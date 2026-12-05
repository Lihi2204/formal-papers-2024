module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevRatioBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import Papers.arxiv_2401_01745.MultirateRKC

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Stability Analysis for mRKC and emRKC

Formalization of Section 4.4 (`src/exp_mES.tex:91-183`) of `arXiv:2401.01745` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Linear scalar test problems (`eq:test_eq_emRKC`, `eq:test_eq_mRKC`), exact closed-form averaged
  forces for `mrkcAveragedForce` and `emrkcAveragedForce`, and exact single-step amplification
  factors for `mrkcStep` and `emrkcStep`.
* Lemma `lemma:stab_mRKC` (`eq:cond_stab_mRKC_raw`, `eq:cond_stab_mRKC_raw_equiv`): stability of
  mRKC whenever `-ℓ_s ≤ Δt Φ_m(η λ_F)(λ_F + λ_S) ≤ 0`.
* Lemma `lemma:stab_cond` (`item:cond_A`, sharp `item:cond_B`): verification of the raw stability
  condition under `(H1)` (`mrkc_stab_cond_H1` via `rkcStabilityPoly_ratio_bound_le_one`) and
  sharp `(H2)` (`(2 + ε)|λ_S| ≤ ε|λ_F|`, `mrkc_stab_cond_H2` via
  `neg_inv_one_add_le_rkcStabilityPoly`), together with the explicit refutation
  `mrkc_cond_B_four_ratio_refuted` of `src/exp_mES.tex:137` footnote 1 (`λ_F ≤ 4 λ_S`).
* Theorems `thm:stab_mRKC`, `thm:stab_emRKC`, and unconditional step-size selection
  (`exists_unconditional_emrkc_stages`).

## Formalization Notes

* `src/exp_mES.tex:137` footnote 1 states *"Essentially we need λ_F ≤ 4 λ_S"* for `(H2)`. At
  `ε = 1 / 20`, `s = 1`, `m = 2`, `λ_S = -1`, `λ_F = -4`, `Δt = 63423 / 67220`, `algo:mRKC`
  selects `(s, m) = (1, 2)` and satisfies `eq:stab_cond_B` and `λ_F ≤ 4 λ_S`, yet produces
  `|R_1^ε(Δt Φ_2^ε(η λ_F)(λ_F + λ_S))| = 36535 / 26888 > 1` (`mrkc_cond_B_four_ratio_refuted`).
  The sharp sufficient threshold is `(2 + ε)|λ_S| ≤ ε|λ_F|` (`mrkc_stab_cond_H2`).
-/

public section

namespace Papers.arxiv_2401_01745

open NumericalAnalysis Polynomial Polynomial.Chebyshev Set

/-! ### Linear Test Problems and Exact Averaged Amplification Factors -/

section LinearTestEquations

/-- Right-hand side `λ_F y + λ_S y + λ_E y` of the linear scalar test ODE (`eq:test_eq_emRKC`,
reducing to `eq:test_eq_mRKC` when `λ_E = 0`). -/
def linearTestRHS (lamF lamS lamE y : ℝ) : ℝ := lamF * y + lamS * y + lamE * y

/-- Definitional unfolding of `linearTestRHS`. -/
theorem linearTestRHS_def (lamF lamS lamE : ℝ) :
    linearTestRHS lamF lamS lamE = fun y ↦ lamF * y + lamS * y + lamE * y := by rfl

@[simp, grind =]
theorem linearTestRHS_apply (lamF lamS lamE y : ℝ) :
    linearTestRHS lamF lamS lamE y = lamF * y + lamS * y + lamE * y := by rfl

/-- Exact solution `t ↦ exp ((λ_F + λ_S + λ_E) t) * y₀` of `eq:test_eq_emRKC`. -/
theorem hasDerivAt_linearTestSolution (lamF lamS lamE y₀ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp ((lamF + lamS + lamE) * τ) * y₀)
      (linearTestRHS lamF lamS lamE (Real.exp ((lamF + lamS + lamE) * t) * y₀)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ (lamF + lamS + lamE) * τ) (lamF + lamS + lamE) t := by
    simpa using (hasDerivAt_id' t).const_mul (lamF + lamS + lamE)
  exact ((hlin.exp).mul_const y₀).congr_deriv (by rw [linearTestRHS_apply]; ring)

/-- Modified linear multiplier `Φ_m(η λ_F)(λ_F + λ_S)` of mRKC on `y' = (λ_F + λ_S) y`. -/
noncomputable def mrkcLinearAveragedEigenvalue (eps : ℝ) (m : ℕ) (η lamF lamS : ℝ) : ℝ :=
  rkcPhi m eps (η * lamF) * (lamF + lamS)

/-- Definitional unfolding of `mrkcLinearAveragedEigenvalue`. -/
theorem mrkcLinearAveragedEigenvalue_def (eps : ℝ) (m : ℕ) (η lamF lamS : ℝ) :
    mrkcLinearAveragedEigenvalue eps m η lamF lamS =
      rkcPhi m eps (η * lamF) * (lamF + lamS) := by rfl

@[simp, grind =]
theorem mrkcLinearAveragedEigenvalue_zero_eta {eps : ℝ} {m : ℕ} (hm : 1 ≤ m) (lamF lamS : ℝ) :
    mrkcLinearAveragedEigenvalue eps m 0 lamF lamS = lamF + lamS := by
  rw [mrkcLinearAveragedEigenvalue_def, zero_mul, rkcPhi_apply_zero hm, one_mul]

/-- Modified linear multiplier `Φ_m(η λ_F)(λ_F + λ_S) e^{η λ_E} + φ(η λ_E) λ_E` of emRKC
on `eq:test_eq_emRKC` (`src/exp_mES.tex:166`). -/
noncomputable def emrkcLinearAveragedEigenvalue (eps : ℝ) (m : ℕ)
    (η lamF lamS lamE : ℝ) : ℝ :=
  rkcPhi m eps (η * lamF) * (lamF + lamS) * Real.exp (η * lamE) + expPhi (η * lamE) * lamE

/-- Definitional unfolding of `emrkcLinearAveragedEigenvalue`. -/
theorem emrkcLinearAveragedEigenvalue_def (eps : ℝ) (m : ℕ) (η lamF lamS lamE : ℝ) :
    emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE =
      rkcPhi m eps (η * lamF) * (lamF + lamS) * Real.exp (η * lamE) +
        expPhi (η * lamE) * lamE := by rfl

@[simp, grind =]
theorem emrkcLinearAveragedEigenvalue_zero_exp (eps : ℝ) (m : ℕ) (η lamF lamS : ℝ) :
    emrkcLinearAveragedEigenvalue eps m η lamF lamS 0 =
      mrkcLinearAveragedEigenvalue eps m η lamF lamS := by
  simp [emrkcLinearAveragedEigenvalue_def, mrkcLinearAveragedEigenvalue_def]

/-- Exact linear evaluation `mrkcAveragedForce (λ_F • ·) (λ_S • ·) ε m t η y =
`mrkcLinearAveragedEigenvalue ε m η λ_F λ_S • y` (`eq:cond_stab_mRKC_raw_equiv`). -/
theorem mrkcAveragedForce_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) {η : ℝ} (hη : η ≠ 0)
    (lamF lamS : ℝ) (y : E) :
    mrkcAveragedForce (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m t η y =
      mrkcLinearAveragedEigenvalue eps m η lamF lamS • y := by
  rw [mrkcAveragedForce_of_ne_zero _ _ eps m t hη y]
  have haff : rkcStageIter m eps η (fun _ u ↦ lamF • u + lamS • y) t y m =
      rkcStabilityPoly m eps (η * lamF) • y +
        (rkcPhi m eps (η * lamF) * η) • (lamS • y) := by
    simpa only using rkcStageIter_affine (E := E) hm heps η lamF (lamS • y) t y
  rw [haff]
  have hmul : rkcStabilityPoly m eps (η * lamF) - 1 =
      (η * lamF) * rkcPhi m eps (η * lamF) := (mul_rkcPhi hm heps (η * lamF)).symm
  calc η⁻¹ • ((rkcStabilityPoly m eps (η * lamF) • y +
          (rkcPhi m eps (η * lamF) * η) • (lamS • y)) - y)
      = η⁻¹ • ((rkcStabilityPoly m eps (η * lamF) - 1) • y +
          (η * rkcPhi m eps (η * lamF) * lamS) • y) := by
          congr 1
          rw [sub_smul, one_smul, smul_smul,
            show rkcPhi m eps (η * lamF) * η * lamS = η * rkcPhi m eps (η * lamF) * lamS by
              ring]
          abel
    _ = η⁻¹ • ((η * rkcPhi m eps (η * lamF) * (lamF + lamS)) • y) := by
          congr 1; rw [hmul, ← add_smul]; congr 1; ring
    _ = mrkcLinearAveragedEigenvalue eps m η lamF lamS • y := by
          rw [smul_smul, mrkcLinearAveragedEigenvalue_def]
          congr 1; field_simp [hη]

/-- Outer `s`-stage RKC step applied to `mrkcAveragedForce` on the linear test system equals
`rkcStabilityPoly s ε (Δt * mrkcLinearAveragedEigenvalue ε m η λ_F λ_S) • y`. -/
theorem rkcStageIter_mrkcLinear_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {eps : ℝ} (heps : 0 ≤ eps) (t dt : ℝ) {η : ℝ}
    (hη : η ≠ 0) (lamF lamS : ℝ) (y : E) :
    rkcStageIter s eps dt
        (fun τ w ↦ mrkcAveragedForce (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
        t y s =
      rkcStabilityPoly s eps (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) • y := by
  have hcongr := rkcStageIter_eq_of_eq s eps dt t y
    (f := fun τ w ↦ mrkcAveragedForce (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
    (g := fun _ w ↦ mrkcLinearAveragedEigenvalue eps m η lamF lamS • w)
    (fun τ w ↦ mrkcAveragedForce_linear heps hm τ hη lamF lamS w) s
  rw [hcongr]
  simpa only [add_zero, smul_zero] using
    rkcStageIter_affine (E := E) hs heps dt (mrkcLinearAveragedEigenvalue eps m η lamF lamS) 0 t y

/-- Exact `mrkcStep` formula on the linear test equation `y' = (λ_F + λ_S) y`. -/
theorem mrkcStep_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {eps : ℝ} (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2) (rhoF rhoS t dt lamF lamS : ℝ)
    (y : E) :
    let (s, ellS) := mrkcGetStages dt rhoS eps
    let η := 2 * dt / ellS
    let m := (mrkcGetStages η rhoF eps).1
    mrkcStep (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps rhoF rhoS t dt y =
      rkcStabilityPoly s eps (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) • y := by
  dsimp only
  by_cases hdt : dt = 0
  · subst hdt
    rw [mrkcStep_zero_dt, mrkcGetStages_def, zero_mul, rkcStabilityPoly_zero _ heps, one_smul]
  · have hs1 : 1 ≤ (mrkcGetStages dt rhoS eps).1 := by
      rw [mrkcGetStages_def]; exact one_le_emrkcGetStages dt rhoS eps
    have hm1 : 1 ≤ (mrkcGetStages (2 * dt / (mrkcGetStages dt rhoS eps).2) rhoF eps).1 := by
      rw [mrkcGetStages_def]; exact one_le_emrkcGetStages _ rhoF eps
    have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
    have hs_pos : (0 : ℝ) < ((emrkcGetStages dt rhoS eps).1 : ℝ) :=
      Nat.cast_pos.mpr (one_le_emrkcGetStages dt rhoS eps)
    have hellS_pos : 0 < (mrkcGetStages dt rhoS eps).2 := by
      rw [mrkcGetStages_def, emrkcGetStages_snd]
      exact mul_pos hβ (sq_pos_of_pos hs_pos)
    have hη_ne : 2 * dt / (mrkcGetStages dt rhoS eps).2 ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hdt) hellS_pos.ne'
    rw [mrkcStep_def, mrkcStageIter_def, mrkcEta_def]
    exact rkcStageIter_mrkcLinear_eq hs1 hm1 heps t dt hη_ne lamF lamS y

/-- Exact formula `emrkcExpPoint = Real.exp (η * λ_E) • y` on `y' = Λ y` with
`Λ = Matrix.diagonal ![λ_E]` and `y_∞ = 0` (`src/exp_mES.tex:159`). -/
theorem emrkcExpPoint_scalar_eq (lamE η : ℝ) (y : Fin 1 → ℝ) :
    emrkcExpPoint (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0) η y =
      Real.exp (η * lamE) • y := by
  have heq : emrkcExpPoint (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0) η y =
      expEulerStep (Matrix.diagonal ![lamE]) 0 η y := by
    rw [emrkcExpPoint_def, expEulerStep_eq_exp_sub_one]
  rw [heq]
  ext i
  fin_cases i
  rw [expEulerStep_diagonal_apply]
  simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
  change y 0 + (Real.exp (η * ![lamE] 0) - 1) * y 0 = Real.exp (η * lamE) * y 0
  simp only [Matrix.cons_val_zero]
  ring

/-- Exact linear evaluation `emrkcAveragedForce = emrkcLinearAveragedEigenvalue • y` on
`eq:test_eq_emRKC` (`src/exp_mES.tex:166`). -/
theorem emrkcAveragedForce_linear {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    {η : ℝ} (hη : η ≠ 0) (lamF lamS lamE : ℝ) (y : Fin 1 → ℝ) :
    emrkcAveragedForce (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
        (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m t η y =
      emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE • y := by
  rw [emrkcAveragedForce_of_ne_zero _ _ _ _ eps m t hη y, emrkcExpPoint_scalar_eq lamE η y]
  set yE : Fin 1 → ℝ := Real.exp (η * lamE) • y
  have haff : rkcStageIter m eps η (fun _ u ↦ lamF • u + lamS • yE) t yE m =
      rkcStabilityPoly m eps (η * lamF) • yE +
        (rkcPhi m eps (η * lamF) * η) • (lamS • yE) := by
    simpa only using rkcStageIter_affine (E := Fin 1 → ℝ) hm heps η lamF (lamS • yE) t yE
  rw [haff]
  have hmul : rkcStabilityPoly m eps (η * lamF) - 1 =
      (η * lamF) * rkcPhi m eps (η * lamF) := (mul_rkcPhi hm heps (η * lamF)).symm
  have hexp : Real.exp (η * lamE) - 1 = (η * lamE) * expPhi (η * lamE) :=
    (mul_expPhi_real (η * lamE)).symm
  have hu : rkcStabilityPoly m eps (η * lamF) • yE +
      (rkcPhi m eps (η * lamF) * η) • (lamS • yE) - y =
      (η * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE) • y := by
    dsimp only [yE]
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    conv_lhs => rhs; rw [← one_smul ℝ y]
    rw [← sub_smul, emrkcLinearAveragedEigenvalue_def]
    congr 1
    calc rkcStabilityPoly m eps (η * lamF) * Real.exp (η * lamE) +
            rkcPhi m eps (η * lamF) * η * lamS * Real.exp (η * lamE) - 1
        = ((rkcStabilityPoly m eps (η * lamF) - 1) +
            η * rkcPhi m eps (η * lamF) * lamS) * Real.exp (η * lamE) +
            (Real.exp (η * lamE) - 1) := by ring
      _ = (η * rkcPhi m eps (η * lamF) * (lamF + lamS)) * Real.exp (η * lamE) +
            (η * lamE) * expPhi (η * lamE) := by rw [hmul, hexp]; ring
      _ = η * (rkcPhi m eps (η * lamF) * (lamF + lamS) * Real.exp (η * lamE) +
            expPhi (η * lamE) * lamE) := by ring
  rw [hu, smul_smul]
  congr 1
  field_simp [hη]

/-- Outer `s`-stage RKC step applied to `emrkcAveragedForce` on `eq:test_eq_emRKC` equals
`rkcStabilityPoly s ε (Δt * emrkcLinearAveragedEigenvalue ε m η λ_F λ_S λ_E) • y`. -/
theorem rkcStageIter_emrkcLinear_eq {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {eps : ℝ}
    (heps : 0 ≤ eps) (t dt : ℝ) {η : ℝ} (hη : η ≠ 0) (lamF lamS lamE : ℝ) (y : Fin 1 → ℝ) :
    rkcStageIter s eps dt
        (fun τ w ↦ emrkcAveragedForce (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
          (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
        t y s =
      rkcStabilityPoly s eps
        (dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE) • y := by
  have hcongr := rkcStageIter_eq_of_eq s eps dt t y
    (f := fun τ w ↦ emrkcAveragedForce (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
      (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
    (g := fun _ w ↦ emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE • w)
    (fun τ w ↦ emrkcAveragedForce_linear heps hm τ hη lamF lamS lamE w) s
  rw [hcongr]
  simpa only [add_zero, smul_zero] using
    rkcStageIter_affine (E := Fin 1 → ℝ) hs heps dt
      (emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE) 0 t y

/-- Exact `emrkcStep` formula on `y' = (λ_F + λ_S + λ_E) y` (`Fin 1 → ℝ`). -/
theorem emrkcStep_linear {eps : ℝ} (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2)
    (rhoF rhoS t dt lamF lamS lamE : ℝ) (y : Fin 1 → ℝ) :
    let (s, ellS) := emrkcGetStages dt rhoS eps
    let η := 2 * dt / ellS
    let m := (emrkcGetStages η rhoF eps).1
    emrkcStep (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
        (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps rhoF rhoS t dt y =
      rkcStabilityPoly s eps
        (dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE) • y := by
  dsimp only
  by_cases hdt : dt = 0
  · subst hdt
    rw [emrkcStep_zero_dt, zero_mul, rkcStabilityPoly_zero _ heps, one_smul]
  · have hs1 : 1 ≤ (emrkcGetStages dt rhoS eps).1 := one_le_emrkcGetStages dt rhoS eps
    have hm1 : 1 ≤ (emrkcGetStages (2 * dt / (emrkcGetStages dt rhoS eps).2) rhoF eps).1 :=
      one_le_emrkcGetStages _ rhoF eps
    have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
    have hs_pos : (0 : ℝ) < ((emrkcGetStages dt rhoS eps).1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hellS_pos : 0 < (emrkcGetStages dt rhoS eps).2 := by
      rw [emrkcGetStages_snd]; positivity
    have hη_ne : 2 * dt / (emrkcGetStages dt rhoS eps).2 ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hdt) hellS_pos.ne'
    rw [emrkcStep_apply]
    exact rkcStageIter_emrkcLinear_eq hs1 hm1 heps t dt hη_ne lamF lamS lamE y

end LinearTestEquations

/-! ### Stability Conditions for mRKC (`lemma:stab_mRKC`, `lemma:stab_cond`, `thm:stab_mRKC`) -/

section MRKCStability

/-- Contractive iterate bound from scalar amplification `|c| ≤ 1`. -/
private lemma norm_iterate_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (step : E → E) {c : ℝ} (hc : |c| ≤ 1) (hstep : ∀ y : E, step y = c • y) (y₀ : E) (n : ℕ) :
    ‖step^[n] y₀‖ ≤ ‖y₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hstep, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖step^[n] y₀‖ ≤ 1 * ‖step^[n] y₀‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖step^[n] y₀‖ := one_mul _
      _ ≤ ‖y₀‖ := ih

/-- `lemma:stab_mRKC` (`eq:cond_stab_mRKC_raw`): if `-ℓ_s ≤ Δt Φ_m(η λ_F)(λ_F + λ_S) ≤ 0`, then
`|R_s^ε(Δt Φ_m(η λ_F)(λ_F + λ_S))| ≤ 1` and all iterates of the outer `s`-stage RKC step on the
averaged linear force are contractive (`‖y_n‖ ≤ ‖y_0‖`). -/
theorem norm_iterate_mrkcLinear_le_of_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {eps : ℝ} (heps : 0 ≤ eps) {dt η lamF lamS : ℝ}
    (hη : η ≠ 0)
    (hcond : dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ∈
      Set.Icc (-rkcStabilityDomain s eps) 0)
    (t : ℝ) (y₀ : E) (n : ℕ) :
    let step : E → E := fun y ↦ rkcStageIter s eps dt
      (fun τ w ↦ mrkcAveragedForce (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
      t y s
    |rkcStabilityPoly s eps (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS)| ≤ 1 ∧
      ‖step^[n] y₀‖ ≤ ‖y₀‖ := by
  have hlim : -rkcStabilityLimit s eps ≤ dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS :=
    (neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hs heps)).trans hcond.1
  have habs : |rkcStabilityPoly s eps (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS)| ≤ 1 :=
    abs_rkcStabilityPoly_le_one hs heps ⟨hlim, hcond.2⟩
  refine ⟨habs, norm_iterate_smul_le _ habs
    (fun y ↦ rkcStageIter_mrkcLinear_eq hs hm heps t dt hη lamF lamS y) y₀ n⟩

/-- `lemma:stab_cond`, Hypothesis `(H1)` (`eq:stab_cond_A` / `item:cond_A`): for any `m ≥ 2`,
`ε ∈ [0, 1 / 2]`, `λ_F, λ_S ≤ 0`, `Δt |λ_S| ≤ ℓ_s`, `η |λ_F| ≤ ℓ_m`, and
`η = (6 Δt / ℓ_s)(m² / (m² - 1))`, the stability condition `eq:cond_stab_mRKC_raw` holds. -/
theorem mrkc_stab_cond_H1 {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) {eps : ℝ}
    (heps : eps ∈ Set.Icc 0 (1 / 2 : ℝ)) {dt η lamF lamS : ℝ} (hdt : 0 ≤ dt)
    (hF : lamF ≤ 0) (hS : lamS ≤ 0)
    (hS_stab : dt * (-lamS) ≤ rkcStabilityDomain s eps)
    (hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps)
    (hη : η = (6 * dt / rkcStabilityDomain s eps) * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1))) :
    dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ∈
      Set.Icc (-rkcStabilityDomain s eps) 0 := by
  have hm1 : 1 ≤ m := by omega
  have heps_lt : eps < 3 / 2 := by linarith [heps.2]
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sq : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hellS_pos : 0 < rkcStabilityDomain s eps := by
    rw [rkcStabilityDomain_apply]; positivity
  have hη_nn : 0 ≤ η := by rw [hη]; positivity
  have hηF_mem : η * lamF ∈ Set.Icc (-rkcStabilityLimit m eps) 0 := by
    have hlim : -rkcStabilityLimit m eps ≤ -rkcStabilityDomain m eps :=
      neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hm1 heps.1)
    have hlow : -rkcStabilityDomain m eps ≤ η * lamF := by linarith [hF_stab]
    exact ⟨hlim.trans hlow, mul_nonpos_of_nonneg_of_nonpos hη_nn hF⟩
  have hphi_nn : 0 ≤ rkcPhi m eps (η * lamF) := rkcPhi_nonneg hm1 heps.1 hηF_mem
  have hupper : dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ≤ 0 := by
    rw [mrkcLinearAveragedEigenvalue_def]
    exact mul_nonpos_of_nonneg_of_nonpos hdt
      (mul_nonpos_of_nonneg_of_nonpos hphi_nn (by linarith))
  refine ⟨?_, hupper⟩
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp only [zero_mul, Left.neg_nonpos_iff]; exact hellS_pos.le
  · rcases hF.eq_or_lt with rfl | hF_neg
    · rw [mrkcLinearAveragedEigenvalue_def, mul_zero, rkcPhi_apply_zero hm1, one_mul, zero_add]
      linarith [hS_stab]
    · set ellS := rkcStabilityDomain s eps
      have hη_pos : 0 < η := by rw [hη]; positivity
      set x : ℝ := η * (-lamF)
      have hx_pos : 0 < x := mul_pos hη_pos (neg_pos.mpr hF_neg)
      have hx_le : x ≤ rkcStabilityLimit m eps :=
        hF_stab.trans (rkcStabilityDomain_le_rkcStabilityLimit hm1 heps.1)
      have hratio := rkcStabilityPoly_ratio_bound_le_one hm heps ⟨hx_pos, hx_le⟩
      have hP_le : rkcStabilityPoly m eps (-x) ≤ 1 :=
        (abs_le.mp (abs_rkcStabilityPoly_le_one hm1 heps.1
          ⟨neg_le_neg hx_le, neg_nonpos.mpr hx_pos.le⟩)).2
      have h1mP_nn : 0 ≤ 1 - rkcStabilityPoly m eps (-x) := sub_nonneg.mpr hP_le
      have hphi_eq : rkcPhi m eps (η * lamF) = (1 - rkcStabilityPoly m eps (-x)) / x := by
        rw [show η * lamF = -x by dsimp [x]; ring,
          rkcPhi_of_ne_zero hm1 eps (neg_ne_zero.mpr hx_pos.ne')]
        ring
      have hr_le : dt * (-lamS) / ellS ≤ 1 := (div_le_one hellS_pos).mpr hS_stab
      have hcoeff_le : (dt / ellS) * ((-lamF + -lamS) / x) ≤
          ((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2) + x⁻¹ := by
        have h1 : (dt / ellS) * (-lamF / x) = ((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2) := by
          dsimp [x, ellS] at hη ⊢
          rw [hη]; field_simp [hellS_pos.ne', hdt_pos.ne', hm_sq.ne', hF_neg.ne]
        have h2 : (dt / ellS) * (-lamS / x) = (dt * (-lamS) / ellS) * x⁻¹ := by ring
        have h3 : (dt * (-lamS) / ellS) * x⁻¹ ≤ 1 * x⁻¹ :=
          mul_le_mul_of_nonneg_right hr_le (inv_pos.mpr hx_pos).le
        have hsum : (dt / ellS) * ((-lamF + -lamS) / x) =
            (dt / ellS) * (-lamF / x) + (dt / ellS) * (-lamS / x) := by ring
        linarith
      have hprod : ((dt / ellS) * ((-lamF + -lamS) / x)) * (1 - rkcStabilityPoly m eps (-x)) ≤
          1 :=
        (mul_le_mul_of_nonneg_right hcoeff_le h1mP_nn).trans hratio
      have hrew : -(dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) =
          ellS * (((dt / ellS) * ((-lamF + -lamS) / x)) *
            (1 - rkcStabilityPoly m eps (-x))) := by
        rw [mrkcLinearAveragedEigenvalue_def, hphi_eq]
        field_simp [hellS_pos.ne', hx_pos.ne']
        ring
      have hneg_le : -(dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) ≤ ellS := by
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left hprod hellS_pos.le).trans_eq (mul_one ellS)
      linarith

/-- `lemma:stab_cond`, sharp Hypothesis `(H2)` (`eq:stab_cond_B` / `item:cond_B`): under
`η |λ_F| ≤ ℓ_m`, `η = 2 Δt / ℓ_s`, and the sharp scale-separation condition
`(2 + ε)|λ_S| ≤ ε|λ_F|` (which holds together with `Δt |λ_S| ≤ ℓ_s` whenever `(s, m)` come from
`mrkcGetStages`), the stability condition `eq:cond_stab_mRKC_raw` holds. -/
theorem mrkc_stab_cond_H2 {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {eps : ℝ}
    (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2) {dt η lamF lamS : ℝ} (hdt : 0 ≤ dt)
    (hF : lamF ≤ 0) (hS : lamS ≤ 0)
    (hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps)
    (hη : η = 2 * dt / rkcStabilityDomain s eps)
    (hgap : (2 + eps) * (-lamS) ≤ eps * (-lamF)) :
    dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ∈
      Set.Icc (-rkcStabilityDomain s eps) 0 := by
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellS_pos : 0 < rkcStabilityDomain s eps := by
    rw [rkcStabilityDomain_apply]; positivity
  have hη_nn : 0 ≤ η := by rw [hη]; positivity
  have hηF_mem : η * lamF ∈ Set.Icc (-rkcStabilityLimit m eps) 0 := by
    have hlim : -rkcStabilityLimit m eps ≤ -rkcStabilityDomain m eps :=
      neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hm heps)
    have hlow : -rkcStabilityDomain m eps ≤ η * lamF := by linarith [hF_stab]
    exact ⟨hlim.trans hlow, mul_nonpos_of_nonneg_of_nonpos hη_nn hF⟩
  have hphi_nn : 0 ≤ rkcPhi m eps (η * lamF) := rkcPhi_nonneg hm heps hηF_mem
  have hupper : dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ≤ 0 := by
    rw [mrkcLinearAveragedEigenvalue_def]
    exact mul_nonpos_of_nonneg_of_nonpos hdt
      (mul_nonpos_of_nonneg_of_nonpos hphi_nn (by linarith))
  refine ⟨?_, hupper⟩
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp only [zero_mul, Left.neg_nonpos_iff]; exact hellS_pos.le
  · rcases hF.eq_or_lt with rfl | hF_neg
    · have hS0 : lamS = 0 := by nlinarith
      subst hS0
      simp only [mrkcLinearAveragedEigenvalue_def, zero_add, mul_zero, Left.neg_nonpos_iff]
      exact hellS_pos.le
    · set ellS := rkcStabilityDomain s eps
      have hη_pos : 0 < η := by rw [hη]; positivity
      have hηF_dom : η * lamF ∈ Set.Icc (-rkcStabilityDomain m eps) 0 :=
        ⟨by linarith [hF_stab], mul_nonpos_of_nonneg_of_nonpos hη_nn hF⟩
      have htrough : -(1 + eps)⁻¹ ≤ rkcStabilityPoly m eps (η * lamF) :=
        neg_inv_one_add_le_rkcStabilityPoly hm heps
          (by simpa only [rkcStabilityDomain_apply] using hηF_dom)
      have h1mP : 1 - rkcStabilityPoly m eps (η * lamF) ≤ (2 + eps) / (1 + eps) := by
        have h1 : 1 - rkcStabilityPoly m eps (η * lamF) ≤ 1 + (1 + eps)⁻¹ := by linarith
        refine h1.trans_eq ?_
        field_simp [(by linarith : 0 < 1 + eps).ne']
        ring
      have hneg_ηF : 0 < -(η * lamF) := neg_pos.mpr (mul_neg_of_pos_of_neg hη_pos hF_neg)
      have hphi_eq : rkcPhi m eps (η * lamF) =
          (1 - rkcStabilityPoly m eps (η * lamF)) / (η * (-lamF)) := by
        rw [rkcPhi_of_ne_zero hm eps (mul_ne_zero hη_pos.ne' hF_neg.ne)]
        field_simp [hη_pos.ne', hF_neg.ne]
        ring
      have hphi_bd : η * rkcPhi m eps (η * lamF) * (-lamF) ≤ (2 + eps) / (1 + eps) := by
        rw [hphi_eq, show η * ((1 - rkcStabilityPoly m eps (η * lamF)) / (η * (-lamF))) *
            (-lamF) = 1 - rkcStabilityPoly m eps (η * lamF) from by
          field_simp [hη_pos.ne', hF_neg.ne]]
        exact h1mP
      have hgap_ratio : ((2 + eps) / (1 + eps)) * ((-lamF + -lamS) / (-lamF)) ≤ 2 := by
        have hnum : (2 + eps) * (-lamF + -lamS) ≤ 2 * (1 + eps) * (-lamF) := by linarith
        have hden : 0 < (1 + eps) * (-lamF) := mul_pos (by linarith) (neg_pos.mpr hF_neg)
        rw [div_mul_div_comm, div_le_iff₀ hden]
        linarith
      have hdt_eq : dt = ellS * η / 2 := by
        dsimp [ellS] at hη ⊢
        rw [hη]; field_simp [hellS_pos.ne']
      have hrew : -(dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) =
          (ellS / 2) * (η * rkcPhi m eps (η * lamF) * (-lamF)) *
            ((-lamF + -lamS) / (-lamF)) := by
        rw [mrkcLinearAveragedEigenvalue_def, hdt_eq]
        field_simp [hF_neg.ne]
        ring
      have hsum_nn : 0 ≤ (-lamF + -lamS) / (-lamF) :=
        div_nonneg (by linarith) (neg_pos.mpr hF_neg).le
      have hneg_le : -(dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) ≤ ellS := by
        rw [hrew]
        calc (ellS / 2) * (η * rkcPhi m eps (η * lamF) * (-lamF)) * ((-lamF + -lamS) / (-lamF))
            ≤ (ellS / 2) * ((2 + eps) / (1 + eps)) * ((-lamF + -lamS) / (-lamF)) := by
                have h1 := mul_le_mul_of_nonneg_left hphi_bd (by positivity : 0 ≤ ellS / 2)
                exact mul_le_mul_of_nonneg_right h1 hsum_nn
          _ = (ellS / 2) * (((2 + eps) / (1 + eps)) * ((-lamF + -lamS) / (-lamF))) := by ring
          _ ≤ (ellS / 2) * 2 := mul_le_mul_of_nonneg_left hgap_ratio (by positivity)
          _ = ellS := by ring
      linarith

/-- Erratum 2 refutation (`src/exp_mES.tex:137` fn. 1): `λ_F ≤ 4 λ_S` with `eq:stab_cond_B`
does NOT imply `eq:cond_stab_mRKC_raw` or mRKC stability. At `ε = 1 / 20`, `λ_S = -1`,
`λ_F = -4`, `Δt = 63423 / 67220`, `mrkcGetStages` selects `s = 1`, `η = 6561 / 6722`, `m = 2`,
satisfying `eq:stab_cond_B` and `λ_F ≤ 4 λ_S`, yet `|mrkcStep ... Δt (1 : ℝ)| = 36535 / 26888 > 1`.
-/
theorem mrkc_cond_B_four_ratio_refuted :
    let eps := mrkcDefaultEps
    let lamS : ℝ := -1
    let lamF : ℝ := -4
    let dt : ℝ := 63423 / 67220
    let η : ℝ := 6561 / 6722
    lamF ≤ 4 * lamS ∧
      dt * (-lamS) ≤ rkcStabilityDomain 1 eps ∧
      η * (-lamF) ≤ rkcStabilityDomain 2 eps ∧
      η = 2 * dt / rkcStabilityDomain 1 eps ∧
      mrkcGetStages dt (-lamS) eps = (1, 29 / 15) ∧
      (mrkcGetStages η (-lamF) eps).1 = 2 ∧
      dt * mrkcLinearAveragedEigenvalue eps 2 η lamF lamS < -rkcStabilityDomain 1 eps ∧
      1 < |rkcStabilityPoly 1 eps (dt * mrkcLinearAveragedEigenvalue eps 2 η lamF lamS)| ∧
      |mrkcStep (fun _ u ↦ lamF * u) (fun _ u ↦ lamS * u) eps (-lamF) (-lamS) 0 dt (1 : ℝ)| =
        36535 / 26888 := by
  intro eps lamS lamF dt η
  have heps_eq : eps = 1 / 20 := mrkcDefaultEps_def
  have hβ : rkcBeta eps = 29 / 15 := by rw [heps_eq, rkcBeta_def]; norm_num
  have heps_nn : 0 ≤ eps := by rw [heps_eq]; norm_num
  have heps_lt : eps < 3 / 2 := by rw [heps_eq]; norm_num
  have hdom1 : rkcStabilityDomain 1 eps = 29 / 15 := by
    rw [rkcStabilityDomain_apply, hβ]; norm_num
  have hdom2 : rkcStabilityDomain 2 eps = 116 / 15 := by
    rw [rkcStabilityDomain_apply, hβ]; norm_num
  have hceil1 : Nat.ceil (Real.sqrt (dt * (-lamS) / rkcBeta eps)) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
    refine ⟨?_, ?_⟩
    · norm_num only [Nat.cast_one, sub_self]
      rw [Real.sqrt_pos, hβ]
      norm_num [dt, lamS]
    · rw [Nat.cast_one, Real.sqrt_le_iff]
      norm_num [hβ, dt, lamS]
  have hget1 : mrkcGetStages dt (-lamS) eps = (1, 29 / 15) := by
    rw [mrkcGetStages_def, emrkcGetStages_def, hceil1, max_eq_right (by decide : 1 ≤ 1)]
    norm_num [hβ]
  have hceil2 : Nat.ceil (Real.sqrt (η * (-lamF) / rkcBeta eps)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num : 2 ≠ 0)]
    refine ⟨?_, ?_⟩
    · norm_num only [Nat.cast_ofNat]
      rw [Real.lt_sqrt (by norm_num), hβ]
      norm_num [η, lamF]
    · norm_num only [Nat.cast_ofNat]
      rw [Real.sqrt_le_iff, hβ]
      norm_num [η, lamF]
  have hget2 : (mrkcGetStages η (-lamF) eps).1 = 2 := by
    rw [mrkcGetStages_def, emrkcGetStages_def, hceil2, max_eq_right (by decide : 1 ≤ 2)]
  have hω0 : rkcOmegaZero 2 eps = 81 / 80 := by
    rw [rkcOmegaZero_def, heps_eq]; norm_num
  have hT2 : (T ℝ ((2 : ℕ) : ℤ)).eval (81 / 80 : ℝ) = 3361 / 3200 := by
    have h := congr_arg (Polynomial.eval (81 / 80 : ℝ)) (T_two ℝ)
    norm_num at h
    exact h
  have hω1 : rkcOmegaOne 2 eps = 3361 / 12960 := by
    rw [rkcOmegaOne_eq_div_U (by decide : 1 ≤ 2), hω0, hT2]
    norm_num [U_one]
  have hP2 : rkcStabilityPoly 2 eps (η * lamF) = -(3200 / 3361 : ℝ) := by
    rw [rkcStabilityPoly_def]
    have harg : rkcOmegaZero 2 eps + rkcOmegaOne 2 eps * (η * lamF) = 0 := by
      rw [hω0, hω1]; norm_num [η, lamF]
    have hT0 : (T ℝ ((2 : ℕ) : ℤ)).eval (0 : ℝ) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, T_two]; norm_num
    rw [harg, hT0, hω0, hT2]
    norm_num
  have hphi2 : rkcPhi 2 eps (η * lamF) = 1 / 2 := by
    rw [rkcPhi_of_ne_zero (by decide : 1 ≤ 2) eps (by norm_num [η, lamF]), hP2]
    norm_num [η, lamF]
  have heig : dt * mrkcLinearAveragedEigenvalue eps 2 η lamF lamS = -(63423 / 26888 : ℝ) := by
    rw [mrkcLinearAveragedEigenvalue_def, hphi2]
    norm_num [dt, lamF, lamS]
  have hP1 : rkcStabilityPoly 1 eps (dt * mrkcLinearAveragedEigenvalue eps 2 η lamF lamS) =
      -(36535 / 26888 : ℝ) := by
    rw [heig, rkcStabilityPoly_one heps_nn]
    norm_num
  have hstep_eq :
      mrkcStep (fun _ u ↦ lamF * u) (fun _ u ↦ lamS * u) eps (-lamF) (-lamS) 0 dt (1 : ℝ) =
        -(36535 / 26888 : ℝ) := by
    have hlin := mrkcStep_linear (E := ℝ) heps_nn heps_lt (-lamF) (-lamS) 0 dt lamF lamS (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at hlin
    rw [hget1] at hlin
    have hη_eq : 2 * dt / (29 / 15 : ℝ) = η := by norm_num [dt, η]
    dsimp only at hlin
    rw [hη_eq, hget2, hP1] at hlin
    exact hlin
  refine ⟨by norm_num [lamF, lamS], ?_, ?_, ?_, hget1, hget2, ?_, ?_, ?_⟩
  · rw [hdom1]; norm_num [dt, lamS]
  · rw [hdom2]; norm_num [η, lamF]
  · rw [hdom1]; norm_num [η, dt]
  · rw [heig, hdom1]; norm_num
  · rw [hP1]; norm_num
  · rw [hstep_eq]; norm_num

/-- `thm:stab_mRKC` (under Hypothesis `(H1)`): if `s ≥ 1`, `m ≥ 2`, `ε ∈ [0, 1 / 2]`, and
`eq:stab_cond_A` holds, then every iterate of the outer `s`-stage RKC step on `y' = (λ_F + λ_S) y`
satisfies `‖y_n‖ ≤ ‖y_0‖`. -/
theorem thm_stab_mRKC_H1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) {eps : ℝ} (heps : eps ∈ Set.Icc 0 (1 / 2 : ℝ))
    {dt η lamF lamS : ℝ} (hdt : 0 ≤ dt) (hη_ne : η ≠ 0) (hF : lamF ≤ 0) (hS : lamS ≤ 0)
    (hS_stab : dt * (-lamS) ≤ rkcStabilityDomain s eps)
    (hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps)
    (hη : η = (6 * dt / rkcStabilityDomain s eps) * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)))
    (t : ℝ) (y₀ : E) (n : ℕ) :
    let step : E → E := fun y ↦ rkcStageIter s eps dt
      (fun τ w ↦ mrkcAveragedForce (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w)
      t y s
    ‖step^[n] y₀‖ ≤ ‖y₀‖ :=
  (norm_iterate_mrkcLinear_le_of_cond hs (by omega : 1 ≤ m) heps.1 hη_ne
    (mrkc_stab_cond_H1 hs hm heps hdt hF hS hS_stab hF_stab hη) t y₀ n).2

/-- `thm:stab_mRKC` (under sharp Hypothesis `(H2)`): for `(2 + ε)|λ_S| ≤ ε|λ_F|`, every iterate
of `mrkcStep` on `y' = (λ_F + λ_S) y` satisfies `‖(mrkcStep ...)^[n] y_0‖ ≤ ‖y_0‖` for ALL
`Δt ≥ 0`. -/
theorem thm_stab_mRKC_H2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eps : ℝ} (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2) {dt lamF lamS : ℝ} (hdt : 0 ≤ dt)
    (hF : lamF ≤ 0) (hS : lamS ≤ 0) (hgap : (2 + eps) * (-lamS) ≤ eps * (-lamF))
    (t : ℝ) (y₀ : E) (n : ℕ) :
    ‖(mrkcStep (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u)
        eps (-lamF) (-lamS) t dt)^[n] y₀‖ ≤ ‖y₀‖ := by
  let s := (mrkcGetStages dt (-lamS) eps).1
  let ellS := (mrkcGetStages dt (-lamS) eps).2
  let η := 2 * dt / ellS
  let m := (mrkcGetStages η (-lamF) eps).1
  have hs1 : 1 ≤ s := by
    dsimp [s]; rw [mrkcGetStages_def]; exact one_le_emrkcGetStages dt (-lamS) eps
  have hm1 : 1 ≤ m := by
    dsimp [m]; rw [mrkcGetStages_def]; exact one_le_emrkcGetStages η (-lamF) eps
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellS_eq : ellS = rkcStabilityDomain s eps := by
    dsimp [ellS, s]; rw [mrkcGetStages_def, emrkcGetStages_snd, rkcStabilityDomain_apply]
  have hellS_pos : 0 < ellS := by rw [hellS_eq, rkcStabilityDomain_apply]; positivity
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps := by
    dsimp [m]; rw [mrkcGetStages_def, rkcStabilityDomain_apply, ← emrkcGetStages_snd]
    exact mul_le_emrkcGetStages_snd (dt := η) (rho := -lamF) (eps := eps) hη_nn
      (neg_nonneg.mpr hF) heps_lt
  have hcond := mrkc_stab_cond_H2 hs1 hm1 heps heps_lt hdt hF hS hF_stab
    (by dsimp [η]; rw [hellS_eq]) hgap
  have hlim : -rkcStabilityLimit s eps ≤ dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS :=
    (neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hs1 heps)).trans hcond.1
  have habs : |rkcStabilityPoly s eps (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS)| ≤ 1 :=
    abs_rkcStabilityPoly_le_one hs1 heps ⟨hlim, hcond.2⟩
  exact norm_iterate_smul_le _ habs
    (fun y ↦ mrkcStep_linear heps heps_lt (-lamF) (-lamS) t dt lamF lamS y) y₀ n

end MRKCStability

/-! ### Stability Analysis for emRKC (`thm:stab_emRKC`, `src/exp_mES.tex:151-183`) -/

section EMRKCStability

/-- Core exponential stability inequality (`src/exp_mES.tex:176-177`): whenever
`-ℓ_s ≤ Δt Φ_m(η λ_F)(λ_F + λ_S) ≤ 0`, `λ_E ≤ 0`, `Δt ≥ 0`, `η > 0`, and `Δt / η ≤ ℓ_s`,
the emRKC averaged multiplier satisfies `-ℓ_s ≤ Δt (Φ_m e^{η λ_E} + φ(η λ_E) λ_E) ≤ 0`. -/
theorem emrkc_averaged_eigenvalue_bounds_of_mrkc {eps : ℝ} {m : ℕ}
    {ellS dt η lamF lamS lamE : ℝ} (hdt : 0 ≤ dt) (hη_pos : 0 < η) (hdt_le : dt / η ≤ ellS)
    (hE : lamE ≤ 0)
    (hmrkc : dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS ∈ Set.Icc (-ellS) 0) :
    dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE ∈ Set.Icc (-ellS) 0 := by
  have hexp_pos : 0 < Real.exp (η * lamE) := Real.exp_pos _
  have hphi_nn : 0 ≤ expPhi (η * lamE) := expPhi_nonneg _
  have hupper : dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE ≤ 0 := by
    rw [emrkcLinearAveragedEigenvalue_def, mul_add]
    have h1 : dt * (rkcPhi m eps (η * lamF) * (lamF + lamS) * Real.exp (η * lamE)) =
        (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) * Real.exp (η * lamE) := by
      rw [mrkcLinearAveragedEigenvalue_def]; ring
    have h2 : dt * (expPhi (η * lamE) * lamE) ≤ 0 := by
      rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdt hphi_nn) hE
    linarith [mul_nonpos_of_nonpos_of_nonneg hmrkc.2 hexp_pos.le]
  refine ⟨?_, hupper⟩
  have hphi_eq : dt * (expPhi (η * lamE) * lamE) = (dt / η) * (Real.exp (η * lamE) - 1) := by
    rw [show dt * (expPhi (η * lamE) * lamE) = (dt / η) * ((η * lamE) * expPhi (η * lamE)) by
      field_simp [hη_pos.ne'], mul_expPhi_real]
  have hexp_sub : Real.exp (η * lamE) - 1 ≤ 0 := by
    rw [sub_nonpos, Real.exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos hη_pos.le hE
  have htail : 0 ≤ (Real.exp (η * lamE) - 1) * (dt / η - ellS) :=
    mul_nonneg_of_nonpos_of_nonpos hexp_sub (sub_nonpos.mpr hdt_le)
  have hrew : dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE =
      (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) * Real.exp (η * lamE) +
        (dt / η) * (Real.exp (η * lamE) - 1) := by
    rw [emrkcLinearAveragedEigenvalue_def, mul_add, hphi_eq, mrkcLinearAveragedEigenvalue_def]
    ring
  have hlo : -ellS * Real.exp (η * lamE) + (dt / η) * (Real.exp (η * lamE) - 1) ≤
      (dt * mrkcLinearAveragedEigenvalue eps m η lamF lamS) * Real.exp (η * lamE) +
        (dt / η) * (Real.exp (η * lamE) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_right hmrkc.1 hexp_pos.le) le_rfl
  have hid : -ellS * Real.exp (η * lamE) + (dt / η) * (Real.exp (η * lamE) - 1) =
      -ellS + (Real.exp (η * lamE) - 1) * (dt / η - ellS) := by ring
  linarith

/-- Helper computing `dt / η ≤ ℓ_s` under either `(H1)` or `(H2)` when `dt > 0`. -/
private lemma div_eta_le_domain_H1 {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) {eps : ℝ}
    (heps : eps ∈ Set.Icc 0 (1 / 2 : ℝ)) {dt η : ℝ} (hdt : 0 < dt)
    (hη : η = (6 * dt / rkcStabilityDomain s eps) * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1))) :
    0 < η ∧ dt / η ≤ rkcStabilityDomain s eps := by
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt (by linarith [heps.2])
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sq : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hellS_pos : 0 < rkcStabilityDomain s eps := by rw [rkcStabilityDomain_apply]; positivity
  have hη_pos : 0 < η := by rw [hη]; positivity
  refine ⟨hη_pos, ?_⟩
  have hratio : dt / η = rkcStabilityDomain s eps * (((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2)) := by
    rw [hη]; field_simp [hellS_pos.ne', hdt.ne', hm_sq.ne']
  have hfrac : ((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rw [hratio]
  exact (mul_le_of_le_one_right hellS_pos.le hfrac)

/-- `thm:stab_emRKC` under Hypothesis `(H1)`: for any `λ_F, λ_S, λ_E ≤ 0`, `m ≥ 2`,
`ε ∈ [0, 1 / 2]`, and `(H1)` parameters, every iterate of the outer `s`-stage RKC step applied to
`emrkcAveragedForce` satisfies `‖y_n‖ ≤ ‖y_0‖`. -/
theorem thm_stab_emRKC_H1 {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) {eps : ℝ}
    (heps : eps ∈ Set.Icc 0 (1 / 2 : ℝ)) {dt η lamF lamS lamE : ℝ} (hdt : 0 ≤ dt)
    (hF : lamF ≤ 0) (hS : lamS ≤ 0) (hE : lamE ≤ 0)
    (hS_stab : dt * (-lamS) ≤ rkcStabilityDomain s eps)
    (hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps)
    (hη : η = (6 * dt / rkcStabilityDomain s eps) * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)))
    (t : ℝ) (y₀ : Fin 1 → ℝ) (n : ℕ) :
    let step : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y ↦ rkcStageIter s eps dt
      (fun τ w ↦ emrkcAveragedForce (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
        (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w) t y s
    ‖step^[n] y₀‖ ≤ ‖y₀‖ := by
  have hm1 : 1 ≤ m := by omega
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · suffices ∀ k : ℕ, (fun y ↦ rkcStageIter s eps 0
        (fun τ w ↦ emrkcAveragedForce (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
          (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps m τ η w) t y s)^[k] y₀ = y₀ by
      simp [this n]
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact sub_eq_zero.mp
        (by simpa only [zero_smul] using rkcStageIter_sub_eq_sum s heps.1 0 _ t y₀ s)
  · obtain ⟨hη_pos, hdt_le⟩ := div_eta_le_domain_H1 hs hm heps hdt_pos hη
    have hmrkc := mrkc_stab_cond_H1 hs hm heps hdt_pos.le hF hS hS_stab hF_stab hη
    have hemrkc := emrkc_averaged_eigenvalue_bounds_of_mrkc hdt_pos.le hη_pos hdt_le hE hmrkc
    have hlim : -rkcStabilityLimit s eps ≤
        dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE :=
      (neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hs heps.1)).trans hemrkc.1
    have habs : |rkcStabilityPoly s eps
        (dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE)| ≤ 1 :=
      abs_rkcStabilityPoly_le_one hs heps.1 ⟨hlim, hemrkc.2⟩
    exact norm_iterate_smul_le _ habs
      (fun y ↦ rkcStageIter_emrkcLinear_eq hs hm1 heps.1 t dt hη_pos.ne' lamF lamS lamE y) y₀ n

/-- `thm:stab_emRKC` under sharp Hypothesis `(H2)`: for any `λ_F, λ_S, λ_E ≤ 0` with
`(2 + ε)|λ_S| ≤ ε|λ_F|` and any `Δt ≥ 0`, every iterate of `emrkcStep` on `eq:test_eq_emRKC`
satisfies `‖(emrkcStep ...)^[n] y_0‖ ≤ ‖y_0‖` unconditionally in `Δt`. -/
theorem thm_stab_emRKC_H2 {eps : ℝ} (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2)
    {dt lamF lamS lamE : ℝ} (hdt : 0 ≤ dt) (hF : lamF ≤ 0) (hS : lamS ≤ 0) (hE : lamE ≤ 0)
    (hgap : (2 + eps) * (-lamS) ≤ eps * (-lamF)) (t : ℝ) (y₀ : Fin 1 → ℝ) (n : ℕ) :
    ‖(emrkcStep (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
        (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps (-lamF) (-lamS) t dt)^[n] y₀‖ ≤
      ‖y₀‖ := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · suffices ∀ k : ℕ, (emrkcStep (fun _ ↦ Matrix.diagonal ![lamE]) (fun _ ↦ 0)
        (fun _ u ↦ lamF • u) (fun _ u ↦ lamS • u) eps (-lamF) (-lamS) t 0)^[k] y₀ = y₀ by
      simp [this n]
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, emrkcStep_zero_dt]
  · let s := (emrkcGetStages dt (-lamS) eps).1
    let ellS := (emrkcGetStages dt (-lamS) eps).2
    let η := 2 * dt / ellS
    let m := (emrkcGetStages η (-lamF) eps).1
    have hs1 : 1 ≤ s := one_le_emrkcGetStages dt (-lamS) eps
    have hm1 : 1 ≤ m := one_le_emrkcGetStages η (-lamF) eps
    have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hellS_eq : ellS = rkcStabilityDomain s eps := by
      dsimp [ellS, s]; rw [emrkcGetStages_snd, rkcStabilityDomain_apply]
    have hellS_pos : 0 < ellS := by rw [hellS_eq, rkcStabilityDomain_apply]; positivity
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hF_stab : η * (-lamF) ≤ rkcStabilityDomain m eps := by
      have h1 := mul_le_emrkcGetStages_snd (dt := η) (rho := -lamF) (eps := eps) hη_pos.le
        (neg_nonneg.mpr hF) heps_lt
      dsimp [m]
      rwa [emrkcGetStages_snd, ← rkcStabilityDomain_apply] at h1
    have hmrkc := mrkc_stab_cond_H2 hs1 hm1 heps heps_lt hdt_pos.le hF hS hF_stab
      (by dsimp [η]; rw [hellS_eq]) hgap
    have hdt_le : dt / η ≤ rkcStabilityDomain s eps := by
      rw [show dt / η = rkcStabilityDomain s eps / 2 by
        dsimp [η]; rw [hellS_eq]; field_simp [hellS_pos.ne', hdt_pos.ne']]
      linarith [hellS_pos]
    have hemrkc := emrkc_averaged_eigenvalue_bounds_of_mrkc hdt_pos.le hη_pos hdt_le hE hmrkc
    have hlim : -rkcStabilityLimit s eps ≤
        dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE :=
      (neg_le_neg_iff.mpr (rkcStabilityDomain_le_rkcStabilityLimit hs1 heps)).trans hemrkc.1
    have habs : |rkcStabilityPoly s eps
        (dt * emrkcLinearAveragedEigenvalue eps m η lamF lamS lamE)| ≤ 1 :=
      abs_rkcStabilityPoly_le_one hs1 heps ⟨hlim, hemrkc.2⟩
    exact norm_iterate_smul_le _ habs
      (fun y ↦ emrkcStep_linear heps heps_lt (-lamF) (-lamS) t dt lamF lamS lamE y) y₀ n

/-- Unconditional step-size stage selection (`src/exp_mES.tex:148,182`): for ANY `Δt ≥ 0`,
`ρ_F ≥ 0`, `ρ_S ≥ 0`, and `ε < 3 / 2`, `emrkcGetStages` produces `s ≥ 1`, `m ≥ 1`, and
`η = 2 Δt / ℓ_s ≥ 0` satisfying both `Δt ρ_S ≤ ℓ_s` and `η ρ_F ≤ ℓ_m`. -/
theorem exists_unconditional_emrkc_stages {dt rhoF rhoS eps : ℝ} (hdt : 0 ≤ dt) (hF : 0 ≤ rhoF)
    (hS : 0 ≤ rhoS) (heps_lt : eps < 3 / 2) :
    let (s, ellS) := emrkcGetStages dt rhoS eps
    let η := 2 * dt / ellS
    let (m, ellM) := emrkcGetStages η rhoF eps
    1 ≤ s ∧ 1 ≤ m ∧ 0 ≤ η ∧ ellS = rkcStabilityDomain s eps ∧
      ellM = rkcStabilityDomain m eps ∧ dt * rhoS ≤ ellS ∧ η * rhoF ≤ ellM := by
  dsimp only
  have hs1 : 1 ≤ (emrkcGetStages dt rhoS eps).1 := one_le_emrkcGetStages dt rhoS eps
  have hβ : 0 < rkcBeta eps := rkcBeta_pos_of_lt heps_lt
  have hs_pos : (0 : ℝ) < ((emrkcGetStages dt rhoS eps).1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellS_pos : 0 < (emrkcGetStages dt rhoS eps).2 := by
    rw [emrkcGetStages_snd]; positivity
  have hη_nn : 0 ≤ 2 * dt / (emrkcGetStages dt rhoS eps).2 := by positivity
  refine ⟨hs1, one_le_emrkcGetStages _ rhoF eps, hη_nn, ?_, ?_,
    mul_le_emrkcGetStages_snd hdt hS heps_lt, mul_le_emrkcGetStages_snd hη_nn hF heps_lt⟩
  · rw [emrkcGetStages_snd, rkcStabilityDomain_apply]
  · rw [emrkcGetStages_snd, rkcStabilityDomain_apply]

end EMRKCStability

/-! ### Non-Vacuity Witness for mRKC/emRKC Stability -/

section Witness

/-- Concrete non-vacuity witness verifying `mrkc_stab_cond_H1`, `mrkc_stab_cond_H2`,
`thm_stab_mRKC_H2`, `thm_stab_emRKC_H2`, and `exists_unconditional_emrkc_stages` at `ε = 1 / 20`,
`λ_F = -100`, `λ_S = -1`, `λ_E = -10`, `Δt = 5`, `n = 4` (plus `H1` at `Δt = 1, λ_F = -4,
λ_S = -1`). -/
theorem exists_stability_witness :
    let eps := mrkcDefaultEps
    (∀ n : ℕ, ‖(mrkcStep (fun _ u ↦ (-100 : ℝ) * u) (fun _ u ↦ (-1 : ℝ) * u)
        eps 100 1 0 5)^[n] (3 : ℝ)‖ ≤ 3) ∧
      (∀ n : ℕ, ‖(emrkcStep (fun _ ↦ Matrix.diagonal ![(-10 : ℝ)]) (fun _ ↦ 0)
        (fun _ u ↦ (-100 : ℝ) • u) (fun _ u ↦ (-1 : ℝ) • u) eps 100 1 0 5)^[n]
        (fun _ ↦ (3 : ℝ))‖ ≤ ‖(fun _ : Fin 1 ↦ (3 : ℝ))‖) ∧
      (1 * mrkcLinearAveragedEigenvalue eps 2
          ((6 * 1 / rkcStabilityDomain 2 eps) * ((2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 1))) (-4) (-1) ∈
        Set.Icc (-rkcStabilityDomain 2 eps) 0) := by
  intro eps
  have heps_eq : eps = 1 / 20 := mrkcDefaultEps_def
  have heps : 0 ≤ eps := by rw [heps_eq]; norm_num
  have heps_lt : eps < 3 / 2 := by rw [heps_eq]; norm_num
  have heps_icc : eps ∈ Set.Icc 0 (1 / 2 : ℝ) := ⟨heps, by rw [heps_eq]; norm_num⟩
  have hgap : (2 + eps) * (-(-1 : ℝ)) ≤ eps * (-(-100 : ℝ)) := by
    rw [heps_eq]; norm_num
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have h := thm_stab_mRKC_H2 (E := ℝ) heps heps_lt (dt := 5) (lamF := -100) (lamS := -1)
      (by norm_num) (by norm_num) (by norm_num) hgap 0 (3 : ℝ) n
    simpa [smul_eq_mul, neg_neg] using h.trans (by norm_num)
  · have h := thm_stab_emRKC_H2 heps heps_lt (dt := 5) (lamF := -100) (lamS := -1) (lamE := -10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgap 0 (fun _ ↦ (3 : ℝ)) n
    simpa [neg_neg] using h
  · have hβ : rkcBeta eps = 29 / 15 := by rw [heps_eq, rkcBeta_def]; norm_num
    have hdom2 : rkcStabilityDomain 2 eps = 116 / 15 := by
      rw [rkcStabilityDomain_apply, hβ]; norm_num
    refine mrkc_stab_cond_H1 (by decide) (by decide) heps_icc (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_ rfl
    · rw [hdom2]; norm_num
    · rw [hdom2]; norm_num

end Witness

end Papers.arxiv_2401_01745
