module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_02825.BinaryDynamics
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Grazing Collision Limit for Controlled Kinetic Dynamics

Section 2.2 (`thm:grazing`) and Appendix A of Albi, Bicego, and Kalise (`arXiv:2404.02825v2`,
`2025-07-14`), under standard Lean axioms.

## Main declarations
`grazingKernel`, `velTaylorRemainder`, `velTaylorRemainder_eq_lagrange`,
`abs_velTaylorRemainder_le`, `grazingRemainder`, `inv_mul_weakBoltzmannPairing_eq`,
`abs_grazingRemainder_le`, `integral_div_eq_zero_of_hasCompactSupport`,
`integral_vel_mul_fderiv_pos_eq_neg`, `integral_fderiv_vel_flux_eq_neg`,
`tendsto_inv_mul_weakBoltzmannPairing`, `grazing_collision_limit`, `grazing_collision_limit_strong`,
`fullStateGrazingKernel`, `fullStateVelTaylorRemainder_eq_lagrange`,
`abs_fullStateGrazingRemainder_le`, `tendsto_inv_mul_fullStateWeakBoltzmannPairing`,
`integral_fderiv_fullState_flux_eq_neg`, `witnessGrazing_drift_neg`,
`witness_grazing_collision_limit`.

## Source correspondence
Sec. 2.2 (`lines 295–331`) & App. A (`lines 1210–1303`): `thm:grazing`, `\eqref{eq:FP}`,
`\eqref{eq:FP_full}`, Lagrange remainders, divergence IBP, and strong PDE recovery.

## Formalization Notes
Repairs `\eqref{weak_form}` (`line 1217`) and `\eqref{eq:app_reminder1}`/`\eqref{eq:app_reminder4}`
(`lines 1237–1238`, `1289`); see `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix
namespace Papers.arxiv_2404_02825
local notation "Vec" => EuclideanSpace ℝ
/-! ### Part 1: Quasi-invariant kernel and binary scaling -/
section GrazingKernel
variable {d : ℕ} (P : Vec (Fin d) → Vec (Fin d) → ℝ)
  (u : Vec (Fin d) → Vec (Fin d) → Vec (Fin d) → Vec (Fin d) → Vec (Fin d))
/-- Quasi-invariant binary kernel $F(x,v,x_*,v_*) = P(x,x_*)(v_*-v) + u(x,v,x_*,v_*)$. -/
noncomputable def grazingKernel (x v x_star v_star : Vec (Fin d)) : Vec (Fin d) :=
  P x x_star • (v_star - v) + u x v x_star v_star
/-- Function-level unfolding of `grazingKernel`. -/
theorem grazingKernel_def : grazingKernel P u =
    fun x v x_star v_star ↦ P x x_star • (v_star - v) + u x v x_star v_star := rfl
@[simp, grind =] lemma grazingKernel_apply (x v x_star v_star : Vec (Fin d)) :
    grazingKernel P u x v x_star v_star = P x x_star • (v_star - v) + u x v x_star v_star := rfl
/-- Quasi-invariant binary scaling identity: $v' - v = \varepsilon F(x, v, x_*, v_*)$. -/
theorem binaryPostVel_sub_eq_smul_grazingKernel (ε : ℝ) (x v x_star v_star : Vec (Fin d)) :
    binaryPostVel P (fun z z_star ↦ u z.1 z.2 z_star.1 z_star.2) ε (x, v) (x_star, v_star) - v =
      ε • grazingKernel P u x v x_star v_star := by
  simp only [binaryPostVel_apply, grazingKernel_apply, add_sub_cancel_left]
end GrazingKernel
/-! ### Part 2: Taylor remainder and uniform $C^2$ Hessian bounds -/
section TaylorRemainder
private lemma taylorRemainder_eq_lagrange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v w : E) (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (v + t • w)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, g (v + w) - g v - fderiv ℝ g v w =
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g (v + θ • w) ![w, w] := by
  let γ : ℝ → E := fun t ↦ v + t • w; have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcomp_on : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) (g ∘ γ) (uIcc (0 : ℝ) 1) :=
    uIcc_of_le h01 ▸ fun t ht ↦ ((hg t ht).comp t hγ_cd.contDiffAt).contDiffWithinAt
  obtain ⟨θ, hθ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1)
    (n := 1) zero_ne_one hcomp_on
  rw [uIoo_of_le h01] at hθ; rw [uIcc_of_le h01] at hrem
  have hγ_d : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const t v).fun_add ((hasDerivAt_id t).smul_const w)
  have hd0 : HasDerivAt (g ∘ γ) (fderiv ℝ g v w) 0 := by
    simpa only [γ, zero_smul, add_zero] using
      ((hg 0 ⟨le_rfl, h01⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)
  have htay : taylorWithinEval (g ∘ γ) 1 (Icc 0 1) 0 1 = g v + fderiv ℝ g v w := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul, Function.comp_apply, sub_zero, Nat.factorial_one,
      pow_one, iteratedDerivWithin_one, γ, zero_smul, add_zero]
    exact congrArg (g v + ·)
      (hd0.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, h01⟩))
  have h2_comp : iteratedDeriv 2 (g ∘ γ) θ = iteratedFDeriv ℝ 2 g (v + θ • w) ![w, w] := by
    rw [iteratedDeriv_vcomp_two (hg θ ⟨hθ.1.le, hθ.2.le⟩) hγ_cd.contDiffAt]
    have hdg : deriv γ = fun _ ↦ w := funext fun t ↦ (hγ_d t).deriv
    have hvec : (fun _ : Fin 2 ↦ deriv γ θ) = ![w, w] := by ext i; fin_cases i <;> simp [hdg]
    have h2γ : iteratedDeriv 2 γ θ = 0 := by rw [iteratedDeriv_succ', iteratedDeriv_one, hdg]; simp
    simp only [hvec, h2γ, map_zero, add_zero, γ]
  refine ⟨θ, hθ, ?_⟩; rw [htay, sub_add_eq_sub_sub] at hrem
  simp only [Function.comp_apply, γ, one_smul, sub_zero, Nat.reduceAdd, Nat.factorial_two,
    Nat.cast_ofNat, one_pow, mul_one, h2_comp] at hrem; rw [hrem]; ring
private lemma abs_taylorRemainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (v w : E) {C : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (v + t • w))
    (hC : ∀ θ ∈ Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 g (v + θ • w)‖ ≤ C) :
    |g (v + w) - g v - fderiv ℝ g v w| ≤ (C / 2) * ‖w‖ ^ 2 := by
  obtain ⟨θ, hθ, hrem⟩ := taylorRemainder_eq_lagrange g v w hg
  have hop := (iteratedFDeriv ℝ 2 g (v + θ • w)).le_opNorm ![w, w]
  rw [Fin.prod_univ_two] at hop; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq] at hop
  have hnorm := hop.trans (mul_le_mul_of_nonneg_right (hC θ hθ) (sq_nonneg _))
  rw [hrem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs] at *
  linarith
variable {d : ℕ}
/-- Second-order velocity Taylor remainder of a test function on `PhaseSpace d`. -/
noncomputable def velTaylorRemainder (φ : PhaseSpace d → ℝ) (x v w : Vec (Fin d)) : ℝ :=
  φ (x, v + w) - φ (x, v) - fderiv ℝ (fun v' ↦ φ (x, v')) v w
/-- Function-level unfolding of `velTaylorRemainder`. -/
theorem velTaylorRemainder_def (φ : PhaseSpace d → ℝ) : velTaylorRemainder φ =
    fun x v w ↦ φ (x, v + w) - φ (x, v) - fderiv ℝ (fun v' ↦ φ (x, v')) v w := rfl
@[simp, grind =] lemma velTaylorRemainder_apply (φ : PhaseSpace d → ℝ) (x v w : Vec (Fin d)) :
    velTaylorRemainder φ x v w = φ (x, v + w) - φ (x, v) - fderiv ℝ (fun v' ↦ φ (x, v')) v w := rfl
/-- Exact Lagrange form of `velTaylorRemainder` along the velocity segment $[v, v + w]$. -/
theorem velTaylorRemainder_eq_lagrange (φ : PhaseSpace d → ℝ) (x v w : Vec (Fin d))
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun v' ↦ φ (x, v')) (v + t • w)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, velTaylorRemainder φ x v w =
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fun v' ↦ φ (x, v')) (v + θ • w) ![w, w] :=
  taylorRemainder_eq_lagrange (fun v' ↦ φ (x, v')) v w hφ
/-- Sharp $(C / 2) \lVert w \rVert^2$ bound on `velTaylorRemainder`. -/
theorem abs_velTaylorRemainder_le (φ : PhaseSpace d → ℝ) (x v w : Vec (Fin d)) {C : ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun v' ↦ φ (x, v')) (v + t • w))
    (hC : ∀ θ ∈ Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 (fun v' ↦ φ (x, v')) (v + θ • w)‖ ≤ C) :
    |velTaylorRemainder φ x v w| ≤ (C / 2) * ‖w‖ ^ 2 :=
  abs_taylorRemainder_le (fun v' ↦ φ (x, v')) v w hφ hC
/-- Uniform global Hessian bound on `PhaseSpace d` for compactly supported $C^2$ functions. -/
theorem exists_norm_iteratedFDeriv_le_of_hasCompactSupport (φ : PhaseSpace d → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : PhaseSpace d, ‖iteratedFDeriv ℝ 2 φ s‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    (hφ.continuous_iteratedFDeriv').bounded_above_of_compact_support (hsupp.iteratedFDeriv 2)
  exact ⟨max 0 C₀, le_max_left _ _, fun s ↦ (hC₀ s).trans (le_max_right _ _)⟩
/-- Uniform global velocity-Hessian bound for compactly supported $C^2$ test functions. -/
theorem exists_norm_iteratedFDeriv_vel_le_of_hasCompactSupport (φ : PhaseSpace d → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : Vec (Fin d), ‖iteratedFDeriv ℝ 2 (fun v' ↦ φ (x, v')) v‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_iteratedFDeriv_le_of_hasCompactSupport φ hφ hsupp
  refine ⟨C, hC_nn, fun x v ↦ ?_⟩
  let inr := ContinuousLinearMap.inr ℝ (Vec (Fin d)) (Vec (Fin d))
  have hf_x : ContDiff ℝ 2 (fun p : PhaseSpace d ↦ φ ((x, 0) + p)) :=
    hφ.comp (contDiff_const.add contDiff_id)
  rw [show (fun v' ↦ φ (x, v')) = (fun p : PhaseSpace d ↦ φ ((x, 0) + p)) ∘ inr from
      funext fun _ ↦ by simp [inr],
    inr.iteratedFDeriv_comp_right hf_x v le_rfl, iteratedFDeriv_comp_add_left]
  simp only [inr, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_).trans (hC (x, v))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ((iteratedFDeriv ℝ 2 φ (x, v)).le_opNorm _).trans_eq
    (congrArg _ (Finset.prod_congr rfl fun i _ ↦ by simp [Prod.norm_def]))
end TaylorRemainder
/-! ### Part 3: Scaled weak Boltzmann decomposition -/
section ScaledDecomposition
variable {d : ℕ}
local notation "PairSpace" => PhaseSpace d × PhaseSpace d
private lemma integral_phase_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PairSpace → E} (hF : Integrable F) : (∫ z, ∫ z_star, F (z, z_star)) = ∫ p, F p :=
  Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d) ▸ (integral_prod F hF).symm
private lemma integrable_abs_prod {F₀ : PhaseSpace d → ℝ} (hF₀ : Integrable F₀) :
    Integrable (fun p : PairSpace ↦ |F₀ p.1 * F₀ p.2|) :=
  (Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d) ▸
    hF₀.abs.mul_prod hF₀.abs).congr (Eventually.of_forall fun p ↦ (abs_mul (F₀ p.1) (F₀ p.2)).symm)
private lemma aestronglyMeasurable_prod_mul {g : PhaseSpace d → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun p : PairSpace ↦ g p.1 * g p.2) volume :=
  Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d) ▸
    (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
private lemma ae_prod_mul_abs_le {g F₀ : PhaseSpace d → ℝ} (hbd : ∀ᵐ z, |g z| ≤ F₀ z) :
    ∀ᵐ p : PairSpace, |g p.1 * g p.2| ≤ |F₀ p.1 * F₀ p.2| := by
  rw [Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbd,
    Measure.quasiMeasurePreserving_snd.ae hbd] with p h1 h2
  have h01 : 0 ≤ F₀ p.1 := (abs_nonneg _).trans h1
  rw [abs_mul, abs_of_nonneg (mul_nonneg h01 ((abs_nonneg _).trans h2))]
  exact mul_le_mul h1 h2 (abs_nonneg _) h01
variable (P : Vec (Fin d) → Vec (Fin d) → ℝ)
  (u : Vec (Fin d) → Vec (Fin d) → Vec (Fin d) → Vec (Fin d) → Vec (Fin d))
/-- Velocity weak drift pairing induced by `grazingKernel`. -/
noncomputable def phaseSpaceVelWeakDriftPairing (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
    (grazingKernel P u z.1 z.2 z_star.1 z_star.2) * (f z * f z_star)
/-- Function-level unfolding of `phaseSpaceVelWeakDriftPairing`. -/
theorem phaseSpaceVelWeakDriftPairing_def : phaseSpaceVelWeakDriftPairing P u = fun f φ ↦
    ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
      (grazingKernel P u z.1 z.2 z_star.1 z_star.2) * (f z * f z_star) := rfl
@[simp, grind =] lemma phaseSpaceVelWeakDriftPairing_apply (f φ : PhaseSpace d → ℝ) :
    phaseSpaceVelWeakDriftPairing P u f φ = ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
      fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2 (grazingKernel P u z.1 z.2 z_star.1 z_star.2) *
        (f z * f z_star) := rfl
/-- Scaled second-order velocity Taylor remainder integral. -/
noncomputable def grazingRemainder (ε : ℝ) (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, (ε ^ 2)⁻¹ * velTaylorRemainder φ z.1 z.2
    (ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) * (f z * f z_star)
/-- Function-level unfolding of `grazingRemainder`. -/
theorem grazingRemainder_def (ε : ℝ) : grazingRemainder P u ε = fun f φ ↦
    ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, (ε ^ 2)⁻¹ * velTaylorRemainder φ z.1 z.2
      (ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) * (f z * f z_star) := rfl
@[simp, grind =] lemma grazingRemainder_apply (ε : ℝ) (f φ : PhaseSpace d → ℝ) :
    grazingRemainder P u ε f φ = ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, (ε ^ 2)⁻¹ *
      velTaylorRemainder φ z.1 z.2 (ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) *
        (f z * f z_star) := rfl
private lemma inv_mul_pairing_eq (step : PhaseSpace d → PhaseSpace d → PhaseSpace d)
    (A B : PairSpace → ℝ) (ε : ℝ) (f φ : PhaseSpace d → ℝ)
    (hpt : ∀ z z_star, (1 / ε) * ((φ (step z z_star) - φ z) * (f z * f z_star)) =
      A (z, z_star) + ε * B (z, z_star)) (hA : Integrable A) (hB : Integrable B) :
    (1 / ε) * (∫ z, ∫ z_star, (φ (step z z_star) - φ z) * (f z * f z_star)) =
      (∫ p, A p) + ε * ∫ p, B p := by
  rw [← integral_const_mul, ← integral_const_mul ε, ← integral_add hA (hB.const_mul ε),
    ← integral_phase_prod (hA.add (hB.const_mul ε) : Integrable (fun p ↦ A p + ε * B p))]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z_star ↦ hpt z z_star)
/-- Scaled weak Boltzmann expansion into velocity drift plus $\varepsilon$ times remainder. -/
theorem inv_mul_weakBoltzmannPairing_eq {ε : ℝ} (hε : ε ≠ 0) (f φ : PhaseSpace d → ℝ)
    (hDrift : Integrable (fun p : PairSpace ↦ fderiv ℝ (fun v' ↦ φ (p.1.1, v'))
      p.1.2 (grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) * (f p.1 * f p.2)))
    (hRem : Integrable (fun p : PairSpace ↦ (ε ^ 2)⁻¹ *
      velTaylorRemainder φ p.1.1 p.1.2 (ε • grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) *
        (f p.1 * f p.2))) :
    (1 / ε) * weakBoltzmannPairing P (fun z z_star ↦ u z.1 z.2 z_star.1 z_star.2) ε f φ =
      phaseSpaceVelWeakDriftPairing P u f φ + ε * grazingRemainder P u ε f φ := by
  rw [weakBoltzmannPairing_apply, inv_mul_pairing_eq (fun z z_star ↦
      (z.1, binaryPostVel P (fun a b ↦ u a.1 a.2 b.1 b.2) ε z z_star)) _ _ ε f φ (fun z z_star ↦ by
    have hd : φ (z.1, z.2 + ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) - φ z =
        ε * fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2 (grazingKernel P u z.1 z.2 z_star.1 z_star.2) +
          velTaylorRemainder φ z.1 z.2 (ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) := by
      rw [velTaylorRemainder_apply, map_smul, smul_eq_mul]; ring
    change (1 / ε) * ((φ (z.1, z.2 + ε • grazingKernel P u z.1 z.2 z_star.1 z_star.2) - φ z) *
      (f z * f z_star)) = _; rw [hd]; dsimp only; field_simp) hDrift hRem,
    phaseSpaceVelWeakDriftPairing_apply, grazingRemainder_apply, integral_phase_prod hDrift,
    integral_phase_prod hRem]
private lemma abs_scaled_remainder_integral_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : PhaseSpace d → V → ℝ) (K : PairSpace → V) (ε : ℝ) (f : PhaseSpace d → ℝ) {C : ℝ}
    (hC_nn : 0 ≤ C) (hR : ∀ z w, |R z w| ≤ (C / 2) * ‖w‖ ^ 2)
    (hRem_int : Integrable (fun p : PairSpace ↦ (ε ^ 2)⁻¹ * R p.1 (ε • K p) * (f p.1 * f p.2)))
    (hBound_int : Integrable (fun p : PairSpace ↦ ‖K p‖ ^ 2 * |f p.1 * f p.2|)) :
    |∫ z, ∫ z_star, (ε ^ 2)⁻¹ * R z (ε • K (z, z_star)) * (f z * f z_star)| ≤
      (C / 2) * ∫ z, ∫ z_star, ‖K (z, z_star)‖ ^ 2 * |f z * f z_star| := by
  rw [integral_phase_prod hRem_int, integral_phase_prod hBound_int]
  refine (abs_integral_le_integral_abs).trans ((integral_mono hRem_int.abs
    (hBound_int.const_mul (C / 2)) fun p ↦ ?_).trans_eq (integral_const_mul (C / 2) _))
  by_cases hε : ε = 0
  · subst hε; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
      zero_mul, abs_zero]
    exact mul_nonneg (div_nonneg hC_nn (by norm_num)) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  · have hrem := hR p.1 (ε • K p); rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hrem
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem (by positivity))
      (abs_nonneg _)).trans_eq (by field_simp)
/-- Sharp $(C / 2)$ estimate on `grazingRemainder` from a global velocity-Hessian bound. -/
theorem abs_grazingRemainder_le (ε : ℝ) (f φ : PhaseSpace d → ℝ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hφ : ∀ x v : Vec (Fin d), ContDiffAt ℝ 2 (fun v' ↦ φ (x, v')) v)
    (hC : ∀ x v : Vec (Fin d), ‖iteratedFDeriv ℝ 2 (fun v' ↦ φ (x, v')) v‖ ≤ C)
    (hRem_int : Integrable (fun p : PairSpace ↦ (ε ^ 2)⁻¹ *
      velTaylorRemainder φ p.1.1 p.1.2 (ε • grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) *
        (f p.1 * f p.2)))
    (hBound_int : Integrable (fun p : PairSpace ↦
      ‖grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2‖ ^ 2 * |f p.1 * f p.2|)) :
    |grazingRemainder P u ε f φ| ≤ (C / 2) * ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
      ‖grazingKernel P u z.1 z.2 z_star.1 z_star.2‖ ^ 2 * |f z * f z_star| :=
  abs_scaled_remainder_integral_le (fun z w ↦ velTaylorRemainder φ z.1 z.2 w)
    (fun p ↦ grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) ε f hC_nn
    (fun z w ↦ abs_velTaylorRemainder_le φ z.1 z.2 w (fun _ _ ↦ hφ z.1 _) (fun _ _ ↦ hC z.1 _))
    hRem_int hBound_int
private lemma vel_drift_eq_double_integral (f φ : PhaseSpace d → ℝ)
    (hP_int : ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      (P z.1 z_star.1 * f z_star) • (z_star.2 - z.2)))
    (hu_int : ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      f z_star • u z.1 z.2 z_star.1 z_star.2)) (z : PhaseSpace d) :
    (∫ z_star, fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
        (grazingKernel P u z.1 z.2 z_star.1 z_star.2) * (f z * f z_star)) =
      f z * fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
        (meanFieldInteractionOp P f z.1 z.2 + meanFieldControlOp u f z.1 z.2) := by
  have hk_eq : (fun z_star ↦ f z_star • grazingKernel P u z.1 z.2 z_star.1 z_star.2) =
      fun z_star ↦ (P z.1 z_star.1 * f z_star) • (z_star.2 - z.2) +
        f z_star • u z.1 z.2 z_star.1 z_star.2 := by
    ext z_star i; simp [grazingKernel_apply, smul_add, smul_smul, mul_comm]
  have hcomm := ContinuousLinearMap.integral_comp_comm (fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2)
    (hk_eq ▸ ((hP_int z).add (hu_int z) : Integrable (fun z_star : PhaseSpace d ↦
      (P z.1 z_star.1 * f z_star) • (z_star.2 - z.2) + f z_star • u z.1 z.2 z_star.1 z_star.2)))
  rw [hk_eq, integral_add (hP_int z) (hu_int z)] at hcomm
  rw [meanFieldInteractionOp_apply, meanFieldControlOp_apply, ← hcomm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
/-- Connecting transport plus `phaseSpaceVelWeakDriftPairing` to `phaseSpaceWeakDriftPairing`. -/
theorem phaseSpaceVelWeakDriftPairing_add_transport_eq (f φ : PhaseSpace d → ℝ)
    (hTrans : Integrable (fun z : PhaseSpace d ↦ f z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2))
    (hP_int : ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      (P z.1 z_star.1 * f z_star) • (z_star.2 - z.2)))
    (hu_int : ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      f z_star • u z.1 z.2 z_star.1 z_star.2))
    (hVel : Integrable (fun z : PhaseSpace d ↦ f z * fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
        (meanFieldInteractionOp P f z.1 z.2 + meanFieldControlOp u f z.1 z.2))) :
    (∫ z : PhaseSpace d, f z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) +
        phaseSpaceVelWeakDriftPairing P u f φ = phaseSpaceWeakDriftPairing P u f φ := by
  rw [phaseSpaceVelWeakDriftPairing_apply]
  simp_rw [vel_drift_eq_double_integral P u f φ hP_int hu_int]
  rw [← integral_add hTrans hVel, phaseSpaceWeakDriftPairing_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
end ScaledDecomposition
/-! ### Part 4: Integration by parts and the grazing collision limit -/
section IntegrationByParts
private lemma euclidean_eq_sum_single {d : ℕ} (v : Vec (Fin d)) :
    v = ∑ i : Fin d, v i • WithLp.toLp 2 (Pi.single i 1) := by
  ext j; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ by simp [hij.symm]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
private lemma fderiv_fst_slice_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PhaseSpace d → E} (hg : Differentiable ℝ g) (z : PhaseSpace d) :
    fderiv ℝ (fun x' ↦ g (x', z.2)) z.1 = (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ _ _) :=
  ((hg z).hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).fderiv
private lemma fderiv_snd_slice_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PhaseSpace d → E} (hg : Differentiable ℝ g) (z : PhaseSpace d) :
    fderiv ℝ (fun v' ↦ g (z.1, v')) z.2 = (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ _ _) :=
  ((hg z).hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
private lemma continuous_fderiv_fst_slice {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : PhaseSpace d → E} (hg : ContDiff ℝ 1 g) :
    Continuous (fun z : PhaseSpace d ↦ fderiv ℝ (fun x' ↦ g (x', z.2)) z.1) :=
  (funext (fderiv_fst_slice_eq (hg.differentiable one_ne_zero)) : (fun _ : PhaseSpace d ↦ _) = _) ▸
    (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const
private lemma continuous_fderiv_snd_slice {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : PhaseSpace d → E} (hg : ContDiff ℝ 1 g) :
    Continuous (fun z : PhaseSpace d ↦ fderiv ℝ (fun v' ↦ g (z.1, v')) z.2) :=
  (funext (fderiv_snd_slice_eq (hg.differentiable one_ne_zero)) : (fun _ : PhaseSpace d ↦ _) = _) ▸
    (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const
private lemma hasCompactSupport_fderiv_fst_apply {d : ℕ} {φ : PhaseSpace d → ℝ}
    (hφ : Differentiable ℝ φ) (hsupp : HasCompactSupport φ) (w : PhaseSpace d → Vec (Fin d)) :
    HasCompactSupport (fun z : PhaseSpace d ↦ fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 (w z)) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz ↦ by
    by_contra h; apply hz; simp [fderiv_fst_slice_eq hφ z, fderiv_of_notMem_tsupport ℝ h]
private lemma integrable_fst_flux {d : ℕ} (J : PhaseSpace d → Vec (Fin d)) (φ : PhaseSpace d → ℝ)
    (hJ : Continuous J) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun s : PhaseSpace d ↦ fderiv ℝ (fun x' ↦ φ (x', s.2)) s.1 (J s)) :=
  ((continuous_fderiv_fst_slice hφ).clm_apply hJ).integrable_of_hasCompactSupport
    (hasCompactSupport_fderiv_fst_apply (hφ.differentiable one_ne_zero) hsupp J)
private lemma integrable_snd_flux {d : ℕ} (J : PhaseSpace d → Vec (Fin d)) (φ : PhaseSpace d → ℝ)
    (hJ : Continuous J) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun s : PhaseSpace d ↦ fderiv ℝ (fun v' ↦ φ (s.1, v')) s.2 (J s)) :=
  ((continuous_fderiv_snd_slice hφ).clm_apply hJ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz ↦ by
      by_contra h; apply hz
      simp [fderiv_snd_slice_eq (hφ.differentiable one_ne_zero) z, fderiv_of_notMem_tsupport ℝ h])
private lemma integrable_fst_div_mul {d : ℕ} (J : PhaseSpace d → Vec (Fin d)) (φ : PhaseSpace d → ℝ)
    (hJ : ContDiff ℝ 1 J) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun s : PhaseSpace d ↦ (∑ i : Fin d,
      fderiv ℝ (fun x' ↦ J (x', s.2)) s.1 (WithLp.toLp 2 (Pi.single i 1)) i) * φ s) :=
  ((continuous_finsetSum Finset.univ fun i _ ↦ (PiLp.continuous_apply 2 _ i).comp
    ((continuous_fderiv_fst_slice hJ).clm_apply continuous_const)).mul
    hφ).integrable_of_hasCompactSupport hsupp.mul_left
private lemma integrable_snd_div_mul {d : ℕ} (J : PhaseSpace d → Vec (Fin d)) (φ : PhaseSpace d → ℝ)
    (hJ : ContDiff ℝ 1 J) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun s : PhaseSpace d ↦ (∑ i : Fin d,
      fderiv ℝ (fun v' ↦ J (s.1, v')) s.2 (WithLp.toLp 2 (Pi.single i 1)) i) * φ s) :=
  ((continuous_finsetSum Finset.univ fun i _ ↦ (PiLp.continuous_apply 2 _ i).comp
    ((continuous_fderiv_snd_slice hJ).clm_apply continuous_const)).mul
    hφ).integrable_of_hasCompactSupport hsupp.mul_left
/-- Divergence theorem on `EuclideanSpace ℝ (Fin d)` for compactly supported $C^1$ fields. -/
theorem integral_div_eq_zero_of_hasCompactSupport {d : ℕ} (G : Vec (Fin d) → Vec (Fin d))
    (hG : ContDiff ℝ 1 G) (hsupp : HasCompactSupport G) :
    (∫ v : Vec (Fin d), ∑ i : Fin d, fderiv ℝ G v (WithLp.toLp 2 (Pi.single i 1)) i) = 0 := by
  cases d with
  | zero => simp
  | succ n =>
    let eL := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let Gpi : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ eL (G (eL.symm x))
    obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Vec (Fin (n + 1)))
    let R : ℝ := max r 0 + 1; have hR_pos : 0 < R := by positivity
    have hcoord_out : ∀ (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)), R ≤ |x i| →
        G (eL.symm x) = 0 ∧ fderiv ℝ G (eL.symm x) = 0 := fun x i hi ↦ by
      have hnot : eL.symm x ∉ tsupport G := fun hmem ↦ by
        have hb := hr hmem; rw [Metric.mem_ball, dist_zero_right] at hb
        have hxi : |x i| ≤ ‖eL.symm x‖ := by
          simpa [eL, Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm x) i
        linarith [le_max_left r 0]
      exact ⟨(notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds,
        fderiv_of_notMem_tsupport ℝ hnot⟩
    let a : Fin (n + 1) → ℝ := fun _ ↦ -R; let b : Fin (n + 1) → ℝ := fun _ ↦ R
    let DF : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := fun x ↦
      eL.toContinuousLinearMap.comp ((fderiv ℝ G (eL.symm x)).comp eL.symm.toContinuousLinearMap)
    have hdiv_supp : ∀ x, x ∉ Icc a b → ∑ i : Fin (n + 1), DF x (Pi.single i 1) i = 0 := by
      intro x hx; rw [mem_Icc, not_and_or] at hx
      obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), R ≤ |x i| := by
        rcases hx with hx | hx <;> obtain ⟨i, hi⟩ := not_forall.mp hx
        · exact ⟨i, by rw [abs_of_neg (by linarith [not_le.mp hi])]; linarith [not_le.mp hi]⟩
        · exact ⟨i, by linarith [le_abs_self (x i), not_le.mp hi]⟩
      simp [DF, (hcoord_out x i hi).2]
    have hbox := integral_divergence_of_hasFDerivAt_off_countable a b (fun _ ↦ by linarith) Gpi DF
      ∅ countable_empty (eL.continuous.comp (hG.continuous.comp eL.symm.continuous)).continuousOn
      (fun x _ ↦ eL.hasFDerivAt.comp x (((hG.differentiable one_ne_zero
        (eL.symm x)).hasFDerivAt).comp x eL.symm.hasFDerivAt))
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (eL.continuous.comp
        (((hG.continuous_fderiv one_ne_zero).comp
          eL.symm.continuous).clm_apply continuous_const))).integrableOn_Icc
    have hface : ∀ (i : Fin (n + 1)) (c : ℝ), |c| = R → ∀ x : Fin n → ℝ,
        Gpi (Fin.insertNth i c x) i = 0 := fun i c hc x ↦ by
      dsimp only [Gpi]; rw [(hcoord_out (Fin.insertNth i c x) i (by simp [hc])).1, map_zero]; rfl
    rw [Finset.sum_eq_zero fun i _ ↦ by
        simp [hface i (b i) (by simp [b, abs_of_pos hR_pos]),
          hface i (a i) (by simp [a, abs_neg, abs_of_pos hR_pos])],
      setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_supp] at hbox
    rwa [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding (fun v ↦
        ∑ i : Fin (n + 1), fderiv ℝ G v (WithLp.toLp 2 (Pi.single i 1)) i)]
private lemma integral_fderiv_euclidean_eq_neg_div {d : ℕ} (J : Vec (Fin d) → Vec (Fin d))
    (φ : Vec (Fin d) → ℝ) (hJ : ContDiff ℝ 1 J) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    (∫ v : Vec (Fin d), fderiv ℝ φ v (J v)) = -∫ v : Vec (Fin d),
      (∑ i : Fin d, fderiv ℝ J v (WithLp.toLp 2 (Pi.single i 1)) i) * φ v := by
  have hzero := integral_div_eq_zero_of_hasCompactSupport (fun v ↦ φ v • J v) (hφ.smul hJ)
    hsupp.smul_right
  have hpt : ∀ v, (∑ i : Fin d, fderiv ℝ (fun w ↦ φ w • J w) v (WithLp.toLp 2 (Pi.single i 1)) i) =
      fderiv ℝ φ v (J v) + (∑ i : Fin d, fderiv ℝ J v (WithLp.toLp 2 (Pi.single i 1)) i) * φ v :=
    fun v ↦ by
      have hfderiv : fderiv ℝ (fun w ↦ φ w • J w) v =
          φ v • fderiv ℝ J v + (fderiv ℝ φ v).smulRight (J v) :=
        ((hφ.differentiable one_ne_zero v).hasFDerivAt.smul
          (hJ.differentiable one_ne_zero v).hasFDerivAt).fderiv
      have hsum1 : (∑ i : Fin d, fderiv ℝ φ v (WithLp.toLp 2 (Pi.single i 1)) * J v i) =
          fderiv ℝ φ v (J v) := by
        conv_rhs => rw [euclidean_eq_sum_single (J v), map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      simp only [hfderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      rw [add_comm, hsum1, Finset.sum_mul]
      exact congrArg (fderiv ℝ φ v (J v) + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have h1 : Integrable (fun v ↦ fderiv ℝ φ v (J v)) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply hJ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun v hv ↦ by
        by_contra h; apply hv; simp [fderiv_of_notMem_tsupport ℝ h])
  have h2 : Integrable (fun v ↦ (∑ i : Fin d,
      fderiv ℝ J v (WithLp.toLp 2 (Pi.single i 1)) i) * φ v) :=
    ((continuous_finsetSum Finset.univ fun i _ ↦ (PiLp.continuous_apply 2 _ i).comp
      ((hJ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
      hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  simp_rw [hpt] at hzero; rw [integral_add h1 h2] at hzero; linarith
private lemma integral_fderiv_fst_flux_eq_neg {d : ℕ} (J : PhaseSpace d → Vec (Fin d))
    (φ : PhaseSpace d → ℝ) (hJ : ContDiff ℝ 1 J) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    (∫ s : PhaseSpace d, fderiv ℝ (fun x' ↦ φ (x', s.2)) s.1 (J s)) = -∫ s : PhaseSpace d,
      (∑ i : Fin d, fderiv ℝ (fun x' ↦ J (x', s.2)) s.1 (WithLp.toLp 2 (Pi.single i 1)) i) *
        φ s := by
  have hp := Measure.volume_eq_prod (α := Vec (Fin d)) (β := Vec (Fin d))
  rw [hp, integral_prod_symm _ (hp ▸ integrable_fst_flux J φ hJ.continuous hφ hsupp),
    integral_prod_symm _ (hp ▸ integrable_fst_div_mul J φ hJ hφ.continuous hsupp), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ integral_fderiv_euclidean_eq_neg_div
    (fun x' ↦ J (x', v)) (fun x' ↦ φ (x', v)) (hJ.comp (contDiff_id.prodMk contDiff_const))
    (hφ.comp (contDiff_id.prodMk contDiff_const)) (HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image continuous_fst) fun x hx ↦ ⟨(x, v), subset_tsupport φ hx, rfl⟩))
/-- Integration by parts for the transport term:
$\int f(z) v \cdot \nabla_x \varphi(z)\,dz = -\int v \cdot \nabla_x f(z) \varphi(z)\,dz$. -/
theorem integral_vel_mul_fderiv_pos_eq_neg {d : ℕ} (f φ : PhaseSpace d → ℝ) (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ z : PhaseSpace d, f z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) =
      -∫ z : PhaseSpace d, fderiv ℝ (fun x' ↦ f (x', z.2)) z.1 z.2 * φ z := by
  have hibp := integral_fderiv_fst_flux_eq_neg (fun z : PhaseSpace d ↦ f z • z.2) φ
    (hf.smul contDiff_snd) hφ hsupp
  simp_rw [show ∀ z : PhaseSpace d, fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 (f z • z.2) =
      f z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2 from fun _ ↦ by rw [map_smul, smul_eq_mul],
    show ∀ z : PhaseSpace d, (∑ i : Fin d, fderiv ℝ (fun x' ↦ f (x', z.2) • z.2) z.1
        (WithLp.toLp 2 (Pi.single i 1)) i) = fderiv ℝ (fun x' ↦ f (x', z.2)) z.1 z.2 from fun z ↦ by
      have hfd : fderiv ℝ (fun x' ↦ f (x', z.2) • z.2) z.1 =
          (fderiv ℝ (fun x' ↦ f (x', z.2)) z.1).smulRight z.2 :=
        (((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
          z.1).hasFDerivAt.smul_const z.2).fderiv
      simp only [hfd, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      conv_rhs => arg 2; rw [euclidean_eq_sum_single z.2]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]]
    at hibp; exact hibp
/-- Integration by parts in velocity for a $C^1$ flux field `J`. -/
theorem integral_fderiv_vel_flux_eq_neg {d : ℕ} (J : PhaseSpace d → Vec (Fin d))
    (φ : PhaseSpace d → ℝ) (hJ : ContDiff ℝ 1 J) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    (∫ z : PhaseSpace d, fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2 (J z)) = -∫ z : PhaseSpace d,
      (∑ i : Fin d, fderiv ℝ (fun v' ↦ J (z.1, v')) z.2 (WithLp.toLp 2 (Pi.single i 1)) i) *
        φ z := by
  have hp := Measure.volume_eq_prod (α := Vec (Fin d)) (β := Vec (Fin d))
  rw [hp, integral_prod _ (hp ▸ integrable_snd_flux J φ hJ.continuous hφ hsupp),
    integral_prod _ (hp ▸ integrable_snd_div_mul J φ hJ hφ.continuous hsupp), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_fderiv_euclidean_eq_neg_div
    (fun v' ↦ J (x, v')) (fun v' ↦ φ (x, v')) (hJ.comp (contDiff_const.prodMk contDiff_id))
    (hφ.comp (contDiff_const.prodMk contDiff_id)) (HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image continuous_snd) fun v hv ↦ ⟨(x, v), subset_tsupport φ hv, rfl⟩))
end IntegrationByParts
section GrazingLimitTheorems
variable {d : ℕ}
local notation "Vel" => Vec (Fin d)
local notation "PairSpace" => PhaseSpace d × PhaseSpace d
private lemma exists_abs_bound_of_hasCompactSupport {f : PhaseSpace d → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hf.bounded_above_of_compact_support hsupp
  exact ⟨max 0 C₀, le_max_left _ _, fun z ↦
    (Real.norm_eq_abs _).symm.trans_le ((hC₀ z).trans (le_max_right _ _))⟩
private lemma exists_fderiv_bound_of_hasCompactSupport (φ : PhaseSpace d → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : PhaseSpace d, ‖fderiv ℝ φ z‖ ≤ C₁ := by
  obtain ⟨C₀, hC₀⟩ :=
    (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hsupp.fderiv ℝ)
  exact ⟨max 0 C₀, le_max_left _ _, fun z ↦ (hC₀ z).trans (le_max_right _ _)⟩
private lemma norm_fderiv_snd_slice_le {φ : PhaseSpace d → ℝ} (hφ : ContDiff ℝ 2 φ) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) (z : PhaseSpace d) :
    ‖fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2‖ ≤ C := by
  let inr := ContinuousLinearMap.inr ℝ Vel Vel
  rw [fderiv_snd_slice_eq (hφ.differentiable (by norm_num)) z]
  exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [inr, Prod.norm_def] using (fderiv ℝ φ z).le_opNorm (inr v)).trans (hC z)
private lemma ae_meas_and_bound_of_tendsto {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {f_seq : ι → α → E} {f : α → E} {F : α → ℝ}
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (f_seq i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (f_seq · x) l (𝓝 (f x)))
    (hbd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f_seq i x‖ ≤ F x) :
    AEStronglyMeasurable f μ ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ F x := by
  obtain ⟨s, hs⟩ := l.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually (hm.and hbd))
  have hs' := hs.comp (tendsto_add_atTop_nat N)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hN _ (Nat.le_add_left N n)).1)
    (hlim.mono fun x hx ↦ hx.comp hs'), ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr fun n ↦ (hN _ (Nat.le_add_left N n)).2] with x h1 h2
  exact le_of_tendsto (h1.comp hs').norm (Eventually.of_forall h2)
private lemma integrable_dom_vel {F₀ : PhaseSpace d → ℝ} {G : PairSpace → ℝ}
    (hF₀ : Integrable F₀) (hG : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|)) (C : ℝ) :
    Integrable (fun p ↦ C * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)) :=
  (by simp_rw [add_mul, one_mul]; exact (integrable_abs_prod hF₀).add hG :
    Integrable (fun p ↦ (1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)).const_mul C
private lemma integrable_mul_of_dom {g ψ F₀ : PhaseSpace d → ℝ} {C : ℝ}
    (hψ : Continuous ψ) (hC : ∀ z, |ψ z| ≤ C) (hF₀ : Integrable F₀)
    (hm : AEStronglyMeasurable g volume) (hbd : ∀ᵐ z, |g z| ≤ F₀ z) :
    (∀ᵐ z, ‖g z * ψ z‖ ≤ C * F₀ z) ∧ Integrable (fun z ↦ g z * ψ z) := by
  have hb : ∀ᵐ z, ‖g z * ψ z‖ ≤ C * F₀ z := hbd.mono fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul hz (hC z) (abs_nonneg _) ((abs_nonneg _).trans hz)
  exact ⟨hb, (hF₀.const_mul C).mono' (hm.mul hψ.aestronglyMeasurable) hb⟩
private lemma clm_prod_integrable_of {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : PhaseSpace d → V →L[ℝ] ℝ) (hT_cont : Continuous T) {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hT : ∀ z, ‖T z‖ ≤ C₁) {K : PairSpace → V} {g F₀ : PhaseSpace d → ℝ} {G : PairSpace → ℝ}
    (hKm : AEStronglyMeasurable K volume) (hKb : ∀ᵐ p, ‖K p‖ ≤ G p)
    (hgm : AEStronglyMeasurable g volume) (hgb : ∀ᵐ z, |g z| ≤ F₀ z)
    (hdom : Integrable (fun p ↦ C₁ * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|))) :
    (∀ᵐ p, ‖T p.1 (K p) * (g p.1 * g p.2)‖ ≤ C₁ * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)) ∧
      Integrable (fun p ↦ T p.1 (K p) * (g p.1 * g p.2)) := by
  have hbd : ∀ᵐ p, ‖T p.1 (K p) * (g p.1 * g p.2)‖ ≤
      C₁ * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|) := by
    filter_upwards [hKb, ae_prod_mul_abs_le hgb] with p hKp hfp
    rw [Real.norm_eq_abs, abs_mul]
    have h1sq : G p ≤ 1 + G p ^ 2 := by nlinarith [sq_nonneg (G p - 1 / 2)]
    have hL := ((T p.1).le_opNorm (K p)).trans (mul_le_mul (hT p.1) hKp (norm_nonneg _) hC₁_nn)
    exact (mul_le_mul hL hfp (abs_nonneg _) (mul_nonneg hC₁_nn ((norm_nonneg _).trans hKp))).trans
      (by rw [mul_assoc]; gcongr)
  exact ⟨hbd, hdom.mono' ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((hT_cont.comp continuous_fst).aestronglyMeasurable.prodMk hKm)).mul
    (aestronglyMeasurable_prod_mul hgm)) hbd⟩
private lemma taylor_rem_prod_integrable_of {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (inj : V →L[ℝ] PhaseSpace d) (hinj : ∀ w : V, ‖inj w‖ ≤ ‖w‖) (φ : PhaseSpace d → ℝ)
    (hφ : ContDiff ℝ 2 φ) {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂ : ∀ s, ‖iteratedFDeriv ℝ 2 φ s‖ ≤ C₂)
    {ε : ℝ} (hε : ε ≠ 0) {K : PairSpace → V} {g F₀ : PhaseSpace d → ℝ} {G : PairSpace → ℝ}
    (hKm : AEStronglyMeasurable K volume) (hKb : ∀ᵐ p, ‖K p‖ ≤ G p)
    (hgm : AEStronglyMeasurable g volume) (hgb : ∀ᵐ z, |g z| ≤ F₀ z)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|)) :
    (∀ᵐ p, ‖(ε ^ 2)⁻¹ * (φ (p.1 + inj (ε • K p)) - φ p.1 -
        fderiv ℝ φ p.1 (inj (ε • K p))) * (g p.1 * g p.2)‖ ≤
        (C₂ / 2) * (G p ^ 2 * |F₀ p.1 * F₀ p.2|)) ∧
      Integrable (fun p ↦ (ε ^ 2)⁻¹ * (φ (p.1 + inj (ε • K p)) -
        φ p.1 - fderiv ℝ φ p.1 (inj (ε • K p))) * (g p.1 * g p.2)) := by
  have hbd : ∀ᵐ p, ‖(ε ^ 2)⁻¹ * (φ (p.1 + inj (ε • K p)) - φ p.1 -
      fderiv ℝ φ p.1 (inj (ε • K p))) * (g p.1 * g p.2)‖ ≤
      (C₂ / 2) * (G p ^ 2 * |F₀ p.1 * F₀ p.2|) := by
    filter_upwards [hKb, ae_prod_mul_abs_le hgb] with p hKp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hrem := (abs_taylorRemainder_le φ p.1 (inj (ε • K p)) (fun _ _ ↦ hφ.contDiffAt)
      (fun _ _ ↦ hC₂ _)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hinj _) 2) (by positivity))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hrem
    have hGsq : ‖K p‖ ^ 2 ≤ G p ^ 2 := by nlinarith [norm_nonneg (K p), hKp]
    have hinv : (ε ^ 2)⁻¹ * ((C₂ / 2) * (ε ^ 2 * ‖K p‖ ^ 2)) = (C₂ / 2) * ‖K p‖ ^ 2 := by
      field_simp
    calc (ε ^ 2)⁻¹ * |φ (p.1 + inj (ε • K p)) - φ p.1 - fderiv ℝ φ p.1 (inj (ε • K p))| *
          |g p.1 * g p.2|
        ≤ (ε ^ 2)⁻¹ * ((C₂ / 2) * (ε ^ 2 * ‖K p‖ ^ 2)) * |F₀ p.1 * F₀ p.2| := by gcongr
      _ = (C₂ / 2) * (‖K p‖ ^ 2 * |F₀ p.1 * F₀ p.2|) := by rw [hinv]; ring
      _ ≤ (C₂ / 2) * (G p ^ 2 * |F₀ p.1 * F₀ p.2|) := by gcongr
  have hinjK := inj.continuous.comp_aestronglyMeasurable (hKm.const_smul ε)
  have hm := (((hφ.continuous.comp_aestronglyMeasurable (continuous_fst.aestronglyMeasurable.add
      hinjK)).sub (hφ.continuous.comp continuous_fst).aestronglyMeasurable).sub
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (((hφ.continuous_fderiv
      (by norm_num)).comp continuous_fst).aestronglyMeasurable.prodMk
      hinjK))).const_mul ((ε ^ 2)⁻¹) |>.mul (aestronglyMeasurable_prod_mul hgm)
  exact ⟨hbd, (hG_int.const_mul (C₂ / 2)).mono' hm hbd⟩
private lemma scaledPairing_filter_tendsto {ι V : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] [NormedAddCommGroup V] [NormedSpace ℝ V] (inj : V →L[ℝ] PhaseSpace d)
    (hinj : ∀ w : V, ‖inj w‖ ≤ ‖w‖) (K_seq : ι → PairSpace → V) (K : PairSpace → V)
    (eps : ι → ℝ) (f_seq : ι → PhaseSpace d → ℝ) (f φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) (heps_pos : ∀ᶠ i in l, 0 < eps i)
    (heps_tend : Tendsto eps l (𝓝 0)) (hf_meas : ∀ᶠ i in l, AEStronglyMeasurable (f_seq i) volume)
    (hK_meas : ∀ᶠ i in l, AEStronglyMeasurable (K_seq i) volume)
    (hf_lim : ∀ᵐ z, Tendsto (fun i ↦ f_seq i z) l (𝓝 (f z)))
    (hK_lim : ∀ᵐ p, Tendsto (fun i ↦ K_seq i p) l (𝓝 (K p)))
    (F₀ : PhaseSpace d → ℝ) (hF₀_int : Integrable F₀)
    (hf_bound : ∀ᶠ i in l, ∀ᵐ z, |f_seq i z| ≤ F₀ z) (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ i in l, ∀ᵐ p, ‖K_seq i p‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|)) :
    Tendsto (fun i ↦ (1 / eps i) * ∫ z, ∫ z_star,
        (φ (z + inj (eps i • K_seq i (z, z_star))) - φ z) * (f_seq i z * f_seq i z_star))
      l (𝓝 (∫ z, ∫ z_star, fderiv ℝ φ z (inj (K (z, z_star))) * (f z * f z_star))) := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_iteratedFDeriv_le_of_hasCompactSupport φ hφ hsupp
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_fderiv_bound_of_hasCompactSupport φ hφ hsupp
  have hdom_drift := integrable_dom_vel hF₀_int hG_int C₁
  let T : PhaseSpace d → V →L[ℝ] ℝ := fun z ↦ (fderiv ℝ φ z).comp inj
  have hT_cont : Continuous T := (hφ.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hT_bd : ∀ z, ‖T z‖ ≤ C₁ := fun z ↦ ContinuousLinearMap.opNorm_le_bound _ hC₁_nn fun w ↦
    ((fderiv ℝ φ z).le_opNorm (inj w)).trans (mul_le_mul (hC₁ z) (hinj w) (norm_nonneg _) hC₁_nn)
  let A : ι → PairSpace → ℝ := fun i p ↦ T p.1 (K_seq i p) * (f_seq i p.1 * f_seq i p.2)
  let B : ι → PairSpace → ℝ := fun i p ↦ (eps i ^ 2)⁻¹ * (φ (p.1 + inj (eps i • K_seq i p)) -
    φ p.1 - fderiv ℝ φ p.1 (inj (eps i • K_seq i p))) * (f_seq i p.1 * f_seq i p.2)
  have hA_info := hK_meas.and (hK_bound.and (hf_meas.and hf_bound)) |>.mono fun i ⟨hm, hb, hfm, hfb⟩
    ↦ clm_prod_integrable_of T hT_cont hC₁_nn hT_bd hm hb hfm hfb hdom_drift
  have hB_info := heps_pos.and (hK_meas.and (hK_bound.and (hf_meas.and hf_bound))) |>.mono
    fun i ⟨hp, hm, hb, hfm, hfb⟩ ↦
      taylor_rem_prod_integrable_of inj hinj φ hφ hC₂_nn hC₂ hp.ne' hm hb hfm hfb hG_int
  have hdecomp : ∀ᶠ i in l, (1 / eps i) * ∫ z, ∫ z_star,
        (φ (z + inj (eps i • K_seq i (z, z_star))) - φ z) * (f_seq i z * f_seq i z_star) =
      (∫ p, A i p) + eps i * (∫ p, B i p) := by
    filter_upwards [heps_pos, hA_info, hB_info] with i heps hAi hBi
    exact inv_mul_pairing_eq (fun z z_star ↦ z + inj (eps i • K_seq i (z, z_star)))
      (A i) (B i) (eps i) (f_seq i) φ (fun z z_star ↦ by
        have hlin : fderiv ℝ φ z (inj (eps i • K_seq i (z, z_star))) =
            eps i * T z (K_seq i (z, z_star)) := by rw [map_smul, map_smul, smul_eq_mul]; rfl
        have hne : eps i ≠ 0 := heps.ne'; dsimp only [A, B]; rw [hlin]; field_simp; ring)
      hAi.2 hBi.2
  have hA_lim : ∀ᵐ p, Tendsto (fun i ↦ A i p) l
      (𝓝 (fderiv ℝ φ p.1 (inj (K p)) * (f p.1 * f p.2))) := by
    have hf_prod : ∀ᵐ p : PairSpace,
        Tendsto (fun i ↦ f_seq i p.1 * f_seq i p.2) l (𝓝 (f p.1 * f p.2)) := by
      rw [Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d)]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_lim,
        Measure.quasiMeasurePreserving_snd.ae hf_lim] with p h1 h2; exact h1.mul h2
    filter_upwards [hK_lim, hf_prod] with p hKp hfp
    exact (((T p.1).continuous.tendsto' _ _ rfl).comp hKp).mul hfp
  have hA_dom := ae_meas_and_bound_of_tendsto (hA_info.mono fun _ h ↦ h.2.1) hA_lim
    (hA_info.mono fun _ h ↦ h.1)
  have hterm1 : Tendsto (fun i ↦ ∫ p, A i p) l
      (𝓝 (∫ z, ∫ z_star, fderiv ℝ φ z (inj (K (z, z_star))) * (f z * f z_star))) := by
    have hconv := tendsto_integral_filter_of_dominated_convergence _ (hA_info.mono fun _ h ↦ h.2.1)
      (hA_info.mono fun _ h ↦ h.1) hdom_drift hA_lim
    rwa [← integral_phase_prod (hdom_drift.mono' hA_dom.1 hA_dom.2)] at hconv
  have hterm2 : Tendsto (fun i ↦ eps i * ∫ p, B i p) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero, zero_mul] using (heps_tend.abs.mul_const
      ((C₂ / 2) * ∫ p, G p ^ 2 * |F₀ p.1 * F₀ p.2|)))
    filter_upwards [hB_info] with i hBi; rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans ((integral_mono_ae
      hBi.2.abs (hG_int.const_mul (C₂ / 2)) hBi.1).trans_eq (integral_const_mul _ _)))
      (abs_nonneg _)
  exact (by simpa only [add_zero] using hterm1.add hterm2 : Tendsto (fun i ↦ (∫ p, A i p) +
    eps i * ∫ p, B i p) l (𝓝 _)).congr' (hdecomp.mono fun _ hi ↦ hi.symm)
private lemma inv_mul_weakBoltzmannPairing_filter_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] (P : Vel → Vel → ℝ)
    (u_seq : ι → Vel → Vel → Vel → Vel → Vel) (u : Vel → Vel → Vel → Vel → Vel) (eps : ι → ℝ)
    (f_seq : ι → PhaseSpace d → ℝ) (f φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) (heps_pos : ∀ᶠ i in l, 0 < eps i)
    (heps_tend : Tendsto eps l (𝓝 0)) (hf_meas : ∀ᶠ i in l, AEStronglyMeasurable (f_seq i) volume)
    (hK_meas : ∀ᶠ i in l, AEStronglyMeasurable
      (fun p : PairSpace ↦ grazingKernel P (u_seq i) p.1.1 p.1.2 p.2.1 p.2.2) volume)
    (hf_lim : ∀ᵐ z, Tendsto (fun i ↦ f_seq i z) l (𝓝 (f z)))
    (hu_lim : ∀ᵐ p : PairSpace, Tendsto
      (fun i ↦ u_seq i p.1.1 p.1.2 p.2.1 p.2.2) l (𝓝 (u p.1.1 p.1.2 p.2.1 p.2.2)))
    (F₀ : PhaseSpace d → ℝ) (hF₀_int : Integrable F₀)
    (hf_bound : ∀ᶠ i in l, ∀ᵐ z, |f_seq i z| ≤ F₀ z) (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ i in l, ∀ᵐ p : PairSpace,
      ‖grazingKernel P (u_seq i) p.1.1 p.1.2 p.2.1 p.2.2‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|)) :
    Tendsto (fun i ↦ (1 / eps i) * weakBoltzmannPairing P
        (fun z z_star ↦ u_seq i z.1 z.2 z_star.1 z_star.2) (eps i) (f_seq i) φ)
      l (𝓝 (phaseSpaceVelWeakDriftPairing P u f φ)) := by
  let inr := ContinuousLinearMap.inr ℝ Vel Vel
  have ht := scaledPairing_filter_tendsto inr (fun w ↦ by simp [inr, Prod.norm_def])
    (fun i p ↦ grazingKernel P (u_seq i) p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p ↦ grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) eps f_seq f φ hφ hsupp heps_pos
    heps_tend hf_meas hK_meas hf_lim (hu_lim.mono fun _ hp ↦ tendsto_const_nhds.add hp)
    F₀ hF₀_int hf_bound G hK_bound hG_int
  have hadd : ∀ z : PhaseSpace d, ∀ w : Vel, z + inr w = (z.1, z.2 + w) :=
    fun _ _ ↦ Prod.ext (add_zero _) rfl
  rwa [show (fun i ↦ (1 / eps i) * ∫ z, ∫ z_star,
        (φ (z + inr (eps i • grazingKernel P (u_seq i) z.1 z.2 z_star.1 z_star.2)) - φ z) *
          (f_seq i z * f_seq i z_star)) = fun i ↦ (1 / eps i) * weakBoltzmannPairing P
        (fun z z_star ↦ u_seq i z.1 z.2 z_star.1 z_star.2) (eps i) (f_seq i) φ from
      funext fun _ ↦ by simp only [weakBoltzmannPairing_apply, binaryPostVel_apply, hadd]; rfl,
    show (∫ z, ∫ z_star, fderiv ℝ φ z (inr (grazingKernel P u z.1 z.2 z_star.1 z_star.2)) *
        (f z * f z_star)) = phaseSpaceVelWeakDriftPairing P u f φ from by
      rw [phaseSpaceVelWeakDriftPairing_apply]
      refine integral_congr_ae (Eventually.of_forall fun z ↦
        integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))
      rw [fderiv_snd_slice_eq (hφ.differentiable (by norm_num)) z]; rfl] at ht
/-- Fixed-`f` grazing collision limit: as $\varepsilon \to 0^+$, the scaled weak Boltzmann pairing
converges to `phaseSpaceVelWeakDriftPairing P u f φ`. -/
theorem tendsto_inv_mul_weakBoltzmannPairing (P : Vel → Vel → ℝ)
    (u_eps : ℝ → Vel → Vel → Vel → Vel → Vel) (u : Vel → Vel → Vel → Vel → Vel)
    (f φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hf_int : Integrable f) (hK_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun p : PairSpace ↦ grazingKernel P (u_eps ε) p.1.1 p.1.2 p.2.1 p.2.2) volume)
    (hlim : ∀ᵐ p : PairSpace, Tendsto
      (fun ε ↦ u_eps ε p.1.1 p.1.2 p.2.1 p.2.2) (𝓝[>] (0 : ℝ)) (𝓝 (u p.1.1 p.1.2 p.2.1 p.2.2)))
    (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : PairSpace,
      ‖grazingKernel P (u_eps ε) p.1.1 p.1.2 p.2.1 p.2.2‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |f p.1 * f p.2|)) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * weakBoltzmannPairing P
        (fun z z_star ↦ u_eps ε z.1 z.2 z_star.1 z_star.2) ε f φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (phaseSpaceVelWeakDriftPairing P u f φ)) :=
  inv_mul_weakBoltzmannPairing_filter_tendsto (l := 𝓝[>] (0 : ℝ)) P u_eps u id (fun _ ↦ f) f φ
    hφ hsupp self_mem_nhdsWithin continuousWithinAt_id (Eventually.of_forall fun _ ↦ hf_int.1)
    hK_meas (Eventually.of_forall fun _ ↦ tendsto_const_nhds) hlim (fun z ↦ |f z|) hf_int.abs
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) G hK_bound
    (hG_int.congr (Eventually.of_forall fun p ↦ by simp only [abs_mul, abs_abs]))
private lemma scaled_weakBoltzmann_abs_le (P : Vel → Vel → ℝ)
    (u_val : Vel → Vel → Vel → Vel → Vel) (φ g F₀ : PhaseSpace d → ℝ) (G : PairSpace → ℝ)
    (hφ : ContDiff ℝ 2 φ) {C_v C₂ ε : ℝ} (hCv_nn : 0 ≤ C_v) (hCv : ∀ z, ‖fderiv ℝ φ z‖ ≤ C_v)
    (hC₂_nn : 0 ≤ C₂) (hC₂ : ∀ s, ‖iteratedFDeriv ℝ 2 φ s‖ ≤ C₂) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hKm : AEStronglyMeasurable
      (fun p : PairSpace ↦ grazingKernel P u_val p.1.1 p.1.2 p.2.1 p.2.2) volume)
    (hKb : ∀ᵐ p : PairSpace, ‖grazingKernel P u_val p.1.1 p.1.2 p.2.1 p.2.2‖ ≤ G p)
    (hgm : AEStronglyMeasurable g volume) (hgb : ∀ᵐ z, |g z| ≤ F₀ z)
    (hdom_vel : Integrable (fun p ↦ C_v * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)))
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|)) :
    |(1 / ε) * weakBoltzmannPairing P (fun z z_star ↦ u_val z.1 z.2 z_star.1 z_star.2) ε g φ| ≤
      (∫ p, C_v * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)) +
        (C₂ / 2) * ∫ p, G p ^ 2 * |F₀ p.1 * F₀ p.2| := by
  let inr := ContinuousLinearMap.inr ℝ Vel Vel
  let K : PairSpace → Vel := fun p ↦ grazingKernel P u_val p.1.1 p.1.2 p.2.1 p.2.2
  have hA := clm_prod_integrable_of (fun z : PhaseSpace d ↦ fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2)
    (continuous_fderiv_snd_slice (hφ.of_le (by norm_num))) hCv_nn
    (norm_fderiv_snd_slice_le hφ hCv) hKm hKb hgm hgb hdom_vel
  have hB := taylor_rem_prod_integrable_of inr (fun w ↦ by simp [inr, Prod.norm_def]) φ hφ
    hC₂_nn hC₂ hε0.ne' hKm hKb hgm hgb hG_int
  have hBeq : ∀ p : PairSpace, velTaylorRemainder φ p.1.1 p.1.2 (ε • K p) =
      φ (p.1 + inr (ε • K p)) - φ p.1 - fderiv ℝ φ p.1 (inr (ε • K p)) := fun p ↦ by
    rw [velTaylorRemainder_apply, show p.1 + inr (ε • K p) = (p.1.1, p.1.2 + ε • K p) from
      Prod.ext (add_zero _) rfl, fderiv_snd_slice_eq (hφ.differentiable (by norm_num)) p.1]; rfl
  have hBi : Integrable (fun p ↦ (ε ^ 2)⁻¹ * velTaylorRemainder φ p.1.1 p.1.2 (ε • K p) *
      (g p.1 * g p.2)) := by simpa only [hBeq] using hB.2
  have hBb : ∀ᵐ p, ‖(ε ^ 2)⁻¹ * velTaylorRemainder φ p.1.1 p.1.2 (ε • K p) * (g p.1 * g p.2)‖ ≤
      (C₂ / 2) * (G p ^ 2 * |F₀ p.1 * F₀ p.2|) := by simpa only [hBeq] using hB.1
  rw [inv_mul_weakBoltzmannPairing_eq P _ hε0.ne' _ φ hA.2 hBi, phaseSpaceVelWeakDriftPairing_apply,
    grazingRemainder_apply, integral_phase_prod hA.2, integral_phase_prod hBi]
  refine (abs_add_le _ _).trans (add_le_add ((abs_integral_le_integral_abs).trans
    (integral_mono_ae hA.2.abs hdom_vel hA.1)) ?_)
  rw [abs_mul, abs_of_pos hε0]
  exact (mul_le_mul hε1 ((abs_integral_le_integral_abs).trans ((integral_mono_ae hBi.abs
    (hG_int.const_mul (C₂ / 2)) hBb).trans_eq (integral_const_mul _ _))) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)
/-- **Grazing Collision Limit (weak form)**: as $\varepsilon_k \to 0^+$, if $f_k$ solves the scaled
weak Boltzmann equation and $f_k(t, z) \to f(t, z)$ a.e. under uniform $L^1$/$L^2$ domination, then
$f$ solves the weak mean-field Fokker–Planck equation. -/
theorem grazing_collision_limit (P : Vel → Vel → ℝ)
    (u_eps : ℝ → Vel → Vel → Vel → Vel → Vel) (u : Vel → Vel → Vel → Vel → Vel)
    (eps : ℕ → ℝ) (f_k : ℕ → ℝ → PhaseSpace d → ℝ) (f : ℝ → PhaseSpace d → ℝ)
    (φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (heps_pos : ∀ k, 0 < eps k) (heps_tend : Tendsto eps atTop (𝓝 0))
    (hf_meas : ∀ k, ∀ t ∈ Ioi (0 : ℝ), AEStronglyMeasurable (f_k k t) volume)
    (hK_meas : ∀ᶠ k in atTop, AEStronglyMeasurable
      (fun p : PairSpace ↦ grazingKernel P (u_eps (eps k)) p.1.1 p.1.2 p.2.1 p.2.2) volume)
    (hu_lim : ∀ᵐ p : PairSpace, Tendsto
      (fun k ↦ u_eps (eps k) p.1.1 p.1.2 p.2.1 p.2.2) atTop (𝓝 (u p.1.1 p.1.2 p.2.1 p.2.2)))
    (F₀ : PhaseSpace d → ℝ) (hF₀_int : Integrable F₀)
    (hf_bound : ∀ k, ∀ t ∈ Ioi (0 : ℝ), ∀ᵐ z, |f_k k t z| ≤ F₀ z) (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ k in atTop, ∀ᵐ p : PairSpace,
      ‖grazingKernel P (u_eps (eps k)) p.1.1 p.1.2 p.2.1 p.2.2‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |F₀ p.1 * F₀ p.2|))
    (hf_lim : ∀ t ∈ Ioi (0 : ℝ), ∀ᵐ z, Tendsto (fun k ↦ f_k k t z) atTop (𝓝 (f t z)))
    (hf_cont : ∀ᵐ z, ContinuousOn (fun t ↦ f t z) (Ioi (0 : ℝ)))
    (hP_int : ∀ t ∈ Ioi (0 : ℝ), ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      (P z.1 z_star.1 * f t z_star) • (z_star.2 - z.2)))
    (hu_int : ∀ t ∈ Ioi (0 : ℝ), ∀ z : PhaseSpace d, Integrable (fun z_star : PhaseSpace d ↦
      f t z_star • u z.1 z.2 z_star.1 z_star.2))
    (hsol : ∀ k, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ ∫ z, f_k k τ z * φ z)
      ((∫ z, f_k k t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) + (1 / eps k) *
        weakBoltzmannPairing P (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2)
          (eps k) (f_k k t) φ) t)
    (hsol_int : ∀ k, ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (fun t ↦
      (∫ z, f_k k t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) + (1 / eps k) *
        weakBoltzmannPairing P (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2)
          (eps k) (f_k k t) φ) volume a b) :
    ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ ∫ z, f τ z * φ z)
      (phaseSpaceWeakDriftPairing P u (f t) φ) t := by
  obtain ⟨Cφ, _, hCφ⟩ := exists_abs_bound_of_hasCompactSupport hφ.continuous hsupp
  let ψT : PhaseSpace d → ℝ := fun z ↦ fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2
  have htrans_cont : Continuous ψT :=
    (continuous_fderiv_fst_slice (hφ.of_le (by norm_num))).clm_apply continuous_snd
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_bound_of_hasCompactSupport htrans_cont
    (hasCompactSupport_fderiv_fst_apply (hφ.differentiable (by norm_num)) hsupp Prod.snd)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_iteratedFDeriv_le_of_hasCompactSupport φ hφ hsupp
  obtain ⟨C_v, hCv_nn, hCv⟩ := exists_fderiv_bound_of_hasCompactSupport φ hφ hsupp
  have hK_info := ae_meas_and_bound_of_tendsto hK_meas
    (hu_lim.mono fun _ hp ↦ tendsto_const_nhds.add hp) hK_bound
  have hf_info : ∀ t ∈ Ioi (0 : ℝ),
      AEStronglyMeasurable (f t) volume ∧ ∀ᵐ z, |f t z| ≤ F₀ z := fun t ht ↦
    have hi := ae_meas_and_bound_of_tendsto (Eventually.of_forall fun k ↦ hf_meas k t ht)
      (hf_lim t ht) (Eventually.of_forall fun k ↦ (hf_bound k t ht).mono fun _ h ↦ h)
    ⟨hi.1, hi.2.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h⟩
  have hdom_vel := integrable_dom_vel hF₀_int hG_int C_v
  have hV_info : ∀ {g : PhaseSpace d → ℝ}, AEStronglyMeasurable g volume → (∀ᵐ z, |g z| ≤ F₀ z) →
      (∀ᵐ p : PairSpace, ‖fderiv ℝ (fun v' ↦ φ (p.1.1, v')) p.1.2
        (grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) * (g p.1 * g p.2)‖ ≤
          C_v * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)) ∧
      Integrable (fun p : PairSpace ↦ fderiv ℝ (fun v' ↦ φ (p.1.1, v')) p.1.2
        (grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) * (g p.1 * g p.2)) := fun hgm hgb ↦
    clm_prod_integrable_of (fun z : PhaseSpace d ↦ fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2)
      (continuous_fderiv_snd_slice (hφ.of_le (by norm_num))) hCv_nn
      (norm_fderiv_snd_slice_le hφ hCv) hK_info.1 hK_info.2 hgm hgb hdom_vel
  have hRHS_eq : ∀ t ∈ Ioi (0 : ℝ), (∫ z, f t z * ψT z) +
        phaseSpaceVelWeakDriftPairing P u (f t) φ =
      phaseSpaceWeakDriftPairing P u (f t) φ := fun t ht ↦
    phaseSpaceVelWeakDriftPairing_add_transport_eq P u (f t) φ
      (integrable_mul_of_dom htrans_cont hC₁ hF₀_int (hf_info t ht).1 (hf_info t ht).2).2
      (hP_int t ht) (hu_int t ht) (by
        simp_rw [← vel_drift_eq_double_integral P u (f t) φ (hP_int t ht) (hu_int t ht)]
        have hp := (hV_info (hf_info t ht).1 (hf_info t ht).2).2
        rw [Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d)] at hp
        exact hp.integral_prod_left)
  intro t ht; have ht_pos : 0 < t := ht.out; let a := t / 2; let b := t + 1
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab_lt : a < b := by dsimp only [a, b]; linarith
  let rhs_k : ℕ → ℝ → ℝ := fun k τ ↦ (∫ z, f_k k τ z * ψT z) + (1 / eps k) *
    weakBoltzmannPairing P (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2)
      (eps k) (f_k k τ) φ
  let rhs : ℝ → ℝ := fun τ ↦ phaseSpaceWeakDriftPairing P u (f τ) φ
  have hg_tend : ∀ τ ∈ Ioi (0 : ℝ), Tendsto (fun k ↦ ∫ z, f_k k τ z * φ z) atTop
      (𝓝 (∫ z, f τ z * φ z)) := fun τ hτ ↦ tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ Cφ * F₀ z)
    (Eventually.of_forall fun k ↦ (hf_meas k τ hτ).mul hφ.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun k ↦
      (integrable_mul_of_dom hφ.continuous hCφ hF₀_int (hf_meas k τ hτ) (hf_bound k τ hτ)).1)
    (hF₀_int.const_mul Cφ) ((hf_lim τ hτ).mono fun z hz ↦ hz.mul_const (φ z))
  have hrhs_tend : ∀ τ ∈ Ioi (0 : ℝ), Tendsto (fun k ↦ rhs_k k τ) atTop (𝓝 (rhs τ)) :=
    fun τ hτ ↦ by
      have ht1 := tendsto_integral_filter_of_dominated_convergence (fun z ↦ C₁ * F₀ z)
        (Eventually.of_forall fun k ↦ (hf_meas k τ hτ).mul htrans_cont.aestronglyMeasurable)
        (Eventually.of_forall fun k ↦
          (integrable_mul_of_dom htrans_cont hC₁ hF₀_int (hf_meas k τ hτ) (hf_bound k τ hτ)).1)
        (hF₀_int.const_mul C₁) ((hf_lim τ hτ).mono fun z hz ↦ hz.mul_const (ψT z))
      have ht2 := inv_mul_weakBoltzmannPairing_filter_tendsto P (fun k ↦ u_eps (eps k)) u eps
        (fun k ↦ f_k k τ) (f τ) φ hφ hsupp (Eventually.of_forall heps_pos) heps_tend
        (Eventually.of_forall fun k ↦ hf_meas k τ hτ) hK_meas (hf_lim τ hτ) hu_lim F₀ hF₀_int
        (Eventually.of_forall fun k ↦ hf_bound k τ hτ) G hK_bound hG_int
      dsimp only [rhs_k, rhs]; rw [← hRHS_eq τ hτ]; exact ht1.add ht2
  let M_rhs := (∫ z, C₁ * F₀ z) + ((∫ p, C_v * ((1 + G p ^ 2) * |F₀ p.1 * F₀ p.2|)) +
    (C₂ / 2) * ∫ p, G p ^ 2 * |F₀ p.1 * F₀ p.2|)
  have hrhs_bd : ∀ᶠ k in atTop, ∀ τ ∈ Ioi (0 : ℝ), ‖rhs_k k τ‖ ≤ M_rhs := by
    filter_upwards [heps_tend.eventually (Iic_mem_nhds zero_lt_one), hK_meas, hK_bound] with
      k hk1 hKm hKb τ hτ
    have hT := integrable_mul_of_dom htrans_cont hC₁ hF₀_int (hf_meas k τ hτ) (hf_bound k τ hτ)
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_integral_le_integral_abs).trans (integral_mono_ae hT.2.abs (hF₀_int.const_mul C₁) hT.1))
      (scaled_weakBoltzmann_abs_le P (u_eps (eps k)) φ (f_k k τ) F₀ G hφ hCv_nn hCv hC₂_nn hC₂
        (heps_pos k) hk1 hKm hKb (hf_meas k τ hτ) (hf_bound k τ hτ) hdom_vel hG_int))
  have hint_eq : ∀ x ∈ Icc a b, (∫ z, f x z * φ z) - (∫ z, f a z * φ z) = ∫ τ in a..x, rhs τ :=
    fun x hx ↦ by
      have hsub : ∀ τ ∈ uIcc a x, τ ∈ Ioi (0 : ℝ) := fun τ hτ ↦
        lt_of_lt_of_le ha_pos (uIcc_of_le hx.1 ▸ hτ).1
      have hRHS := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_rhs)
        (Eventually.of_forall fun k ↦ by
          rw [uIoc_of_le hx.1]; exact ((hsol_int k a b ha_pos hab_lt.le).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))).1.aestronglyMeasurable)
        (hrhs_bd.mono fun k hk ↦ Eventually.of_forall fun τ hτ ↦
          hk τ (ha_pos.trans (uIoc_of_le hx.1 ▸ hτ).1)) intervalIntegrable_const
        (Eventually.of_forall fun τ hτ ↦ hrhs_tend τ (hsub τ (uIoc_subset_uIcc hτ)))
      exact tendsto_nhds_unique (((hg_tend x (lt_of_lt_of_le ha_pos hx.1)).sub
        (hg_tend a ha_pos)).congr fun k ↦
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hsol k τ (hsub τ hτ))
            ((hsol_int k a b ha_pos hab_lt.le).mono_set
              (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2)))).symm) hRHS
  have hrhs_cont : ContinuousOn rhs (Ioi (0 : ℝ)) := by
    have hF_cont : ∀ᵐ p : PairSpace, ContinuousOn (fun τ ↦ fderiv ℝ (fun v' ↦ φ (p.1.1, v'))
        p.1.2 (grazingKernel P u p.1.1 p.1.2 p.2.1 p.2.2) * (f τ p.1 * f τ p.2)) (Ioi (0 : ℝ)) := by
      rw [Measure.volume_eq_prod (α := PhaseSpace d) (β := PhaseSpace d)]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_cont,
        Measure.quasiMeasurePreserving_snd.ae hf_cont] with p h1 h2
      exact continuousOn_const.mul (h1.mul h2)
    have hV_cont : ContinuousOn (fun τ ↦ phaseSpaceVelWeakDriftPairing P u (f τ) φ) (Ioi (0 : ℝ)) :=
      (continuousOn_of_dominated (fun τ hτ ↦ (hV_info (hf_info τ hτ).1 (hf_info τ hτ).2).2.1)
        (fun τ hτ ↦ (hV_info (hf_info τ hτ).1 (hf_info τ hτ).2).1) hdom_vel hF_cont).congr
        fun τ hτ ↦ by rw [phaseSpaceVelWeakDriftPairing_apply,
          integral_phase_prod (hV_info (hf_info τ hτ).1 (hf_info τ hτ).2).2]
    have hT_cont : ContinuousOn (fun τ ↦ ∫ z, f τ z * ψT z) (Ioi (0 : ℝ)) :=
      continuousOn_of_dominated (fun τ hτ ↦ (hf_info τ hτ).1.mul htrans_cont.aestronglyMeasurable)
        (fun τ hτ ↦ (integrable_mul_of_dom htrans_cont hC₁ hF₀_int
          (hf_info τ hτ).1 (hf_info τ hτ).2).1)
        (hF₀_int.const_mul C₁) (hf_cont.mono fun z hz ↦ hz.mul continuousOn_const)
    exact (hT_cont.add hV_cont).congr fun τ hτ ↦ (hRHS_eq τ hτ).symm
  have hrhs_int : IntervalIntegrable rhs volume a t := ContinuousOn.intervalIntegrable_of_Icc
    (by dsimp only [a]; linarith) (hrhs_cont.mono fun τ hτ ↦ lt_of_lt_of_le ha_pos hτ.1)
  exact ((intervalIntegral.integral_hasDerivAt_right hrhs_int
    (hrhs_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hrhs_cont.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add
      (∫ z, f a z * φ z)).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds (show a < t by dsimp only [a]; linarith)
      (show t < b by dsimp only [b]; linarith)) fun x hx ↦ by dsimp only; rw [← hint_eq x hx]; ring)
private lemma continuous_eq_zero_of_integral_contDiff_bump_mul {E : PhaseSpace d → ℝ}
    (hE : Continuous E) (hvanish : ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → ∫ z, E z * φ z = 0) : ∀ z, E z = 0 := by
  intro z₀; by_contra hne; wlog hpos : 0 < E z₀ generalizing E
  · exact this hE.neg (fun φ hφ hs ↦ by
      simp_rw [Pi.neg_apply, neg_mul, integral_neg, hvanish φ hφ hs, neg_zero])
      (neg_ne_zero.mpr hne) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hE.continuousAt (E z₀ / 2) (half_pos hpos)
  let b : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hprod_int : Integrable (fun z ↦ E z * b z) :=
    (hE.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hnn : 0 ≤ᵐ[volume] fun z ↦ E z * b z := Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ Metric.ball z₀ r
    · have h1 := hr hz; rw [Real.dist_eq, abs_lt] at h1; exact mul_nonneg (by linarith) b.nonneg
    · simp [show b z = 0 by rwa [← Function.notMem_support, b.support_eq]]
  have hset : (E z₀ / 2) * volume.real (Metric.ball z₀ (r / 2)) ≤
      ∫ z in Metric.ball z₀ (r / 2), E z * b z := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hprod_int.integrableOn measurableSet_ball fun z hz ↦ ?_
    have h1 := hr (Metric.ball_subset_ball (half_lt_self hr_pos).le hz)
    rw [Real.dist_eq, abs_lt] at h1
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), mul_one]; linarith
  have hball_pos : 0 < volume.real (Metric.ball z₀ (r / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ (half_pos hr_pos)).ne'
      measure_ball_lt_top.ne
  linarith [mul_pos (half_pos hpos) hball_pos, hset.trans (setIntegral_le_integral hprod_int hnn),
    hvanish b b.contDiff b.hasCompactSupport]
/-- **Grazing Collision Limit (strong PDE)**: derives the strong form of the mean-field
Fokker–Planck equation from the weak formulation via integration by parts. -/
theorem grazing_collision_limit_strong (P : Vel → Vel → ℝ) (u : Vel → Vel → Vel → Vel → Vel)
    (f df_dt : ℝ → PhaseSpace d → ℝ) (t : ℝ) (hf_cd : ContDiff ℝ 1 (f t))
    (hJ_cd : ContDiff ℝ 1 (fun z : PhaseSpace d ↦
      f t z • (meanFieldInteractionOp P (f t) z.1 z.2 + meanFieldControlOp u (f t) z.1 z.2)))
    (hdf_cont : Continuous (df_dt t)) (s : Set ℝ) (hs : s ∈ 𝓝 t)
    (bound_dt : PhaseSpace d → ℝ) (hbd_int : Integrable bound_dt)
    (hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (f τ) volume)
    (hf_int_t : Integrable (f t)) (hdf_meas : AEStronglyMeasurable (df_dt t) volume)
    (hdf_bound : ∀ᵐ z, ∀ τ ∈ s, ‖df_dt τ z‖ ≤ bound_dt z)
    (hf_deriv : ∀ᵐ z, ∀ τ ∈ s, HasDerivAt (f · z) (df_dt τ z) τ)
    (hweak : ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivAt (fun τ ↦ ∫ z, f τ z * φ z) (phaseSpaceWeakDriftPairing P u (f t) φ) t) :
    ∀ z : PhaseSpace d, df_dt t z + fderiv ℝ (fun x' ↦ f t (x', z.2)) z.1 z.2 =
      -∑ i : Fin d, fderiv ℝ (fun v' ↦ (f t (z.1, v') • (meanFieldInteractionOp P (f t) z.1 v' +
        meanFieldControlOp u (f t) z.1 v'))) z.2 (WithLp.toLp 2 (Pi.single i 1)) i := by
  let J : PhaseSpace d → Vel := fun z ↦
    f t z • (meanFieldInteractionOp P (f t) z.1 z.2 + meanFieldControlOp u (f t) z.1 z.2)
  let E : PhaseSpace d → ℝ := fun z ↦ df_dt t z + fderiv ℝ (fun x' ↦ f t (x', z.2)) z.1 z.2 +
    ∑ i : Fin d, fderiv ℝ (fun v' ↦ J (z.1, v')) z.2 (WithLp.toLp 2 (Pi.single i 1)) i
  have hE_zero := continuous_eq_zero_of_integral_contDiff_bump_mul (E := E)
    ((hdf_cont.add ((continuous_fderiv_fst_slice hf_cd).clm_apply continuous_snd)).add
      (continuous_finsetSum Finset.univ fun i _ ↦ (PiLp.continuous_apply 2 _ i).comp
        ((continuous_fderiv_snd_slice hJ_cd).clm_apply continuous_const)))
    fun φ hφ hsupp ↦ by
      obtain ⟨Cφ, _, hCφ⟩ := exists_abs_bound_of_hasCompactSupport hφ.continuous hsupp
      have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
        (hf_meas.mono fun τ hτ ↦ hτ.mul hφ.continuous.aestronglyMeasurable)
        ((hf_int_t.abs.const_mul Cφ).mono' (hf_int_t.1.mul hφ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by
            simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, mul_comm Cφ]
            exact mul_le_mul_of_nonneg_left (hCφ z) (abs_nonneg _)))
        (hdf_meas.mul hφ.continuous.aestronglyMeasurable)
        (hdf_bound.mono fun z hz τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm Cφ]
          exact mul_le_mul (hz τ hτ) (hCφ z) (abs_nonneg _) ((norm_nonneg _).trans (hz τ hτ)))
        (hbd_int.const_mul Cφ) (hf_deriv.mono fun z hz τ hτ ↦ (hz τ hτ).mul_const (φ z))
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hL1 : Integrable (fun z ↦ f t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) :=
        (hf_cd.continuous.mul ((continuous_fderiv_fst_slice hφ1).clm_apply
          continuous_snd)).integrable_of_hasCompactSupport
            (hasCompactSupport_fderiv_fst_apply (hφ1.differentiable one_ne_zero) hsupp
              Prod.snd).mul_left
      have hL2 := integrable_snd_flux J φ hJ_cd.continuous hφ1 hsupp
      have hR1 : Integrable (fun z ↦ fderiv ℝ (fun x' ↦ f t (x', z.2)) z.1 z.2 * φ z) :=
        (((continuous_fderiv_fst_slice hf_cd).clm_apply continuous_snd).mul
          hφ1.continuous).integrable_of_hasCompactSupport hsupp.mul_left
      have hR2 := integrable_snd_div_mul J φ hJ_cd hφ1.continuous hsupp
      rw [show (∫ z, E z * φ z) = (∫ z, df_dt t z * φ z) +
          ((∫ z, fderiv ℝ (fun x' ↦ f t (x', z.2)) z.1 z.2 * φ z) + ∫ z, (∑ i : Fin d,
            fderiv ℝ (fun v' ↦ J (z.1, v')) z.2 (WithLp.toLp 2 (Pi.single i 1)) i) * φ z) from by
          rw [← integral_add hR1 hR2,
            ← integral_add hdt.1 (by simpa only [Pi.add_def] using hR1.add hR2)]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only [E]; ring),
        hdt.2.unique (hweak φ hφ hsupp), show phaseSpaceWeakDriftPairing P u (f t) φ =
          (∫ z, f t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) +
            ∫ z, fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2 (J z) from by
          rw [phaseSpaceWeakDriftPairing_apply, ← integral_add hL1 hL2]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only [J]; rw [map_smul, smul_eq_mul]; ring),
        integral_vel_mul_fderiv_pos_eq_neg (f t) φ hf_cd hφ1 hsupp,
        integral_fderiv_vel_flux_eq_neg J φ hJ_cd hφ1 hsupp]; ring
  intro z; linarith [hE_zero z]
end GrazingLimitTheorems
/-! ### Part 5: Appendix A Full-State Remark -/
section FullStateGrazing
variable {d : ℕ} (P : Vec (Fin d) → Vec (Fin d) → ℝ)
  (u : PhaseSpace d → PhaseSpace d → Vec (Fin d))
local notation "PairSpace" => PhaseSpace d × PhaseSpace d
/-- Full-state quasi-invariant kernel $F(s, s_*) = G(s, s_*) + H u(s, s_*)$. -/
noncomputable def fullStateGrazingKernel (s s_star : PhaseSpace d) : PhaseSpace d :=
  fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star)
/-- Function-level unfolding of `fullStateGrazingKernel`. -/
theorem fullStateGrazingKernel_def : fullStateGrazingKernel P u = fun s s_star ↦
    fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star) := rfl
@[simp, grind =] lemma fullStateGrazingKernel_apply (s s_star : PhaseSpace d) :
    fullStateGrazingKernel P u s s_star =
      fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star) := rfl
/-- Full-state binary scaling identity: $s' - s = \eta F(s, s_*)$. -/
theorem fullStateBinaryStep_sub_eq_smul_fullStateGrazingKernel (η : ℝ) (s s_star : PhaseSpace d) :
    fullStateBinaryStep P u η s s_star - s = η • fullStateGrazingKernel P u s s_star := by
  simp only [fullStateBinaryStep_apply, fullStateGrazingKernel_apply, add_sub_cancel_left]
/-- Second-order full-state Taylor remainder on `PhaseSpace d`. -/
noncomputable def fullStateVelTaylorRemainder (φ : PhaseSpace d → ℝ) (s w : PhaseSpace d) : ℝ :=
  φ (s + w) - φ s - fderiv ℝ φ s w
/-- Function-level unfolding of `fullStateVelTaylorRemainder`. -/
theorem fullStateVelTaylorRemainder_def (φ : PhaseSpace d → ℝ) :
    fullStateVelTaylorRemainder φ = fun s w ↦ φ (s + w) - φ s - fderiv ℝ φ s w := rfl
@[simp, grind =] lemma fullStateVelTaylorRemainder_apply (φ : PhaseSpace d → ℝ)
    (s w : PhaseSpace d) : fullStateVelTaylorRemainder φ s w = φ (s + w) - φ s - fderiv ℝ φ s w :=
  rfl
/-- Exact Lagrange form of the full-state second-order Taylor remainder. -/
theorem fullStateVelTaylorRemainder_eq_lagrange (φ : PhaseSpace d → ℝ) (s w : PhaseSpace d)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (s + t • w)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      fullStateVelTaylorRemainder φ s w = (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ (s + θ • w) ![w, w] :=
  taylorRemainder_eq_lagrange φ s w hφ
/-- Sharp $(C / 2) \lVert w \rVert^2$ bound on `fullStateVelTaylorRemainder`. -/
theorem abs_fullStateVelTaylorRemainder_le (φ : PhaseSpace d → ℝ) (s w : PhaseSpace d) {C : ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (s + t • w))
    (hC : ∀ θ ∈ Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ (s + θ • w)‖ ≤ C) :
    |fullStateVelTaylorRemainder φ s w| ≤ (C / 2) * ‖w‖ ^ 2 :=
  abs_taylorRemainder_le φ s w hφ hC
/-- Full-state weak Boltzmann pairing (without the collision rate factor $\lambda$). -/
noncomputable def fullStateWeakBoltzmannPairing (η : ℝ) (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d,
    (φ (fullStateBinaryStep P u η s s_star) - φ s) * (f s * f s_star)
/-- Function-level unfolding of `fullStateWeakBoltzmannPairing`. -/
theorem fullStateWeakBoltzmannPairing_def (η : ℝ) : fullStateWeakBoltzmannPairing P u η =
    fun f φ ↦ ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d,
      (φ (fullStateBinaryStep P u η s s_star) - φ s) * (f s * f s_star) := rfl
@[simp, grind =] lemma fullStateWeakBoltzmannPairing_apply (η : ℝ) (f φ : PhaseSpace d → ℝ) :
    fullStateWeakBoltzmannPairing P u η f φ = ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d,
      (φ (fullStateBinaryStep P u η s s_star) - φ s) * (f s * f s_star) := rfl
/-- Full-state second-order Taylor remainder integral $\mathcal{R}^\Phi_\varepsilon$. -/
noncomputable def fullStateGrazingRemainder (ε : ℝ) (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d, (ε ^ 2)⁻¹ * fullStateVelTaylorRemainder φ s
    (ε • fullStateGrazingKernel P u s s_star) * (f s * f s_star)
/-- Function-level unfolding of `fullStateGrazingRemainder`. -/
theorem fullStateGrazingRemainder_def (ε : ℝ) : fullStateGrazingRemainder P u ε = fun f φ ↦
    ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d, (ε ^ 2)⁻¹ * fullStateVelTaylorRemainder φ s
      (ε • fullStateGrazingKernel P u s s_star) * (f s * f s_star) := rfl
@[simp, grind =] lemma fullStateGrazingRemainder_apply (ε : ℝ) (f φ : PhaseSpace d → ℝ) :
    fullStateGrazingRemainder P u ε f φ = ∫ s : PhaseSpace d, ∫ s_star : PhaseSpace d, (ε ^ 2)⁻¹ *
      fullStateVelTaylorRemainder φ s (ε • fullStateGrazingKernel P u s s_star) *
        (f s * f s_star) := rfl
private lemma fullState_drift_inner_eq (f φ : PhaseSpace d → ℝ)
    (hu_int : ∀ s, Integrable (fun s_star ↦ f s_star • fullStateGrazingKernel P u s s_star))
    (s : PhaseSpace d) :
    (∫ s_star, fderiv ℝ φ s (fullStateGrazingKernel P u s s_star) * (f s * f s_star)) =
      f s * fderiv ℝ φ s (∫ s_star, f s_star •
        (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star))) := by
  have hcomm := ContinuousLinearMap.integral_comp_comm (fderiv ℝ φ s) (hu_int s)
  simp_rw [fullStateGrazingKernel_apply] at hcomm; rw [← hcomm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [fullStateGrazingKernel_apply, map_smul, smul_eq_mul]; ring)
/-- Full-state scaled weak Boltzmann decomposition into drift and remainder integrals. -/
theorem inv_mul_fullStateWeakBoltzmannPairing_eq {ε : ℝ} (hε : ε ≠ 0) (f φ : PhaseSpace d → ℝ)
    (hu_int : ∀ s, Integrable (fun s_star ↦ f s_star • fullStateGrazingKernel P u s s_star))
    (hDrift : Integrable (fun p : PairSpace ↦
      fderiv ℝ φ p.1 (fullStateGrazingKernel P u p.1 p.2) * (f p.1 * f p.2)))
    (hRem : Integrable (fun p : PairSpace ↦ (ε ^ 2)⁻¹ *
      fullStateVelTaylorRemainder φ p.1 (ε • fullStateGrazingKernel P u p.1 p.2) *
        (f p.1 * f p.2))) :
    (1 / ε) * fullStateWeakBoltzmannPairing P u ε f φ =
      fullStateWeakDriftPairing P u f φ + ε * fullStateGrazingRemainder P u ε f φ := by
  have hdec := inv_mul_pairing_eq (fullStateBinaryStep P u ε) _ _ ε f φ (fun s s_star ↦ by
    have hdiff : φ (s + ε • fullStateGrazingKernel P u s s_star) - φ s =
        ε * fderiv ℝ φ s (fullStateGrazingKernel P u s s_star) +
          fullStateVelTaylorRemainder φ s (ε • fullStateGrazingKernel P u s s_star) := by
      rw [fullStateVelTaylorRemainder_apply, map_smul, smul_eq_mul]; ring
    change (1 / ε) * ((φ (s + ε • fullStateGrazingKernel P u s s_star) - φ s) * (f s * f s_star)) =
      _; rw [hdiff]; dsimp only; field_simp) hDrift hRem
  rw [fullStateWeakBoltzmannPairing_apply, hdec, ← integral_phase_prod hDrift,
    ← integral_phase_prod hRem, fullStateWeakDriftPairing_apply, fullStateGrazingRemainder_apply]
  simp_rw [fullState_drift_inner_eq P u f φ hu_int]
/-- Full-state sharp $(C / 2)$ remainder bound from the global $C^2$ Hessian norm bound. -/
theorem abs_fullStateGrazingRemainder_le (ε : ℝ) (f φ : PhaseSpace d → ℝ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hφ : ∀ s, ContDiffAt ℝ 2 φ s) (hC : ∀ s, ‖iteratedFDeriv ℝ 2 φ s‖ ≤ C)
    (hRem_int : Integrable (fun p : PairSpace ↦ (ε ^ 2)⁻¹ *
      fullStateVelTaylorRemainder φ p.1 (ε • fullStateGrazingKernel P u p.1 p.2) *
        (f p.1 * f p.2)))
    (hBound_int : Integrable (fun p : PairSpace ↦
      ‖fullStateGrazingKernel P u p.1 p.2‖ ^ 2 * |f p.1 * f p.2|)) :
    |fullStateGrazingRemainder P u ε f φ| ≤ (C / 2) * ∫ s, ∫ s_star,
      ‖fullStateGrazingKernel P u s s_star‖ ^ 2 * |f s * f s_star| :=
  abs_scaled_remainder_integral_le (fullStateVelTaylorRemainder φ)
    (fun p ↦ fullStateGrazingKernel P u p.1 p.2) ε f hC_nn
    (fun s w ↦ abs_fullStateVelTaylorRemainder_le φ s w (fun _ _ ↦ hφ _) (fun _ _ ↦ hC _))
    hRem_int hBound_int
/-- Full-state grazing limit as $\varepsilon \to 0^+$. -/
theorem tendsto_inv_mul_fullStateWeakBoltzmannPairing
    (u_eps : ℝ → PhaseSpace d → PhaseSpace d → Vec (Fin d))
    (f φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hf_int : Integrable f)
    (hu_int : ∀ s, Integrable (fun s_star ↦ f s_star • fullStateGrazingKernel P u s s_star))
    (hK_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun p : PairSpace ↦ fullStateGrazingKernel P (u_eps ε) p.1 p.2) volume)
    (hlim : ∀ᵐ p : PairSpace, Tendsto (fun ε ↦ u_eps ε p.1 p.2) (𝓝[>] (0 : ℝ)) (𝓝 (u p.1 p.2)))
    (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : PairSpace,
      ‖fullStateGrazingKernel P (u_eps ε) p.1 p.2‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |f p.1 * f p.2|)) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * fullStateWeakBoltzmannPairing P (u_eps ε) ε f φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (fullStateWeakDriftPairing P u f φ)) := by
  let L : Vec (Fin d) →ₗ[ℝ] PhaseSpace d :=
    { toFun := fun w ↦ (phaseVecEquiv d).symm (fullStateH *ᵥ w)
      map_add' := fun a b ↦ by simp [WithLp.ofLp_add, Matrix.mulVec_add, map_add]
      map_smul' := fun c a ↦ by simp [WithLp.ofLp_smul, Matrix.mulVec_smul, map_smul] }
  have ht := scaledPairing_filter_tendsto (l := 𝓝[>] (0 : ℝ))
    (ContinuousLinearMap.id ℝ (PhaseSpace d)) (fun _ ↦ le_rfl)
    (fun ε p ↦ fullStateGrazingKernel P (u_eps ε) p.1 p.2)
    (fun p ↦ fullStateGrazingKernel P u p.1 p.2) id (fun _ ↦ f) f φ hφ hsupp
    self_mem_nhdsWithin continuousWithinAt_id (Eventually.of_forall fun _ ↦ hf_int.1) hK_meas
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds) (hlim.mono fun p hp ↦ tendsto_const_nhds.add
      ((L.continuous_of_finiteDimensional.tendsto' _ _ rfl).comp hp))
    (fun z ↦ |f z|) hf_int.abs (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    G hK_bound (hG_int.congr (Eventually.of_forall fun p ↦ by simp only [abs_mul, abs_abs]))
  rwa [show (fun ε : ℝ ↦ (1 / id ε) * ∫ s, ∫ s_star, (φ (s + ContinuousLinearMap.id ℝ
        (PhaseSpace d) (id ε • fullStateGrazingKernel P (u_eps ε) (s, s_star).1 (s, s_star).2)) -
        φ s) * (f s * f s_star)) = fun ε ↦ (1 / ε) * fullStateWeakBoltzmannPairing P (u_eps ε) ε f φ
      from funext fun _ ↦ by simp [fullStateWeakBoltzmannPairing_apply, fullStateBinaryStep_apply],
    show (∫ s, ∫ s_star, fderiv ℝ φ s (ContinuousLinearMap.id ℝ (PhaseSpace d)
        (fullStateGrazingKernel P u (s, s_star).1 (s, s_star).2)) * (f s * f s_star)) =
      fullStateWeakDriftPairing P u f φ from by
      rw [fullStateWeakDriftPairing_apply]
      exact integral_congr_ae (Eventually.of_forall fun s ↦
        fullState_drift_inner_eq P u f φ hu_int s)] at ht
/-- Full-state grazing limit equivalence with `phaseSpaceWeakDriftPairing` for unit-mass `f`. -/
theorem tendsto_inv_mul_fullStateWeakBoltzmannPairing_phaseSpace
    (u_eps : ℝ → PhaseSpace d → PhaseSpace d → Vec (Fin d))
    (f φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hf_int : Integrable f) (hMass : ∫ s_star, f s_star = 1)
    (hP_int : ∀ s : PhaseSpace d, Integrable (fun s_star : PhaseSpace d ↦
      (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2)))
    (hu_int : ∀ s, Integrable (fun s_star ↦ f s_star • u s s_star))
    (hK_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun p : PairSpace ↦ fullStateGrazingKernel P (u_eps ε) p.1 p.2) volume)
    (hlim : ∀ᵐ p : PairSpace, Tendsto (fun ε ↦ u_eps ε p.1 p.2) (𝓝[>] (0 : ℝ)) (𝓝 (u p.1 p.2)))
    (G : PairSpace → ℝ)
    (hK_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : PairSpace,
      ‖fullStateGrazingKernel P (u_eps ε) p.1 p.2‖ ≤ G p)
    (hG_int : Integrable (fun p ↦ G p ^ 2 * |f p.1 * f p.2|)) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * fullStateWeakBoltzmannPairing P (u_eps ε) ε f φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (phaseSpaceWeakDriftPairing P
        (fun x v x_star v_star ↦ u (x, v) (x_star, v_star)) f φ)) := by
  have hu_full : ∀ s, Integrable (fun s_star ↦ f s_star • fullStateGrazingKernel P u s s_star) :=
    fun s ↦ by
      rw [show (fun s_star ↦ f s_star • fullStateGrazingKernel P u s s_star) = fun s_star ↦
          (f s_star • s.2, (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2) + f s_star • u s s_star)
        from funext fun s_star ↦ by
          rw [fullStateGrazingKernel_apply, fullStateDrift_add_control_eq]; refine Prod.ext rfl ?_
          change f s_star • (P s.1 s_star.1 • (s_star.2 - s.2) + u s s_star) = _
          rw [smul_add, smul_smul, mul_comm]]
      exact (hf_int.smul_const s.2).prodMk ((hP_int s).add (hu_int s))
  exact (fullStateWeakDriftPairing_eq_phaseSpace P u hf_int hMass hP_int hu_int
    (fun s ↦ hφ.differentiable (by norm_num) s)) ▸ tendsto_inv_mul_fullStateWeakBoltzmannPairing
      P u u_eps f φ hφ hsupp hf_int hu_full hK_meas hlim G hK_bound hG_int
/-- Full-state integration by parts for compactly supported $C^1$ test functions. -/
theorem integral_fderiv_fullState_flux_eq_neg (J : PhaseSpace d → PhaseSpace d)
    (Φ : PhaseSpace d → ℝ) (hJ : ContDiff ℝ 1 J) (hΦ : ContDiff ℝ 1 Φ)
    (hsupp : HasCompactSupport Φ) :
    (∫ s : PhaseSpace d, fderiv ℝ Φ s (J s)) = -∫ s : PhaseSpace d,
      ((∑ i : Fin d, fderiv ℝ (fun x' ↦ (J (x', s.2)).1) s.1 (WithLp.toLp 2 (Pi.single i 1)) i) +
        ∑ i : Fin d, fderiv ℝ (fun v' ↦ (J (s.1, v')).2) s.2 (WithLp.toLp 2 (Pi.single i 1)) i) *
        Φ s := by
  have hΦd := hΦ.differentiable one_ne_zero
  have hJ1 := contDiff_fst.comp hJ; have hJ2 := contDiff_snd.comp hJ
  rw [show (fun s : PhaseSpace d ↦ fderiv ℝ Φ s (J s)) = fun s ↦
        fderiv ℝ (fun x' ↦ Φ (x', s.2)) s.1 (J s).1 + fderiv ℝ (fun v' ↦ Φ (s.1, v')) s.2 (J s).2
      from funext fun s ↦ by
        rw [fderiv_fst_slice_eq hΦd s, fderiv_snd_slice_eq hΦd s]
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add],
    integral_add (integrable_fst_flux (fun s ↦ (J s).1) Φ (continuous_fst.comp hJ.continuous)
      hΦ hsupp) (integrable_snd_flux (fun s ↦ (J s).2) Φ (continuous_snd.comp hJ.continuous)
      hΦ hsupp),
    integral_fderiv_fst_flux_eq_neg (fun s ↦ (J s).1) Φ hJ1 hΦ hsupp,
    integral_fderiv_vel_flux_eq_neg (fun s ↦ (J s).2) Φ hJ2 hΦ hsupp, ← neg_add,
    ← integral_add (integrable_fst_div_mul (fun s ↦ (J s).1) Φ hJ1 hΦ.continuous hsupp)
      (integrable_snd_div_mul (fun s ↦ (J s).2) Φ hJ2 hΦ.continuous hsupp)]
  congr 2; ext s; ring
end FullStateGrazing
/-! ### Part 6: Non-vacuity witness on `PhaseSpace 2` via `ContDiffBump` -/
section NonVacuityWitness
private abbrev bumpPhi : ContDiffBump (0 : PhaseSpace 2) := ⟨1, 2, by norm_num, by norm_num⟩
private abbrev bumpDen : ContDiffBump (0 : PhaseSpace 2) := ⟨3, 4, by norm_num, by norm_num⟩
/-- Compactly supported $C^\infty$ bump test function equal to $1$ on $\overline{B(0, 1)}$. -/
noncomputable def witnessGrazingPhi : PhaseSpace 2 → ℝ :=
  (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2))
/-- Function-level unfolding of `witnessGrazingPhi`. -/
theorem witnessGrazingPhi_def : witnessGrazingPhi =
    ((⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2)) : PhaseSpace 2 → ℝ) := rfl
@[simp, grind =] lemma witnessGrazingPhi_apply (z : PhaseSpace 2) : witnessGrazingPhi z =
    (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2)) z := rfl
/-- Compactly supported symmetric $C^\infty$ density equal to $1$ on $\overline{B(0, 3)}$. -/
noncomputable def witnessGrazingDensity : PhaseSpace 2 → ℝ :=
  (⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2))
/-- Function-level unfolding of `witnessGrazingDensity`. -/
theorem witnessGrazingDensity_def : witnessGrazingDensity =
    ((⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2)) : PhaseSpace 2 → ℝ) := rfl
@[simp, grind =] lemma witnessGrazingDensity_apply (z : PhaseSpace 2) : witnessGrazingDensity z =
    (⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : PhaseSpace 2)) z := rfl
private lemma witnessDen_int : Integrable witnessGrazingDensity :=
  bumpDen.continuous.integrable_of_hasCompactSupport bumpDen.hasCompactSupport
private lemma integral_bump_pos (g : ContDiffBump (0 : PhaseSpace 2)) : 0 < ∫ z, g z := by
  have hg_int : Integrable g := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hset : (volume : Measure (PhaseSpace 2)).real (Metric.ball 0 g.rIn) ≤
      ∫ z in Metric.ball (0 : PhaseSpace 2) g.rIn, g z := by
    rw [← mul_one ((volume : Measure (PhaseSpace 2)).real _), ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hg_int.integrableOn measurableSet_ball
      fun z hz ↦ (g.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)).symm.le
  exact (ENNReal.toReal_pos (Metric.measure_ball_pos (volume : Measure (PhaseSpace 2)) 0
    g.rIn_pos).ne' (measure_ball_lt_top (μ := (volume : Measure (PhaseSpace 2)))).ne).trans_le
    (hset.trans (setIntegral_le_integral hg_int (Eventually.of_forall g.nonneg')))
private lemma witnessPhi_cd2 : ContDiff ℝ 2 witnessGrazingPhi := bumpPhi.contDiff
private lemma witnessPhi_cd1 : ContDiff ℝ 1 witnessGrazingPhi := bumpPhi_cd1_aux where
  bumpPhi_cd1_aux := bumpPhi.contDiff
private lemma witnessDensity_eq_one_on_tsupport_phi {z : PhaseSpace 2}
    (hz : z ∈ tsupport witnessGrazingPhi) : witnessGrazingDensity z = 1 := by
  rw [witnessGrazingPhi_def, ContDiffBump.tsupport_eq] at hz
  exact bumpDen.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by norm_num) hz)
private lemma witness_op_sum (x v : Vec (Fin 2)) : meanFieldInteractionOp (fun _ _ ↦ (1 : ℝ))
      witnessGrazingDensity x v + meanFieldControlOp (fun _ v _ _ ↦ (2 : ℝ) • v)
      witnessGrazingDensity x v = (∫ z : PhaseSpace 2, witnessGrazingDensity z) • v := by
  have hvel0 : (∫ z : PhaseSpace 2, witnessGrazingDensity z • z.2) = 0 := by
    have : (volume : Measure (PhaseSpace 2)).IsAddHaarMeasure := (Measure.volume_eq_prod
      (α := Vec (Fin 2)) (β := Vec (Fin 2))).symm ▸ Measure.prod.instIsAddHaarMeasure volume volume
    have hcomp := Measure.integral_comp_smul (volume : Measure (PhaseSpace 2))
      (fun z : PhaseSpace 2 ↦ witnessGrazingDensity z • z.2) (-1 : ℝ)
    rw [show (fun z : PhaseSpace 2 ↦ witnessGrazingDensity ((-1 : ℝ) • z) • ((-1 : ℝ) • z).2) =
        fun z ↦ -(witnessGrazingDensity z • z.2) by ext z i; have h := bumpDen.neg z; simp only
        [neg_smul, one_smul, witnessGrazingDensity_apply, h, Prod.snd_neg, PiLp.neg_apply,
          smul_neg], integral_neg, show |((-1 : ℝ) ^ Module.finrank ℝ (PhaseSpace 2))⁻¹| = 1 by
      simp [abs_inv, abs_pow], one_smul] at hcomp
    ext i; have hi := congr_arg (fun w : Vec (Fin 2) ↦ w i) hcomp
    simp only [PiLp.neg_apply, PiLp.zero_apply] at *; linarith
  have hmom : Integrable (fun z : PhaseSpace 2 ↦ (1 * witnessGrazingDensity z) • z.2) :=
    ((continuous_const (y := (1 : ℝ))).mul bumpDen.continuous |>.smul
      continuous_snd).integrable_of_hasCompactSupport bumpDen.hasCompactSupport.mul_left.smul_right
  have hinter := meanFieldInteractionOp_eq_sub (P := fun _ _ ↦ (1 : ℝ)) (f := witnessGrazingDensity)
    (x := x) (v := v) hmom (by simpa only [one_mul] using witnessDen_int)
  simp only [one_mul, hvel0, zero_sub] at hinter
  rw [hinter, meanFieldControlOp_apply, integral_smul_const, smul_smul, mul_comm]; module
private lemma witness_transport_eq_zero : (∫ z : PhaseSpace 2, witnessGrazingDensity z *
    fderiv ℝ (fun x' ↦ witnessGrazingPhi (x', z.2)) z.1 z.2) = 0 := by
  rw [show (fun z : PhaseSpace 2 ↦ witnessGrazingDensity z * fderiv ℝ (fun x' ↦
        witnessGrazingPhi (x', z.2)) z.1 z.2) = fun z ↦ (1 : ℝ) * fderiv ℝ (fun x' ↦
        witnessGrazingPhi (x', z.2)) z.1 z.2 from funext fun z ↦ by
    by_cases hz : z ∈ tsupport witnessGrazingPhi
    · rw [witnessDensity_eq_one_on_tsupport_phi hz]
    · rw [fderiv_fst_slice_eq (witnessPhi_cd1.differentiable one_ne_zero) z,
        fderiv_of_notMem_tsupport ℝ hz]; simp, integral_vel_mul_fderiv_pos_eq_neg (fun _ ↦ (1 : ℝ))
      witnessGrazingPhi contDiff_const witnessPhi_cd1 bumpPhi.hasCompactSupport]; simp
private lemma witness_drift_integrable : Integrable (fun z : PhaseSpace 2 ↦
      witnessGrazingDensity z * fderiv ℝ (fun x' ↦ witnessGrazingPhi (x', z.2)) z.1 z.2) ∧
    Integrable (fun z : PhaseSpace 2 ↦ witnessGrazingDensity z *
      fderiv ℝ (fun v' ↦ witnessGrazingPhi (z.1, v')) z.2 (meanFieldInteractionOp (fun _ _ ↦ 1)
        witnessGrazingDensity z.1 z.2 + meanFieldControlOp (fun _ v _ _ ↦ (2 : ℝ) • v)
        witnessGrazingDensity z.1 z.2)) := by
  refine ⟨(bumpDen.continuous.mul ((continuous_fderiv_fst_slice witnessPhi_cd1).clm_apply
      continuous_snd)).integrable_of_hasCompactSupport bumpDen.hasCompactSupport.mul_right, ?_⟩
  simp_rw [witness_op_sum]
  exact (bumpDen.continuous.mul ((continuous_fderiv_snd_slice witnessPhi_cd1).clm_apply
    ((continuous_const (y := ∫ z, witnessGrazingDensity z)).smul
      continuous_snd))).integrable_of_hasCompactSupport bumpDen.hasCompactSupport.mul_right
/-- Explicit negative-drift computation on `PhaseSpace 2` for `witnessGrazingDensity` and
`witnessGrazingPhi` under $P \equiv 1$ and $u(x, v, x_*, v_*) = 2 v$. -/
theorem witnessGrazing_drift_neg : phaseSpaceWeakDriftPairing (fun (_ _ : Vec (Fin 2)) ↦ (1 : ℝ))
      (fun _ v _ _ ↦ (2 : ℝ) • v) witnessGrazingDensity witnessGrazingPhi < 0 := by
  let M : ℝ := ∫ z : PhaseSpace 2, witnessGrazingDensity z
  have hM_pos : 0 < M := integral_bump_pos bumpDen; have hΦ_pos : 0 < ∫ z, witnessGrazingPhi z :=
    integral_bump_pos bumpPhi
  have hvel_eq : ∀ z : PhaseSpace 2, witnessGrazingDensity z * fderiv ℝ (fun v' ↦
        witnessGrazingPhi (z.1, v')) z.2 (M • z.2) =
      M * fderiv ℝ (fun v' ↦ witnessGrazingPhi (z.1, v')) z.2 z.2 := fun z ↦ by
    by_cases hz : z ∈ tsupport witnessGrazingPhi
    · rw [witnessDensity_eq_one_on_tsupport_phi hz, one_mul, map_smul, smul_eq_mul]
    · rw [fderiv_snd_slice_eq (witnessPhi_cd1.differentiable one_ne_zero) z,
        fderiv_of_notMem_tsupport ℝ hz]; simp
  have hibp := integral_fderiv_vel_flux_eq_neg (fun z : PhaseSpace 2 ↦ z.2) witnessGrazingPhi
    contDiff_snd witnessPhi_cd1 bumpPhi.hasCompactSupport
  simp_rw [show ∀ z : PhaseSpace 2, (∑ i : Fin 2, fderiv ℝ (fun v' : Vec (Fin 2) ↦ v')
      z.2 (WithLp.toLp 2 (Pi.single i 1)) i) = (2 : ℝ) from fun _ ↦ by simp only [fderiv_fun_id,
    ContinuousLinearMap.id_apply, PiLp.toLp_apply, Pi.single_apply, Fin.sum_univ_two]; norm_num,
    integral_const_mul] at hibp
  have hV_int : Integrable (fun z : PhaseSpace 2 ↦ M * fderiv ℝ (fun v' ↦
      witnessGrazingPhi (z.1, v')) z.2 z.2) := (by simpa only [witness_op_sum] using
    witness_drift_integrable.2 : Integrable (fun z ↦ witnessGrazingDensity z * fderiv ℝ (fun v' ↦
      witnessGrazingPhi (z.1, v')) z.2 (M • z.2))).congr (Eventually.of_forall hvel_eq)
  rw [phaseSpaceWeakDriftPairing_apply, show (fun z : PhaseSpace 2 ↦ witnessGrazingDensity z *
        (fderiv ℝ (fun x' ↦ witnessGrazingPhi (x', z.2)) z.1 z.2 + fderiv ℝ (fun v' ↦
          witnessGrazingPhi (z.1, v')) z.2 (meanFieldInteractionOp (fun _ _ ↦ 1)
          witnessGrazingDensity z.1 z.2 + meanFieldControlOp (fun _ v _ _ ↦ (2 : ℝ) • v)
          witnessGrazingDensity z.1 z.2))) = fun z ↦ witnessGrazingDensity z * fderiv ℝ (fun x' ↦
          witnessGrazingPhi (x', z.2)) z.1 z.2 + M * fderiv ℝ (fun v' ↦
          witnessGrazingPhi (z.1, v')) z.2 z.2 from funext fun z ↦ by
    rw [mul_add, witness_op_sum, ← hvel_eq z], integral_add witness_drift_integrable.1 hV_int,
    witness_transport_eq_zero, zero_add, integral_const_mul, hibp]
  nlinarith
/-- Joint non-vacuity witness on `PhaseSpace 2`: constructs `eps`, `f_k`, and `f` using
`ContDiffBump` profiles where every hypothesis of `grazing_collision_limit` holds simultaneously
and the limiting drift is strictly negative (`≠ 0`) at all $t \ge 0$. -/
theorem witness_grazing_collision_limit :
    let P : Vec (Fin 2) → Vec (Fin 2) → ℝ := fun _ _ ↦ 1
    let u_eps : ℝ → Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) :=
      fun ε _ v _ _ ↦ (2 + ε) • v
    let u : Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) → Vec (Fin 2) :=
      fun _ v _ _ ↦ (2 : ℝ) • v
    ∃ (eps : ℕ → ℝ) (f_k : ℕ → ℝ → PhaseSpace 2 → ℝ) (f : ℝ → PhaseSpace 2 → ℝ),
      (∀ k, 0 < eps k) ∧ Tendsto eps atTop (𝓝 0) ∧ (∀ k, ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun τ ↦ ∫ z : PhaseSpace 2, f_k k τ z * witnessGrazingPhi z)
          ((∫ z : PhaseSpace 2, f_k k t z * fderiv ℝ (fun x' ↦ witnessGrazingPhi (x', z.2))
            z.1 z.2) + (1 / eps k) * weakBoltzmannPairing P
              (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2) (eps k) (f_k k t)
              witnessGrazingPhi) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ z : PhaseSpace 2, Tendsto (fun k ↦ f_k k t z) atTop (𝓝 (f t z))) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ ∫ z : PhaseSpace 2, f τ z * witnessGrazingPhi z)
        (phaseSpaceWeakDriftPairing P u (f t) witnessGrazingPhi) t) ∧
      (∀ t : ℝ, 0 ≤ t → phaseSpaceWeakDriftPairing P u (f t) witnessGrazingPhi < 0) := by
  intro P u_eps u; let b := witnessGrazingDensity; let φ := witnessGrazingPhi
  let G : PhaseSpace 2 × PhaseSpace 2 → ℝ := fun p ↦ ‖p.2.2‖ + 2 * ‖p.1.2‖
  have hG_int : Integrable (fun p ↦ G p ^ 2 * |b p.1 * b p.2|) :=
    (((continuous_snd.snd.norm.add (continuous_const.mul continuous_fst.snd.norm)).pow 2).mul
      ((bumpDen.continuous.comp continuous_fst).mul
        (bumpDen.continuous.comp continuous_snd)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (bumpDen.hasCompactSupport.isCompact.prod
        bumpDen.hasCompactSupport.isCompact) fun p hp ↦ by
        by_contra h; apply hp; rw [mem_prod, not_and_or] at h
        simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, mul_eq_zero, sq_eq_zero_iff,
          abs_eq_zero] at *; rcases h with h | h <;> simp [image_eq_zero_of_notMem_tsupport h])
  have hK_cont : ∀ ε : ℝ, Continuous (fun p : PhaseSpace 2 × PhaseSpace 2 ↦
      grazingKernel P (u_eps ε) p.1.1 p.1.2 p.2.1 p.2.2) := fun ε ↦
    ((continuous_const (y := (1 : ℝ))).smul (continuous_snd.snd.sub continuous_fst.snd)).add
      ((continuous_const (y := (2 + ε : ℝ))).smul continuous_fst.snd)
  have hK_bd : ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ p,
      ‖grazingKernel P (u_eps ε) p.1.1 p.1.2 p.2.1 p.2.2‖ ≤ G p := fun {ε} hε0 hε1 p ↦ by
    rw [show grazingKernel P (u_eps ε) p.1.1 p.1.2 p.2.1 p.2.2 = p.2.2 + (1 + ε) • p.1.2 by
      simp [P, u_eps, grazingKernel_apply]; module]
    have h12 : |1 + ε| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
    exact (norm_add_le _ _).trans (by
      simpa [G, norm_smul, Real.norm_eq_abs] using
        add_le_add_right (mul_le_mul_of_nonneg_right h12 (norm_nonneg _)) ‖p.2.2‖)
  have ht_b := tendsto_inv_mul_weakBoltzmannPairing P u_eps u b φ witnessPhi_cd2
    bumpPhi.hasCompactSupport witnessDen_int (Eventually.of_forall fun ε ↦
      (hK_cont ε).aestronglyMeasurable) (Eventually.of_forall fun p ↦ by
      simpa only [id_eq, add_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).add
        (continuousWithinAt_id : ContinuousWithinAt id (Ioi (0 : ℝ)) 0)).smul_const p.1.2) G
    (by filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))]
      with ε hε; exact Eventually.of_forall fun p ↦ hK_bd hε.1 hε.2 p) hG_int
  let B_inf := phaseSpaceWeakDriftPairing P u b φ; have hB_neg : B_inf < 0 :=
    witnessGrazing_drift_neg
  have hP_int : ∀ z : PhaseSpace 2, Integrable (fun z_star : PhaseSpace 2 ↦
      (P z.1 z_star.1 * b z_star) • (z_star.2 - z.2)) := fun _ ↦
    ((continuous_const (y := (1 : ℝ))).mul bumpDen.continuous |>.smul
      (continuous_snd.sub continuous_const)).integrable_of_hasCompactSupport
      bumpDen.hasCompactSupport.mul_left.smul_right
  have hu_int : ∀ z : PhaseSpace 2, Integrable (fun z_star : PhaseSpace 2 ↦
      b z_star • u z.1 z.2 z_star.1 z_star.2) := fun z ↦ witnessDen_int.smul_const ((2 : ℝ) • z.2)
  rw [show phaseSpaceVelWeakDriftPairing P u b φ = B_inf by
    have hadd := phaseSpaceVelWeakDriftPairing_add_transport_eq P u b φ
      witness_drift_integrable.1 hP_int hu_int witness_drift_integrable.2
    rwa [witness_transport_eq_zero, zero_add] at hadd] at ht_b
  let B_eps : ℝ → ℝ := fun ε ↦ (1 / ε) * weakBoltzmannPairing P
    (fun z z_star ↦ u_eps ε z.1 z.2 z_star.1 z_star.2) ε b φ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht_b (-B_inf / 2) (by linarith)
  let δ' := min δ 1; have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  let eps : ℕ → ℝ := fun k ↦ (δ' / 2) / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun _ ↦ by positivity
  have heps_lt : ∀ k, eps k < 1 ∧ eps k < δ := fun k ↦
    have hle : eps k ≤ δ' / 2 := div_le_self (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
    ⟨hle.trans_lt (by linarith [min_le_right δ 1]), hle.trans_lt (by linarith [min_le_left δ 1])⟩
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hB_eps_neg : ∀ k, B_eps (eps k) < B_inf / 2 := fun k ↦ by
    have hdist := hδ (heps_pos k) (by simpa [Real.dist_eq, abs_of_pos (heps_pos k)] using
      (heps_lt k).2)
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  let I₀ := ∫ z, b z * φ z
  have hI₀_pos : 0 < I₀ := by
    rw [show I₀ = ∫ z, φ z from integral_congr_ae (Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ tsupport witnessGrazingPhi
      · dsimp only [b]; rw [witnessDensity_eq_one_on_tsupport_phi hz, one_mul]
      · simp only [φ, image_eq_zero_of_notMem_tsupport hz, mul_zero])]
    exact integral_bump_pos bumpPhi
  let c_k : ℕ → ℝ := fun k ↦ -B_eps (eps k) / I₀; let c_inf := -B_inf / I₀
  have hck_pos : ∀ k, 0 < c_k k := fun k ↦ div_pos (by linarith [hB_eps_neg k]) hI₀_pos
  have hc_inf_pos : 0 < c_inf := div_pos (by linarith) hI₀_pos
  let f_k : ℕ → ℝ → PhaseSpace 2 → ℝ := fun k t z ↦ (1 + c_k k * t)⁻¹ * b z
  let f : ℝ → PhaseSpace 2 → ℝ := fun t z ↦ (1 + c_inf * t)⁻¹ * b z
  have hck_tend : Tendsto c_k atTop (𝓝 c_inf) := ((ht_b.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_tend
      (Eventually.of_forall heps_pos))).neg).div_const I₀
  have hrhs_scale : ∀ k t, (∫ z, f_k k t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) +
      (1 / eps k) * weakBoltzmannPairing P (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2)
        (eps k) (f_k k t) φ = ((1 + c_k k * t)⁻¹) ^ 2 * B_eps (eps k) := fun k t ↦ by
    have hT0 : (∫ z, f_k k t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) = 0 := by
      simp only [f_k, mul_assoc, integral_const_mul]; rw [witness_transport_eq_zero, mul_zero]
    have hwb : weakBoltzmannPairing P (fun z _ ↦ (2 + eps k) • z.2) (eps k) (f_k k t) φ =
        ((1 + c_k k * t)⁻¹) ^ 2 * weakBoltzmannPairing P (fun z _ ↦ (2 + eps k) • z.2)
          (eps k) b φ := by
      rw [weakBoltzmannPairing_apply, weakBoltzmannPairing_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only [f_k]; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall
          fun _ ↦ by ring))
    rw [hT0, zero_add, hwb]; dsimp only [B_eps]; ring
  have hsol : ∀ k, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ ∫ z, f_k k τ z * φ z)
      ((∫ z, f_k k t z * fderiv ℝ (fun x' ↦ φ (x', z.2)) z.1 z.2) + (1 / eps k) *
        weakBoltzmannPairing P (fun z z_star ↦ u_eps (eps k) z.1 z.2 z_star.1 z_star.2)
          (eps k) (f_k k t) φ) t := fun k t ht ↦ by
    have ht0 : 0 < t := ht.out; have hck0 := hck_pos k; have hden : 0 < 1 + c_k k * t := by
      positivity
    rw [show (fun τ ↦ ∫ z, f_k k τ z * φ z) = fun τ ↦ (1 + c_k k * τ)⁻¹ * I₀ from
      funext fun τ ↦ by simp only [f_k, mul_assoc, integral_const_mul, I₀], hrhs_scale]
    refine (((hasDerivAt_inv hden.ne').comp t ((hasDerivAt_const t (1 : ℝ)).fun_add
      ((hasDerivAt_id t).const_mul (c_k k)))).mul_const I₀).congr_deriv ?_
    dsimp only [c_k]; field_simp [hI₀_pos.ne', hden.ne']; ring
  have hlim_all : ∀ t ∈ Ioi (0 : ℝ), ∀ z, Tendsto (fun k ↦ f_k k t z) atTop (𝓝 (f t z)) :=
    fun t ht z ↦ ((tendsto_const_nhds.add (hck_tend.mul_const t)).inv₀
      (by have ht0 : 0 < t := ht.out; positivity : (1 + c_inf * t) ≠ 0)).mul_const (b z)
  have hlimit_eq := grazing_collision_limit P u_eps u eps f_k f φ witnessPhi_cd2
    bumpPhi.hasCompactSupport heps_pos heps_tend
    (fun k t _ ↦ (continuous_const.mul bumpDen.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun k ↦ (hK_cont (eps k)).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ by simpa only [add_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).add heps_tend).smul_const p.1.2) b witnessDen_int
    (fun k t ht ↦ Eventually.of_forall fun z ↦ by
      have ht0 : 0 < t := ht.out; have hck0 := hck_pos k; have hb_nn : 0 ≤ b z := bumpDen.nonneg' z
      dsimp only [f_k]; rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hb_nn]
      exact mul_le_of_le_one_left hb_nn (inv_le_one_of_one_le₀ (by nlinarith))) G
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun p ↦ hK_bd (heps_pos k) (heps_lt k).1 p)
    hG_int (fun t ht ↦ Eventually.of_forall fun z ↦ hlim_all t ht z) (Eventually.of_forall fun z ↦
      (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun t ht ↦ by have ht0 : 0 < t := ht.out; change 1 + c_inf * t ≠ 0; positivity).mul
        continuousOn_const)
    (fun t _ z ↦ (hP_int z).smul ((1 + c_inf * t)⁻¹) |>.congr (Eventually.of_forall fun _ ↦ by
      dsimp only [f, Pi.smul_apply]; rw [smul_smul]; congr 1; ring))
    (fun t _ z ↦ (hu_int z).smul ((1 + c_inf * t)⁻¹) |>.congr (Eventually.of_forall fun _ ↦ by
      dsimp only [f, Pi.smul_apply, u]; simp only [smul_smul, mul_assoc]))
    hsol (fun k a b0 ha hab ↦ by
      simp_rw [hrhs_scale]; exact ContinuousOn.intervalIntegrable_of_Icc hab
        ((ContinuousOn.pow (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul
          continuousOn_id)) fun t ht ↦ by have hck0 := hck_pos k; change 1 + c_k k * t ≠ 0
                                          nlinarith [ht.1]) 2).mul continuousOn_const))
  refine ⟨eps, f_k, f, heps_pos, heps_tend, hsol, hlim_all, hlimit_eq, fun t ht ↦ ?_⟩
  let c := (1 + c_inf * t)⁻¹
  have hop : ∀ x v, meanFieldInteractionOp P (fun z ↦ c * b z) x v +
        meanFieldControlOp u (fun z ↦ c * b z) x v =
      c • (meanFieldInteractionOp P b x v + meanFieldControlOp u b x v) := fun x v ↦ by
    rw [meanFieldInteractionOp_apply, meanFieldInteractionOp_apply, meanFieldControlOp_apply,
      meanFieldControlOp_apply, smul_add, ← integral_smul, ← integral_smul]
    exact congrArg₂ (· + ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [smul_smul]; congr 1; ring))
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_smul]))
  have hT := witness_drift_integrable.1; have hV := witness_drift_integrable.2
  rw [show phaseSpaceWeakDriftPairing P u (f t) φ = c ^ 2 * B_inf by
    rw [phaseSpaceWeakDriftPairing_apply, show B_inf = phaseSpaceWeakDriftPairing P u b φ from rfl,
      phaseSpaceWeakDriftPairing_apply, show (fun z : PhaseSpace 2 ↦ f t z * (fderiv ℝ (fun x' ↦
          φ (x', z.2)) z.1 z.2 + fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2 (meanFieldInteractionOp P (f t)
          z.1 z.2 + meanFieldControlOp u (f t) z.1 z.2))) = fun z ↦ c * (b z * fderiv ℝ (fun x' ↦
          φ (x', z.2)) z.1 z.2) + c ^ 2 * (b z * fderiv ℝ (fun v' ↦ φ (z.1, v')) z.2
          (meanFieldInteractionOp P b z.1 z.2 + meanFieldControlOp u b z.1 z.2)) from
        funext fun z ↦ by change (c * b z) * _ = _; rw [hop, map_smul, smul_eq_mul]; ring]
    simp_rw [mul_add]; rw [integral_add (hT.const_mul c) (hV.const_mul (c ^ 2)), integral_add hT hV,
      integral_const_mul, integral_const_mul, witness_transport_eq_zero]; ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by positivity)) hB_neg
end NonVacuityWitness
end Papers.arxiv_2404_02825
