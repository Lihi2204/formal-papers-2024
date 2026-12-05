module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.MonodromyEigenvalues
public import PaperLib.Analysis.ODE.Floquet

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Orbit Stability Corollary and Galileo Numerical Witness

Floquet stability of circular periodic orbits (`PaperLib.Analysis.ODE.Floquet`), the repaired
Section 3.2 stability corollary and its resonance erratum, and the Galileo numerical witness from
the Section 3.2 remark in `arXiv:2405.14593v1` (compiled `Averaged.tex`, Section 3.2).

## Main declarations

* `IsEllipticPeriodicOrbit`, `IsSaddlePeriodicOrbit`, `elliptic_of_abs_trace_lt_two`,
  `saddle_of_two_lt_abs_trace`: Floquet elliptic boundedness and hyperbolic exponential growth.
* `cor_periodic_stability_repaired`, `erratum_cor_fixed_hatGamma0_1_hyperbolic`: repaired per-`s_0`
  and uniform stability corollary of Theorem `\ref{prop:eigenvalues_monodromy}` together with its
  `s_0 = \hat{\Gamma}_0^{(1)}` resonance counterexample.
* `rem_monodromy_galileo_witness`: certified Galileo witness (`a = 29600 km`,
  `\hat{\Gamma}_0 = 0.058788134221194`) separating the corrected eigenvalue `\approx 1.61` from
  the uncorrected averaged approximation `\approx 2.04`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 3.2 (Corollary L1130–1138 and
  Remark L1154–1192).

## Formalization notes

- At fixed `s_0 = \hat{\Gamma}_0^{(1)}` (`\notin [\hat{\Gamma}_-(\delta), \hat{\Gamma}_+(\delta)]`),
  the periodic orbit is hyperbolic/saddle (`\mathrm{tr}(\Psi) < -2 - 8\delta^2`) rather than
  elliptic, refuting both the per-`s_0` and uniform literal forms of the Section 3.2 Corollary.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Section 1: Floquet Ellipticity and Hyperbolicity Criteria -/

/-- Continuity of the normal variational matrix `normalVarMat L E` along the circular periodic
orbit. -/
lemma continuous_normalVarMat' {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : Continuous (normalVarMat L E) := by
  have ⟨hH_cd, hG_cd⟩ := contDiff_orbit hL hE
  have hG_mem : ∀ t, orbitGamma L E t / L ∈ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) := fun t ↦ by
    have hm := orbitGamma_mem_Icc hL hE t
    exact ⟨by have := div_nonneg hm.1 hL.1.le; linarith only [this],
      (div_lt_iff₀ hL.1).mpr (by nlinarith only [hm.2, hL.1])⟩
  have horig : Continuous (fun t ↦ originJac L (orbitGamma L E t)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, originJac_def, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    · exact continuous_const
    · simp_rw [Xeta_eq_div hL.1, calXMinus_eq_aDeltaMinus, aDeltaMinus_def, aCirc_def, bCirc_def]
      fun_prop
    · simp_rw [Xxi_eq_div hL.1, calXPlus_eq_aDeltaPlus, aDeltaPlus_def, aCirc_def, bCirc_def]
      fun_prop
    · exact continuous_const
  have htilde : Continuous (fun t ↦ tildeBHat (orbitGamma L E t / L) (orbitH L E t)) :=
    contDiffOn_tildeBHat.continuousOn.comp_continuous
      ((hG_cd.continuous.div_const L).prodMk hH_cd.continuous) fun t ↦ ⟨hG_mem t, trivial⟩
  rw [show normalVarMat L E = fun t ↦ originJac L (orbitGamma L E t) +
      ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (orbitGamma L E t / L) (orbitH L E t)
      from funext (normalVarMat_def L E)]
  exact horig.add (Continuous.smul
    (continuous_const : Continuous fun _ : ℝ ↦ (alpha L) ^ 3 * rho1Model / L ^ 3) htilde)

/-- Periodicity of `normalVarMat L E` with period `orbitPeriod L E`. -/
lemma periodic_normalVarMat {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    Function.Periodic (normalVarMat L E) (orbitPeriod L E) := fun t ↦ by
  have hG := orbitGamma_periodic hL hE t
  have hH := orbitH_add_period hL hE t
  have ht := tildeBHat_periodic (orbitGamma L E t / L) (orbitH L E t - 2 * Real.pi)
  rw [sub_add_cancel] at ht
  rw [normalVarMat_def, normalVarMat_def, hG, hH, ht]

/-- Elliptic periodic orbit: `|\mathrm{tr}(\Psi)| < 2`, all normal characteristic multipliers have
unit modulus and nonzero imaginary part, and all normal variational solutions are uniformly
bounded. -/
def IsEllipticPeriodicOrbit (L Γ0 : ℝ) : Prop :=
  |(monodromyNormal L Γ0).trace| < 2 ∧
  (∀ μ : ℂ, ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ →
    ‖μ‖ = 1 ∧ μ.im ≠ 0) ∧
  ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
    (∀ t, HasDerivAt x (normalVarMat L (calHCP L 0 Γ0 0 0) t *ᵥ x t) t) →
    ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖

/-- Hyperbolic (saddle) periodic orbit: `2 < |\mathrm{tr}(\Psi)|`, distinct real eigenvalues with
`|μ₁| > 1 > |μ₂|`, and an exponentially growing normal variational solution. -/
def IsSaddlePeriodicOrbit (L Γ0 : ℝ) : Prop :=
  2 < |(monodromyNormal L Γ0).trace| ∧
  (∃ μ₁ μ₂ : ℝ, 1 < |μ₁| ∧ |μ₂| < 1 ∧
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ v = μ₁ • v) ∧
    (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ w = μ₂ • w)) ∧
  ∃ x : ℝ → Fin 2 → ℝ,
    (∀ t, HasDerivAt x (normalVarMat L (calHCP L 0 Γ0 0 0) t *ᵥ x t) t) ∧
    (∃ lam > 0, ∃ c > 0, ∀ k : ℕ,
      c * Real.exp (lam * ((k : ℝ) * orbitPeriod L (calHCP L 0 Γ0 0 0))) ≤
        ‖x ((k : ℝ) * orbitPeriod L (calHCP L 0 Γ0 0 0))‖) ∧
    ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖

@[simp] lemma isEllipticPeriodicOrbit_def (L Γ0 : ℝ) :
    IsEllipticPeriodicOrbit L Γ0 =
      (|(monodromyNormal L Γ0).trace| < 2 ∧
      (∀ μ : ℂ, ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ →
        ‖μ‖ = 1 ∧ μ.im ≠ 0) ∧
      ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
        (∀ t, HasDerivAt x (normalVarMat L (calHCP L 0 Γ0 0 0) t *ᵥ x t) t) →
        ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖) := by rfl

@[simp] lemma isSaddlePeriodicOrbit_def (L Γ0 : ℝ) :
    IsSaddlePeriodicOrbit L Γ0 =
      (2 < |(monodromyNormal L Γ0).trace| ∧
      (∃ μ₁ μ₂ : ℝ, 1 < |μ₁| ∧ |μ₂| < 1 ∧
        (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ v = μ₁ • v) ∧
        (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ w = μ₂ • w)) ∧
      ∃ x : ℝ → Fin 2 → ℝ,
        (∀ t, HasDerivAt x (normalVarMat L (calHCP L 0 Γ0 0 0) t *ᵥ x t) t) ∧
        (∃ lam > 0, ∃ c > 0, ∀ k : ℕ,
          c * Real.exp (lam * ((k : ℝ) * orbitPeriod L (calHCP L 0 Γ0 0 0))) ≤
            ‖x ((k : ℝ) * orbitPeriod L (calHCP L 0 Γ0 0 0))‖) ∧
        ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖) := by rfl

lemma elliptic_of_abs_trace_lt_two {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L))
    (hΔ : |(monodromyNormal L Γ0).trace| < 2) : IsEllipticPeriodicOrbit L Γ0 := by
  set E := calHCP L 0 Γ0 0 0; set T := orbitPeriod L E; set τ := (monodromyNormal L Γ0).trace
  have hcont := continuous_normalVarMat' hL hE
  have hper := periodic_normalVarMat hL hE
  have hT := orbitPeriod_pos hL hE
  have htr : ∫ s in (0 : ℝ)..T, (normalVarMat L E s).trace = 0 := by simp [normalVarMat_trace]
  have hhill : |TauCeti.hillDiscriminant (normalVarMat L E) T| < 2 := by
    rw [TauCeti.hillDiscriminant_def, ← psiNormal_def, ← monodromyNormal_def]; exact hΔ
  have hfl := TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    hcont hT hper htr hhill
  refine ⟨hΔ, fun μ hr ↦ ?_, hfl⟩
  have hdet := monodromyNormal_det hL hE
  rw [Polynomial.IsRoot.def, ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, hdet, Complex.ofReal_one] at hr
  have hfac : (μ - eigBranch 1 τ) * (μ - eigBranch (-1) τ) = 0 := by
    have hsum : eigBranch 1 τ + eigBranch (-1) τ = (τ : ℂ) := by
      simp only [eigBranch_def, Complex.ofReal_one, Complex.ofReal_neg]; ring
    linear_combination hr - μ * hsum + eigPlus_mul_eigMinus τ
  have hτ2 : τ ^ 2 < 4 := by
    have hsq := pow_lt_pow_left₀ hΔ (abs_nonneg τ) (by norm_num : 2 ≠ 0)
    rw [sq_abs] at hsq
    linarith only [hsq]
  have hdisc := csqrtDisc_eq_I_mul_of_le hτ2.le
  have hroot_spec (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ‖eigBranch sgn τ‖ = 1 ∧ (eigBranch sgn τ).im ≠ 0 := by
    have heq : eigBranch sgn τ =
        (τ / 2 : ℝ) + (sgn * Real.sqrt (4 - τ ^ 2) / 2 : ℝ) * Complex.I := by
      rw [eigBranch_def, hdisc]; push_cast; ring
    have him : (eigBranch sgn τ).im = sgn * Real.sqrt (4 - τ ^ 2) / 2 := by
      rw [heq]; simp
    have hsq_pos : 0 < Real.sqrt (4 - τ ^ 2) := Real.sqrt_pos.mpr (by linarith only [hτ2])
    have him_ne : (eigBranch sgn τ).im ≠ 0 := by
      rw [him]; rcases hsgn with rfl | rfl <;> positivity
    have hns : Complex.normSq (eigBranch sgn τ) = 1 := by
      rw [heq, Complex.normSq_add_mul_I]
      have hsq1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hsq2 : Real.sqrt (4 - τ ^ 2) ^ 2 = 4 - τ ^ 2 := Real.sq_sqrt (by linarith only [hτ2])
      linear_combination (1 / 4 : ℝ) * Real.sqrt (4 - τ ^ 2) ^ 2 * hsq1 + (1 / 4 : ℝ) * hsq2
    have hn1 : ‖eigBranch sgn τ‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact hns
    have hn_eq : ‖eigBranch sgn τ‖ = 1 := by nlinarith only [hn1, norm_nonneg (eigBranch sgn τ)]
    exact ⟨hn_eq, him_ne⟩
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]; exact hroot_spec 1 (Or.inl rfl)
  · rw [sub_eq_zero.mp h2]; exact hroot_spec (-1) (Or.inr rfl)

lemma saddle_of_two_lt_abs_trace {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L))
    (hΔ : 2 < |(monodromyNormal L Γ0).trace|) : IsSaddlePeriodicOrbit L Γ0 := by
  set E := calHCP L 0 Γ0 0 0; set T := orbitPeriod L E
  have hcont := continuous_normalVarMat' hL hE
  have hper := periodic_normalVarMat hL hE
  have hT := orbitPeriod_pos hL hE
  have htr : ∫ s in (0 : ℝ)..T, (normalVarMat L E s).trace = 0 := by simp [normalVarMat_trace]
  have hhill : 2 < |TauCeti.hillDiscriminant (normalVarMat L E) T| := by
    rw [TauCeti.hillDiscriminant_def, ← psiNormal_def, ← monodromyNormal_def]; exact hΔ
  have heigs := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant hcont htr hhill
  dsimp only at heigs
  have heig_pair : ∃ μ₁ μ₂ : ℝ, 1 < |μ₁| ∧ |μ₂| < 1 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ v = μ₁ • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ monodromyNormal L Γ0 *ᵥ w = μ₂ • w) := by
    rw [monodromyNormal_def, psiNormal_def]
    rcases lt_abs.mp hhill with hpos | hneg
    · exact ⟨_, _, (heigs.2.2.2.1 hpos).1, (heigs.2.2.2.1 hpos).2, heigs.2.1, heigs.2.2.1⟩
    · exact ⟨_, _, (heigs.2.2.2.2 (by linarith only [hneg])).1,
        (heigs.2.2.2.2 (by linarith only [hneg])).2, heigs.2.2.1, heigs.2.1⟩
  have hgrow := TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant hcont hT hper htr hhill
  exact ⟨hΔ, heig_pair, hgrow⟩

/-! ### Section 2: Uniform and Fixed-`s_0` Trace Bounds Across Regimes -/

private lemma calHCP_circ_mem_of_hat {L s0 : ℝ} (hL : 0 < L)
    (hE : hatHCPCirc s0 0 (delta L) ∈ Set.Icc (hatEMin (delta L)) (hatEMax (delta L))) :
    calHCP L 0 (s0 * L) 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
  have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hL
  rw [mul_comm L s0] at h1
  change calHCP L 0 (s0 * L) 0 0 = _ at h1
  rw [h1, EMin_eq hL, EMax_eq hL]
  have hk : 0 ≤ rho0 / (16 * L ^ 6) := by positivity [rho0_pos]
  exact ⟨mul_le_mul_of_nonneg_left hE.1 hk, mul_le_mul_of_nonneg_left hE.2 hk⟩

lemma hatC0_at_m_half_bounds {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    0 ≤ hatC0 (mResonance / 2) d ∧ hatC0 (mResonance / 2) d ≤ 0.18 := by
  have hm := mResonance_bounds
  have hm_mem : mResonance / 2 ∈ Set.Icc (0 : ℝ) 0.49 :=
    ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
  have hC0_nn := (hatC_bounds hm_mem hd).1
  refine ⟨hC0_nn, ?_⟩
  have hrad_hi : (1 - 2 * (mResonance / 2)) * (3 + 2 * (mResonance / 2)) < 2.754 := by
    nlinarith only [hm.1, hm.2]
  have hsq_hi : Real.sqrt ((1 - 2 * (mResonance / 2)) * (3 + 2 * (mResonance / 2))) < 1.66 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith only [hrad_hi])
  have hsq_nn : 0 ≤ Real.sqrt ((1 - 2 * (mResonance / 2)) * (3 + 2 * (mResonance / 2))) :=
    Real.sqrt_nonneg _
  have hden_neg : 24 * hatA0 (mResonance / 2) d ≤ -26.796 := by
    rw [hatA0_def, U2_00_def]; nlinarith only [hm.1, hm.2, hd.1]
  rw [hatC0_def, div_le_iff_of_neg (by linarith only [hden_neg])]
  rw [U2_10_def, U2_20_def]
  nlinarith only [hm.1, hm.2, hrad_hi, hsq_hi, hsq_nn, hden_neg]

lemma parabolic_m_half_trace_gt_two :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      let s0 := mResonance / 2; let Γ0 := s0 * L
      Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
        hatGammaMinus (delta L) < s0 ∧ s0 < hatGammaPlus (delta L) ∧
        2 < (monodromyNormal L Γ0).trace := by
  obtain ⟨Mtr, hMtr_pos, hTr⟩ := lem_trace_fondamental_matrix_near_zero
  obtain ⟨Cq, hCq_pos, hQuad⟩ := hatGamma_quadratic_error
  let d0 : ℝ := min deltaMax (min 0.005 (min (1 / (36 * Mtr + 1)) (0.05 / (Cq + 1))))
  have hd0_pos : 0 < d0 := by positivity [deltaMax_pos]
  refine ⟨d0, ⟨hd0_pos, min_le_left _ _⟩, fun L hL hd_le ↦ ?_⟩
  intro s0 Γ0
  have hs0_eq : s0 = mResonance / 2 := rfl
  have hd_pos : 0 < delta L := delta_pos hL.1
  have hd_max : delta L ≤ deltaMax := hd_le.trans (min_le_left _ _)
  have hd_005 : delta L ≤ 0.005 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm := mResonance_bounds
  have hs0_40 : s0 ∈ Set.Icc (0 : ℝ) 0.40 :=
    ⟨by linarith only [hm.1, hs0_eq], by linarith only [hm.2, hs0_eq]⟩
  have hs0_49 : s0 ∈ Set.Icc (0 : ℝ) 0.49 := ⟨hs0_40.1, by linarith only [hs0_40.2]⟩
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨mul_nonneg hs0_49.1 hL.1.le, by nlinarith only [hs0_49.2, hL.1]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_max⟩ hs0_40
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) :=
    calHCP_circ_mem_of_hat hL.1 hEhat
  set d := delta L; set σ0 := sigma0OfInit s0 d
  have hd_eq : d = delta L := rfl
  have hσ_def : σ0 = s0 + d * hatC0 s0 d := by dsimp [σ0]; rw [sigma0OfInit_def]
  have hq := hQuad d ⟨hd_pos.le, hd_max⟩
  have hC0T := C0True_bounds.1
  have hCq_d : Cq * d ^ 2 ≤ 0.05 * d := by
    have h1 : d ≤ 0.05 / (Cq + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by linarith only [hCq_pos])] at h1
    nlinarith only [h1, hd_pos, hCq_pos]
  have hgm_lt : hatGammaMinus d < s0 := by
    have h2 := (abs_le.mp hq.2).2
    nlinarith only [h2, hCq_d, hC0T, hd_pos, hs0_eq]
  have hgp_gt : s0 < hatGammaPlus d := by
    have h1 := (abs_le.mp hq.1).1
    nlinarith only [h1, hCq_d, hC0T, hd_pos, hs0_eq]
  have hC0_bds := hatC0_at_m_half_bounds ⟨hd_pos.le, hd_max⟩
  have hσ0_bds : s0 ≤ σ0 ∧ σ0 ≤ s0 + 0.18 * d := by
    rw [hσ_def, hs0_eq]
    exact ⟨by nlinarith only [hC0_bds.1, hd_pos], by nlinarith only [hC0_bds.2, hd_pos]⟩
  have hσ0_07 : σ0 ∈ Set.Icc (0.05 : ℝ) 0.07 :=
    ⟨by linarith only [hσ0_bds.1, hm.1, hs0_eq],
     by linarith only [hσ0_bds.2, hm.2, hd_005, hs0_eq]⟩
  have ha_bds : -3.4 * d ≤ aCirc σ0 ∧ aCirc σ0 ≤ 0 := by
    have ha_id : aCirc σ0 = -(16 + 20 * (σ0 + s0)) * (σ0 - s0) := by
      have ha0 := aCirc_mResonance_half
      rw [← sub_zero (aCirc σ0), ← ha0, aCirc_def, aCirc_def]; rw [hs0_eq]; ring
    have hslope1 : 16 ≤ 16 + 20 * (σ0 + s0) := by nlinarith only [hσ0_07.1, hm.1, hs0_eq]
    have hslope2 : 16 + 20 * (σ0 + s0) ≤ 18.6 := by nlinarith only [hσ0_07.2, hm.2, hs0_eq]
    rw [ha_id]
    exact ⟨by nlinarith only [hσ0_bds.1, hσ0_bds.2, hslope2],
      by nlinarith only [hσ0_bds.1, hslope1]⟩
  have hb_ge : 4.92 ≤ bCirc σ0 := by
    have hrad : (1.64 : ℝ) ^ 2 < 3 - 4 * σ0 - 4 * σ0 ^ 2 := by nlinarith only [hσ0_07.1, hσ0_07.2]
    have hsq := Real.lt_sqrt_of_sq_lt hrad
    rw [bCirc_def]; nlinarith only [hsq, hσ0_07.1]
  have hb_le : bCirc σ0 ≤ 5.6 := by
    have hrad : 3 - 4 * σ0 - 4 * σ0 ^ 2 < 2.8 := by nlinarith only [hσ0_07.1, hσ0_07.2]
    have hsq : Real.sqrt (3 - 4 * σ0 - 4 * σ0 ^ 2) < 1.68 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith only [hrad])
    have hsq_nn : 0 ≤ Real.sqrt (3 - 4 * σ0 - 4 * σ0 ^ 2) := Real.sqrt_nonneg _
    rw [bCirc_def]; nlinarith only [hsq, hsq_nn, hσ0_07.1, hσ0_07.2]
  have huf : 1 ≤ 1 + (U2_00 / 2) * d ∧ 1 + (U2_00 / 2) * d ≤ 1.002 := by
    rw [U2_00_def]; exact ⟨by linarith only [hd_pos], by linarith only [hd_005]⟩
  have hbd_g : 4.48 * d ≤ (5 * U2_10 / 3) * d * bCirc σ0 ∧
      (5 * U2_10 / 3) * d * bCirc σ0 ≤ 5.2 * d := by
    rw [U2_10_def]
    exact ⟨by nlinarith only [hb_ge, hd_pos], by nlinarith only [hb_le, hd_pos]⟩
  have hap_lo : 1.05 * d ≤ aDeltaPlus σ0 d := by
    rw [aDeltaPlus_def]
    nlinarith only [ha_bds.1, ha_bds.2, huf.1, huf.2, hbd_g.1, hd_pos]
  have ham_hi : aDeltaMinus σ0 d ≤ -4.48 * d := by
    rw [aDeltaMinus_def]
    nlinarith only [ha_bds.1, ha_bds.2, huf.1, huf.2, hbd_g.1, hd_pos]
  have hap_hi : aDeltaPlus σ0 d ≤ 5.2 * d := by
    rw [aDeltaPlus_def]
    nlinarith only [ha_bds.1, ha_bds.2, huf.1, huf.2, hbd_g.2, hd_pos]
  have ham_lo : -9 * d ≤ aDeltaMinus σ0 d := by
    rw [aDeltaMinus_def]
    nlinarith only [ha_bds.1, ha_bds.2, huf.1, huf.2, hbd_g.2, hd_pos]
  have hm_lo : 0.29 * d ^ 2 ≤ hatMcal σ0 d := by
    rw [hatMcal_def]; nlinarith only [hap_lo, ham_hi, hd_pos]
  have hm_hi : hatMcal σ0 d ≤ 3 * d ^ 2 := by
    rw [hatMcal_def]; nlinarith only [hap_lo, hap_hi, ham_lo, ham_hi, hd_pos]
  have hm_pos : 0 < hatMcal σ0 d := lt_of_lt_of_le (by positivity) hm_lo
  have hlam_lo : 0.5 * d ≤ ‖hatLambdaAV σ0 d‖ := by
    rw [norm_hatLambdaAV_eq, abs_of_pos hm_pos]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [hm_lo, sq_nonneg d])
  have hlam_hi : ‖hatLambdaAV σ0 d‖ ≤ 2 * d := by
    rw [norm_hatLambdaAV_eq, abs_of_pos hm_pos]
    exact (Real.sqrt_le_left (by positivity [hd_pos])).mpr (by nlinarith only [hm_hi, sq_nonneg d])
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  have hT_bds := hatPeriodOfEnergy_bounds ⟨hd_pos.le, hd_max⟩ hEhat
  have hT_lo : 2 ≤ hatT := by
    have hpi := Real.pi_gt_three
    have h2 : (2 : ℝ) ≤ 2 * Real.pi / 2.7 :=
      (le_div_iff₀ (by norm_num)).mpr (by linarith only [hpi])
    exact h2.trans hT_bds.1
  have hT_hi : hatT ≤ 16 := hT_bds.2.trans (by linarith only [Real.pi_lt_four])
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hx_eq : x = hatT * ‖hatLambdaAV σ0 d‖ := rfl
  have hx_lo : d ≤ x := by nlinarith only [hT_lo, hlam_lo, hd_pos, hx_eq]
  have hx_hi : x ≤ 32 * d := by
    nlinarith only [hT_hi, hT_lo, hlam_hi, norm_nonneg (hatLambdaAV σ0 d), hd_pos, hx_eq]
  have htr_0 : 2 + d ^ 2 ≤ (hatPsi0 σ0 d hatT).trace := by
    have hτ := ((hatPsi0_trace_eigBranch (hatPeriodOfEnergy_pos ⟨hd_pos.le, hd_max⟩ hEhat).le).1
      hm_pos.le).1
    have hcosh := cosh_ge_one_add_sq_div_two x
    have hx2 : d ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hd_pos.le hx_lo 2
    rw [hτ]; linarith only [hcosh, hx2]
  have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL.1.ne']
  have htr_err := hTr L hL Γ0 hΓ0_mem hE_mem (by
    rw [hdiv_eq]; exact ⟨by linarith only [hσ0_07.1], by linarith only [hσ0_07.2]⟩)
  rw [hdiv_eq] at htr_err
  change |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤
    Mtr * (‖hatLambdaAV σ0 d‖ * hatT * d ^ 2 + d ^ 3) at htr_err
  have herr_le : Mtr * (‖hatLambdaAV σ0 d‖ * hatT * d ^ 2 + d ^ 3) ≤
      (33 * Mtr * d) * d ^ 2 := by
    have hprod : ‖hatLambdaAV σ0 d‖ * hatT ≤ 32 * d := by nlinarith only [hx_hi, hx_eq]
    have hm1 : ‖hatLambdaAV σ0 d‖ * hatT * d ^ 2 + d ^ 3 ≤ 33 * d * d ^ 2 := by
      nlinarith only [hprod, sq_nonneg d, hd_pos]
    exact (mul_le_mul_of_nonneg_left hm1 hMtr_pos.le).trans_eq (by ring)
  have h33_lt : 33 * Mtr * d < 1 := by
    have h1 : d ≤ 1 / (36 * Mtr + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by linarith only [hMtr_pos])] at h1
    nlinarith only [h1, hd_pos, hMtr_pos]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  have htr_gt : 2 < (monodromyNormal L Γ0).trace := by
    have hlo := (abs_le.mp htr_err).1
    nlinarith only [hlo, htr_0, herr_le, h33_lt, hd2_pos]
  exact ⟨hΓ0_mem, hE_mem, hgm_lt, hgp_gt, htr_gt⟩

private lemma near_zero_left_right_elliptic :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, ∀ s0 : ℝ,
      (s0 ∈ Set.Ioc 0 (mResonance / 4) ∨ s0 ∈ Set.Icc mResonance 0.12) →
      delta L ≤ d0 →
      (monodromyNormal L (s0 * L)).trace ∈ Set.Ioo (-2 : ℝ) 2 := by
  obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
  obtain ⟨MT, hMT_pos, hPer⟩ := hatPeriodOfEnergy_first_order
  let d0 : ℝ := min deltaMax (min 0.005 (min (0.3 / (MT + 1)) (0.008 / (M_glob + 1))))
  have hd0_pos : 0 < d0 := by positivity [deltaMax_pos]
  refine ⟨d0, ⟨hd0_pos, min_le_left _ _⟩, fun L hL s0 hs_mem hd_le ↦ ?_⟩
  set d := delta L; set Γ0 := s0 * L; set σ0 := sigma0OfInit s0 d
  have hd_pos : 0 < d := delta_pos hL.1
  have hd_max : d ≤ deltaMax := hd_le.trans (min_le_left _ _)
  have hd_005 : d ≤ 0.005 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm := mResonance_bounds
  have hs0_40 : s0 ∈ Set.Icc (0 : ℝ) 0.40 := by
    rcases hs_mem with h | h
    · exact ⟨h.1.le, h.2.trans (by linarith only [hm.2])⟩
    · exact ⟨by linarith only [hm.1, h.1], h.2.trans (by norm_num)⟩
  have hs0_49 : s0 ∈ Set.Icc (0 : ℝ) 0.49 := ⟨hs0_40.1, hs0_40.2.trans (by norm_num)⟩
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨mul_nonneg hs0_49.1 hL.1.le, by nlinarith only [hs0_49.2, hL.1]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_max⟩ hs0_40
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) :=
    calHCP_circ_mem_of_hat hL.1 hEhat
  have hC0 := hatC_bounds hs0_49 ⟨hd_pos.le, hd_max⟩
  have hσ_def : σ0 = s0 + d * hatC0 s0 d := by dsimp [σ0]; rw [sigma0OfInit_def]
  have hs0_12 : s0 ≤ 0.12 := by
    rcases hs_mem with h | h
    · exact h.2.trans (by linarith only [hm.2])
    · exact h.2
  have hσ0_125 : σ0 ∈ Set.Icc (0 : ℝ) 0.125 := by
    refine ⟨hC0.2.2.2.2.1, ?_⟩
    rw [hσ_def]; nlinarith only [hs0_12, hC0.2.1, hd_005, hd_pos]
  have hb_bd := bCirc_abs_le (σ := σ0) ⟨hσ0_125.1, hσ0_125.2.trans (by norm_num)⟩
  have hU10_bd : (5 * U2_10 / 3) * d * |bCirc σ0| ≤ 0.04 := by
    rw [U2_10_def]
    have h8 : |(5 * 0.547442 / 3) * d * bCirc σ0| ≤ 8 * d := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hd_pos]
      nlinarith only [hb_bd, hd_pos]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hd_pos] at h8
    nlinarith only [h8, hd_005]
  have hrem_sgn : |(5 * U2_10 / 3) * d * bCirc σ0| ≤ 0.04 := by
    rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity), abs_of_pos hd_pos]
    exact hU10_bd
  have huf : 1 ≤ 1 + (U2_00 / 2) * d ∧ 1 + (U2_00 / 2) * d ≤ 1.01 := by
    rw [U2_00_def]; exact ⟨by linarith only [hd_pos], by linarith only [hd_005]⟩
  have hM_bds : -0.16 ≤ hatMcal σ0 d ∧ hatMcal σ0 d ≤ -0.008 := by
    rcases hs_mem with hleft | hright
    · have hσ_le : σ0 ≤ 0.032 := by
        rw [hσ_def]; nlinarith only [hleft.2, hm.2, hC0.2.1, hd_005, hd_pos]
      have ha_lo : 0.46 ≤ aCirc σ0 := by rw [aCirc_def]; nlinarith only [hσ0_125.1, hσ_le]
      have ha_hi : aCirc σ0 ≤ 1 := by rw [aCirc_def]; nlinarith only [hσ0_125.1]
      have hp_lo : 0.42 ≤ aDeltaPlus σ0 d := by
        rw [aDeltaPlus_def]; linarith only [(abs_le.mp hrem_sgn).1,
          show aCirc σ0 ≤ aCirc σ0 * (1 + (U2_00 / 2) * d) by nlinarith only [ha_lo, huf.1], ha_lo]
      have hm_lo : 0.42 ≤ aDeltaMinus σ0 d := by
        rw [aDeltaMinus_def]; linarith only [(abs_le.mp hrem_sgn).2,
          show aCirc σ0 ≤ aCirc σ0 * (1 + (U2_00 / 2) * d) by nlinarith only [ha_lo, huf.1], ha_lo]
      have hp_hi : aDeltaPlus σ0 d ≤ 1.05 := by
        rw [aDeltaPlus_def]; nlinarith only [ha_lo, ha_hi, huf.1, huf.2, (abs_le.mp hrem_sgn).2]
      have hm_hi : aDeltaMinus σ0 d ≤ 1.05 := by
        rw [aDeltaMinus_def]; nlinarith only [ha_lo, ha_hi, huf.1, huf.2, (abs_le.mp hrem_sgn).1]
      rw [hatMcal_def]
      exact ⟨by nlinarith only [hp_lo, hp_hi, hm_lo, hm_hi], by nlinarith only [hp_lo, hm_lo]⟩
    · have hσ_ge : 0.1165 ≤ σ0 := by
        rw [hσ_def]; nlinarith only [hright.1, hm.1, hC0.1, hd_pos]
      have ha_lo : -1.35 ≤ aCirc σ0 := by rw [aCirc_def]; nlinarith only [hσ_ge, hσ0_125.2]
      have ha_hi : aCirc σ0 ≤ -1.13 := by rw [aCirc_def]; nlinarith only [hσ_ge, hσ0_125.2]
      have hp_hi : aDeltaPlus σ0 d ≤ -1.08 := by
        rw [aDeltaPlus_def]; nlinarith only [ha_hi, huf.1, (abs_le.mp hrem_sgn).2]
      have hm_hi : aDeltaMinus σ0 d ≤ -1.08 := by
        rw [aDeltaMinus_def]; nlinarith only [ha_hi, huf.1, (abs_le.mp hrem_sgn).1]
      have hp_lo : -1.42 ≤ aDeltaPlus σ0 d := by
        rw [aDeltaPlus_def]; nlinarith only [ha_lo, ha_hi, huf.1, huf.2, (abs_le.mp hrem_sgn).1]
      have hm_lo : -1.42 ≤ aDeltaMinus σ0 d := by
        rw [aDeltaMinus_def]; nlinarith only [ha_lo, ha_hi, huf.1, huf.2, (abs_le.mp hrem_sgn).2]
      rw [hatMcal_def]
      exact ⟨by nlinarith only [hp_lo, hp_hi, hm_lo, hm_hi], by nlinarith only [hp_hi, hm_hi]⟩
  have hm_neg : hatMcal σ0 d < 0 := hM_bds.2.trans_lt (by norm_num)
  have hlam_lo : 0.089 ≤ ‖hatLambdaAV σ0 d‖ := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
    exact Real.le_sqrt_of_sq_le (by linarith only [hM_bds.2])
  have hlam_hi : ‖hatLambdaAV σ0 d‖ ≤ 0.4 := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hM_bds.1])
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  have hT_bds := hatPeriodOfEnergy_bounds ⟨hd_pos.le, hd_max⟩ hEhat
  have hMT_d : MT * d ≤ 0.3 := by
    have h1 : d ≤ 0.3 / (MT + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by linarith only [hMT_pos])] at h1; nlinarith only [h1, hd_pos]
  have hT_lo : 2.3 ≤ hatT := by
    have hpi := Real.pi_gt_d4
    have h23 : (2.3 : ℝ) ≤ 2 * Real.pi / 2.7 :=
      (le_div_iff₀ (by norm_num)).mpr (by linarith only [hpi])
    exact h23.trans hT_bds.1
  have hT_hi : hatT ≤ 6.6 := by
    have h1 := hPer d s0 ⟨hd_pos.le, hd_max⟩ ⟨hs0_49.1, by linarith only [hs0_49.2]⟩ hEhat
    have h2 : 2 * Real.pi / (1 + 2 * s0) ≤ 2 * Real.pi :=
      div_le_self (by positivity [Real.pi_pos]) (by linarith only [hs0_49.1])
    linarith only [(abs_le.mp h1).2, h2, hMT_d, Real.pi_lt_d2]
  have hlam_x_hi : hatT * ‖hatLambdaAV σ0 d‖ ≤ 2.23 := by
    rcases hs_mem with hleft | hright
    · have hσ_le : σ0 ≤ 0.032 := by
        rw [hσ_def]; nlinarith only [hleft.2, hm.2, hC0.2.1, hd_005, hd_pos]
      have hnz := hatLambdaAV_near_zero_bds ⟨hσ0_125.1, by linarith only [hσ_le]⟩
        ⟨hd_pos.le, hd_max⟩
      have hl : ‖hatLambdaAV σ0 d‖ ≤ 0.33 := hnz.2 hm_neg
      nlinarith only [hT_hi, hl, Real.pi_pos, hT_bds.1, norm_nonneg (hatLambdaAV σ0 d)]
    · have h1 := hPer d s0 ⟨hd_pos.le, hd_max⟩ ⟨hs0_49.1, by linarith only [hs0_49.2]⟩ hEhat
      have h2 : 2 * Real.pi / (1 + 2 * s0) ≤ 5.2 := by
        have hpi := Real.pi_lt_d4
        rw [div_le_iff₀ (by linarith only [hs0_49.1])]
        nlinarith only [hpi, hright.1, hm.1]
      have hTs : hatT ≤ 5.5 := by linarith only [(abs_le.mp h1).2, h2, hMT_d]
      nlinarith only [hTs, hlam_hi, Real.pi_pos, hT_bds.1, norm_nonneg (hatLambdaAV σ0 d)]
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hx_lo : 0.2 ≤ x := by nlinarith only [hT_lo, hlam_lo]
  have hx_nn : 0 ≤ x := by linarith only [hx_lo]
  have hL_ge : 0.2 ≤ distPiNat x := by
    have hfl := distPiNat_eq_min_floor hx_nn
    have hk0 : ⌊x / Real.pi⌋₊ = 0 := Nat.floor_eq_zero.mpr (div_lt_one Real.pi_pos |>.mpr
      (by linarith only [hlam_x_hi, Real.pi_gt_d2]))
    simp only [hk0, Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul] at hfl
    rw [hfl]; exact le_min hx_lo (by linarith only [hlam_x_hi, Real.pi_gt_d2])
  have hcos_bd : |2 * Real.cos x| ≤ 1.984 := by
    have h2 := two_sub_two_abs_cos_ge x hx_nn
    have hsq : (0.04 : ℝ) ≤ distPiNat x ^ 2 := by nlinarith only [hL_ge]
    linarith only [h2, hsq]
  have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
    ((hatPsi0_trace_eigBranch (hatPeriodOfEnergy_pos ⟨hd_pos.le, hd_max⟩ hEhat).le).2 hm_neg).1
  have hglob := hGlob L hL Γ0 hΓ0_mem hE_mem
  dsimp only at hglob
  have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL.1.ne']
  rw [hdiv_eq] at hglob
  change |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤ M_glob * d ^ 2 at hglob
  rw [hτ0_eq] at hglob
  have hM_d : M_glob * d ^ 2 ≤ 0.008 := by
    have h1 : d ≤ 0.008 / (M_glob + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by linarith only [hM_glob_pos])] at h1
    nlinarith only [h1, hd_pos, hd_005]
  have htr_abs : |(monodromyNormal L Γ0).trace| < 2 := by
    have htri := abs_sub_abs_le_abs_sub (monodromyNormal L Γ0).trace (2 * Real.cos x)
    linarith only [htri, hglob, hcos_bd, hM_d]
  exact abs_lt.mp htr_abs

private lemma mid_outside_res_elliptic {c : ℝ} (hc : 0 < c) :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      delta L ≤ d0 → 0.12 ≤ Γ0 / L →
      c * (delta L) ^ ((1 : ℝ) / 2) ≤ |Γ0 / L - hatGamma0_1| →
      c * (delta L) ^ ((1 : ℝ) / 2) ≤ |Γ0 / L - hatGamma0_2| →
      |(monodromyNormal L Γ0).trace| < 2 := by
  obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  let c1 : ℝ := min 1 (4 * c)
  have hc1_pos : 0 < c1 := by positivity [hc]
  let d0 : ℝ := min deltaMax (min (min 0.01 (0.04 / (c + 1)) ^ 2)
    (min (1 / (Cx2 + 2) ^ 2) (min (c ^ 2 / 4) (c1 ^ 2 / (5 * M_glob + 1)))))
  have hd0_pos : 0 < d0 := by positivity [deltaMax_pos]
  refine ⟨d0, ⟨hd0_pos, min_le_left _ _⟩, fun L hL Γ0 hΓ0 hE hd_le hs_12 ha1 ha2 ↦ ?_⟩
  obtain ⟨hd_pos_max, hs0, hEhat, hσ0, hT_pos, _, _⟩ := monodromy_setup hL hΓ0 hE
  set d := delta L; set s0 := Γ0 / L; set σ0 := sigma0OfInit s0 d
  have hd_pos : 0 < d := hd_pos_max.1; have hd_max : d ≤ deltaMax := hd_pos_max.2
  have hC0_bd := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).2.1
  have hC0_nn := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).1
  have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 := by
    have hs_le : s0 ≤ σ0 := by
      dsimp [σ0]; rw [sigma0OfInit_def]; nlinarith only [hC0_nn, hd_pos]
    exact ⟨by linarith only [hs_12, hs_le], hσ0.2⟩
  have hm_neg := (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_max⟩).2.2
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
    ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
  have htr_bd := hGlob L hL Γ0 hΓ0 hE; dsimp only at htr_bd
  rw [hτ0_eq] at htr_bd
  have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
  have hd_12_sq : (d ^ ((1 : ℝ) / 2)) ^ 2 = d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
  have hd_12_nn : 0 ≤ d ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hd_pos.le _
  have hd_sq_c : d ≤ c ^ 2 / 4 :=
    hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hd_12_le_d : d ≤ (c / 2) * d ^ ((1 : ℝ) / 2) := by
    have h12 : d ^ ((1 : ℝ) / 2) ≤ c / 2 := le_of_not_gt fun hlt ↦ by
      have hlt2 := pow_lt_pow_left₀ hlt (by linarith only [hc]) (by norm_num : 2 ≠ 0)
      rw [hd_12_sq] at hlt2; nlinarith only [hlt2, hd_sq_c]
    have hd_eq : d = d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := by rw [← sq, hd_12_sq]
    calc d = d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := hd_eq
      _ ≤ (c / 2) * d ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h12 hd_12_nn
  have hsig_diff (sk : ℝ) (hask : c * d ^ ((1 : ℝ) / 2) ≤ |s0 - sk|) :
      (7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2) ≤ |σ0 - sk| := by
    have hs0_σ0 : |s0 - σ0| ≤ 0.25 * d := by
      dsimp [σ0]; rw [abs_sub_comm, sigma0OfInit_def, add_sub_cancel_left, abs_mul,
        abs_of_nonneg hd_pos.le, abs_of_nonneg hC0_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hC0_bd hd_pos.le
    have h025 : 0.25 * d ≤ (1 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2) := by linarith only [hd_12_le_d]
    have htri := abs_sub_abs_le_abs_sub (s0 - sk) (s0 - σ0)
    rw [show (s0 - sk) - (s0 - σ0) = σ0 - sk by ring] at htri
    linarith only [htri, hs0_σ0, h025, hask]
  have hd_cx : d ≤ 1 / (Cx2 + 2) ^ 2 :=
    hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCx2_d : Cx2 * d ^ 2 ≤ c * d ^ ((1 : ℝ) / 2) := by
    have hcx_le : Cx2 * d ^ ((1 : ℝ) / 2) ≤ 1 := by
      have h12 : d ^ ((1 : ℝ) / 2) ≤ 1 / (Cx2 + 2) := le_of_not_gt fun hlt ↦ by
        have h2 := pow_lt_pow_left₀ hlt (div_nonneg zero_le_one (by positivity [hCx2_pos]))
          (by norm_num : 2 ≠ 0)
        rw [hd_12_sq, div_pow, one_pow] at h2; linarith only [h2, hd_cx]
      rw [le_div_iff₀ (by linarith only [hCx2_pos])] at h12
      linarith only [h12, hd_12_nn]
    have hd_sq_id : d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) = d := by rw [← sq, hd_12_sq]
    have h12_1 : d ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hd_pos.le
      (by linarith only [hd_max, deltaMax_bounds.2]) (by norm_num)
    calc Cx2 * d ^ 2 = (Cx2 * d ^ ((1 : ℝ) / 2)) * (d ^ ((1 : ℝ) / 2) * d) := by
          rw [← mul_assoc, mul_assoc Cx2, hd_sq_id]; ring
      _ ≤ 1 * (1 * d) := mul_le_mul hcx_le
          (mul_le_mul_of_nonneg_right h12_1 hd_pos.le) (mul_nonneg hd_12_nn hd_pos.le) zero_le_one
      _ = d := by ring
      _ ≤ c * d ^ ((1 : ℝ) / 2) := by nlinarith only [hd_12_le_d, hc, hd_12_nn]
  have hL_ge : c1 * d ^ ((1 : ℝ) / 2) ≤ distPiNat x := by
    have hp := hPhase s0 hs0 d ⟨hd_pos.le, hd_max⟩ hEhat hσ0_11
    have hphi_nn : 0 ≤ phi0Circ σ0 := by
      rw [phi0Circ_def, aCirc_def]; have := Real.pi_pos
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith only [hσ0_11.1, hσ0_11.2]))
        (by linarith only [hσ0_11.1])
    have hdL := abs_distPiNat_sub_le hx_nn hphi_nn
    have hphi_ge := distPiNat_phi0Circ_ge hσ0_11
    have hd_04 : d ^ ((1 : ℝ) / 2) ≤ 0.04 / (c + 1) := le_of_not_gt fun hlt ↦ by
      have h2 := pow_lt_pow_left₀ hlt (div_nonneg (by norm_num) (by linarith only [hc]))
        (by norm_num : 2 ≠ 0)
      rw [hd_12_sq] at h2
      have h3 : d ≤ min 0.01 (0.04 / (c + 1)) ^ 2 :=
        hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h4 : min 0.01 (0.04 / (c + 1)) ^ 2 ≤ (0.04 / (c + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity [hc]) (min_le_right _ _) 2
      linarith only [h2, h3, h4]
    have hcd : c * d ^ ((1 : ℝ) / 2) ≤ 0.04 := by
      have h1 : c * (0.04 / (c + 1)) ≤ 0.04 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith only [hc])]; linarith only [hc]
      exact (mul_le_mul_of_nonneg_left hd_04 hc.le).trans h1
    have h_c1 : c1 * d ^ ((1 : ℝ) / 2) ≤ 0.04 := by
      have h04 : d ^ ((1 : ℝ) / 2) ≤ 0.04 :=
        hd_04.trans (div_le_self (by norm_num) (by linarith only [hc]))
      exact (mul_le_mul (min_le_left 1 (4 * c)) h04 hd_12_nn zero_le_one).trans_eq (one_mul _)
    have hc1_le_08 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 0.08 := by
      linarith only [h_c1, hcd]
    have hc1_4c : c1 ≤ 4 * c := min_le_right _ _
    have h6_1 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 6 * |σ0 - hatGamma0_1| := by
      have hs1 := hsig_diff hatGamma0_1 ha1
      have h5 : c1 + c ≤ (21 / 4 : ℝ) * c := by linarith only [hc1_4c, hc]
      calc c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2)
          = (c1 + c) * d ^ ((1 : ℝ) / 2) := by ring
        _ ≤ ((21 / 4 : ℝ) * c) * d ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h5 hd_12_nn
        _ = 6 * ((7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ 6 * |σ0 - hatGamma0_1| := mul_le_mul_of_nonneg_left hs1 (by norm_num)
    have h6_2 : c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2) ≤ 6 * |σ0 - hatGamma0_2| := by
      have hs2 := hsig_diff hatGamma0_2 ha2
      have h5 : c1 + c ≤ (21 / 4 : ℝ) * c := by linarith only [hc1_4c, hc]
      calc c1 * d ^ ((1 : ℝ) / 2) + c * d ^ ((1 : ℝ) / 2)
          = (c1 + c) * d ^ ((1 : ℝ) / 2) := by ring
        _ ≤ ((21 / 4 : ℝ) * c) * d ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h5 hd_12_nn
        _ = 6 * ((7 / 8 : ℝ) * c * d ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ 6 * |σ0 - hatGamma0_2| := mul_le_mul_of_nonneg_left hs2 (by norm_num)
    have hmin := (le_min hc1_le_08 (le_min h6_1 h6_2)).trans hphi_ge
    linarith only [hmin, (abs_le.mp hdL).1, hp, hCx2_d]
  have hcos_sub := two_sub_two_abs_cos_ge x hx_nn
  have hL_sq : c1 ^ 2 * d ≤ distPiNat x ^ 2 := by
    have hp := pow_le_pow_left₀ (mul_nonneg hc1_pos.le hd_12_nn) hL_ge 2
    rwa [mul_pow, hd_12_sq] at hp
  have hMg_d : M_glob * d ^ 2 < (2 / 5 : ℝ) * c1 ^ 2 * d := by
    have h1 : d ≤ c1 ^ 2 / (5 * M_glob + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity [hM_glob_pos])] at h1
    nlinarith only [h1, hd_pos, hM_glob_pos, hc1_pos]
  have htri : |(monodromyNormal L Γ0).trace| - |2 * Real.cos x| ≤ M_glob * d ^ 2 :=
    (abs_sub_abs_le_abs_sub _ _).trans htr_bd
  linarith only [htri, hcos_sub, hL_sq, hMg_d]

private lemma hatC0_near_hatGamma0_2 {s0 d : ℝ} (hs : |s0 - hatGamma0_2| ≤ 0.0005)
    (hd : d ∈ Set.Icc (0 : ℝ) 0.002) :
    0.105 ≤ hatC0 s0 d ∧ hatC0 s0 d ≤ 0.108 := by
  have hs2 := hatGamma0_2_bounds
  have hs_mem : s0 ∈ Set.Icc (0.338 : ℝ) 0.3391 := by
    rw [abs_le] at hs; constructor <;> linarith only [hs.1, hs.2, hs2.1, hs2.2]
  have hs_nn : 0 ≤ s0 := by linarith only [hs_mem.1]
  have hrad_bds : 1.183 < (1 - 2 * s0) * (3 + 2 * s0) ∧ (1 - 2 * s0) * (3 + 2 * s0) < 1.192 := by
    rw [show (1 - 2 * s0) * (3 + 2 * s0) = 3 - 4 * s0 - 4 * s0 ^ 2 by ring]
    constructor <;> nlinarith only [hs_mem.1, hs_mem.2]
  have hsq_lo : 1.087 < Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith only [hrad_bds.1])
  have hsq_hi : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) < 1.092 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith only [hrad_bds.2])
  have ha_neg := hatA0_neg hs_nn hd.1
  have hden_pos : 0 < 24 * (-hatA0 s0 d) := by linarith only [ha_neg, hs_nn]
  have hden_bds : 40.224 ≤ 24 * (-hatA0 s0 d) ∧ 24 * (-hatA0 s0 d) ≤ 40.32 := by
    rw [hatA0_def, U2_00_def]
    constructor <;> nlinarith only [hs_mem.1, hs_mem.2, hd.1, hd.2]
  have heq : hatC0 s0 d =
      (4 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) +
        U2_20 * (1 - 2 * s0) * (3 + 2 * s0)) / (24 * (-hatA0 s0 d)) := by
    rw [hatC0_eq_hatHCP1Star_div (hatA0_ne_zero hs_nn hd.1), hatHCP1Star_def, Real.cos_zero,
      show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
    field_simp [hatA0_ne_zero hs_nn hd.1]; ring
  rw [heq, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos, U2_10_def, U2_20_def]
  constructor <;> nlinarith only [hs_mem.1, hs_mem.2, hrad_bds.1, hrad_bds.2, hsq_lo, hsq_hi,
    hden_bds.1, hden_bds.2]

private lemma fixed_hatGamma0_2_trace_lt_two :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      |(monodromyNormal L (hatGamma0_2 * L)).trace| < 2 := by
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  obtain ⟨dN, hdN_pos, rN, hrN_pos, MN, hMN_pos, hdN_le, hNdet⟩ :=
    hatN1_det_near_resonance 2 (Or.inr rfl)
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  let d0 : ℝ := min (min dN 0.001) (min (0.05 / (Cx2 + 1)) (min (0.01 / (MN + 1))
    (0.1 / (MM * 60 + 100))))
  have hd0_pos : 0 < d0 := by positivity [hdN_pos, hCx2_pos, hMN_pos, hMM_pos]
  have hd0_max : d0 ≤ deltaMax := ((min_le_left _ _).trans (min_le_left _ _)).trans hdN_le
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, fun L hL hd_le ↦ ?_⟩
  set Γ0 := hatGamma0_2 * L; set d := delta L
  set s0 := hatGamma0_2; set σ0 := sigma0OfInit s0 d
  have hd_pos : 0 < d := delta_pos hL.1
  have hd_dN : d ∈ Set.Ioc 0 dN :=
    ⟨hd_pos, hd_le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hd_001 : d ≤ 0.001 := hd_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 0.49 :=
    ⟨by linarith only [hatGamma0_2_bounds.1], by linarith only [hatGamma0_2_bounds.2]⟩
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨mul_nonneg hs0_mem.1 hL.1.le, by nlinarith only [hs0_mem.2, hL.1]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_le.trans hd0_max⟩
    ⟨hs0_mem.1, by linarith only [hatGamma0_2_bounds.2]⟩
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) :=
    calHCP_circ_mem_of_hat hL.1 hEhat
  have hC0 := hatC0_near_hatGamma0_2 (s0 := s0) (d := d)
    (by rw [show s0 - hatGamma0_2 = 0 by dsimp [s0]; ring, abs_zero]; norm_num)
    ⟨hd_pos.le, by linarith only [hd_001]⟩
  have hσ0_34 : σ0 ∈ Set.Icc (0.3385 : ℝ) 0.3387 := by
    have h2_lo : (0.338516 : ℝ) < s0 := hatGamma0_2_bounds.1
    have h2_hi : s0 < (0.338517 : ℝ) := hatGamma0_2_bounds.2
    have hmul_nn : 0 ≤ d * hatC0 s0 d := mul_nonneg hd_pos.le (by linarith only [hC0.1])
    have hmul : d * hatC0 s0 d ≤ 0.001 * 0.108 :=
      mul_le_mul hd_001 hC0.2 (by linarith only [hC0.1]) (by norm_num)
    dsimp [σ0]; rw [sigma0OfInit_def]
    exact ⟨by linarith only [h2_lo, hmul_nn], by linarith only [h2_hi, hmul]⟩
  have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 :=
    ⟨by linarith only [hσ0_34.1], by linarith only [hσ0_34.2]⟩
  have hm_neg : hatMcal σ0 d < 0 :=
    (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_le.trans hd0_max⟩).2.2
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  have hT_pos := hatPeriodOfEnergy_pos ⟨hd_pos.le, hd_le.trans hd0_max⟩ hEhat
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hp_bd := hPhase s0 hs0_mem d ⟨hd_pos.le, hd_le.trans hd0_max⟩ hEhat hσ0_11
  have hphi_sub : phi0Circ σ0 - 2 * Real.pi =
      (Real.pi / 2) * ((20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18) *
        (d * hatC0 s0 d)) / ((1 + 2 * σ0) * (1 + 2 * hatGamma0_2)) := by
    conv_lhs => rw [← phi0Circ_eq_pi_two]
    rw [phi0Circ_sub_eq (by linarith only [hσ0_34.1]) (by linarith only [hatGamma0_2_bounds.1])]
    dsimp [σ0]; rw [sigma0OfInit_def,
      show s0 + d * hatC0 s0 d - hatGamma0_2 = d * hatC0 s0 d by dsimp [s0]; ring]
  have hslope_bds : 19.5 ≤ (Real.pi / 2) * (20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18) /
        ((1 + 2 * σ0) * (1 + 2 * hatGamma0_2)) ∧
      (Real.pi / 2) * (20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18) /
        ((1 + 2 * σ0) * (1 + 2 * hatGamma0_2)) ≤ 21 := by
    have hn_lo : 36.12 ≤ 20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18 := by
      nlinarith only [hσ0_34.1, hatGamma0_2_bounds.1]
    have hn_hi : 20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18 ≤ 36.135 := by
      nlinarith only [hσ0_34.1, hσ0_34.2, hatGamma0_2_bounds.1, hatGamma0_2_bounds.2]
    have hd_lo : 2.812 ≤ (1 + 2 * σ0) * (1 + 2 * hatGamma0_2) := by
      nlinarith only [hσ0_34.1, hatGamma0_2_bounds.1]
    have hd_hi : (1 + 2 * σ0) * (1 + 2 * hatGamma0_2) ≤ 2.814 := by
      nlinarith only [hσ0_34.1, hσ0_34.2, hatGamma0_2_bounds.1, hatGamma0_2_bounds.2]
    have hpi1 := Real.pi_gt_d4; have hpi2 := Real.pi_lt_d4
    constructor
    · rw [le_div_iff₀ (by linarith only [hd_lo])]
      nlinarith only [hn_lo, hd_lo, hd_hi, hpi1]
    · rw [div_le_iff₀ (by linarith only [hd_lo])]
      nlinarith only [hn_hi, hn_lo, hd_lo, hpi2]
  have hx_2pi : 1.99 * d ≤ x - 2 * Real.pi ∧ x - 2 * Real.pi ≤ 2.32 * d := by
    have hCx2_d : Cx2 * d ≤ 0.05 := by
      have h1 : d ≤ 0.05 / (Cx2 + 1) :=
        hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by linarith only [hCx2_pos])] at h1; nlinarith only [h1, hd_pos]
    have hphi_bds : 2.04 * d ≤ phi0Circ σ0 - 2 * Real.pi ∧
        phi0Circ σ0 - 2 * Real.pi ≤ 2.27 * d := by
      rw [hphi_sub, show (Real.pi / 2) *
          ((20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18) * (d * hatC0 s0 d)) /
          ((1 + 2 * σ0) * (1 + 2 * hatGamma0_2)) =
        ((Real.pi / 2) * (20 * (σ0 + hatGamma0_2) + 40 * σ0 * hatGamma0_2 + 18) /
          ((1 + 2 * σ0) * (1 + 2 * hatGamma0_2))) * (d * hatC0 s0 d) by ring]
      constructor
      · have hdc1 : 0.105 * d ≤ d * hatC0 s0 d := by nlinarith only [hC0.1, hd_pos]
        nlinarith only [hslope_bds.1, hdc1, hd_pos]
      · have hdc2 : d * hatC0 s0 d ≤ 0.108 * d := by nlinarith only [hC0.2, hd_pos]
        have hdc_nn : 0 ≤ d * hatC0 s0 d := mul_nonneg hd_pos.le (by linarith only [hC0.1])
        nlinarith only [hslope_bds.2, hdc2, hdc_nn, hd_pos]
    have hp_abs := abs_le.mp hp_bd
    have hCx2_2 : Cx2 * d ^ 2 ≤ 0.05 * d := by nlinarith only [hCx2_d, hd_pos]
    exact ⟨by linarith only [hp_abs.1, hphi_bds.1, hCx2_2],
      by linarith only [hp_abs.2, hphi_bds.2, hCx2_2]⟩
  have hdist_ge : 1.99 * d ≤ distPiNat x := by
    have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
    have hfl := distPiNat_eq_min_floor hx_nn
    have hpi1 := Real.pi_gt_three
    have hk2 : ⌊x / Real.pi⌋₊ = 2 := (Nat.floor_eq_iff (div_nonneg hx_nn Real.pi_pos.le)).mpr
      ⟨(le_div_iff₀ Real.pi_pos).mpr (by norm_num; linarith only [hx_2pi.1, hd_pos]),
       (div_lt_iff₀ Real.pi_pos).mpr (by norm_num; nlinarith only [hx_2pi.2, hd_001, hpi1])⟩
    rw [hk2] at hfl; norm_num at hfl; rw [hfl]
    exact le_min (by linarith only [hx_2pi.1]) (by nlinarith only [hx_2pi.2, hd_001, hpi1])
  have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
    ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
  have hcos_ub : |2 * Real.cos x| ≤ 2 - 1.58 * d ^ 2 := by
    have h2 := two_sub_two_abs_cos_ge x (mul_nonneg hT_pos.le (norm_nonneg _))
    have hsq : (1.99 * d) ^ 2 ≤ distPiNat x ^ 2 :=
      pow_le_pow_left₀ (by positivity [hd_pos]) hdist_ge 2
    nlinarith only [h2, hsq, sq_nonneg d]
  have hN_det := (hNdet d hd_dN s0
    (by dsimp [s0]; rw [sub_self, abs_zero]; exact hrN_pos.le)).2.2.2
  simp only [Nat.reduceEqDiff, ↓reduceIte, sub_self, abs_zero, zero_add] at hN_det
  have hMN_d : MN * d ≤ 0.01 := by
    have h1 : d ≤ 0.01 / (MN + 1) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by linarith only [hMN_pos])] at h1; nlinarith only [h1, hd_pos]
  have hdet_abs : |(hatN1 s0 d hatT).det| ≤ 0.11 := by
    rw [hatN1Limit_det_two] at hN_det
    have hb := hatN1ResCoeff2_sq_bounds
    have ha := abs_le.mp hN_det
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hMN_d]
  have hoff_le : offDiagScale σ0 d hatT ≤ 47 * d := by
    refine (offDiagScale_11_40_le ⟨by linarith only [hσ0_34.1], by linarith only [hσ0_34.2]⟩
      ⟨hd_pos.le, hd_le.trans hd0_max⟩ 2).trans ?_
    have hx' : |hatT * ‖hatLambdaAV σ0 d‖ - ((2 : ℕ) : ℝ) * Real.pi| ≤ 2.32 * d := by
      have hsub : x - ((2 : ℕ) : ℝ) * Real.pi = x - 2 * Real.pi := by norm_num
      change |x - ((2 : ℕ) : ℝ) * Real.pi| ≤ 2.32 * d
      rw [hsub, abs_of_nonneg (by linarith only [hx_2pi.1, hd_pos])]; exact hx_2pi.2
    exact (mul_le_mul_of_nonneg_left hx' (by norm_num)).trans (by nlinarith only [hd_pos])
  have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0, s0]; field_simp [hL.1.ne']
  have hm_bd := hMaster L hL Γ0 hΓ0_mem hE_mem; dsimp only at hm_bd; rw [hdiv_eq] at hm_bd
  change |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace -
      -(1 / 2) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det| ≤
    MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) at hm_bd
  have hMM_d : MM * (47 * d * d ^ 2 + d ^ 3) ≤ 0.1 * d ^ 2 := by
    have h1 : d ≤ 0.1 / (MM * 60 + 100) :=
      hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by linarith only [hMM_pos])] at h1
    nlinarith only [h1, sq_nonneg d, hd_pos, hMM_pos]
  have hm_err : MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) ≤ 0.1 * d ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hoff_le (sq_nonneg d)) le_rfl)
      hMM_pos.le).trans hMM_d
  have hshift_abs : |-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det| ≤
      0.11 * d ^ 2 := by
    have htr0 : |(hatPsi0 σ0 d hatT).trace| ≤ 2 := by
      rw [hτ0_eq, abs_mul, abs_of_pos (by norm_num)]; linarith only [Real.abs_cos_le_one x]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_sq]
    have hp1 : (1 / 2 : ℝ) * |(hatPsi0 σ0 d hatT).trace| * d ^ 2 ≤ d ^ 2 := by
      nlinarith only [htr0, sq_nonneg d]
    have hp2 := mul_le_mul hp1 hdet_abs (abs_nonneg _) (by positivity)
    linarith only [hp2]
  have htr_diff : |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤ 0.21 * d ^ 2 := by
    have h1 := (abs_add_le _ _).trans (add_le_add (hm_bd.trans hm_err) hshift_abs)
    rw [sub_add_cancel] at h1
    linarith only [h1]
  rw [hτ0_eq] at htr_diff
  have htri : |(monodromyNormal L Γ0).trace| ≤ |2 * Real.cos x| + 0.21 * d ^ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (monodromyNormal L Γ0).trace (hatPsi0 σ0 d hatT).trace
    rw [hτ0_eq] at h1
    linarith only [h1, htr_diff]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  exact lt_of_le_of_lt htri (by linarith only [hcos_ub, hd2_pos])

/-! ### Section 3: Section 3.2 Stability Corollary and Counterexample (`Averaged.tex` L1130–1138)
-/

private lemma gamma0_mem_49_of_energy {L s0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : calHCP L 0 (s0 * L) 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    s0 * L ∈ Set.Icc 0 (0.49 * L) := by
  have hd := delta_pos_and_le_deltaMax hL
  have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hL.1
  rw [mul_comm L s0] at h1
  change calHCP L 0 (s0 * L) 0 0 = rho0 / (16 * L ^ 6) * hatHCPCirc s0 0 (delta L) at h1
  have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity [rho0_pos, hL.1]
  have hlo := mul_le_mul_of_nonneg_left hE.1 hk
  have hhi := mul_le_mul_of_nonneg_left hE.2 hk
  rw [h1] at hlo hhi
  rw [EMin_eq hL.1] at hlo
  rw [EMax_eq hL.1] at hhi
  have ha : (16 * L ^ 6 / rho0) * (rho0 / (16 * L ^ 6) * hatHCPCirc s0 0 (delta L)) =
      hatHCPCirc s0 0 (delta L) := by field_simp [rho0_pos.ne', hL.1.ne']
  have hb : (16 * L ^ 6 / rho0) * (rho0 / (16 * L ^ 6) * hatEMin (delta L)) =
      hatEMin (delta L) := by field_simp [rho0_pos.ne', hL.1.ne']
  have hc : (16 * L ^ 6 / rho0) * (rho0 / (16 * L ^ 6) * hatEMax (delta L)) =
      hatEMax (delta L) := by field_simp [rho0_pos.ne', hL.1.ne']
  rw [ha, hb] at hlo; rw [ha, hc] at hhi
  have hs49 := (hatGamma0_mem_Icc_49_of_hatE_mem ⟨hd.1.le, hd.2⟩ hs0 ⟨hlo, hhi⟩).1
  exact ⟨mul_nonneg hs49.1 hL.1.le, by nlinarith only [hs49.2, hL.1]⟩

/-- Repaired Section 3.2 Stability Corollary (`Averaged.tex` L1130–1138):
1. For any fixed `s_0 \in (0, 1/2)` with `s_0 \neq \hat{\Gamma}_0^{(1)}`, for sufficiently small
   `\delta(L) \le \delta_0`, energy-admissible circular periodic orbits with `\Gamma_0 = s_0 L` are
   of saddle type when `s_0 \in (\hat{\Gamma}_-(\delta), \hat{\Gamma}_+(\delta))` and of elliptic
   type when `s_0 \notin [\hat{\Gamma}_-(\delta), \hat{\Gamma}_+(\delta)]`.
2. Uniformly for every `c > 0`, there exists `\delta_0 > 0` such that circular periodic orbits are
   of saddle type at `s_0 = m/2`, and of elliptic type for all `s_0 \in (0, m/4]` and all
   energy-admissible `s_0 \in [m, 1/2)` avoiding `c\delta^{1/2}`-neighborhoods of
   `\hat{\Gamma}_0^{(1,2)}`. -/
theorem cor_periodic_stability_repaired :
    (∀ s0 ∈ Set.Ioo (0 : ℝ) (1 / 2), s0 ≠ hatGamma0_1 →
      ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
        let Γ0 := s0 * L
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
        (s0 ∈ Set.Ioo (hatGammaMinus (delta L)) (hatGammaPlus (delta L)) →
          IsSaddlePeriodicOrbit L Γ0) ∧
        (s0 ∉ Set.Icc (hatGammaMinus (delta L)) (hatGammaPlus (delta L)) →
          IsEllipticPeriodicOrbit L Γ0)) ∧
    (∀ c > 0, ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      (IsSaddlePeriodicOrbit L ((mResonance / 2) * L)) ∧
      (∀ s0 ∈ Set.Ioc (0 : ℝ) (mResonance / 4),
        IsEllipticPeriodicOrbit L (s0 * L)) ∧
      (∀ s0 ∈ Set.Ico mResonance (1 / 2 : ℝ),
        calHCP L 0 (s0 * L) 0 0 ∈ Set.Icc (EMin L) (EMax L) →
        c * (delta L) ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_1| →
        c * (delta L) ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_2| →
        IsEllipticPeriodicOrbit L (s0 * L))) := by
  constructor
  · intro s0 hs0 hne1
    by_cases hm_eq : s0 = mResonance / 2
    · subst hm_eq
      obtain ⟨d0, hd0, hP⟩ := parabolic_m_half_trace_gt_two
      refine ⟨d0, hd0, fun L hL hd_le hE ↦ ?_⟩
      obtain ⟨_, _, hgm, hgp, htr⟩ := hP L hL hd_le
      refine ⟨fun _ ↦ saddle_of_two_lt_abs_trace hL hE (lt_of_lt_of_le htr (le_abs_self _)),
        fun hnot ↦ absurd ⟨hgm.le, hgp.le⟩ hnot⟩
    · obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
      obtain ⟨MT, hMT_pos, hPer⟩ := hatPeriodOfEnergy_first_order
      obtain ⟨Cq, hCq_pos, hQuad⟩ := hatGamma_quadratic_error
      obtain ⟨d_mid, hd_mid_mem, hMid⟩ := mid_outside_res_elliptic (c := 1) zero_lt_one
      obtain ⟨d_g2, hd_g2_mem, hG2⟩ := fixed_hatGamma0_2_trace_lt_two
      have ha0_pos : 0 < |aCirc s0| := abs_pos.mpr fun ha0 ↦ hm_eq <| by
        have hid : aCirc s0 = -(16 + 20 * (s0 + mResonance / 2)) * (s0 - mResonance / 2) := by
          rw [← sub_zero (aCirc s0), ← aCirc_mResonance_half, aCirc_def, aCirc_def]; ring
        have hsum_pos : 16 + 20 * (s0 + mResonance / 2) ≠ 0 := by
          linarith only [hs0.1, mResonance_pos]
        rw [hid, mul_eq_zero, neg_eq_zero] at ha0
        rcases ha0 with h1 | h2
        · exact absurd h1 hsum_pos
        · exact sub_eq_zero.mp h2
      have hd_gap_pos : 0 < |s0 - mResonance / 2| := abs_pos.mpr (sub_ne_zero.mpr hm_eq)
      let d_nz : ℝ := min deltaMax (min 0.001
        (min (|s0 - mResonance / 2| / (2 * (C0True + Cq + 1)))
          (min (|aCirc s0| / 200) (min (0.3 / (MT + 1)) (min (0.01 / (M_glob + 1))
            (min (|aCirc s0| ^ 2 / (2000 * M_glob + 1)) (min d_mid d_g2)))))))
      have hd_nz_pos : 0 < d_nz := by
        dsimp [d_nz]; positivity [deltaMax_pos, hd_gap_pos, C0True_bounds.1, hCq_pos, ha0_pos,
          hMT_pos, hM_glob_pos, hd_mid_mem.1, hd_g2_mem.1]
      let d0 : ℝ := min d_nz (min ((s0 - hatGamma0_1) ^ 2 / 4)
        (if s0 = hatGamma0_2 then 1 else (s0 - hatGamma0_2) ^ 2 / 4))
      have hd0_pos : 0 < d0 := by
        have h1 : 0 < (s0 - hatGamma0_1) ^ 2 / 4 := by positivity [sub_ne_zero.mpr hne1]
        have h2 : 0 < (if s0 = hatGamma0_2 then (1 : ℝ) else (s0 - hatGamma0_2) ^ 2 / 4) := by
          split_ifs with h
          · norm_num
          · positivity [sub_ne_zero.mpr h]
        positivity [hd_nz_pos]
      have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨d0, ⟨hd0_pos, hd0_max⟩, fun L hL hd_le hE ↦ ?_⟩
      set Γ0 : ℝ := s0 * L
      change calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) at hE
      set d := delta L
      have hd_pos : 0 < d := delta_pos hL.1
      have hd_max : d ≤ deltaMax := hd_le.trans hd0_max
      have hd_nz_le : d ≤ d_nz := hd_le.trans (min_le_left _ _)
      have hd_001 : d ≤ 0.001 := hd_nz_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hnot_in : s0 ∉ Set.Icc (hatGammaMinus d) (hatGammaPlus d) := fun hmem ↦ by
        have hq := hQuad d ⟨hd_pos.le, hd_max⟩
        have hm1 : hatGammaMinus d ≥ mResonance / 2 - C0True * d - Cq * d ^ 2 := by
          linarith only [(abs_le.mp hq.2).1]
        have hp1 : hatGammaPlus d ≤ mResonance / 2 + C0True * d + Cq * d ^ 2 := by
          linarith only [(abs_le.mp hq.1).2]
        have hdist : |s0 - mResonance / 2| ≤ C0True * d + Cq * d ^ 2 := by
          rw [abs_le]; constructor <;> linarith only [hmem.1, hmem.2, hm1, hp1]
        have hcq_d : Cq * d ^ 2 ≤ Cq * d := by
          have hd2 : d ^ 2 ≤ d := by nlinarith only [hd_pos, hd_001]
          nlinarith only [hd2, hCq_pos]
        have hbound : (C0True + Cq + 1) * d ≤ |s0 - mResonance / 2| / 2 := by
          have h1 : d ≤ |s0 - mResonance / 2| / (2 * (C0True + Cq + 1)) :=
            hd_nz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          rw [le_div_iff₀ (by linarith only [C0True_bounds.1, hCq_pos])] at h1
          linarith only [h1]
        linarith only [hdist, hcq_d, hbound, hd_gap_pos, hd_pos]
      refine ⟨fun hIoo ↦ absurd ⟨hIoo.1.le, hIoo.2.le⟩ hnot_in, fun _ ↦ ?_⟩
      have hΓ0_49 : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
        gamma0_mem_49_of_energy hL ⟨hs0.1.le, hs0.2.le⟩ hE
      refine elliptic_of_abs_trace_lt_two hL hE ?_
      have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL.1.ne']
      by_cases hs12 : 0.12 ≤ s0
      · by_cases heq2 : s0 = hatGamma0_2
        · subst heq2
          exact hG2 L hL (hd_nz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))
        · have hd_mid_le : d ≤ d_mid := hd_nz_le.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans (min_le_left _ _))))))))
          have ha1 : 1 * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_1| := by
            have h1 : d ≤ (s0 - hatGamma0_1) ^ 2 / 4 := hd_le.trans ((min_le_right _ _).trans
              (min_le_left _ _))
            have h12 := Real.sqrt_le_sqrt
              (by linarith only [h1, sq_nonneg (s0 - hatGamma0_1)] : d ≤ (s0 - hatGamma0_1) ^ 2)
            rw [Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs] at h12; linarith only [h12]
          have ha2 : 1 * d ^ ((1 : ℝ) / 2) ≤ |s0 - hatGamma0_2| := by
            have h1 : d ≤ (s0 - hatGamma0_2) ^ 2 / 4 := by
              have hif := hd_le.trans ((min_le_right _ _).trans (min_le_right _ _))
              simpa [heq2] using hif
            have h12 := Real.sqrt_le_sqrt
              (by linarith only [h1, sq_nonneg (s0 - hatGamma0_2)] : d ≤ (s0 - hatGamma0_2) ^ 2)
            rw [Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs] at h12; linarith only [h12]
          exact hMid L hL Γ0 hΓ0_49 hE hd_mid_le (by linarith only [hdiv_eq, hs12])
            (by rw [hdiv_eq]; exact ha1) (by rw [hdiv_eq]; exact ha2)
      · push Not at hs12
        obtain ⟨_, hs49, hEhat, hσ0, hT_pos_raw, _, _⟩ := monodromy_setup hL hΓ0_49 hE
        rw [hdiv_eq] at hs49 hEhat
        have hT_pos : 0 < hatPeriodOfEnergy d (hatHCPCirc s0 0 d) := by
          rw [← hdiv_eq]; exact hT_pos_raw
        set σ0 := sigma0OfInit s0 d
        have hσ0' : σ0 ∈ Set.Icc (0 : ℝ) 0.495 := by
          dsimp [σ0]; rw [← hdiv_eq]; exact hσ0
        have hC0 := hatC_bounds hs49 ⟨hd_pos.le, hd_max⟩
        have hσ_def : σ0 = s0 + d * hatC0 s0 d := by dsimp [σ0]; rw [sigma0OfInit_def]
        have hσ_125 : σ0 ≤ 0.125 := by
          rw [hσ_def]; nlinarith only [hs12, hC0.2.1, hd_001, hd_pos]
        have ha_diff : |aCirc σ0 - aCirc s0| ≤ 10 * d := by
          have hid : aCirc σ0 - aCirc s0 = -(16 + 20 * (σ0 + s0)) * (σ0 - s0) := by
            rw [aCirc_def, aCirc_def]; ring
          have h1 : |16 + 20 * (σ0 + s0)| ≤ 25 := by
            rw [abs_of_nonneg (by linarith only [hσ0'.1, hs0.1])]; linarith only [hσ_125, hs12]
          have h2 : |σ0 - s0| ≤ 0.25 * d := by
            rw [hσ_def, add_sub_cancel_left, abs_mul, abs_of_pos hd_pos, abs_of_nonneg hC0.1]
            nlinarith only [hC0.2.1, hd_pos]
          rw [hid, abs_mul, abs_neg]
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by nlinarith only [hd_pos])
        have hd_a0 : d ≤ |aCirc s0| / 200 :=
          hd_nz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        have haσ_lo : |aCirc s0| / 2 ≤ |aCirc σ0| := by
          have h1 := abs_sub_abs_le_abs_sub (aCirc s0) (aCirc σ0)
          rw [abs_sub_comm] at h1; linarith only [h1, ha_diff, hd_a0, ha0_pos]
        have hrem_bd : |(5 * U2_10 / 3) * d * bCirc σ0| ≤ |aCirc s0| / 4 := by
          have hb := bCirc_abs_le (σ := σ0) hσ0'
          rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity), abs_of_pos hd_pos,
            U2_10_def]
          nlinarith only [hb, hd_pos, hd_a0]
        have huf : 1 ≤ 1 + (U2_00 / 2) * d := by rw [U2_00_def]; nlinarith only [hd_pos]
        have had_lo (sgn : ℝ) (hsgn : |sgn| = 1) : |aCirc s0| / 4 ≤ |aDelta sgn σ0 d| := by
          rw [aDelta_def]
          have h1 : |aCirc s0| / 2 ≤ |aCirc σ0 * (1 + (U2_00 / 2) * d)| := by
            rw [abs_mul, abs_of_pos (by linarith only [huf] : 0 < 1 + (U2_00 / 2) * d)]
            nlinarith only [haσ_lo, huf, abs_nonneg (aCirc σ0), ha0_pos]
          have h2 : |sgn * (5 * U2_10 / 3) * d * bCirc σ0| ≤ |aCirc s0| / 4 := by
            rw [show sgn * (5 * U2_10 / 3) * d * bCirc σ0 =
                sgn * ((5 * U2_10 / 3) * d * bCirc σ0) by ring, abs_mul, hsgn, one_mul]
            exact hrem_bd
          have htri := abs_sub_abs_le_abs_sub (aCirc σ0 * (1 + (U2_00 / 2) * d))
            (-(sgn * (5 * U2_10 / 3) * d * bCirc σ0))
          rw [abs_neg, sub_neg_eq_add] at htri
          linarith only [htri, h1, h2]
        have hm_lo : |aCirc s0| ^ 2 / 256 ≤ |hatMcal σ0 d| := by
          rw [hatMcal_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
          have hp := had_lo 1 (by norm_num); rw [aDelta_one] at hp
          have hm := had_lo (-1) (by norm_num); rw [aDelta_neg_one] at hm
          have hm2 := mul_le_mul hp hm (by positivity) (by positivity)
          linarith only [hm2]
        have hlam_lo : |aCirc s0| / 16 ≤ ‖hatLambdaAV σ0 d‖ := by
          rw [norm_hatLambdaAV_eq]
          exact Real.le_sqrt_of_sq_le (by linarith only [hm_lo] : (|aCirc s0| / 16) ^ 2 ≤ _)
        set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
        have hT_bds := hatPeriodOfEnergy_bounds ⟨hd_pos.le, hd_max⟩ hEhat
        have hT_lo : 2.3 ≤ hatT := by
          have hpi := Real.pi_gt_d4
          have h23 : (2.3 : ℝ) ≤ 2 * Real.pi / 2.7 :=
            (le_div_iff₀ (by norm_num)).mpr (by linarith only [hpi])
          exact h23.trans hT_bds.1
        have hx_lo : |aCirc s0| / 7 ≤ hatT * ‖hatLambdaAV σ0 d‖ := by
          nlinarith only [hT_lo, hlam_lo, ha0_pos]
        have hMT_d : MT * d ≤ 0.3 := by
          have h1 : d ≤ 0.3 / (MT + 1) :=
            hd_nz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          rw [le_div_iff₀ (by linarith only [hMT_pos])] at h1; nlinarith only [h1, hd_pos]
        have hT_hi : hatT ≤ 6.6 := by
          have h1 := hPer d s0 ⟨hd_pos.le, hd_max⟩ ⟨hs49.1, by linarith only [hs49.2]⟩ hEhat
          have h2 : 2 * Real.pi / (1 + 2 * s0) ≤ 2 * Real.pi :=
            div_le_self (by positivity [Real.pi_pos]) (by linarith only [hs49.1])
          linarith only [(abs_le.mp h1).2, h2, hMT_d, Real.pi_lt_d2]
        rcases le_or_gt 0 (hatMcal σ0 d) with hm_pos | hm_neg
        · exfalso
          have hsgn_same : 0 < aDeltaPlus σ0 d * aDeltaMinus σ0 d := by
            have hne : aCirc σ0 ≠ 0 := abs_pos.mp (by linarith only [haσ_lo, ha0_pos])
            rcases lt_or_gt_of_ne hne with hn | hp
            · have ha1 : aCirc σ0 * (1 + (U2_00 / 2) * d) ≤ -(|aCirc s0| / 2) := by
                rw [abs_of_neg hn] at haσ_lo
                nlinarith only [haσ_lo, huf, hn, ha0_pos]
              have hp1 : aDeltaPlus σ0 d < 0 := by
                rw [aDeltaPlus_def]; linarith only [ha1, (abs_le.mp hrem_bd).2, ha0_pos]
              have hm1' : aDeltaMinus σ0 d < 0 := by
                rw [aDeltaMinus_def]; linarith only [ha1, (abs_le.mp hrem_bd).1, ha0_pos]
              exact mul_pos_of_neg_of_neg hp1 hm1'
            · have ha1 : |aCirc s0| / 2 ≤ aCirc σ0 * (1 + (U2_00 / 2) * d) := by
                rw [abs_of_pos hp] at haσ_lo
                nlinarith only [haσ_lo, huf, hp, ha0_pos]
              have hp1 : 0 < aDeltaPlus σ0 d := by
                rw [aDeltaPlus_def]; linarith only [ha1, (abs_le.mp hrem_bd).1, ha0_pos]
              have hm1' : 0 < aDeltaMinus σ0 d := by
                rw [aDeltaMinus_def]; linarith only [ha1, (abs_le.mp hrem_bd).2, ha0_pos]
              exact mul_pos hp1 hm1'
          rw [hatMcal_def] at hm_pos; linarith only [hm_pos, hsgn_same]
        · have hx_hi : hatT * ‖hatLambdaAV σ0 d‖ ≤ 2.2 := by
            by_cases hs11 : s0 ≤ 0.11
            · have hσ_12 : σ0 ≤ 0.12 := by
                rw [hσ_def]; nlinarith only [hs11, hC0.2.1, hd_001, hd_pos]
              have hnz := hatLambdaAV_near_zero_bds ⟨hσ0'.1, hσ_12⟩ ⟨hd_pos.le, hd_max⟩
              have hl : ‖hatLambdaAV σ0 d‖ ≤ 0.33 := hnz.2 hm_neg
              nlinarith only [hT_hi, hl, Real.pi_pos, hT_bds.1, norm_nonneg (hatLambdaAV σ0 d)]
            · push Not at hs11
              have h1 := hPer d s0 ⟨hd_pos.le, hd_max⟩ ⟨hs49.1, by linarith only [hs49.2]⟩ hEhat
              have h2 : 2 * Real.pi / (1 + 2 * s0) ≤ 5.2 := by
                have hpi := Real.pi_lt_d4
                rw [div_le_iff₀ (by linarith only [hs49.1])]; nlinarith only [hpi, hs11]
              have hT_11 : hatT ≤ 5.5 := by linarith only [(abs_le.mp h1).2, h2, hMT_d]
              have hnz11 : ‖hatLambdaAV σ0 d‖ ≤ 0.4 := by
                have ha_bd : |aCirc σ0| ≤ 1.4 := by
                  rw [aCirc_def, abs_le]; constructor <;> nlinarith only [hσ0'.1, hσ_125]
                have hb_bd := bCirc_abs_le (σ := σ0) hσ0'
                have hrem1 : |(5 * U2_10 / 3) * d * bCirc σ0| ≤ 0.01 := by
                  rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity),
                    abs_of_pos hd_pos, U2_10_def]
                  nlinarith only [hb_bd, hd_pos, hd_001]
                have had_hi (sgn : ℝ) (hsgn : |sgn| = 1) : |aDelta sgn σ0 d| ≤ 1.5 := by
                  rw [aDelta_def]
                  have huf1 : |1 + (U2_00 / 2) * d| ≤ 1.01 := by
                    rw [abs_of_nonneg (by linarith only [huf]), U2_00_def]; nlinarith only [hd_001]
                  have htri := abs_add_le (aCirc σ0 * (1 + (U2_00 / 2) * d))
                    (sgn * (5 * U2_10 / 3) * d * bCirc σ0)
                  have hmul : |aCirc σ0 * (1 + (U2_00 / 2) * d)| ≤ 1.4 * 1.01 := by
                    rw [abs_mul]; exact mul_le_mul ha_bd huf1 (abs_nonneg _) (by norm_num)
                  have hrem2 : |sgn * (5 * U2_10 / 3) * d * bCirc σ0| ≤ 0.01 := by
                    rw [show sgn * (5 * U2_10 / 3) * d * bCirc σ0 =
                        sgn * ((5 * U2_10 / 3) * d * bCirc σ0) by ring, abs_mul, hsgn, one_mul]
                    exact hrem1
                  linarith only [htri, hmul, hrem2]
                have hm_abs : |hatMcal σ0 d| ≤ 0.16 := by
                  rw [hatMcal_def, abs_mul, abs_mul, abs_neg,
                    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
                  have hp := had_hi 1 (by norm_num); rw [aDelta_one] at hp
                  have hm := had_hi (-1) (by norm_num); rw [aDelta_neg_one] at hm
                  nlinarith only [hp, hm, abs_nonneg (aDeltaPlus σ0 d),
                    abs_nonneg (aDeltaMinus σ0 d)]
                rw [norm_hatLambdaAV_eq]
                exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hm_abs])
              nlinarith only [hT_11, hnz11, Real.pi_pos, hT_bds.1, norm_nonneg (hatLambdaAV σ0 d)]
          have hx_nn : 0 ≤ hatT * ‖hatLambdaAV σ0 d‖ := mul_nonneg hT_pos.le (norm_nonneg _)
          have hL_ge : min (|aCirc s0| / 7) 0.9 ≤ distPiNat (hatT * ‖hatLambdaAV σ0 d‖) := by
            have hfl := distPiNat_eq_min_floor hx_nn
            have hk0 : ⌊(hatT * ‖hatLambdaAV σ0 d‖) / Real.pi⌋₊ = 0 :=
              Nat.floor_eq_zero.mpr (div_lt_one Real.pi_pos |>.mpr
                (by linarith only [hx_hi, Real.pi_gt_d2]))
            simp only [hk0, Nat.cast_zero, zero_mul, sub_zero, zero_add,
              Nat.cast_one, one_mul] at hfl
            rw [hfl]
            exact le_min (le_trans (min_le_left _ _) hx_lo)
              (le_trans (min_le_right _ _) (by linarith only [hx_hi, Real.pi_gt_d2]))
          have hcos_bd := two_sub_two_abs_cos_ge (hatT * ‖hatLambdaAV σ0 d‖) hx_nn
          have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos (hatT * ‖hatLambdaAV σ0 d‖) :=
            ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
          have htr_diff := hGlob L hL Γ0 hΓ0_49 hE; dsimp only at htr_diff
          rw [hdiv_eq] at htr_diff
          change |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤
            M_glob * d ^ 2 at htr_diff
          rw [hτ0_eq] at htr_diff
          have hmin_pos : 0 < min (|aCirc s0| / 7) 0.9 := lt_min (by positivity) (by norm_num)
          have hmin_sq : (min (|aCirc s0| / 7) 0.9) ^ 2 ≤
              distPiNat (hatT * ‖hatLambdaAV σ0 d‖) ^ 2 :=
            pow_le_pow_left₀ hmin_pos.le hL_ge 2
          have hgap_sq : (2 / 5 : ℝ) * (min (|aCirc s0| / 7) 0.9) ^ 2 ≤
              2 - |2 * Real.cos (hatT * ‖hatLambdaAV σ0 d‖)| := by linarith only [hcos_bd, hmin_sq]
          have hM_lt : M_glob * d ^ 2 < (2 / 5 : ℝ) * (min (|aCirc s0| / 7) 0.9) ^ 2 := by
            have ha_le1 : |aCirc s0| ≤ 3 := by
              rw [aCirc_def, abs_le]; constructor <;> nlinarith only [hs0.1, hs12]
            have hmin_eq : min (|aCirc s0| / 7) 0.9 = |aCirc s0| / 7 :=
              min_eq_left (by linarith only [ha_le1])
            rw [hmin_eq]
            have h1 : d ≤ |aCirc s0| ^ 2 / (2000 * M_glob + 1) :=
              hd_nz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                  ((min_le_right _ _).trans (min_le_left _ _)))))))
            rw [le_div_iff₀ (by linarith only [hM_glob_pos])] at h1
            nlinarith only [h1, hd_001, hd_pos, hM_glob_pos, sq_pos_of_pos ha0_pos]
          have htri := abs_sub_abs_le_abs_sub (monodromyNormal L Γ0).trace
            (2 * Real.cos (hatT * ‖hatLambdaAV σ0 d‖))
          linarith only [htri, htr_diff, hgap_sq, hM_lt]
  · intro c hc
    obtain ⟨d1, hd1, hPar⟩ := parabolic_m_half_trace_gt_two
    obtain ⟨d2, hd2, hNZ⟩ := near_zero_left_right_elliptic
    obtain ⟨d3, hd3, hMid⟩ := mid_outside_res_elliptic hc
    let d0 : ℝ := min d1 (min d2 d3)
    have hd0_pos : 0 < d0 := lt_min hd1.1 (lt_min hd2.1 hd3.1)
    have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hd1.2
    refine ⟨d0, ⟨hd0_pos, hd0_max⟩, fun L hL hd_le ↦ ?_⟩
    refine ⟨?_, fun s0 hs0 ↦ ?_, fun s0 hs0 hE ha1 ha2 ↦ ?_⟩
    · have hP := hPar L hL (hd_le.trans (min_le_left _ _))
      exact saddle_of_two_lt_abs_trace hL hP.2.1
        (lt_of_lt_of_le hP.2.2.2.2 (le_abs_self _))
    · have htr := hNZ L hL s0 (Or.inl hs0)
        (hd_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hd_pos := delta_pos hL.1; have hd_max := hd_le.trans hd0_max
      have hs40 : s0 ∈ Set.Icc (0 : ℝ) 0.40 :=
        ⟨hs0.1.le, hs0.2.trans (by linarith only [mResonance_bounds.2])⟩
      have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_max⟩ hs40
      have hE_mem : calHCP L 0 (s0 * L) 0 0 ∈ Set.Icc (EMin L) (EMax L) :=
        calHCP_circ_mem_of_hat hL.1 hEhat
      exact elliptic_of_abs_trace_lt_two hL hE_mem (abs_lt.mpr htr)
    · have hΓ0_mem : s0 * L ∈ Set.Icc 0 (0.49 * L) :=
        gamma0_mem_49_of_energy hL ⟨by linarith only [hs0.1, mResonance_pos], hs0.2.le⟩ hE
      by_cases hs12 : s0 ≤ 0.12
      · have htr := hNZ L hL s0 (Or.inr ⟨hs0.1, hs12⟩)
          (hd_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        exact elliptic_of_abs_trace_lt_two hL hE (abs_lt.mpr htr)
      · push Not at hs12
        have hdiv_eq : (s0 * L) / L = s0 := by field_simp [hL.1.ne']
        have htr := hMid L hL (s0 * L) hΓ0_mem hE
          (hd_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
          (by linarith only [hdiv_eq, hs12]) (by rwa [hdiv_eq]) (by rwa [hdiv_eq])
        exact elliptic_of_abs_trace_lt_two hL hE htr

/-- Counterexample refuting both per-`s_0` and uniform literal forms of the Section 3.2
Stability Corollary (`Averaged.tex` L1130–1138): at `s_0 = \hat{\Gamma}_0^{(1)} \in [m, 1/2)`,
`\hat{\Gamma}_0^{(1)} \notin [\hat{\Gamma}_-(\delta), \hat{\Gamma}_+(\delta)]`, yet the
circular periodic orbit is strictly hyperbolic (`IsSaddlePeriodicOrbit`) for all sufficiently
small `\delta(L) > 0`. -/
theorem erratum_cor_fixed_hatGamma0_1_hyperbolic :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ L ∈ Set.Ioc 0 LMax, delta L ≤ d0 →
      let Γ0 := hatGamma0_1 * L
      hatGamma0_1 ∈ Set.Ico mResonance (1 / 2 : ℝ) ∧
        Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
        hatGamma0_1 ∉ Set.Icc (hatGammaMinus (delta L)) (hatGammaPlus (delta L)) ∧
        IsSaddlePeriodicOrbit L Γ0 := by
  obtain ⟨d0, hd0, hFix⟩ := fixed_hatGamma0_1_trace_lt
  refine ⟨min d0 0.01, ⟨lt_min hd0.1 (by norm_num), (min_le_left _ _).trans hd0.2⟩,
    fun L hL hd_le ↦ ?_⟩
  intro Γ0
  obtain ⟨hΓ0, hE, htr_lt, _⟩ := hFix L hL (hd_le.trans (min_le_left _ _))
  have hd_pos := delta_pos hL.1
  have hd_max := hd_le.trans ((min_le_left _ _).trans hd0.2)
  have hd_01 : delta L ≤ 0.01 := hd_le.trans (min_le_right _ _)
  have hm1 : hatGamma0_1 ∈ Set.Ico mResonance (1 / 2 : ℝ) :=
    ⟨by linarith only [mResonance_bounds.2, hatGamma0_1_bounds.1],
      by linarith only [hatGamma0_1_bounds.2]⟩
  have hnot_in : hatGamma0_1 ∉ Set.Icc (hatGammaMinus (delta L)) (hatGammaPlus (delta L)) :=
    fun hmem ↦ by
      have hd_cc : delta L ∈ Set.Icc 0 deltaMax := ⟨hd_pos.le, hd_max⟩
      have hsp := tildeSigmaPlus_spec hd_cc
      have h189 : aDeltaPlus 0.189 (delta L) < 0 := by
        have ha : aCirc 0.189 = -2.73842 := by rw [aCirc_def]; norm_num
        have hb := bCirc_abs_le (σ := 0.189) (by norm_num)
        have hb_nn : 0 ≤ bCirc 0.189 := bCirc_nonneg 0.189 (by norm_num)
        have hf : 1 ≤ 1 + (U2_00 / 2) * delta L := by rw [U2_00_def]; nlinarith only [hd_pos]
        have hrem : (5 * U2_10 / 3) * delta L * bCirc 0.189 ≤ 0.08 := by
          rw [U2_10_def]; nlinarith only [abs_le.mp hb, hb_nn, hd_pos, hd_01]
        rw [aDeltaPlus_def, ha]; nlinarith only [hf, hrem]
      have hlt_189 : tildeSigmaPlus (delta L) < 0.189 := by
        by_contra hge
        push Not at hge
        have hle := (aDeltaPlus_strictAntiOn hd_pos.le).antitoneOn
          (⟨by norm_num, by norm_num⟩ : (0.189 : ℝ) ∈ Set.Icc 0 (1 / 2)) hsp.1 hge
        linarith only [hle, h189, hsp.2]
      have hgp_eq : hatGammaPlus (delta L) = tildeSigmaPlus (delta L) := by rw [hatGammaPlus_def]
      linarith only [hmem.2, hgp_eq, hlt_189, hatGamma0_1_bounds.1]
  have htr_abs : 2 < |(monodromyNormal L Γ0).trace| := by
    have hneg : (monodromyNormal L Γ0).trace < -2 := by linarith only [htr_lt, sq_nonneg (delta L)]
    rw [abs_of_neg (by linarith only [hneg])]
    linarith only [hneg]
  exact ⟨hm1, hΓ0, hE, hnot_in, saddle_of_two_lt_abs_trace hL hE htr_abs⟩

/-! ### Section 4: Galileo Numerical Witness (`Averaged.tex` L1177–1192) -/

private lemma muCP0True_real_exp {Γ L : ℝ} (hL : L ≠ 0) (hm : 0 ≤ hatMcal (Γ / L) (delta L)) :
    let x := hatT0 (Γ / L) (delta L) * Real.sqrt (hatMcal (Γ / L) (delta L))
    (muCP0True Γ L).re = Real.exp x ∧ (muCP0True Γ L).im = 0 := by
  intro x
  have hlam : hatLambdaAV (Γ / L) (delta L) = (Real.sqrt (hatMcal (Γ / L) (delta L)) : ℂ) := by
    simp only [hatLambdaAV_def, hm, ↓reduceIte]
  have hex : muCP0True Γ L = (Real.exp x : ℂ) := by
    rw [muCP0True_eq_hat hL, hlam, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [hex]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

/-- Certified Galileo witness (`a = 29600 km`, `\hat{\Gamma}_0 = 0.058788134221194`) from the
Section 3.2 Remark (`Averaged.tex` L1177–1192): at `L = LGalileo`, `\delta(L) \in [0.112, 0.1121]`,
`\hat{\Gamma}_{\CP}^{(0)} \in [0.077, 0.078]` (`\Gamma_0 < \Gamma_{\CP}^{(0)}`), and the
corrected approximation `\mu_{\CP}^{(0)}(\Gamma_{\CP}^{(0)}) \in [1.60, 1.62]` is strictly
separated from the uncorrected value `\mu_{\CP}^{(0)}(\Gamma_0) \in [2.03, 2.05]`. -/
theorem rem_monodromy_galileo_witness :
    let L := LGalileo
    let sGal : ℝ := 0.058788134221194
    let Γ0 := sGal * L
    delta L ∈ Set.Icc (0.112 : ℝ) 0.1121 ∧
      Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
      hatGammaCP0 sGal (delta L) ∈ Set.Icc (0.077 : ℝ) 0.078 ∧
      Γ0 < GammaCP0 Γ0 L ∧
      (muCP0True (GammaCP0 Γ0 L) L).re ∈ Set.Icc (1.60 : ℝ) 1.62 ∧
      (muCP0True (GammaCP0 Γ0 L) L).im = 0 ∧
      (muCP0True Γ0 L).re ∈ Set.Icc (2.03 : ℝ) 2.05 ∧
      (muCP0True Γ0 L).im = 0 ∧
      (muCP0True (GammaCP0 Γ0 L) L).re < (muCP0True Γ0 L).re := by
  intro L sGal Γ0
  have hsGal_eq : sGal = 0.058788134221194 := rfl
  have hL_pos : 0 < L := LGalileo_pos; have hL_mem : L ∈ Set.Ioc 0 LMax := ⟨hL_pos, LGalileo_mem.2⟩
  have hd_gal : delta L ∈ Set.Icc (0.112 : ℝ) 0.1121 := by
    dsimp [L]
    rw [delta_eq_pow_five, LGalileo_eq_LOfA, aOfL_LOfA (by rw [aGalileo_def]; norm_num),
      rho_def, aGalileo_def, mu_def, aM_def]
    constructor <;> norm_num
  set d := delta L; have hd_eq : d = delta L := rfl
  have hd_pos : 0 < d := by linarith only [hd_gal.1]
  have hd_max : d ≤ deltaMax := delta_le_deltaMax hL_pos.le hL_mem.2
  have hsGal_40 : sGal ∈ Set.Icc (0 : ℝ) 0.40 := by rw [hsGal_eq]; norm_num
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨by dsimp [Γ0]; positivity [hsGal_40.1, hL_pos],
     by dsimp [Γ0]; nlinarith only [hsGal_40.2, hL_pos]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 ⟨hd_pos.le, hd_max⟩ hsGal_40
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) :=
    calHCP_circ_mem_of_hat hL_pos hEhat
  have hrad_gal_lo : (1.6586 : ℝ) ^ 2 < (1 - 2 * sGal) * (3 + 2 * sGal) := by
    rw [hsGal_eq]; norm_num
  have hrad_gal_hi : (1 - 2 * sGal) * (3 + 2 * sGal) < (1.6587 : ℝ) ^ 2 := by
    rw [hsGal_eq]; norm_num
  have hsq_gal_lo : 1.6586 < Real.sqrt ((1 - 2 * sGal) * (3 + 2 * sGal)) :=
    Real.lt_sqrt_of_sq_lt hrad_gal_lo
  have hsq_gal_hi : Real.sqrt ((1 - 2 * sGal) * (3 + 2 * sGal)) < 1.6587 :=
    (Real.sqrt_lt' (by norm_num)).mpr hrad_gal_hi
  have huf_gal : 1.0427 ≤ 1 + d * U2_00 / 2 ∧ 1 + d * U2_00 / 2 ≤ 1.0428 := by
    rw [U2_00_def]; constructor <;> nlinarith only [hd_gal.1, hd_gal.2]
  have hC0_gal : 0.1684 ≤ hatC0 sGal d ∧ hatC0 sGal d ≤ 0.1686 := by
    have ha_neg : hatA0 sGal d < 0 := by linarith only [hatA0_neg hsGal_40.1 hd_pos.le, hsGal_40.1]
    have hden_pos : 0 < 24 * (-hatA0 sGal d) := by linarith only [ha_neg]
    have hden_bds : 27.967 ≤ 24 * (-hatA0 sGal d) ∧ 24 * (-hatA0 sGal d) ≤ 27.970 := by
      rw [hatA0_def, show 24 * -(-(1 + 2 * sGal) * (1 + d * U2_00 / 2)) =
        (24 * (1 + 2 * sGal)) * (1 + d * U2_00 / 2) by ring]
      have h24 : 26.8218 ≤ 24 * (1 + 2 * sGal) ∧ 24 * (1 + 2 * sGal) ≤ 26.8219 := by
        rw [hsGal_eq]; norm_num
      constructor <;> nlinarith only [h24.1, h24.2, huf_gal.1, huf_gal.2]
    have heq : hatC0 sGal d = (4 * U2_10 * Real.sqrt ((1 - 2 * sGal) * (3 + 2 * sGal)) *
        (2 * sGal + 1) + U2_20 * (1 - 2 * sGal) * (3 + 2 * sGal)) / (24 * (-hatA0 sGal d)) := by
      rw [hatC0_eq_hatHCP1Star_div ha_neg.ne, hatHCP1Star_def, Real.cos_zero,
        show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
      field_simp [ha_neg.ne]; ring
    rw [heq, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos, U2_10_def, U2_20_def]
    have hrad_nn : (2.7510 : ℝ) ≤ (1 - 2 * sGal) * (3 + 2 * sGal) ∧
        (1 - 2 * sGal) * (3 + 2 * sGal) ≤ 2.7511 := by rw [hsGal_eq]; norm_num
    have h2s : 1.11757 ≤ 2 * sGal + 1 ∧ 2 * sGal + 1 ≤ 1.11758 := by rw [hsGal_eq]; norm_num
    constructor <;> nlinarith only [hsq_gal_lo, hsq_gal_hi, hrad_nn.1, hrad_nn.2,
      h2s.1, h2s.2, hden_bds.1, hden_bds.2]
  set σ0 := hatGammaCP0 sGal d
  have hσ0_tight : σ0 ∈ Set.Icc (0.07764 : ℝ) 0.07770 := by
    dsimp [σ0]; rw [hatGammaCP0_def, hsGal_eq]
    constructor <;> nlinarith only [hd_gal.1, hd_gal.2, hC0_gal.1, hC0_gal.2]
  have hσ0_mem : σ0 ∈ Set.Icc (0.077 : ℝ) 0.078 :=
    ⟨by linarith only [hσ0_tight.1], by linarith only [hσ0_tight.2]⟩
  have hΓ_lt : Γ0 < GammaCP0 Γ0 L := by
    have hdiv : Γ0 / L = sGal := by dsimp [Γ0]; field_simp [hL_pos.ne']
    rw [GammaCP0_def, hdiv, ← hd_eq]
    have hlt : sGal < hatGammaCP0 sGal d := by
      have hmul : 0 < d * hatC0 sGal d :=
        mul_pos hd_pos ((by norm_num : (0 : ℝ) < 0.1684).trans_le hC0_gal.1)
      rw [hatGammaCP0_def]; linarith only [hmul]
    exact (mul_lt_mul_of_pos_left hlt hL_pos).trans_eq' (by dsimp [Γ0]; ring)
  have hexp_bds (x : ℝ) (hx : x ∈ Set.Icc (0.473 : ℝ) 0.481) :
      Real.exp x ∈ Set.Icc (1.60 : ℝ) 1.62 := by
    have hlo : (1.60 : ℝ) ≤ Real.exp 0.473 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.473) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs; linarith only [hs]
    have hhi : Real.exp 0.481 ≤ 1.62 := by
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.481)
        (by norm_num) (by norm_num : 0 < 5)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      norm_num at hb; linarith only [hb]
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hx.1), (Real.exp_le_exp.mpr hx.2).trans hhi⟩
  have hexp_bds2 (x : ℝ) (hx : x ∈ Set.Icc (0.7105 : ℝ) 0.7145) :
      Real.exp x ∈ Set.Icc (2.03 : ℝ) 2.05 := by
    have hlo : (2.03 : ℝ) ≤ Real.exp 0.7105 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7105) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs; linarith only [hs]
    have hhi : Real.exp 0.7145 ≤ 2.05 := by
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.7145)
        (by norm_num) (by norm_num : 0 < 5)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      norm_num at hb; linarith only [hb]
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hx.1), (Real.exp_le_exp.mpr hx.2).trans hhi⟩
  have hm_cp0 : 0.00828 ≤ hatMcal σ0 d ∧ hatMcal σ0 d ≤ 0.00846 := by
    have ha : -0.3640 ≤ aCirc σ0 ∧ aCirc σ0 ≤ -0.3627 := by
      rw [aCirc_def]; constructor <;> nlinarith only [hσ0_tight.1, hσ0_tight.2]
    have hrad : (1.6324 : ℝ) ^ 2 < 3 - 4 * σ0 - 4 * σ0 ^ 2 ∧
        3 - 4 * σ0 - 4 * σ0 ^ 2 < (1.6327 : ℝ) ^ 2 := by
      constructor <;> nlinarith only [hσ0_tight.1, hσ0_tight.2]
    have hb : 5.150 ≤ bCirc σ0 ∧ bCirc σ0 ≤ 5.153 := by
      rw [bCirc_def]; constructor <;> nlinarith only [Real.lt_sqrt_of_sq_lt hrad.1,
        (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1.6327)).mpr hrad.2, hσ0_tight.1, hσ0_tight.2]
    have hrem : 0.5262 ≤ (5 * U2_10 / 3) * d * bCirc σ0 ∧
        (5 * U2_10 / 3) * d * bCirc σ0 ≤ 0.5271 := by
      rw [U2_10_def]; constructor <;> nlinarith only [hd_gal.1, hd_gal.2, hb.1, hb.2]
    have hau : -0.3796 ≤ aCirc σ0 * (1 + U2_00 / 2 * d) ∧
        aCirc σ0 * (1 + U2_00 / 2 * d) ≤ -0.3781 := by
      have h1 : 1.0427 ≤ 1 + U2_00 / 2 * d ∧ 1 + U2_00 / 2 * d ≤ 1.0428 := by
        rw [show U2_00 / 2 * d = d * U2_00 / 2 by ring]; exact huf_gal
      constructor <;> nlinarith only [ha.1, ha.2, h1.1, h1.2]
    have hap : 0.1466 ≤ aDeltaPlus σ0 d ∧ aDeltaPlus σ0 d ≤ 0.1490 := by
      rw [aDeltaPlus_def]; constructor <;> linarith only [hau.1, hau.2, hrem.1, hrem.2]
    have ham : -0.9067 ≤ aDeltaMinus σ0 d ∧ aDeltaMinus σ0 d ≤ -0.9043 := by
      rw [aDeltaMinus_def]; constructor <;> linarith only [hau.1, hau.2, hrem.1, hrem.2]
    rw [hatMcal_def]; constructor <;> nlinarith only [hap.1, hap.2, ham.1, ham.2]
  have hx_cp0 : hatT0 σ0 d * Real.sqrt (hatMcal σ0 d) ∈ Set.Icc (0.473 : ℝ) 0.481 := by
    have hsq1 : 0.0909 < Real.sqrt (hatMcal σ0 d) :=
      Real.lt_sqrt_of_sq_lt (by norm_num; linarith only [hm_cp0.1])
    have hsq2 : Real.sqrt (hatMcal σ0 d) < 0.0920 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith only [hm_cp0.2])
    have hden_pos : 0 < |hatA0 σ0 d| := abs_pos.mpr
      (hatA0_ne_zero (by linarith only [hσ0_tight.1]) hd_pos.le)
    have hden_bds : 1.2046 ≤ |hatA0 σ0 d| ∧ |hatA0 σ0 d| ≤ 1.2050 := by
      rw [hatA0_def, abs_mul, abs_neg, abs_of_pos (by linarith only [hσ0_tight.1]),
        abs_of_pos (by linarith only [huf_gal.1])]
      constructor <;> nlinarith only [hσ0_tight.1, hσ0_tight.2, huf_gal.1, huf_gal.2]
    have hT_lo : 5.21 ≤ hatT0 σ0 d := by
      rw [hatT0_def, le_div_iff₀ hden_pos]; nlinarith only [Real.pi_gt_d4, hden_bds.2]
    have hT_hi : hatT0 σ0 d ≤ 5.22 := by
      rw [hatT0_def, div_le_iff₀ hden_pos]; nlinarith only [Real.pi_lt_d4, hden_bds.1]
    constructor <;> nlinarith only [hT_lo, hT_hi, hsq1, hsq2]
  have hcp0_eq : GammaCP0 Γ0 L / L = σ0 := by
    rw [GammaCP0_div_eq hL_pos.ne']; dsimp [σ0]; congr 1; dsimp [Γ0]; field_simp [hL_pos.ne']
  have hcp0_spec := muCP0True_real_exp (Γ := GammaCP0 Γ0 L) (L := L) hL_pos.ne' (by
    rw [hcp0_eq, ← hd_eq]; exact (by norm_num : (0 : ℝ) ≤ 0.00828).trans hm_cp0.1)
  rw [hcp0_eq] at hcp0_spec
  have hcp0_mem : (muCP0True (GammaCP0 Γ0 L) L).re ∈ Set.Icc (1.60 : ℝ) 1.62 := by
    rw [hcp0_spec.1, ← hd_eq]; exact hexp_bds _ hx_cp0
  have hm_raw : 0.01742 ≤ hatMcal sGal d ∧ hatMcal sGal d ≤ 0.01751 := by
    have ha : -0.0098 ≤ aCirc sGal ∧ aCirc sGal ≤ -0.0097 := by
      rw [aCirc_def, hsGal_eq]; constructor <;> norm_num
    have hb : 5.170 ≤ bCirc sGal ∧ bCirc sGal ≤ 5.173 := by
      rw [bCirc_def, show 3 - 4 * sGal - 4 * sGal ^ 2 = (1 - 2 * sGal) * (3 + 2 * sGal) by ring]
      have h23 : 3.1175 ≤ 2 * sGal + 3 ∧ 2 * sGal + 3 ≤ 3.1176 := by rw [hsGal_eq]; norm_num
      constructor <;> nlinarith only [hsq_gal_lo, hsq_gal_hi, h23.1, h23.2]
    have hrem : 0.5283 ≤ (5 * U2_10 / 3) * d * bCirc sGal ∧
        (5 * U2_10 / 3) * d * bCirc sGal ≤ 0.5291 := by
      rw [U2_10_def]; constructor <;> nlinarith only [hd_gal.1, hd_gal.2, hb.1, hb.2]
    have hau : -0.0103 ≤ aCirc sGal * (1 + U2_00 / 2 * d) ∧
        aCirc sGal * (1 + U2_00 / 2 * d) ≤ -0.0101 := by
      have h1 : 1.0427 ≤ 1 + U2_00 / 2 * d ∧ 1 + U2_00 / 2 * d ≤ 1.0428 := by
        rw [show U2_00 / 2 * d = d * U2_00 / 2 by ring]; exact huf_gal
      constructor <;> nlinarith only [ha.1, ha.2, h1.1, h1.2]
    have hap : 0.5180 ≤ aDeltaPlus sGal d ∧ aDeltaPlus sGal d ≤ 0.5190 := by
      rw [aDeltaPlus_def]; constructor <;> linarith only [hau.1, hau.2, hrem.1, hrem.2]
    have ham : -0.5394 ≤ aDeltaMinus sGal d ∧ aDeltaMinus sGal d ≤ -0.5384 := by
      rw [aDeltaMinus_def]; constructor <;> linarith only [hau.1, hau.2, hrem.1, hrem.2]
    rw [hatMcal_def]; constructor <;> nlinarith only [hap.1, hap.2, ham.1, ham.2]
  have hx_raw : hatT0 sGal d * Real.sqrt (hatMcal sGal d) ∈ Set.Icc (0.7105 : ℝ) 0.7145 := by
    have hsq1 : 0.1319 < Real.sqrt (hatMcal sGal d) :=
      Real.lt_sqrt_of_sq_lt (by norm_num; linarith only [hm_raw.1])
    have hsq2 : Real.sqrt (hatMcal sGal d) < 0.1324 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith only [hm_raw.2])
    have hden_pos : 0 < |hatA0 sGal d| := abs_pos.mpr (hatA0_ne_zero hsGal_40.1 hd_pos.le)
    have hden_bds : 1.1652 ≤ |hatA0 sGal d| ∧ |hatA0 sGal d| ≤ 1.1655 := by
      rw [hatA0_def, abs_mul, abs_neg, abs_of_pos (by linarith only [hsGal_40.1]),
        abs_of_pos (by linarith only [huf_gal.1])]
      have h12 : 1.11757 ≤ 1 + 2 * sGal ∧ 1 + 2 * sGal ≤ 1.11758 := by rw [hsGal_eq]; norm_num
      constructor <;> nlinarith only [h12.1, h12.2, huf_gal.1, huf_gal.2]
    have hT_lo : 5.390 ≤ hatT0 sGal d := by
      rw [hatT0_def, le_div_iff₀ hden_pos]; nlinarith only [Real.pi_gt_d4, hden_bds.2]
    have hT_hi : hatT0 sGal d ≤ 5.393 := by
      rw [hatT0_def, div_le_iff₀ hden_pos]; nlinarith only [Real.pi_lt_d4, hden_bds.1]
    constructor <;> nlinarith only [hT_lo, hT_hi, hsq1, hsq2]
  have hraw_div : Γ0 / L = sGal := by dsimp [Γ0]; field_simp [hL_pos.ne']
  have hraw_spec := muCP0True_real_exp (Γ := Γ0) (L := L) hL_pos.ne' (by
    rw [hraw_div, ← hd_eq]; exact (by norm_num : (0 : ℝ) ≤ 0.01742).trans hm_raw.1)
  rw [hraw_div, ← hd_eq] at hraw_spec
  have hraw_mem : (muCP0True Γ0 L).re ∈ Set.Icc (2.03 : ℝ) 2.05 := by
    rw [hraw_spec.1]; exact hexp_bds2 _ hx_raw
  exact ⟨hd_gal, hΓ0_mem, hE_mem, hσ0_mem, hΓ_lt, hcp0_mem, hcp0_spec.2,
    hraw_mem, hraw_spec.2, by linarith only [hcp0_mem.2, hraw_mem.1]⟩

end Papers.arxiv_2405_14593

end
