module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_04236/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.HellingerMixture
public import Papers.arxiv_2403_04236.Preliminaries

import PaperLib.Probability.EmpiricalProcess.Localization
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Population Tikhonov Regularization Bias and Stage-2 Localized Excess Risk Bounds

Population regularization-bias estimates, misspecification shift decompositions, conditional
expectation $L^2$-operator bridges, deterministic and high-probability Stage-2 localized excess
risk bounds, quadratic-to-rate solvers, and product-measure conditioning helpers for Regularized
DeepIV (`arXiv:2403.04236v1`).

## Main declarations and source correspondence

Corresponds to `Sections/method.tex` (Section 4) and
`Sections/appdx.tex` (Appendices D–E):
- **Population Tikhonov bias**: `tikhonov_regularization_bias`,
  `tikhonov_constrained_bias_le_one`, `tikhonov_constrained_bias_le_one_of_convex`,
  `unconstrainedTikhonovExcessRisk` (`_def`, `_eq`), `popTikhonovRisk_sub_unconstrained_eq`,
  `popTikhonovRisk_sub_add_unconstrained_eq`.
- **Misspecification decomposition**:
  `popTikhonovRisk_approx_sub_unconstrained_le`, `tikhonov_constrained_shift_sq_le`,
  `misspecified_population_bias_decomp`, `direct_unconstrained_bias_decomp`.
- **Conditional expectation $L^2$ bridges & deterministic Stage-2 risk**:
  `sq_sub_diff_eq_operator_err`, `l2Norm_condExpFn_sub_le_sqrt_div`,
  `l2Norm_condExpFn_sub_le_tri`, `l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger`,
  `popTikhonovRisk_sub_le_emp_add_operator_err_centered`,
  `popTikhonovRisk_sub_le_emp_add_operator_err`.
- **High-probability Stage-2 localization**: `stageTwo_excess_risk_bound_centered`,
  `stageTwo_excess_risk_bound`.
- **Rate inversions & sample-splitting union bounds**: `solve_mle_stageTwo_sq_bound`,
  `solve_chi2_stageTwo_sq_bound`, `solve_chi2_stageTwo_sq_bound_of_le_one`,
  `measureReal_prod_ge_of_slice`, `measureReal_prod_good_event_ge`.

## Proof notes

The exact polynomial identity `sq_sub_diff_eq_operator_err` retains the cross term
`2 * (v₁ - v₂) * (u₂ - v₂)` arising in the squared-loss risk difference and controls it at the
same rate via Cauchy–Schwarz and `l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2403_04236

/-! ### 1. Population Tikhonov Regularization Bias and Misspecification Decomposition -/

section TikhonovBias

open ContinuousLinearMap

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Unconstrained one-step Tikhonov regularization bias bounds in both `L²(PX)` and prediction
`L²(PZ)` norms under a fractional `β`-source condition on `condExpOp`. -/
theorem tikhonov_regularization_bias (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β : ℝ}
    {h₀ w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)} (hα : 0 < α) (hβ : 0 ≤ β)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀) :
    let T := condExpOp μX PZ g₀ hg₀
    let hStarLp := iteratedTikhonovSeq T α h₀ 1
    ‖hStarLp - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min β 2 ∧
      ‖T (hStarLp - h₀)‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min (β + 1) 2 := by
  intro T hStarLp
  have hT := norm_condExpOp_le_one μX PZ g₀ hg₀
  have h1 := norm_iteratedTikhonovSeq_sub_sq_le T 1 hα hβ hT hsrc
  have h2 := norm_apply_iteratedTikhonovSeq_sub_sq_le T 1 hα hβ hT hsrc
  rw [Nat.cast_one, mul_one] at h1 h2; exact ⟨h1, h2⟩

/-- Constrained Tikhonov regularization bias bound for `0 ≤ β ≤ 1` over an arbitrary subset
`S ⊆ L²(PX)` containing `h₀`. -/
theorem tikhonov_constrained_bias_le_one (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β : ℝ}
    {h₀ w₀ hStar : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    {S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀))} (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀) (hh₀ : h₀ ∈ S)
    (hmin : IsMinOn (tikhonovResidualObj (condExpOp μX PZ g₀ hg₀)
      (condExpOp μX PZ g₀ hg₀ h₀) α 0) S hStar) :
    ‖hStar - h₀‖ ^ 2 ≤ 4 * ‖w₀‖ ^ 2 * α ^ β :=
  norm_constrainedTikhonov_sub_sq_le_of_le_one (condExpOp μX PZ g₀ hg₀)
    hα hβ hβ₁ (norm_condExpOp_le_one μX PZ g₀ hg₀) hsrc hh₀ hmin

/-- Sharp constrained Tikhonov regularization bias bound for `0 ≤ β ≤ 1` over a convex subset
`S ⊆ L²(PX)` containing `h₀`. -/
theorem tikhonov_constrained_bias_le_one_of_convex (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β : ℝ}
    {h₀ w₀ hStar : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    {S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀))}
    (hS : Convex ℝ S) (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀)
    (hh₀ : h₀ ∈ S) (hhStar : hStar ∈ S)
    (hmin : IsMinOn (tikhonovResidualObj (condExpOp μX PZ g₀ hg₀)
      (condExpOp μX PZ g₀ hg₀ h₀) α 0) S hStar) :
    ‖hStar - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ β :=
  norm_constrainedTikhonov_sub_sq_le_of_convex (condExpOp μX PZ g₀ hg₀)
    hS hα hβ hβ₁ (norm_condExpOp_le_one μX PZ g₀ hg₀) hsrc hh₀ hhStar hmin

section UnconstrainedExcess
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Excess Tikhonov residual objective relative to the unconstrained Hilbert-space minimizer
`iteratedTikhonovOp T α h₀ hPrev`. -/
def unconstrainedTikhonovExcessRisk (T : H₁ →L[ℝ] H₂) (h₀ : H₁) (α : ℝ) (hPrev h : H₁) : ℝ :=
  tikhonovResidualObj T (T h₀) α hPrev h -
    tikhonovResidualObj T (T h₀) α hPrev (iteratedTikhonovOp T α h₀ hPrev)

/-- Definitional formula for `unconstrainedTikhonovExcessRisk`. -/
theorem unconstrainedTikhonovExcessRisk_def (T : H₁ →L[ℝ] H₂) (h₀ : H₁) (α : ℝ) (hPrev h : H₁) :
    unconstrainedTikhonovExcessRisk T h₀ α hPrev h =
      tikhonovResidualObj T (T h₀) α hPrev h -
        tikhonovResidualObj T (T h₀) α hPrev (iteratedTikhonovOp T α h₀ hPrev) := by rfl

/-- Exact global strong-convexity identity for `unconstrainedTikhonovExcessRisk` around
`iteratedTikhonovOp T α h₀ hPrev` when `0 < α`. -/
theorem unconstrainedTikhonovExcessRisk_eq (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (h₀ hPrev h : H₁) :
    unconstrainedTikhonovExcessRisk T h₀ α hPrev h =
      ‖T (h - iteratedTikhonovOp T α h₀ hPrev)‖ ^ 2 +
        α * ‖h - iteratedTikhonovOp T α h₀ hPrev‖ ^ 2 :=
  tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀ hPrev h
end UnconstrainedExcess

/-- Exact strong-convexity identity for `popTikhonovRisk` around any measurable bounded
representative `hStar` of the unconstrained minimizer `iteratedTikhonovOp T α h₀ hPrev`. -/
theorem popTikhonovRisk_sub_unconstrained_eq (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    {α : ℝ} (hα : 0 < α) {hPrev h hStar : 𝒳 → ℝ}
    (hhP : Measurable hPrev) (hh : Measurable h) (hhStar : Measurable hStar)
    {C_H : ℝ} (hbP : ∀ x, |hPrev x| ≤ C_H) (hb : ∀ x, |h x| ≤ C_H) (hbStar : ∀ x, |hStar x| ≤ C_H)
    (hhStar_eq : toLpX μX PZ hg₀ hhStar hbStar =
      iteratedTikhonovOp (condExpOp μX PZ g₀ hg₀) α
        (leastNormNPIV μX PZ g₀ hg₀ PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex)
        (toLpX μX PZ hg₀ hhP hbP)) :
    let T := condExpOp μX PZ g₀ hg₀
    popTikhonovRisk μX PXYZ α g₀ hPrev h - popTikhonovRisk μX PXYZ α g₀ hPrev hStar =
      ‖T (toLpX μX PZ hg₀ hh hb - toLpX μX PZ hg₀ hhStar hbStar)‖ ^ 2 +
        α * ‖toLpX μX PZ hg₀ hh hb - toLpX μX PZ hg₀ hhStar hbStar‖ ^ 2 := by
  intro T
  rw [popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex
      α hhP hh hhStar hbP hb hbStar, hhStar_eq]
  exact tikhonovResidualObj_sub_iteratedTikhonovOp T hα _ _ _

/-- Direct strong-convexity excess-risk identity comparing `h` and any measurable bounded
approximant `hDagger` relative to the unconstrained minimizer `iteratedTikhonovOp T α h₀ hPrev`,
without requiring the unconstrained minimizer itself to be bounded or realized in `ℋ`. -/
theorem popTikhonovRisk_sub_add_unconstrained_eq (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    {α : ℝ} (hα : 0 < α) {hPrev h hDagger : 𝒳 → ℝ}
    (hhP : Measurable hPrev) (hh : Measurable h) (hhD : Measurable hDagger)
    {C_H : ℝ} (hbP : ∀ x, |hPrev x| ≤ C_H) (hb : ∀ x, |h x| ≤ C_H) (hbD : ∀ x, |hDagger x| ≤ C_H) :
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let hAlpha := iteratedTikhonovOp T α h₀ (toLpX μX PZ hg₀ hhP hbP)
    ‖T (toLpX μX PZ hg₀ hh hb - hAlpha)‖ ^ 2 + α * ‖toLpX μX PZ hg₀ hh hb - hAlpha‖ ^ 2 =
      (popTikhonovRisk μX PXYZ α g₀ hPrev h - popTikhonovRisk μX PXYZ α g₀ hPrev hDagger) +
        (‖T (toLpX μX PZ hg₀ hhD hbD - hAlpha)‖ ^ 2 +
          α * ‖toLpX μX PZ hg₀ hhD hbD - hAlpha‖ ^ 2) := by
  intro hPZ_map T h₀ hAlpha
  linarith [popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint hCY hY_bdd
      hex α hhP hh hhD hbP hb hbD,
    tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀
      (toLpX μX PZ hg₀ hhP hbP) (toLpX μX PZ hg₀ hh hb),
    tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀
      (toLpX μX PZ hg₀ hhP hbP) (toLpX μX PZ hg₀ hhD hbD)]

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

/-- Unconstrained Tikhonov excess risk at an approximant `hDagger` satisfying
`‖hDagger - h₀‖ ≤ ε_H` under a fractional `β`-source condition and `0 < α ≤ 1`. -/
theorem popTikhonovRisk_approx_sub_unconstrained_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β ε_H : ℝ}
    {h₀ w₀ hDagger : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀)
    (happrox : ‖hDagger - h₀‖ ≤ ε_H) :
    let T := condExpOp μX PZ g₀ hg₀
    let hAlpha := iteratedTikhonovSeq T α h₀ 1
    ‖T (hDagger - hAlpha)‖ ^ 2 + α * ‖hDagger - hAlpha‖ ^ 2 ≤
      4 * ε_H ^ 2 + 4 * ‖w₀‖ ^ 2 * α ^ min (β + 1) 2 := by
  intro T hAlpha
  have hbias := tikhonov_regularization_bias μX PZ hg₀ hα hβ hsrc
  have hsplit : hDagger - hAlpha = (hDagger - h₀) - (hAlpha - h₀) := by abel
  have hnorm_sq : ‖hDagger - h₀‖ ^ 2 ≤ ε_H ^ 2 := pow_le_pow_left₀ (norm_nonneg _) happrox 2
  have hTnorm_sq : ‖T (hDagger - h₀)‖ ^ 2 ≤ ε_H ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((le_opNorm T _).trans
      ((mul_le_mul_of_nonneg_right (norm_condExpOp_le_one μX PZ g₀ hg₀) (norm_nonneg _)).trans
        (by simpa using happrox))) 2
  have hpart1 : ‖T (hDagger - hAlpha)‖ ^ 2 ≤ 2 * ε_H ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min (β + 1) 2 := by
    rw [hsplit, map_sub]
    linarith [norm_sub_sq_le_two_mul_add (T (hDagger - h₀)) (T (hAlpha - h₀)), hbias.2]
  have h1 : ‖hDagger - hAlpha‖ ^ 2 ≤ 2 * ε_H ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
    rw [hsplit]; linarith [norm_sub_sq_le_two_mul_add (hDagger - h₀) (hAlpha - h₀), hbias.1]
  have hexp_le : min (β + 1) 2 ≤ 1 + min β 2 := by
    rcases le_total β 2 with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by norm_num)
  have hpow_le : α * α ^ min β 2 ≤ α ^ min (β + 1) 2 :=
    (show α * α ^ min β 2 = α ^ (1 + min β 2) by rw [Real.rpow_add hα, Real.rpow_one]).le.trans
      (Real.rpow_le_rpow_of_exponent_ge hα hα1 hexp_le)
  nlinarith [mul_le_mul_of_nonneg_left h1 hα.le, sq_nonneg ε_H, sq_nonneg ‖w₀‖]

/-- Constrained Tikhonov minimizer shift bound relative to the unconstrained minimizer
`hAlpha = iteratedTikhonovSeq T α h₀ 1` under misspecification `‖hDagger - h₀‖ ≤ ε_H`. -/
theorem tikhonov_constrained_shift_sq_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β ε_H : ℝ}
    {h₀ w₀ hDagger hStar : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    {S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀))} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀)
    (hhD : hDagger ∈ S) (happrox : ‖hDagger - h₀‖ ≤ ε_H)
    (hmin : IsMinOn (tikhonovResidualObj (condExpOp μX PZ g₀ hg₀)
      (condExpOp μX PZ g₀ hg₀ h₀) α 0) S hStar) :
    let T := condExpOp μX PZ g₀ hg₀
    let hAlpha := iteratedTikhonovSeq T α h₀ 1
    ‖hStar - hAlpha‖ ^ 2 ≤ (4 / α) * (ε_H ^ 2 + ‖w₀‖ ^ 2 * α ^ min (β + 1) 2) := by
  intro T hAlpha
  have hle : tikhonovResidualObj T (T h₀) α 0 hStar ≤ tikhonovResidualObj T (T h₀) α 0 hDagger :=
    hmin hhD
  have h1 := tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀ 0 hStar
  have h2 := tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀ 0 hDagger
  have h3 := popTikhonovRisk_approx_sub_unconstrained_le μX PZ hg₀ hα hα1 hβ hsrc happrox
  change _ = ‖T (hStar - hAlpha)‖ ^ 2 + α * ‖hStar - hAlpha‖ ^ 2 at h1
  change _ = ‖T (hDagger - hAlpha)‖ ^ 2 + α * ‖hDagger - hAlpha‖ ^ 2 at h2
  rw [div_mul_eq_mul_div, le_div_iff₀' hα]; linarith [sq_nonneg ‖T (hStar - hAlpha)‖]

/-- Population misspecification decomposition separating estimation error `‖hHat - hStar‖²`,
approximation shift `(12 / α) (ε_H² + ‖w₀‖² α^{min(β + 1, 2)})`, and regularization bias
`3 ‖w₀‖² α^{min(β, 2)}`. -/
theorem misspecified_population_bias_decomp (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β ε_H : ℝ}
    {h₀ w₀ hDagger hStar hHat : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    {S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀))} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀)
    (hhD : hDagger ∈ S) (happrox : ‖hDagger - h₀‖ ≤ ε_H)
    (hmin : IsMinOn (tikhonovResidualObj (condExpOp μX PZ g₀ hg₀)
      (condExpOp μX PZ g₀ hg₀ h₀) α 0) S hStar) :
    ‖hHat - h₀‖ ^ 2 ≤ 3 * ‖hHat - hStar‖ ^ 2 +
      (12 / α) * (ε_H ^ 2 + ‖w₀‖ ^ 2 * α ^ min (β + 1) 2) + 3 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
  set hAlpha := iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1
  have htri : ‖hHat - h₀‖ ≤ ‖hHat - hStar‖ + ‖hStar - hAlpha‖ + ‖hAlpha - h₀‖ := by
    rw [show hHat - h₀ = (hHat - hStar) + (hStar - hAlpha) + (hAlpha - h₀) by abel]
    linarith [norm_add_le (hHat - hStar) (hStar - hAlpha),
      norm_add_le (hHat - hStar + (hStar - hAlpha)) (hAlpha - h₀)]
  have hsq3 : ‖hHat - h₀‖ ^ 2 ≤
      3 * ‖hHat - hStar‖ ^ 2 + 3 * ‖hStar - hAlpha‖ ^ 2 + 3 * ‖hAlpha - h₀‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖hHat - hStar‖ - ‖hStar - hAlpha‖), sq_nonneg (‖hHat - hStar‖ - ‖hAlpha - h₀‖),
      sq_nonneg (‖hStar - hAlpha‖ - ‖hAlpha - h₀‖)]
  have hshift := tikhonov_constrained_shift_sq_le μX PZ hg₀ hα hα1 hβ hsrc hhD happrox hmin
  have hbias := (tikhonov_regularization_bias μX PZ hg₀ hα hβ hsrc).1
  linarith [show 3 * ((4 / α) * (ε_H ^ 2 + ‖w₀‖ ^ 2 * α ^ min (β + 1) 2)) =
    (12 / α) * (ε_H ^ 2 + ‖w₀‖ ^ 2 * α ^ min (β + 1) 2) by ring]

/-- Direct two-term error decomposition around the unconstrained Tikhonov minimizer `hAlpha`
without requiring existence of a constrained minimizer or convexity of the hypothesis class. -/
theorem direct_unconstrained_bias_decomp (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {α β : ℝ}
    {h₀ w₀ hHat : Lp ℝ 2 (marginalXMeasure μX PZ g₀)} (hα : 0 < α) (hβ : 0 ≤ β)
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀) :
    let hAlpha := iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1
    ‖hHat - h₀‖ ^ 2 ≤ 2 * ‖hHat - hAlpha‖ ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
  intro hAlpha
  have h1 := norm_sub_sq_le_two_mul_add (hHat - hAlpha) (h₀ - hAlpha)
  rw [show (hHat - hAlpha) - (h₀ - hAlpha) = hHat - h₀ by abel, norm_sub_rev h₀ hAlpha] at h1
  linarith [(tikhonov_regularization_bias μX PZ hg₀ hα hβ hsrc).1]

end TikhonovBias

/-! ### 2. Conditional Expectation `L²` Bridges and Deterministic Excess Risk Bounds -/

section DeterministicStageTwo

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private lemma integrable_density_mul_of_bdd (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ}
    (hg : IsCondDensity μX g) {f : 𝒳 → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (z : 𝒵) : Integrable (fun x ↦ g x z * f x) μX := by
  refine ((hg.integrable z).const_mul B).mono'
    (((hg.measurable.comp measurable_prodMk_right).mul hf).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x) (hg.nonneg x z)

private lemma integrable_fiber_density_mul_sq (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [SigmaFinite μX] [IsProbabilityMeasure PZ] {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    Integrable (fun z ↦ ∫ x, g x z * (f x) ^ 2 ∂μX) PZ := by
  have hf2_b : ∀ x, |(f x) ^ 2| ≤ C ^ 2 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2
  have hm : Measurable (fun z ↦ ∫ x, g x z * (f x) ^ 2 ∂μX) :=
    (hg.measurable.mul
      ((hf.pow_const 2).comp measurable_fst)).stronglyMeasurable.integral_prod_left.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (C ^ 2) (ae_of_all PZ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (hg.nonneg x z) (sq_nonneg _))]
  calc ∫ x, g x z * (f x) ^ 2 ∂μX
      ≤ ∫ x, C ^ 2 * g x z ∂μX :=
        integral_mono (integrable_density_mul_of_bdd μX hg (hf.pow_const 2) hf2_b z)
          ((hg.integrable z).const_mul (C ^ 2)) fun x ↦ by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right
              ((abs_of_nonneg (sq_nonneg (f x))) ▸ hf2_b x) (hg.nonneg x z)
    _ = C ^ 2 := by rw [integral_const_mul, hg.integral_eq_one z, mul_one]

/-- Exact algebraic decomposition of the squared-loss excess-risk discrepancy between two
conditional expectation evaluations `(u₁, u₂)` and `(v₁, v₂)`. -/
theorem sq_sub_diff_eq_operator_err (y u₁ u₂ v₁ v₂ : ℝ) :
    ((y - u₁) ^ 2 - (y - u₂) ^ 2) - ((y - v₁) ^ 2 - (y - v₂) ^ 2) =
      ((v₁ - v₂) - (u₁ - u₂)) * (2 * y - u₁ - u₂ - v₁ + v₂) +
        2 * (v₁ - v₂) * (u₂ - v₂) := by
  ring

/-- `L²(PZ)` norm bound for `condExpFn μX gHat` in terms of `L²(PX)` under density ratio bounds
`0 < C₀ ≤ g₀` and `gHat ≤ C_G`. -/
theorem l2Norm_condExpFn_sub_le_sqrt_div (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {C₀ C_G : ℝ} (hC₀ : 0 < C₀) (hCG : 0 ≤ C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    l2Norm PZ (condExpFn μX gHat f) ≤
      Real.sqrt (C_G / C₀) * l2Norm (marginalXMeasure μX PZ g₀) f := by
  have hf2_b : ∀ x, |(f x) ^ 2| ≤ C ^ 2 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2
  have hcontr := (memLp_two_and_integral_sq_condExpFn_le μX PZ hgHat
    (memLp_two_marginalXMeasure_of_bdd μX PZ hgHat hf hbdd) hf).2.2
  rw [← l2Norm_sq, ← l2Norm_sq, l2Norm_marginalXMeasure_sq μX PZ hgHat hf hbdd] at hcontr
  have hratio : ∫ z, ∫ x, gHat x z * (f x) ^ 2 ∂μX ∂PZ ≤
      (C_G / C₀) * ∫ z, ∫ x, g₀ x z * (f x) ^ 2 ∂μX ∂PZ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_fiber_density_mul_sq μX PZ hgHat hf hbdd)
      ((integrable_fiber_density_mul_sq μX PZ hg₀ hf hbdd).const_mul (C_G / C₀)) fun z ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (integrable_density_mul_of_bdd μX hgHat (hf.pow_const 2) hf2_b z)
      ((integrable_density_mul_of_bdd μX hg₀ (hf.pow_const 2) hf2_b z).const_mul (C_G / C₀))
      fun x ↦ ?_
    have hg_le : gHat x z ≤ (C_G / C₀) * g₀ x z :=
      (hgHat_ub x z).trans ((show C_G = (C_G / C₀) * C₀ by field_simp [hC₀.ne']).le.trans
        (mul_le_mul_of_nonneg_left (hg₀_lb x z) (div_nonneg hCG hC₀.le)))
    nlinarith [sq_nonneg (f x)]
  rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)),
    mul_pow, Real.sq_sqrt (div_nonneg hCG hC₀.le), l2Norm_marginalXMeasure_sq μX PZ hg₀ hf hbdd]
  exact hcontr.trans hratio

/-- Triangle-inequality `L²(PZ)` bound for `condExpFn μX gHat` without requiring any positive
lower bound on `g₀`. -/
theorem l2Norm_condExpFn_sub_le_tri (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    l2Norm PZ (condExpFn μX gHat f) ≤
      l2Norm (marginalXMeasure μX PZ g₀) f +
        l2Norm PZ (fun z ↦ condExpFn μX gHat f z - condExpFn μX g₀ f z) := by
  have hmem₀ := memLp_two_condExpFn_of_bdd μX PZ hg₀ hf hbdd
  have htri : l2Norm PZ (condExpFn μX gHat f) ≤
      l2Norm PZ (condExpFn μX g₀ f) +
        l2Norm PZ (fun z ↦ condExpFn μX gHat f z - condExpFn μX g₀ f z) := by
    have h1 := l2Norm_add_le hmem₀ ((memLp_two_condExpFn_of_bdd μX PZ hgHat hf hbdd).sub hmem₀)
    rwa [add_sub_cancel] at h1
  have hcontr : l2Norm PZ (condExpFn μX g₀ f) ≤ l2Norm (marginalXMeasure μX PZ g₀) f := by
    rw [l2Norm_def, l2Norm_def]
    exact Real.sqrt_le_sqrt (memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀
      (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hf hbdd) hf).2.2
  linarith

/-- Uniformly bounded functions satisfy the Hellinger `L²(PZ)` operator-difference bound
`‖(T̂ - T) h‖_{L²(PZ)} ≤ 2 C_H √(E_Z[H²(gHat(·|Z), g₀(·|Z))])` without requiring density bounds. -/
theorem l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {h : 𝒳 → ℝ} (hh : Measurable h) {C_H : ℝ} (hCH : 0 ≤ C_H) (hbdd : ∀ x, |h x| ≤ C_H) :
    l2Norm PZ (fun z ↦ condExpFn μX gHat h z - condExpFn μX g₀ h z) ≤
      2 * C_H * Real.sqrt (∫ z, InformationTheory.sqHellingerIntegral μX
        (fun x ↦ gHat x z) (fun x ↦ g₀ x z) ∂PZ) := by
  have hfib : ∀ z : 𝒵,
      (condExpFn μX gHat h z - condExpFn μX g₀ h z) ^ 2 ≤ (2 * C_H) ^ 2 *
        InformationTheory.sqHellingerIntegral μX (fun x ↦ gHat x z) (fun x ↦ g₀ x z) := fun z ↦ by
    have hgH_m : Measurable (fun x ↦ gHat x z) := hgHat.measurable.comp measurable_prodMk_right
    have hg₀_m : Measurable (fun x ↦ g₀ x z) := hg₀.measurable.comp measurable_prodMk_right
    have hH := integrable_density_mul_of_bdd μX hgHat hh hbdd z
    have h0 := integrable_density_mul_of_bdd μX hg₀ hh hbdd z
    have hl1 : |condExpFn μX gHat h z - condExpFn μX g₀ h z| ≤
        C_H * ∫ x, |gHat x z - g₀ x z| ∂μX := by
      rw [show condExpFn μX gHat h z - condExpFn μX g₀ h z = ∫ x, (gHat x z - g₀ x z) * h x ∂μX by
        simp only [condExpFn_apply]; rw [← integral_sub hH h0]
        exact integral_congr_ae (ae_of_all μX fun x ↦ by ring), ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono
        ((hH.sub h0).congr (ae_of_all μX fun x ↦ by dsimp only [Pi.sub_apply]; ring)).abs
        (((hgHat.integrable z).sub (hg₀.integrable z)).abs.const_mul C_H) fun x ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hbdd x) (abs_nonneg _))
    let u : 𝒳 → ℝ := fun x ↦ |Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)|
    let v : 𝒳 → ℝ := fun x ↦ Real.sqrt (gHat x z) + Real.sqrt (g₀ x z)
    have hv_pt : ∀ x, (v x) ^ 2 ≤ 2 * (gHat x z + g₀ x z) := fun x ↦ by
      dsimp only [v]
      nlinarith [sq_nonneg (Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)),
        Real.sq_sqrt (hgHat.nonneg x z), Real.sq_sqrt (hg₀.nonneg x z)]
    have hv_sq : Integrable (fun x ↦ (v x) ^ 2) μX :=
      (((hgHat.integrable z).add (hg₀.integrable z)).const_mul 2).mono'
        ((hgH_m.sqrt.add hg₀_m.sqrt).pow_const 2).aestronglyMeasurable
        (ae_of_all μX fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hv_pt x)
    have hv_le4 : ∫ x, (v x) ^ 2 ∂μX ≤ 4 := by
      calc ∫ x, (v x) ^ 2 ∂μX
          ≤ ∫ x, 2 * (gHat x z + g₀ x z) ∂μX :=
            integral_mono hv_sq (((hgHat.integrable z).add (hg₀.integrable z)).const_mul 2) hv_pt
        _ = 4 := by
            rw [integral_const_mul, integral_add (hgHat.integrable z) (hg₀.integrable z),
              hgHat.integral_eq_one z, hg₀.integral_eq_one z]; norm_num
    have hu : MemLp u 2 μX :=
      (memLp_two_iff_integrable_sq
        (continuous_abs.measurable.comp (hgH_m.sqrt.sub hg₀_m.sqrt)).aestronglyMeasurable).mpr
        ((InformationTheory.integrable_sq_sqrt_sub (fun x ↦ hgHat.nonneg x z)
          (fun x ↦ hg₀.nonneg x z) (hgHat.integrable z) (hg₀.integrable z)).congr
          (ae_of_all μX fun x ↦ by simp))
    have hv : MemLp v 2 μX :=
      (memLp_two_iff_integrable_sq (hgH_m.sqrt.add hg₀_m.sqrt).aestronglyMeasurable).mpr hv_sq
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv
    rw [show (fun x ↦ u x * v x) = fun x ↦ |gHat x z - g₀ x z| from funext fun x ↦ by
        dsimp only [u, v]
        rw [show gHat x z - g₀ x z = (Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)) *
            (Real.sqrt (gHat x z) + Real.sqrt (g₀ x z)) by
              conv_lhs => rw [← Real.sq_sqrt (hgHat.nonneg x z), ← Real.sq_sqrt (hg₀.nonneg x z)]
              ring, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))],
      show (∫ x, (u x) ^ 2 ∂μX) =
        InformationTheory.sqHellingerIntegral μX (fun x ↦ gHat x z) (fun x ↦ g₀ x z) by
          simp only [u, sq_abs, InformationTheory.sqHellingerIntegral_def]] at hcs
    have htv_sq : (∫ x, |gHat x z - g₀ x z| ∂μX) ^ 2 ≤
        4 * InformationTheory.sqHellingerIntegral μX (fun x ↦ gHat x z) (fun x ↦ g₀ x z) := by
      nlinarith [InformationTheory.sqHellingerIntegral_nonneg μX
        (fun x ↦ gHat x z) (fun x ↦ g₀ x z)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hl1 2; rw [sq_abs] at hsq
    nlinarith [sq_nonneg C_H]
  have hlhs_i : Integrable (fun z ↦ (condExpFn μX gHat h z - condExpFn μX g₀ h z) ^ 2) PZ := by
    simpa [Real.norm_eq_abs, sq_abs] using ((memLp_two_condExpFn_of_bdd μX PZ hgHat hh hbdd).sub
      (memLp_two_condExpFn_of_bdd μX PZ hg₀ hh hbdd)).integrable_sq
  have hH_m : Measurable (fun z ↦
      InformationTheory.sqHellingerIntegral μX (fun x ↦ gHat x z) (fun x ↦ g₀ x z)) := by
    simp_rw [InformationTheory.sqHellingerIntegral_def]
    exact ((hgHat.measurable.sqrt.sub
      hg₀.measurable.sqrt).pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  have hH_i : Integrable (fun z ↦
      InformationTheory.sqHellingerIntegral μX (fun x ↦ gHat x z) (fun x ↦ g₀ x z)) PZ := by
    refine Integrable.of_bound hH_m.aestronglyMeasurable 2 (ae_of_all PZ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (InformationTheory.sqHellingerIntegral_nonneg μX _ _),
      InformationTheory.sqHellingerIntegral_def]
    calc ∫ x, (Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)) ^ 2 ∂μX
        ≤ ∫ x, (gHat x z + g₀ x z) ∂μX :=
          integral_mono (InformationTheory.integrable_sq_sqrt_sub (fun x ↦ hgHat.nonneg x z)
            (fun x ↦ hg₀.nonneg x z) (hgHat.integrable z) (hg₀.integrable z))
            ((hgHat.integrable z).add (hg₀.integrable z)) fun x ↦ by
              rw [sub_sq, Real.sq_sqrt (hgHat.nonneg x z), Real.sq_sqrt (hg₀.nonneg x z)]
              linarith [mul_nonneg (Real.sqrt_nonneg (gHat x z)) (Real.sqrt_nonneg (g₀ x z))]
      _ = 2 := by
          rw [integral_add (hgHat.integrable z) (hg₀.integrable z), hgHat.integral_eq_one z,
            hg₀.integral_eq_one z]; norm_num
  have hH_nn : 0 ≤ ∫ z, InformationTheory.sqHellingerIntegral μX
      (fun x ↦ gHat x z) (fun x ↦ g₀ x z) ∂PZ :=
    integral_nonneg fun z ↦ InformationTheory.sqHellingerIntegral_nonneg μX _ _
  rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
    l2Norm_sq, mul_pow, Real.sq_sqrt hH_nn, ← integral_const_mul]
  exact integral_mono hlhs_i (hH_i.const_mul ((2 * C_H) ^ 2)) hfib

private lemma integrable_sq_sub_condExp_PXYZ (μX : Measure 𝒳) [SigmaFinite μX]
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ] {g : 𝒳 → 𝒵 → ℝ}
    (hg : IsCondDensity μX g) {C_Y C_H : ℝ} (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    {h : 𝒳 → ℝ} (hh : Measurable h) (hb : ∀ x, |h x| ≤ C_H) :
    Integrable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.2.1 - condExpFn μX g h p.2.2) ^ 2) PXYZ := by
  have hY : MemLp (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.1) 2 PXYZ :=
    MemLp.of_bound (measurable_fst.comp measurable_snd).aestronglyMeasurable C_Y
      (hY_bdd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)
  have hT : MemLp (fun p : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX g h p.2.2) 2 PXYZ :=
    MemLp.of_bound ((measurable_condExpFn μX hg hh).comp
      (measurable_snd.comp measurable_snd)).aestronglyMeasurable C_H
      (ae_of_all PXYZ fun p ↦ (Real.norm_eq_abs _).trans_le (abs_condExpFn_le μX hg hh hb p.2.2))
  simpa [Real.norm_eq_abs, sq_abs] using (hY.sub hT).integrable_sq

private lemma integrable_sq_sub_hPrev_PXYZ (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ] {h hPrev : 𝒳 → ℝ} (hh : Measurable h) (hhP : Measurable hPrev)
    {C_H C_P : ℝ} (hb : ∀ x, |h x| ≤ C_H) (hbP : ∀ x, |hPrev x| ≤ C_P) :
    Integrable (fun p : 𝒳 × ℝ × 𝒵 ↦ (h p.1 - hPrev p.1) ^ 2) PXYZ := by
  refine Integrable.of_bound (((hh.sub hhP).pow_const 2).comp measurable_fst).aestronglyMeasurable
    ((C_H + C_P) ^ 2) (ae_of_all PXYZ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by linarith [abs_sub (h p.1) (hPrev p.1), hb p.1, hbP p.1]) 2

/-- Deterministic Stage-2 excess-risk decomposition around a general measurable bounded center
`hPrev`, separating empirical risk difference, centered empirical deviations, `L¹(PZ)` operator
error on `h - hRef`, and the `L²(PZ)` Cauchy–Schwarz cross term on `hRef`. -/
theorem popTikhonovRisk_sub_le_emp_add_operator_err_centered (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) = PZ)
    {C_Y C_H C_P α : ℝ} (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hα : 0 ≤ α)
    {n : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵) {hPrev h hRef : 𝒳 → ℝ}
    (hhP : Measurable hPrev) (hh : Measurable h) (hhR : Measurable hRef)
    (hbP : ∀ x, |hPrev x| ≤ C_P) (hb : ∀ x, |h x| ≤ C_H) (hbR : ∀ x, |hRef x| ≤ C_H) :
    popTikhonovRisk μX PXYZ α g₀ hPrev h - popTikhonovRisk μX PXYZ α g₀ hPrev hRef ≤
      (empTikhonovRisk μX ω α gHat hPrev h - empTikhonovRisk μX ω α gHat hPrev hRef) +
      |empiricalExpectation ω (fun p ↦
          (p.2.1 - condExpFn μX gHat h p.2.2) ^ 2 -
            (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) -
        ∫ p, ((p.2.1 - condExpFn μX gHat h p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) ∂PXYZ| +
      α * |empiricalExpectation ω (fun p ↦
          (h p.1 - hPrev p.1) ^ 2 - (hRef p.1 - hPrev p.1) ^ 2) -
        ∫ p, ((h p.1 - hPrev p.1) ^ 2 - (hRef p.1 - hPrev p.1) ^ 2) ∂PXYZ| +
      (2 * C_Y + 4 * C_H) *
        ∫ z, |condExpFn μX gHat (fun x ↦ h x - hRef x) z -
          condExpFn μX g₀ (fun x ↦ h x - hRef x) z| ∂PZ +
      2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ h x - hRef x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) := by
  let L₀ : 𝒳 × ℝ × 𝒵 → ℝ := fun p ↦
    (p.2.1 - condExpFn μX g₀ h p.2.2) ^ 2 - (p.2.1 - condExpFn μX g₀ hRef p.2.2) ^ 2
  let LH : 𝒳 × ℝ × 𝒵 → ℝ := fun p ↦
    (p.2.1 - condExpFn μX gHat h p.2.2) ^ 2 - (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2
  let R : 𝒳 × ℝ × 𝒵 → ℝ := fun p ↦ (h p.1 - hPrev p.1) ^ 2 - (hRef p.1 - hPrev p.1) ^ 2
  have hL₀h := integrable_sq_sub_condExp_PXYZ μX PXYZ hg₀ hY_bdd hh hb
  have hL₀R := integrable_sq_sub_condExp_PXYZ μX PXYZ hg₀ hY_bdd hhR hbR
  have hLHh := integrable_sq_sub_condExp_PXYZ μX PXYZ hgHat hY_bdd hh hb
  have hLHR := integrable_sq_sub_condExp_PXYZ μX PXYZ hgHat hY_bdd hhR hbR
  have hRh := integrable_sq_sub_hPrev_PXYZ PXYZ hh hhP hb hbP
  have hRR := integrable_sq_sub_hPrev_PXYZ PXYZ hhR hhP hbR hbP
  have hpop_eq : popTikhonovRisk μX PXYZ α g₀ hPrev h -
      popTikhonovRisk μX PXYZ α g₀ hPrev hRef = (∫ p, L₀ p ∂PXYZ) + α * ∫ p, R p ∂PXYZ := by
    simp only [popTikhonovRisk_def, L₀, R]
    rw [integral_add hL₀h (hRh.const_mul α), integral_add hL₀R (hRR.const_mul α),
      integral_const_mul, integral_const_mul, integral_sub hL₀h hL₀R, integral_sub hRh hRR]; ring
  have hemp_eq : empTikhonovRisk μX ω α gHat hPrev h -
      empTikhonovRisk μX ω α gHat hPrev hRef =
      empiricalExpectation ω LH + α * empiricalExpectation ω R := by
    simp only [empTikhonovRisk_def, LH, R]
    rw [empiricalExpectation_add, empiricalExpectation_add, empiricalExpectation_const_mul,
      empiricalExpectation_const_mul, empiricalExpectation_sub, empiricalExpectation_sub]; ring
  have hdiff_split : (∫ p, L₀ p ∂PXYZ) - ∫ p, LH p ∂PXYZ = ∫ p, (L₀ p - LH p) ∂PXYZ :=
    (integral_sub (hL₀h.sub hL₀R) (hLHh.sub hLHR)).symm
  let φZ : 𝒳 × ℝ × 𝒵 → 𝒵 := fun p ↦ p.2.2
  have hφZ : Measurable φZ := measurable_snd.comp measurable_snd
  let dDiff : 𝒵 → ℝ := fun z ↦
    |condExpFn μX gHat (fun x ↦ h x - hRef x) z - condExpFn μX g₀ (fun x ↦ h x - hRef x) z|
  let dCross : 𝒵 → ℝ := fun z ↦
    |condExpFn μX gHat (fun x ↦ h x - hRef x) z *
      (condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z)|
  have hd_m : Measurable (fun x ↦ h x - hRef x) := hh.sub hhR
  have hd_b : ∀ x, |h x - hRef x| ≤ 2 * C_H := fun x ↦ by
    linarith [abs_sub (h x) (hRef x), hb x, hbR x]
  have hdDiff_m : Measurable dDiff := continuous_abs.measurable.comp
    ((measurable_condExpFn μX hgHat hd_m).sub (measurable_condExpFn μX hg₀ hd_m))
  have hdCross_m : Measurable dCross := continuous_abs.measurable.comp
    ((measurable_condExpFn μX hgHat hd_m).mul
      ((measurable_condExpFn μX hgHat hhR).sub (measurable_condExpFn μX hg₀ hhR)))
  have hdDiff_Z : Integrable dDiff PZ :=
    Integrable.of_bound hdDiff_m.aestronglyMeasurable (4 * C_H) (ae_of_all PZ fun z ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      linarith [abs_sub (condExpFn μX gHat (fun x ↦ h x - hRef x) z)
          (condExpFn μX g₀ (fun x ↦ h x - hRef x) z),
        abs_condExpFn_le μX hgHat hd_m hd_b z, abs_condExpFn_le μX hg₀ hd_m hd_b z])
  have hdCross_Z : Integrable dCross PZ :=
    Integrable.of_bound hdCross_m.aestronglyMeasurable (4 * C_H ^ 2) (ae_of_all PZ fun z ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
      have h1 := abs_condExpFn_le μX hgHat hd_m hd_b z
      have h2 : |condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z| ≤ 2 * C_H := by
        linarith [abs_sub (condExpFn μX gHat hRef z) (condExpFn μX g₀ hRef z),
          abs_condExpFn_le μX hgHat hhR hbR z, abs_condExpFn_le μX hg₀ hhR hbR z]
      nlinarith [abs_nonneg (condExpFn μX gHat (fun x ↦ h x - hRef x) z),
        abs_nonneg (condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z)])
  have hdDiff_P : Integrable (fun p ↦ (2 * C_Y + 4 * C_H) * dDiff (φZ p)) PXYZ :=
    ((integrable_map_measure hdDiff_m.aestronglyMeasurable hφZ.aemeasurable).mp
      (hPZ_map ▸ hdDiff_Z)).const_mul _
  have hdCross_P : Integrable (fun p ↦ 2 * dCross (φZ p)) PXYZ :=
    ((integrable_map_measure hdCross_m.aestronglyMeasurable hφZ.aemeasurable).mp
      (hPZ_map ▸ hdCross_Z)).const_mul _
  have hae_pt : ∀ᵐ p ∂PXYZ,
      L₀ p - LH p ≤ (2 * C_Y + 4 * C_H) * dDiff (φZ p) + 2 * dCross (φZ p) := by
    filter_upwards [hY_bdd] with p hpY
    dsimp only [L₀, LH, dDiff, dCross, φZ]
    rw [sq_sub_diff_eq_operator_err, ← condExpFn_sub μX hg₀ hh hhR hb hbR,
      ← condExpFn_sub μX hgHat hh hhR hb hbR]
    set a := condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 -
      condExpFn μX g₀ (fun x ↦ h x - hRef x) p.2.2
    set b := 2 * p.2.1 - condExpFn μX g₀ h p.2.2 - condExpFn μX g₀ hRef p.2.2 -
      condExpFn μX gHat h p.2.2 + condExpFn μX gHat hRef p.2.2
    have hb_le : |b| ≤ 2 * C_Y + 4 * C_H := abs_le.mpr ⟨by
      linarith [(abs_le.mp hpY).1, (abs_le.mp (abs_condExpFn_le μX hg₀ hh hb p.2.2)).2,
        (abs_le.mp (abs_condExpFn_le μX hg₀ hhR hbR p.2.2)).2,
        (abs_le.mp (abs_condExpFn_le μX hgHat hh hb p.2.2)).2,
        (abs_le.mp (abs_condExpFn_le μX hgHat hhR hbR p.2.2)).1], by
      linarith [(abs_le.mp hpY).2, (abs_le.mp (abs_condExpFn_le μX hg₀ hh hb p.2.2)).1,
        (abs_le.mp (abs_condExpFn_le μX hg₀ hhR hbR p.2.2)).1,
        (abs_le.mp (abs_condExpFn_le μX hgHat hh hb p.2.2)).1,
        (abs_le.mp (abs_condExpFn_le μX hgHat hhR hbR p.2.2)).2]⟩
    have ht1 : a * b ≤ (2 * C_Y + 4 * C_H) * |a| :=
      (le_abs_self _).trans ((abs_mul a b).le.trans
        ((mul_le_mul_of_nonneg_left hb_le (abs_nonneg a)).trans_eq (mul_comm _ _)))
    have ht2 : 2 * condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 *
          (condExpFn μX g₀ hRef p.2.2 - condExpFn μX gHat hRef p.2.2) ≤
        2 * |condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 *
          (condExpFn μX gHat hRef p.2.2 - condExpFn μX g₀ hRef p.2.2)| := by
      have hneg := neg_le_abs (condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 *
        (condExpFn μX gHat hRef p.2.2 - condExpFn μX g₀ hRef p.2.2))
      rw [show 2 * condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 *
          (condExpFn μX g₀ hRef p.2.2 - condExpFn μX gHat hRef p.2.2) =
        -(2 * (condExpFn μX gHat (fun x ↦ h x - hRef x) p.2.2 *
          (condExpFn μX gHat hRef p.2.2 - condExpFn μX g₀ hRef p.2.2))) by ring]
      linarith
    linarith
  have hop_le : ∫ p, (L₀ p - LH p) ∂PXYZ ≤
      (2 * C_Y + 4 * C_H) * ∫ z, dDiff z ∂PZ +
      2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ h x - hRef x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) := by
    have h1' : ∫ p, (L₀ p - LH p) ∂PXYZ ≤
        (2 * C_Y + 4 * C_H) * (∫ p, dDiff (φZ p) ∂PXYZ) + 2 * ∫ p, dCross (φZ p) ∂PXYZ := by
      simpa only [Pi.add_apply, Pi.sub_apply, integral_add hdDiff_P hdCross_P,
        integral_const_mul] using integral_mono_ae ((hL₀h.sub hL₀R).sub (hLHh.sub hLHR))
        (hdDiff_P.add hdCross_P) hae_pt
    have hm1 : ∫ p, dDiff (φZ p) ∂PXYZ = ∫ z, dDiff z ∂PZ := by
      rw [← hPZ_map, integral_map hφZ.aemeasurable hdDiff_m.aestronglyMeasurable]
    have hm2 : ∫ p, dCross (φZ p) ∂PXYZ = ∫ z, dCross z ∂PZ := by
      rw [← hPZ_map, integral_map hφZ.aemeasurable hdCross_m.aestronglyMeasurable]
    have hcs : ∫ z, dCross z ∂PZ ≤
        l2Norm PZ (condExpFn μX gHat (fun x ↦ h x - hRef x)) *
          l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) :=
      integral_abs_mul_le_l2Norm_mul (memLp_two_condExpFn_of_bdd μX PZ hgHat hd_m hd_b)
        ((memLp_two_condExpFn_of_bdd μX PZ hgHat hhR hbR).sub
          (memLp_two_condExpFn_of_bdd μX PZ hg₀ hhR hbR))
    rw [hm1, hm2] at h1'; rw [mul_assoc]; linarith
  have hdevL : (∫ p, LH p ∂PXYZ) - empiricalExpectation ω LH ≤
      |empiricalExpectation ω LH - ∫ p, LH p ∂PXYZ| := by rw [abs_sub_comm]; exact le_abs_self _
  have hdevR : α * ((∫ p, R p ∂PXYZ) - empiricalExpectation ω R) ≤
      α * |empiricalExpectation ω R - ∫ p, R p ∂PXYZ| :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hα
  linarith

/-- Deterministic Stage-2 excess-risk decomposition for non-iterative Tikhonov regularization
(`hPrev = 0`). -/
theorem popTikhonovRisk_sub_le_emp_add_operator_err (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) = PZ)
    {C_Y C_H α : ℝ} (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hα : 0 ≤ α)
    {n : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵) {h hRef : 𝒳 → ℝ}
    (hh : Measurable h) (hhR : Measurable hRef)
    (hb : ∀ x, |h x| ≤ C_H) (hbR : ∀ x, |hRef x| ≤ C_H) :
    popTikhonovRisk μX PXYZ α g₀ 0 h - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
      (empTikhonovRisk μX ω α gHat 0 h - empTikhonovRisk μX ω α gHat 0 hRef) +
      |empiricalExpectation ω (fun p ↦
          (p.2.1 - condExpFn μX gHat h p.2.2) ^ 2 -
            (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) -
        ∫ p, ((p.2.1 - condExpFn μX gHat h p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) ∂PXYZ| +
      α * |empiricalExpectation ω (fun p ↦ (h p.1) ^ 2 - (hRef p.1) ^ 2) -
        ∫ p, ((h p.1) ^ 2 - (hRef p.1) ^ 2) ∂PXYZ| +
      (2 * C_Y + 4 * C_H) *
        ∫ z, |condExpFn μX gHat (fun x ↦ h x - hRef x) z -
          condExpFn μX g₀ (fun x ↦ h x - hRef x) z| ∂PZ +
      2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ h x - hRef x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) := by
  have hb0 : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ 0 := fun _ ↦ by simp
  have h0 := popTikhonovRisk_sub_le_emp_add_operator_err_centered μX PZ hg₀ hgHat PXYZ hPZ_map
    hY_bdd hα ω (hPrev := (0 : 𝒳 → ℝ)) measurable_zero hh hhR hb0 hb hbR
  simpa only [Pi.zero_apply, sub_zero] using h0

end DeterministicStageTwo

/-! ### 3. High-Probability Stage-2 Localized Excess Risk Bounds -/

section StageTwoLocalization

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private def clipReal (B u : ℝ) : ℝ := max (-B) (min B u)

private lemma abs_clipReal_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |clipReal B u| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clipReal_eq_self {B u : ℝ} (hu : |u| ≤ B) : clipReal B u = u := by
  have h := abs_le.mp hu; simp [clipReal, min_eq_right h.2, max_eq_right h.1]

private lemma abs_clipReal_sub_le (B u v : ℝ) : |clipReal B u - clipReal B v| ≤ |u - v| := by
  have hmin : ∀ a b : ℝ, |min B a - min B b| ≤ |a - b| := fun a b ↦
    have h1 : ∀ x y : ℝ, min B x - min B y ≤ |x - y| := fun x y ↦ by
      rcases le_total B y with h | h
      · rw [min_eq_left h]; linarith [min_le_left B x, abs_nonneg (x - y)]
      · rw [min_eq_right h]; linarith [min_le_right B x, le_abs_self (x - y)]
    abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  have hmax : ∀ a b : ℝ, |max (-B) a - max (-B) b| ≤ |a - b| := fun a b ↦
    have h1 : ∀ x y : ℝ, max (-B) x - max (-B) y ≤ |x - y| := fun x y ↦ by
      rcases le_total (-B) x with h | h
      · rw [max_eq_right h]; linarith [le_max_right (-B) y, le_abs_self (x - y)]
      · rw [max_eq_left h]; linarith [le_max_left (-B) y, abs_nonneg (x - y)]
    abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  exact (hmax _ _).trans (hmin u v)

private lemma map_projX_eq_of_map_projXZ (μX : Measure 𝒳) (PZ : Measure 𝒵)
    {g₀ : 𝒳 → 𝒵 → ℝ} (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀) :
    PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
  ext s hs
  have hφXZ : Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply measurable_fst hs, marginalXMeasure_def,
    Measure.map_apply measurable_fst hs, ← hjoint, Measure.map_apply hφXZ (measurable_fst hs)]; rfl

private lemma hasCountablePointwiseDense_condExpFn_image (μX : Measure 𝒳)
    {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) {ℋ : Set (𝒳 → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {C_H : ℝ} (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) :
    HasCountablePointwiseDense (condExpFn μX g '' ℋ) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  refine ⟨condExpFn μX g '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := hlim h hh
  refine ⟨fun k ↦ condExpFn μX g (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
  simp only [condExpFn_apply]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ C_H * g x z)
    (fun k ↦ ((hg.measurable.comp measurable_prodMk_right).mul
      (hmeas _ (hsub (hu k)))).aestronglyMeasurable) ((hg.integrable z).const_mul C_H)
    (fun k ↦ ae_of_all μX fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbdd _ (hsub (hu k)) x) (hg.nonneg x z))
    (ae_of_all μX fun x ↦ tendsto_const_nhds.mul (hu_lim x))

private lemma hasCountablePointwiseDense_comp {Ω β : Type*} (φ : Ω → β) {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) :
    HasCountablePointwiseDense ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun g : β → ℝ ↦ g ∘ φ) '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := hlim g hg
  exact ⟨fun k ↦ u k ∘ φ, fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ hu_lim (φ ω)⟩

private lemma l2Norm_comp_measurePreserving {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure β} {φ : Ω → β} (hmp : MeasurePreserving φ P Q)
    {g : β → ℝ} (hg : Measurable g) : l2Norm P (g ∘ φ) = l2Norm Q g := by
  rw [l2Norm_def, l2Norm_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable]; rfl

private lemma isCriticalRadius_comp_measurePreserving {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {Q : Measure β}
    [IsProbabilityMeasure Q] {φ : Ω → β} (hmp : MeasurePreserving φ P Q)
    {n : ℕ} {𝒢 : Set (β → ℝ)} (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, Measurable g) {B : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ y, |g y| ≤ B)
    {δ : ℝ} (hcrit : IsCriticalRadius Q n 𝒢 δ) :
    IsCriticalRadius P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) δ := by
  refine ⟨hcrit.1, ?_⟩
  let S : Set (β → ℝ) := { g ∈ symmStarHull 𝒢 | l2Norm Q g ≤ δ }
  have hsymm : symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) =
      (fun g : β → ℝ ↦ g ∘ φ) '' symmStarHull 𝒢 := by
    ext f; simp only [mem_symmStarHull_iff, mem_image]
    exact ⟨by rintro ⟨γ, hγ, _, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
              exact ⟨fun y ↦ γ * (g₁ y - g₂ y), ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩
              exact ⟨γ, hγ, g₁ ∘ φ, ⟨g₁, hg₁, rfl⟩, g₂ ∘ φ, ⟨g₂, hg₂, rfl⟩, rfl⟩⟩
  have hball : { f ∈ symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) | l2Norm P f ≤ δ } =
      (fun g : β → ℝ ↦ g ∘ φ) '' S := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨hf, hfl2⟩; rw [hsymm] at hf; obtain ⟨g, hg, rfl⟩ := hf
      exact ⟨g, ⟨hg, (l2Norm_comp_measurePreserving hmp
        (measurable_of_mem_symmStarHull hmeas hg)) ▸ hfl2⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hgl2⟩, rfl⟩
      exact ⟨hsymm ▸ mem_image_of_mem _ hg,
        (l2Norm_comp_measurePreserving hmp (measurable_of_mem_symmStarHull hmeas hg)).symm ▸ hgl2⟩
  obtain ⟨𝒟, h𝒟_sub, h𝒟_cnt, h𝒟_lim⟩ :=
    hasCountablePointwiseDense_l2Ball_of_starShaped Q (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg)
      (hasCountablePointwiseDense_symmStarHull hsep)
      (fun _ hg ↦ measurable_of_mem_symmStarHull hmeas hg)
      (fun _ hg y ↦ abs_le_of_mem_symmStarHull hbdd hg y) hcrit.1
  have hrad_m : Measurable (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) := by
    rw [show (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) =
        absEmpiricalRademacherComplexity 𝒟 from funext fun y ↦
      absEmpiricalRademacherComplexity_eq_of_pointwiseDense h𝒟_sub
        (fun g hg z ↦ abs_le_of_mem_symmStarHull hbdd hg.1 z) h𝒟_lim y]
    exact measurable_absEmpiricalRademacherComplexity h𝒟_cnt
      (fun g hg ↦ measurable_of_mem_symmStarHull hmeas (h𝒟_sub hg).1)
  have hmp_pi := measurePreserving_pi (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ Q) (fun _ ↦ hmp)
  have hrad_pt : ∀ ω : Fin n → Ω,
      absEmpiricalRademacherComplexity ((fun g : β → ℝ ↦ g ∘ φ) '' S) ω =
        absEmpiricalRademacherComplexity S (fun i ↦ φ (ω i)) := fun ω ↦ by
    simp only [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, Set.image_image]; rfl
  rw [hball, absPopulationRademacherComplexity_def]; simp_rw [hrad_pt]
  rw [← integral_map hmp_pi.measurable.aemeasurable hrad_m.aestronglyMeasurable, hmp_pi.map_eq]
  exact hcrit.2

private lemma measurableSet_lipschitz_localized_good {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) {ℱ : Set (Ω → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B L δ c : ℝ} (hL : 0 < L) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {f₀ : Ω → ℝ} (hf₀ : f₀ ∈ ℱ)
    {ℓ : Ω → ℝ → ℝ} (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    (hℓf_m : ∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x))) :
    MeasurableSet { ω : Fin n → Ω | ∀ f ∈ ℱ,
      |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
        ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ c * (δ * l2Norm μ (f - f₀) + δ ^ 2) } := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  have heq : { ω : Fin n → Ω | ∀ f ∈ ℱ,
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
          ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ c * (δ * l2Norm μ (f - f₀) + δ ^ 2) } =
      ⋂ f ∈ 𝒟, { ω : Fin n → Ω |
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
          ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ c * (δ * l2Norm μ (f - f₀) + δ ^ 2) } := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hω f hf ↦ hω f (hsub hf), fun hω f hf ↦ ?_⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    have hℓ_lim : ∀ x, Tendsto (fun k ↦ ℓ x (u k x) - ℓ x (f₀ x)) atTop
        (𝓝 (ℓ x (f x) - ℓ x (f₀ x))) := fun x ↦ by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun k ↦ L * |u k x - f x|) atTop (𝓝 0) := by
        simpa using ((hu_lim x).sub (tendsto_const_nhds (x := f x))).abs.const_mul L
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]; exact hℓ_lip x (u k x) (f x))
        h0
    have hemp_lim : Tendsto (fun k ↦ empiricalExpectation ω (fun x ↦ ℓ x (u k x) - ℓ x (f₀ x)))
        atTop (𝓝 (empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)))) := by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hℓ_lim (ω i))
    have hint_lim : Tendsto (fun k ↦ ∫ x, (ℓ x (u k x) - ℓ x (f₀ x)) ∂μ) atTop
        (𝓝 (∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ L * (2 * B))
        (fun k ↦ ((hℓf_m _ (hsub (hu k))).sub (hℓf_m f₀ hf₀)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ae_of_all μ fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hℓ_lip x _ _).trans (mul_le_mul_of_nonneg_left
            (by linarith [abs_sub (u k x) (f₀ x), hbdd _ (hsub (hu k)) x, hbdd f₀ hf₀ x]) hL.le))
        (ae_of_all μ hℓ_lim)
    have hl2_lim : Tendsto (fun k ↦ l2Norm μ (u k - f₀)) atTop (𝓝 (l2Norm μ (f - f₀))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <|
        tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
          (fun k ↦ (((hmeas _ (hsub (hu k))).sub (hmeas f₀ hf₀)).pow_const 2).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ ae_of_all μ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              dsimp only [Pi.sub_apply]
              linarith [abs_sub (u k x) (f₀ x), hbdd _ (hsub (hu k)) x, hbdd f₀ hf₀ x]) 2)
          (ae_of_all μ fun x ↦ ((hu_lim x).sub tendsto_const_nhds).pow 2)
    exact le_of_tendsto_of_tendsto (hemp_lim.sub hint_lim).abs
      (((hl2_lim.const_mul δ).add tendsto_const_nhds).const_mul c)
      (Eventually.of_forall fun k ↦ hω (u k) (hu k))
  rw [heq]
  exact MeasurableSet.biInter hcnt fun f hf ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_empiricalExpectation
      ((hℓf_m f (hsub hf)).sub (hℓf_m f₀ hf₀))).sub measurable_const)) measurable_const

/-- High-probability Stage-2 localized excess-risk bound around a fixed measurable bounded center
`hPrev` (`|hPrev x| ≤ C_P`), holding simultaneously for all empirical Tikhonov minimizers. -/
theorem stageTwo_excess_risk_bound_centered (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H C_P α δ_H : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hCP : 0 ≤ C_P) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n : ℕ} (hn : 0 < n)
    {ℋ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hPrev hRef : 𝒳 → ℝ} (hhP : Measurable hPrev) (hbP : ∀ x, |hPrev x| ≤ C_P) (hhRef : hRef ∈ ℋ)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_H)
    (hcrit_Z : IsCriticalRadius PZ n (condExpFn μX gHat '' ℋ) δ_H)
    (hnδ : 2 * Real.log (2 + C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2) :
    1 - 4 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        { ω | ∀ hHat, IsEmpTikhonovMinimizer μX ω α gHat ℋ hPrev hHat →
          popTikhonovRisk μX PXYZ α g₀ hPrev hHat - popTikhonovRisk μX PXYZ α g₀ hPrev hRef ≤
            64 * (C_Y + C_H) *
              (δ_H * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ_H ^ 2) +
            64 * (C_H + C_P) * α *
              (δ_H * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ_H ^ 2) +
            (2 * C_Y + 4 * C_H) *
              ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
                condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
            2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
              l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) } := by
  let Pn : Measure (Fin n → 𝒳 × ℝ × 𝒵) := Measure.pi fun _ : Fin n ↦ PXYZ
  let PX : Measure 𝒳 := marginalXMeasure μX PZ g₀
  have hPX_prob : IsProbabilityMeasure PX := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  let φX : 𝒳 × ℝ × 𝒵 → 𝒳 := Prod.fst
  let φZ : 𝒳 × ℝ × 𝒵 → 𝒵 := fun p ↦ p.2.2
  have hmpX : MeasurePreserving φX PXYZ PX :=
    ⟨measurable_fst, map_projX_eq_of_map_projXZ μX PZ PXYZ hjoint⟩
  have hmpZ : MeasurePreserving φZ PXYZ PZ :=
    ⟨measurable_snd.comp measurable_snd, map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint⟩
  let ℱ_Z : Set (𝒳 × ℝ × 𝒵 → ℝ) := (fun f : 𝒵 → ℝ ↦ f ∘ φZ) '' (condExpFn μX gHat '' ℋ)
  let ℱ_X : Set (𝒳 × ℝ × 𝒵 → ℝ) := (fun h : 𝒳 → ℝ ↦ h ∘ φX) '' ℋ
  let ℓ_Z : (𝒳 × ℝ × 𝒵) → ℝ → ℝ := fun p u ↦ (clipReal C_Y p.2.1 - clipReal C_H u) ^ 2
  let ℓ_X : (𝒳 × ℝ × 𝒵) → ℝ → ℝ := fun p u ↦ (clipReal C_H u - hPrev p.1) ^ 2
  have hclip_m : Measurable (clipReal C_H) :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hℓZ_lip : ∀ p u v, |ℓ_Z p u - ℓ_Z p v| ≤ (2 * (C_Y + C_H)) * |u - v| := fun p u v ↦ by
    dsimp only [ℓ_Z]
    rw [show (clipReal C_Y p.2.1 - clipReal C_H u) ^ 2 - (clipReal C_Y p.2.1 - clipReal C_H v) ^ 2 =
      (clipReal C_H v - clipReal C_H u) * (2 * clipReal C_Y p.2.1 - clipReal C_H u -
        clipReal C_H v) by ring, abs_mul, abs_sub_comm, mul_comm (2 * (C_Y + C_H))]
    have h1 := abs_le.mp (abs_clipReal_le hCY p.2.1)
    have h2 := abs_le.mp (abs_clipReal_le hCH.le u); have h3 := abs_le.mp (abs_clipReal_le hCH.le v)
    exact mul_le_mul (abs_clipReal_sub_le C_H u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (abs_nonneg _)
  have hℓX_lip : ∀ p u v, |ℓ_X p u - ℓ_X p v| ≤ (2 * (C_H + C_P)) * |u - v| := fun p u v ↦ by
    dsimp only [ℓ_X]
    rw [show (clipReal C_H u - hPrev p.1) ^ 2 - (clipReal C_H v - hPrev p.1) ^ 2 =
      (clipReal C_H u - clipReal C_H v) * (clipReal C_H u + clipReal C_H v - 2 * hPrev p.1) by
        ring, abs_mul, mul_comm (2 * (C_H + C_P))]
    have h1 := abs_le.mp (abs_clipReal_le hCH.le u); have h2 := abs_le.mp (abs_clipReal_le hCH.le v)
    have h3 := abs_le.mp (hbP p.1)
    exact mul_le_mul (abs_clipReal_sub_le C_H u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (abs_nonneg _)
  have hT_sep := hasCountablePointwiseDense_condExpFn_image μX hgHat hsep hmeas hbdd
  have hT_m : ∀ f ∈ condExpFn μX gHat '' ℋ, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩; exact measurable_condExpFn μX hgHat (hmeas h hh)
  have hT_b : ∀ f ∈ condExpFn μX gHat '' ℋ, ∀ z, |f z| ≤ C_H := by
    rintro _ ⟨h, hh, rfl⟩ z; exact abs_condExpFn_le μX hgHat (hmeas h hh) (hbdd h hh) z
  have hFZ_m : ∀ f ∈ ℱ_Z, Measurable f := by
    rintro _ ⟨f, hf, rfl⟩; exact (hT_m f hf).comp hmpZ.measurable
  have hFX_m : ∀ f ∈ ℱ_X, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩; exact (hmeas h hh).comp hmpX.measurable
  have hFZ_b : ∀ f ∈ ℱ_Z, ∀ p, |f p| ≤ C_H := by rintro _ ⟨f, hf, rfl⟩ p; exact hT_b f hf (φZ p)
  have hFX_b : ∀ f ∈ ℱ_X, ∀ p, |f p| ≤ C_H := by rintro _ ⟨h, hh, rfl⟩ p; exact hbdd h hh (φX p)
  have hℓZ_m : ∀ u, Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ ℓ_Z p u) := fun _ ↦
    ((measurable_const.max (measurable_const.min (measurable_fst.comp measurable_snd))).sub
      measurable_const).pow_const 2
  have hℓX_m : ∀ u, Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ ℓ_X p u) := fun _ ↦
    (measurable_const.sub (hhP.comp measurable_fst)).pow_const 2
  have hconc_Z := measureReal_iSup_lipschitz_localized_le PXYZ hn
    (hasCountablePointwiseDense_comp φZ hT_sep) hFZ_m hCH hFZ_b
    (mem_image_of_mem _ (mem_image_of_mem _ hhRef)) hℓZ_m (by positivity : 0 < 2 * (C_Y + C_H))
    hℓZ_lip (isCriticalRadius_comp_measurePreserving hmpZ hT_sep hT_m hT_b hcrit_Z) hnδ
  have hconc_X := measureReal_iSup_lipschitz_localized_le PXYZ hn
    (hasCountablePointwiseDense_comp φX hsep) hFX_m hCH hFX_b (mem_image_of_mem _ hhRef)
    hℓX_m (by positivity : 0 < 2 * (C_H + C_P)) hℓX_lip
    (isCriticalRadius_comp_measurePreserving hmpX hsep hmeas hbdd hcrit_X) hnδ
  let f₀Z : 𝒳 × ℝ × 𝒵 → ℝ := condExpFn μX gHat hRef ∘ φZ
  let f₀X : 𝒳 × ℝ × 𝒵 → ℝ := hRef ∘ φX
  let Good_Z : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∀ f ∈ ℱ_Z,
    |empiricalExpectation ω (fun x ↦ ℓ_Z x (f x) - ℓ_Z x (f₀Z x)) -
      ∫ x, (ℓ_Z x (f x) - ℓ_Z x (f₀Z x)) ∂PXYZ| ≤
      32 * (2 * (C_Y + C_H)) * (δ_H * l2Norm PXYZ (f - f₀Z) + δ_H ^ 2) }
  let Good_X : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∀ f ∈ ℱ_X,
    |empiricalExpectation ω (fun x ↦ ℓ_X x (f x) - ℓ_X x (f₀X x)) -
      ∫ x, (ℓ_X x (f x) - ℓ_X x (f₀X x)) ∂PXYZ| ≤
      32 * (2 * (C_H + C_P)) * (δ_H * l2Norm PXYZ (f - f₀X) + δ_H ^ 2) }
  let Bad_Y : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∃ i : Fin n, ¬|(ω i).2.1| ≤ C_Y }
  have hGoodZ_m : MeasurableSet Good_Z := measurableSet_lipschitz_localized_good PXYZ n
    (hasCountablePointwiseDense_comp φZ hT_sep) hFZ_m (by positivity) hFZ_b
    (mem_image_of_mem _ (mem_image_of_mem _ hhRef)) hℓZ_lip
    (fun f hf ↦ ((measurable_const.max (measurable_const.min
      (measurable_fst.comp measurable_snd))).sub (hclip_m.comp (hFZ_m f hf))).pow_const 2)
  have hGoodX_m : MeasurableSet Good_X := measurableSet_lipschitz_localized_good PXYZ n
    (hasCountablePointwiseDense_comp φX hsep) hFX_m (by positivity) hFX_b
    (mem_image_of_mem _ hhRef) hℓX_lip
    (fun f hf ↦ ((hclip_m.comp (hFX_m f hf)).sub (hhP.comp hmpX.measurable)).pow_const 2)
  have hBadY_zero : Pn.real Bad_Y = 0 := by
    have hae : ∀ᵐ ω ∂Pn, ∀ i : Fin n, |(ω i).2.1| ≤ C_Y := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ PXYZ) i).map_eq.symm ▸ hY_bdd)
    have hnull : Pn Bad_Y = 0 := by
      rw [show Bad_Y = { ω | ¬∀ i : Fin n, |(ω i).2.1| ≤ C_Y } by ext ω; simp [Bad_Y]]
      exact ae_iff.mp hae
    simp [measureReal_def, hnull]
  have hexp_eq : -(1 / 40 : ℝ) * (n : ℝ) * δ_H ^ 2 / (1 + C_H) =
      -((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H))) := by
    field_simp [(by positivity : (0 : ℝ) < 1 + C_H).ne']
  have hBadZ_le : Pn.real Good_Zᶜ ≤ 2 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))) := by
    rw [probReal_compl_eq_one_sub hGoodZ_m]; rw [hexp_eq] at hconc_Z; linarith
  have hBadX_le : Pn.real Good_Xᶜ ≤ 2 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))) := by
    rw [probReal_compl_eq_one_sub hGoodX_m]; rw [hexp_eq] at hconc_X; linarith
  let Good : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
    { ω | ∀ hHat, IsEmpTikhonovMinimizer μX ω α gHat ℋ hPrev hHat →
      popTikhonovRisk μX PXYZ α g₀ hPrev hHat - popTikhonovRisk μX PXYZ α g₀ hPrev hRef ≤
        64 * (C_Y + C_H) *
          (δ_H * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ_H ^ 2) +
        64 * (C_H + C_P) * α *
          (δ_H * l2Norm PX (fun x ↦ hHat x - hRef x) + δ_H ^ 2) +
        (2 * C_Y + 4 * C_H) *
          ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
            condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
        2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
          l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) }
  have hGood_sub : (Bad_Y ∪ (Good_Zᶜ ∪ Good_Xᶜ))ᶜ ⊆ Good := by
    intro ω hω hHat hmin
    have hωY : ∀ i : Fin n, |(ω i).2.1| ≤ C_Y := fun i ↦ by by_contra h; exact hω (Or.inl ⟨i, h⟩)
    have hωZ : ω ∈ Good_Z := by by_contra h; exact hω (Or.inr (Or.inl h))
    have hωX : ω ∈ Good_X := by by_contra h; exact hω (Or.inr (Or.inr h))
    have hhH : hHat ∈ ℋ := hmin.1
    have hemp_le : empTikhonovRisk μX ω α gHat hPrev hHat -
        empTikhonovRisk μX ω α gHat hPrev hRef ≤ 0 := sub_nonpos.mpr (hmin.2 hRef hhRef)
    have hdet := popTikhonovRisk_sub_le_emp_add_operator_err_centered μX PZ hg₀ hgHat PXYZ
      hmpZ.map_eq hY_bdd hα ω hhP (hmeas hHat hhH) (hmeas hRef hhRef) hbP (hbdd hHat hhH)
      (hbdd hRef hhRef)
    have hZb := hωZ (condExpFn μX gHat hHat ∘ φZ) (mem_image_of_mem _ (mem_image_of_mem _ hhH))
    have hXb := hωX (hHat ∘ φX) (mem_image_of_mem _ hhH)
    have hZ_pt : ∀ p : 𝒳 × ℝ × 𝒵, |p.2.1| ≤ C_Y →
        ℓ_Z p ((condExpFn μX gHat hHat ∘ φZ) p) - ℓ_Z p (f₀Z p) =
          (p.2.1 - condExpFn μX gHat hHat p.2.2) ^ 2 -
            (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2 := fun p hp ↦ by
      dsimp only [ℓ_Z, f₀Z, φZ, Function.comp_apply]
      rw [clipReal_eq_self hp,
        clipReal_eq_self (abs_condExpFn_le μX hgHat (hmeas hHat hhH) (hbdd hHat hhH) _),
        clipReal_eq_self (abs_condExpFn_le μX hgHat (hmeas hRef hhRef) (hbdd hRef hhRef) _)]
    have hZ_emp : empiricalExpectation ω (fun x ↦
          ℓ_Z x ((condExpFn μX gHat hHat ∘ φZ) x) - ℓ_Z x (f₀Z x)) =
        empiricalExpectation ω (fun p ↦ (p.2.1 - condExpFn μX gHat hHat p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hZ_pt (ω i) (hωY i)
    have hZ_int : ∫ x, (ℓ_Z x ((condExpFn μX gHat hHat ∘ φZ) x) - ℓ_Z x (f₀Z x)) ∂PXYZ =
        ∫ p, ((p.2.1 - condExpFn μX gHat hHat p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) ∂PXYZ :=
      integral_congr_ae (hY_bdd.mono fun p hp ↦ hZ_pt p hp)
    have hZ_l2 : l2Norm PXYZ (condExpFn μX gHat hHat ∘ φZ - f₀Z) =
        l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) := by
      rw [show condExpFn μX gHat hHat ∘ φZ - f₀Z =
          (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) ∘ φZ from funext fun p ↦ by
            simp only [Pi.sub_apply, Function.comp_apply, f₀Z]
            exact (condExpFn_sub μX hgHat (hmeas hHat hhH) (hmeas hRef hhRef) (hbdd hHat hhH)
              (hbdd hRef hhRef) (φZ p)).symm]
      exact l2Norm_comp_measurePreserving hmpZ
        (measurable_condExpFn μX hgHat ((hmeas hHat hhH).sub (hmeas hRef hhRef)))
    have hX_fn : (fun p : 𝒳 × ℝ × 𝒵 ↦ ℓ_X p ((hHat ∘ φX) p) - ℓ_X p (f₀X p)) =
        fun p ↦ (hHat p.1 - hPrev p.1) ^ 2 - (hRef p.1 - hPrev p.1) ^ 2 := funext fun p ↦ by
      dsimp only [ℓ_X, f₀X, φX, Function.comp_apply]
      rw [clipReal_eq_self (hbdd hHat hhH p.1), clipReal_eq_self (hbdd hRef hhRef p.1)]
    have hX_l2 : l2Norm PXYZ (hHat ∘ φX - f₀X) = l2Norm PX (fun x ↦ hHat x - hRef x) :=
      l2Norm_comp_measurePreserving hmpX ((hmeas hHat hhH).sub (hmeas hRef hhRef))
    rw [hZ_emp, hZ_int, hZ_l2] at hZb; rw [hX_fn, hX_l2] at hXb
    have hX_sc := mul_le_mul_of_nonneg_left hXb hα
    linarith [show 32 * (2 * (C_Y + C_H)) = 64 * (C_Y + C_H) by ring,
      show α * (32 * (2 * (C_H + C_P)) * (δ_H * l2Norm PX (fun x ↦ hHat x - hRef x) + δ_H ^ 2)) =
        64 * (C_H + C_P) * α * (δ_H * l2Norm PX (fun x ↦ hHat x - hRef x) + δ_H ^ 2) by ring]
  have huniv : univ ⊆ Good ∪ (Bad_Y ∪ (Good_Zᶜ ∪ Good_Xᶜ)) := fun ω _ ↦
    (em (ω ∈ Bad_Y ∪ (Good_Zᶜ ∪ Good_Xᶜ))).elim Or.inr fun h ↦ Or.inl (hGood_sub h)
  linarith [(probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _)),
    measureReal_union_le (μ := Pn) Bad_Y (Good_Zᶜ ∪ Good_Xᶜ),
    measureReal_union_le (μ := Pn) Good_Zᶜ Good_Xᶜ]

/-- High-probability Stage-2 localized excess-risk bound for non-iterative Tikhonov regularization
(`hPrev = 0`), holding simultaneously for all empirical Tikhonov minimizers. -/
theorem stageTwo_excess_risk_bound (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α δ_H : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n : ℕ} (hn : 0 < n)
    {ℋ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hRef : 𝒳 → ℝ} (hhRef : hRef ∈ ℋ)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_H)
    (hcrit_Z : IsCriticalRadius PZ n (condExpFn μX gHat '' ℋ) δ_H)
    (hnδ : 2 * Real.log (2 + C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2) :
    1 - 4 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        { ω | ∀ hHat, IsEmpTikhonovMinimizer μX ω α gHat ℋ 0 hHat →
          popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
            64 * (C_Y + C_H) *
              (δ_H * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ_H ^ 2) +
            64 * C_H * α *
              (δ_H * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ_H ^ 2) +
            (2 * C_Y + 4 * C_H) *
              ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
                condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
            2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
              l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) } := by
  have hb0 : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ 0 := fun _ ↦ by simp
  simpa only [add_zero] using stageTwo_excess_risk_bound_centered μX PZ hg₀ hgHat PXYZ hjoint hCY
    hCH le_rfl hα hY_bdd hn hsep hmeas hbdd (hPrev := (0 : 𝒳 → ℝ)) measurable_zero hb0 hhRef
    hcrit_X hcrit_Z hnδ

end StageTwoLocalization

/-! ### 4. Quadratic-to-Rate Solvers and Product-Measure Union-Bound Helpers -/

section AlgebraicSolversAndProductMeasure

/-- Quadratic-to-rate solver for MLE-based Stage-2 inequalities: from
`α * x ^ 2 ≤ A₁ * δ_H * x + A₂ * δ_H ^ 2 + A₃ * r_G * x + B_bias` with `0 < α ≤ 1`,
deduces `x ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2 + B_bias / α)`. -/
theorem solve_mle_stageTwo_sq_bound {α x A₁ A₂ A₃ δ_H r_G B_bias : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B_bias)
    (hineq : α * x ^ 2 ≤ A₁ * δ_H * x + A₂ * δ_H ^ 2 + A₃ * r_G * x + B_bias) :
    x ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2 + B_bias / α) := by
  have hq : ∀ A r : ℝ, A * r * x ≤ (α / 4) * x ^ 2 + A ^ 2 * r ^ 2 / α := fun A r ↦ by
    have h1 := div_le_div_of_nonneg_right (by linarith [sq_nonneg (α * x - 2 * A * r)] :
      4 * α * (A * r * x) ≤ α ^ 2 * x ^ 2 + 4 * A ^ 2 * r ^ 2) (by positivity : (0 : ℝ) ≤ 4 * α)
    rw [show 4 * α * (A * r * x) / (4 * α) = A * r * x by field_simp [hα.ne'],
      show (α ^ 2 * x ^ 2 + 4 * A ^ 2 * r ^ 2) / (4 * α) = (α / 4) * x ^ 2 + A ^ 2 * r ^ 2 / α by
        field_simp [hα.ne']] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hq A₁ δ_H, hq A₃ r_G] :
    (α / 2) * x ^ 2 ≤ A₁ ^ 2 * δ_H ^ 2 / α + A₂ * δ_H ^ 2 + A₃ ^ 2 * r_G ^ 2 / α + B_bias)
    (by positivity : (0 : ℝ) ≤ 2 / α)
  rw [show (2 / α) * ((α / 2) * x ^ 2) = x ^ 2 by field_simp [hα.ne'],
    show (2 / α) * (A₁ ^ 2 * δ_H ^ 2 / α + A₂ * δ_H ^ 2 + A₃ ^ 2 * r_G ^ 2 / α + B_bias) =
      2 * (A₁ ^ 2 + α * A₂) * (δ_H ^ 2 / α ^ 2) + 2 * A₃ ^ 2 * (r_G ^ 2 / α ^ 2) +
        2 * (B_bias / α) by field_simp [hα.ne']] at hmul
  have h1 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A₃] :
    2 * (A₁ ^ 2 + α * A₂) ≤ 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1)) (by positivity : 0 ≤ δ_H ^ 2 / α ^ 2)
  have h2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A₁] :
    2 * A₃ ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1)) (by positivity : 0 ≤ r_G ^ 2 / α ^ 2)
  have h3 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A₁, sq_nonneg A₃] :
    (2 : ℝ) ≤ 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1)) (by positivity : 0 ≤ B_bias / α)
  linarith [show 2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2 + B_bias / α) =
    2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * (δ_H ^ 2 / α ^ 2) +
      2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * (r_G ^ 2 / α ^ 2) +
      2 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * (B_bias / α) by ring]

/-- Fractional-exponent solver for `χ²`-MLE Stage-2 inequalities under `γ`-smoothness (`0 ≤ γ ≤ 1`),
deducing the explicit `((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ))` rate without requiring
small-radius assumptions. -/
theorem solve_chi2_stageTwo_sq_bound {α γ x A₁ A₂ A₃ A₄ A₅ δ_H r_G B_bias : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hA₅ : 0 ≤ A₅)
    (hδ : 0 ≤ δ_H) (hr : 0 ≤ r_G) (hB : 0 ≤ B_bias)
    (hineq : α * x ^ 2 ≤ A₁ * δ_H * x + A₂ * δ_H ^ 2 + A₃ * r_G * x +
      A₄ * r_G * x ^ γ + A₅ * r_G ^ 2 * x ^ γ + B_bias) :
    x ^ 2 ≤ 9 * ((2 * A₁ ^ 2 + A₂ + 2 * A₃ ^ 2) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) +
      (1 + (A₄ + A₅ * r_G) ^ 2) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) +
      B_bias / α) := by
  let c₁ : ℝ := (A₂ * δ_H ^ 2 + B_bias) / α
  let c₂ : ℝ := (A₁ * δ_H + A₃ * r_G) / α
  let c₃ : ℝ := (A₄ * r_G + A₅ * r_G ^ 2) / α
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have hdiv : x ^ 2 ≤ c₁ + c₂ * x ^ (1 : ℝ) + c₃ * x ^ γ := by
    rw [Real.rpow_one]
    have h1 := div_le_div_of_nonneg_right hineq hα.le; rw [mul_div_cancel_left₀ _ hα.ne'] at h1
    exact h1.trans_eq (by dsimp only [c₁, c₂, c₃]; field_simp [hα.ne']; ring)
  have hroot := le_three_mul_max_of_sq_le_add_rpow hc₁ hc₂ hc₃ ⟨zero_le_one, le_rfl⟩ ⟨hγ0, hγ1⟩ hdiv
  rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one] at hroot
  have hxsq : x ^ 2 ≤ 9 * (c₁ + c₂ ^ 2 + c₃ ^ (2 / (2 - γ))) := by
    have hpow2 : (c₃ ^ (1 / (2 - γ))) ^ 2 = c₃ ^ (2 / (2 - γ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₃]; congr 1; push_cast; ring
    have hmax_sq : (max (Real.sqrt c₁) (max c₂ (c₃ ^ (1 / (2 - γ))))) ^ 2 ≤
        c₁ + c₂ ^ 2 + c₃ ^ (2 / (2 - γ)) := by
      rcases le_total (Real.sqrt c₁) (max c₂ (c₃ ^ (1 / (2 - γ)))) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total c₂ (c₃ ^ (1 / (2 - γ))) with h2 | h2
        · rw [max_eq_right h2, hpow2]; linarith [sq_nonneg c₂]
        · rw [max_eq_left h2]; linarith [Real.rpow_nonneg hc₃ (2 / (2 - γ))]
      · rw [max_eq_left h1, Real.sq_sqrt hc₁]
        linarith [sq_nonneg c₂, Real.rpow_nonneg hc₃ (2 / (2 - γ))]
    nlinarith [pow_le_pow_left₀ hx hroot 2]
  have hc₁_le : c₁ ≤ A₂ * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) + B_bias / α := by
    have h1 : A₂ * δ_H ^ 2 / α ≤ A₂ * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hα (sq_pos_of_pos hα)]
      nlinarith [mul_le_mul_of_nonneg_left (show α ^ 2 ≤ α by nlinarith)
        (show 0 ≤ A₂ * δ_H ^ 2 by positivity), show 0 ≤ A₂ * r_G ^ 2 * α by positivity]
    dsimp only [c₁]; rw [add_div]; linarith
  have hc₂_le : c₂ ^ 2 ≤ (2 * A₁ ^ 2 + 2 * A₃ ^ 2) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) := by
    dsimp only [c₂]; rw [div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
    nlinarith [sq_nonneg (A₁ * δ_H - A₃ * r_G), sq_nonneg A₁, sq_nonneg A₃,
      sq_nonneg δ_H, sq_nonneg r_G]
  have hc₃_le : c₃ ^ (2 / (2 - γ)) ≤
      (1 + (A₄ + A₅ * r_G) ^ 2) * ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) := by
    have h2γ : 0 < 2 - γ := by linarith
    have hp2 : 2 / (2 - γ) ≤ 2 := (div_le_iff₀ h2γ).mpr (by linarith)
    rw [show c₃ = (A₄ + A₅ * r_G) * (r_G / α) by dsimp only [c₃]; ring,
      Real.mul_rpow (by positivity) (by positivity)]
    have hK_le : (A₄ + A₅ * r_G) ^ (2 / (2 - γ)) ≤ 1 + (A₄ + A₅ * r_G) ^ 2 := by
      set K := A₄ + A₅ * r_G
      rcases le_total K 1 with hK1 | h1K
      · exact (Real.rpow_le_one (by positivity) hK1 (by positivity)).trans
          (by linarith [sq_nonneg K])
      · exact (Real.rpow_le_rpow_of_exponent_le h1K hp2).trans (by rw [Real.rpow_two]; linarith)
    have hr_pow : (r_G / α) ^ (2 / (2 - γ)) ≤ ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) := by
      rw [show (r_G / α) ^ (2 / (2 - γ)) = (r_G ^ 2 / α ^ 2) ^ (1 / (2 - γ)) by
        rw [← div_pow, ← Real.rpow_natCast (r_G / α) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg δ_H]) (sq_nonneg α)) (by positivity)
    exact mul_le_mul hK_le hr_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
  linarith

/-- Single-rate corollary of `solve_chi2_stageTwo_sq_bound` in the small-error regime
`(δ_H ^ 2 + r_G ^ 2) / α ^ 2 ≤ 1`. -/
theorem solve_chi2_stageTwo_sq_bound_of_le_one {α γ x A₁ A₂ A₃ A₄ A₅ δ_H r_G B_bias : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hA₅ : 0 ≤ A₅)
    (hδ : 0 ≤ δ_H) (hr : 0 ≤ r_G) (hB : 0 ≤ B_bias)
    (hu1 : (δ_H ^ 2 + r_G ^ 2) / α ^ 2 ≤ 1)
    (hineq : α * x ^ 2 ≤ A₁ * δ_H * x + A₂ * δ_H ^ 2 + A₃ * r_G * x +
      A₄ * r_G * x ^ γ + A₅ * r_G ^ 2 * x ^ γ + B_bias) :
    x ^ 2 ≤ 9 * ((2 * A₁ ^ 2 + A₂ + 2 * A₃ ^ 2 + 1 + (A₄ + A₅ * r_G) ^ 2) *
      ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) + B_bias / α) := by
  have hbase := solve_chi2_stageTwo_sq_bound hα hα1 hγ0 hγ1 hx hA₁ hA₂ hA₃ hA₄ hA₅ hδ hr hB hineq
  have hu_le : (δ_H ^ 2 + r_G ^ 2) / α ^ 2 ≤ ((δ_H ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) := by
    have h2γ : 0 < 2 - γ := by linarith
    rcases eq_or_lt_of_le (by positivity : 0 ≤ (δ_H ^ 2 + r_G ^ 2) / α ^ 2) with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (by positivity)]
    · conv_lhs => rw [← Real.rpow_one ((δ_H ^ 2 + r_G ^ 2) / α ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 ((div_le_one h2γ).mpr (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * A₁ ^ 2 + A₂ + 2 * A₃ ^ 2)]

/-- Product-measure Fubini lower bound for a measurable joint event `G ⊆ Ω₁ × Ω₂` from a Stage-1
good event `E₁ ⊆ Ω₁` and uniform slice probability lower bounds on `E₁`. -/
theorem measureReal_prod_ge_of_slice {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {E₁ : Set Ω₁} {G : Set (Ω₁ × Ω₂)} {p₁ p₂ : ℝ}
    (hG : MeasurableSet G) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hE₁ : 1 - p₁ ≤ P₁.real E₁)
    (hE₂ : ∀ ω₁ ∈ E₁, 1 - p₂ ≤ P₂.real (Prod.mk ω₁ ⁻¹' G)) :
    1 - (p₁ + p₂) ≤ (P₁.prod P₂).real G := by
  by_cases hsum : 1 ≤ p₁ + p₂
  · linarith [measureReal_nonneg (μ := P₁.prod P₂) (s := G)]
  · push Not at hsum
    have h1p₂ : 0 ≤ 1 - p₂ := by linarith
    let S : Set Ω₁ := { ω₁ | ENNReal.ofReal (1 - p₂) ≤ P₂ (Prod.mk ω₁ ⁻¹' G) }
    have hS_m : MeasurableSet S :=
      measurableSet_le measurable_const (measurable_measure_prodMk_left hG)
    have hS_ge : 1 - p₁ ≤ P₁.real S := hE₁.trans (measureReal_mono fun ω₁ hω₁ ↦
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P₂ _)).mpr (hE₂ ω₁ hω₁))
    have hprod_ge : ENNReal.ofReal (1 - p₂) * P₁ S ≤ (P₁.prod P₂) G := by
      rw [Measure.prod_apply hG, ← setLIntegral_const]
      exact (setLIntegral_mono' hS_m fun _ h ↦ h).trans (setLIntegral_le_lintegral _ _)
    have hreal : (1 - p₂) * P₁.real S ≤ (P₁.prod P₂).real G := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal h1p₂, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top (P₁.prod P₂) G) hprod_ge
    nlinarith

/-- Product-measure Fubini union bound for two-stage sample-split events: if `P₁.real E₁ᶜ ≤ p₁`
and every `ω₁ ∈ E₁` satisfies `P₂.real (E₂ ω₁)ᶜ ≤ p₂` for a jointly measurable slice family `E₂`,
then `(P₁.prod P₂).real {p | p.1 ∈ E₁ ∧ p.2 ∈ E₂ p.1} ≥ 1 - (p₁ + p₂)`. -/
theorem measureReal_prod_good_event_ge {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {E₁ : Set Ω₁} {E₂ : Ω₁ → Set Ω₂} {p₁ p₂ : ℝ}
    (hE₁ : P₁.real E₁ᶜ ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hmeas : MeasurableSet { p : Ω₁ × Ω₂ | p.2 ∈ E₂ p.1 })
    (hE₂ : ∀ ω₁ ∈ E₁, P₂.real (E₂ ω₁)ᶜ ≤ p₂) :
    1 - (p₁ + p₂) ≤ (P₁.prod P₂).real { p : Ω₁ × Ω₂ | p.1 ∈ E₁ ∧ p.2 ∈ E₂ p.1 } := by
  let N₁ : Set Ω₁ := toMeasurable P₁ E₁ᶜ
  have hN₁_m : MeasurableSet N₁ := measurableSet_toMeasurable P₁ E₁ᶜ
  have hN₁_sub : E₁ᶜ ⊆ N₁ := subset_toMeasurable P₁ E₁ᶜ
  let A : Set (Ω₁ × Ω₂) := (N₁ ×ˢ Set.univ) ∪ { p : Ω₁ × Ω₂ | p.2 ∈ E₂ p.1 }ᶜ
  have hA_m : MeasurableSet A := (hN₁_m.prod MeasurableSet.univ).union hmeas.compl
  have hslice : ∀ ω₁,
      P₂ (Prod.mk ω₁ ⁻¹' A) ≤ N₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω₁ + ENNReal.ofReal p₂ := by
    intro ω₁; by_cases hω₁ : ω₁ ∈ N₁
    · rw [Set.indicator_of_mem hω₁]; exact (prob_le_one (μ := P₂)).trans le_self_add
    · rw [Set.indicator_of_notMem hω₁, zero_add]
      have hmem : ω₁ ∈ E₁ := by by_contra hnot; exact hω₁ (hN₁_sub hnot)
      rw [show Prod.mk ω₁ ⁻¹' A = (E₂ ω₁)ᶜ by ext ω₂; simp [A, hω₁]]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P₂ _) hp₂).mpr (hE₂ ω₁ hmem)
  have hA_le : (P₁.prod P₂) A ≤ P₁ E₁ᶜ + ENNReal.ofReal p₂ := by
    rw [Measure.prod_apply hA_m]
    calc ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' A) ∂P₁
        ≤ ∫⁻ ω₁, (N₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω₁ + ENNReal.ofReal p₂) ∂P₁ :=
          lintegral_mono hslice
      _ = P₁ E₁ᶜ + ENNReal.ofReal p₂ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator hN₁_m, setLIntegral_one,
            lintegral_const, measure_toMeasurable, measure_univ, mul_one]
  have hA_real : (P₁.prod P₂).real A ≤ p₁ + p₂ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P₁ E₁ᶜ, ENNReal.ofReal_ne_top⟩) hA_le
    rw [ENNReal.toReal_add (measure_ne_top P₁ E₁ᶜ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₂] at h1
    change (P₁.prod P₂).real A ≤ P₁.real E₁ᶜ + p₂ at h1; linarith
  have huniv : univ ⊆ { p : Ω₁ × Ω₂ | p.1 ∈ E₁ ∧ p.2 ∈ E₂ p.1 } ∪ A := fun p _ ↦ by
    by_cases h1 : p.1 ∈ E₁
    · exact (em (p.2 ∈ E₂ p.1)).elim (fun h2 ↦ Or.inl ⟨h1, h2⟩) (fun h2 ↦ Or.inr (Or.inr h2))
    · exact Or.inr (Or.inl ⟨hN₁_sub h1, trivial⟩)
  linarith [(probReal_univ (μ := P₁.prod P₂)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))]

end AlgebraicSolversAndProductMeasure

end Papers.arxiv_2403_04236
