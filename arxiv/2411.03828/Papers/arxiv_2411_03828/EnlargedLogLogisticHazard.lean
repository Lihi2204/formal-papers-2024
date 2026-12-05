module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03828.EnlargedLogLogistic
public import Papers.arxiv_2411_03828.DomoModel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pointwise Odds Comparisons and Hazard-Rate Orderings for the ELL and d-oMO Families

Formalization of the second part of Section 5 (`sec:GLL`, `cor:odds-point`, `cor:odds-point-alt`,
`thm:genGLLhr`, `cor:genGLLhr-alpha0`, `cor:genGLLhr-theta`, and `cor:genGLLhr-theta-alpha0`,
lines 719–864) of *Stochastic orders and shape properties for a new distorted proportional odds
model* (`arXiv:2411.03828`, `ModPropOddsREV1_v5.tex`) under standard Lean axioms, including
explicit counterexamples and repaired boundary statements for the two $\alpha = 0$ hazard-rate
corollaries.

## Main declarations

- `Papers.arxiv_2411_03828.oddsFun_dOmoMeasure_le_of_st1`,
  `Papers.arxiv_2411_03828.oddsFun_dOmoMeasure_le_of_st2`,
  `Papers.arxiv_2411_03828.oddsFun_dOmoMeasure_le`: pointwise odds-function ordering for
  `dOmoMeasure` under `(ST1)` and `(ST2)`.
- `Papers.arxiv_2411_03828.stochOrderLe_dOmoMeasure_of_st1`,
  `Papers.arxiv_2411_03828.stochOrderLe_dOmoMeasure_of_st2`,
  `Papers.arxiv_2411_03828.stochOrderLe_dOmoMeasure`: usual stochastic ordering between
  `dOmoMeasure` laws under `(ST1)` and `(ST2)`.
- `Papers.arxiv_2411_03828.hazardRateLe_ellMeasure`: general hazard-rate ordering
  `HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁)` under `(HR1)`–`(HR4)`.
- `Papers.arxiv_2411_03828.not_hazardRateLe_ellMeasure_alpha0_counterexample`,
  `Papers.arxiv_2411_03828.hazardRateLe_ellMeasure_alpha0_one`: counterexample for
  $\alpha = 0, \theta < 1$ and repaired boundary theorem at $(\alpha, \theta) = (0, 1)$.
- `Papers.arxiv_2411_03828.hazardRateLe_ellMeasure_of_theta_eq`: equal-shape hazard-rate
  ordering `HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ)` for $\alpha_1 < \alpha$.
- `Papers.arxiv_2411_03828.not_hazardRateLe_ellMeasure_theta_alpha0_counterexample`,
  `Papers.arxiv_2411_03828.hazardRateLe_ellMeasure_theta_alpha0_of_one_le`: counterexample for
  $\alpha = 0, \theta < 1$ and repaired equal-shape theorem for $\alpha = 0, 1 \le \theta$.

## Source correspondence

Formalizes Section 5 (`sec:GLL`, lines 719–864) of `arXiv:2411.03828` (`ModPropOddsREV1_v5.tex`):
- `cor:odds-point`: `oddsFun_dOmoMeasure_le_of_st1`, `oddsFun_dOmoMeasure_le_of_st2`,
  `oddsFun_dOmoMeasure_le`.
- `cor:odds-point-alt`: `stochOrderLe_dOmoMeasure_of_st1`, `stochOrderLe_dOmoMeasure_of_st2`,
  `stochOrderLe_dOmoMeasure`.
- `thm:genGLLhr`: `hazardRateLe_ellMeasure`.
- `cor:genGLLhr-alpha0`: `not_hazardRateLe_ellMeasure_alpha0_counterexample` and
  `hazardRateLe_ellMeasure_alpha0_one`.
- `cor:genGLLhr-theta`: `hazardRateLe_ellMeasure_of_theta_eq` (strictly generalizing the source
  statement by relaxing the second branch $\theta \le 1$ to $\theta < 1$ and $<$ to $\le$).
- `cor:genGLLhr-theta-alpha0`: `not_hazardRateLe_ellMeasure_theta_alpha0_counterexample` and
  `hazardRateLe_ellMeasure_theta_alpha0_of_one_le`.

## Formalization Notes

1. In `cor:genGLLhr-alpha0` (`ModPropOddsREV1_v5.tex`, line 793), the text allows $0 < \theta \le 1$
   and omits `(HR1-i)`: for $(\alpha, \beta, \theta) = (0, 1, 1/2)$ and
   $(\alpha_1, \beta_1, \theta_1) = (1, 1, 2)$, `not_hazardRateLe_ellMeasure_alpha0_counterexample`
   shows `¬ HazardRateLe (ellMeasure 0 1 (1 / 2)) (ellMeasure 1 1 2)` since $h_{0,1,1/2}(0) = 0 <
   1/2 = h_{1,1,2}(0)$; `hazardRateLe_ellMeasure_alpha0_one` states the valid boundary case
   $\alpha = 0, \theta = 1$ with $\beta \le \beta_1 \theta_1 \alpha_1^{\theta_1 - 1}$.
2. In `cor:genGLLhr-theta-alpha0` (`ModPropOddsREV1_v5.tex`, lines 828–863), the text allows any
   $\theta > 0$ under `(HR5)` or `(HR6)` (also printing $1 - \alpha_1^\theta$ for
   $(1 - \alpha_1)^\theta$ in `(HR6)` and $x_0$ as well as $\beta_a$ for $\beta_1$ in line 862):
   for $(\alpha, \beta, \theta) = (0, 1/16, 1/2)$ and
   $(\alpha_1, \beta_1, \theta_1) = (1/4, 1, 1/2)$,
   `not_hazardRateLe_ellMeasure_theta_alpha0_counterexample` verifies `(HR6)` in both the literal
   and proof-intended forms while proving
   `¬ HazardRateLe (ellMeasure 0 (1 / 16) (1 / 2)) (ellMeasure (1 / 4) 1 (1 / 2))`;
   `hazardRateLe_ellMeasure_theta_alpha0_of_one_le` establishes the repaired result for
   $1 \le \theta$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Pointwise odds and stochastic order comparisons for the d-oMO model -/

section DomoPointwiseOdds

private theorem oddsFun_ellMeasure_comp_dOmo {μ : Measure ℝ}
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    oddsFun (ellMeasure α β θ) (oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x) = oddsFun μ x := by
  set u := oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x
  have hu : 0 ≤ u := oddsFun_nonneg _ x
  have hy : 0 ≤ oddsFun μ x := oddsFun_nonneg μ x
  rw [oddsFun_ellMeasure hα hβ hθ hu]
  have hdiv : u / β + α ^ θ = (α + oddsFun μ x) ^ θ := by
    simp only [u, oddsFun_dOmoMeasure]
    field_simp
    ring
  rw [hdiv, ← Real.rpow_mul (add_nonneg hα hy), mul_one_div_cancel hθ.ne', Real.rpow_one]
  ring

private theorem oddsFun_dOmoMeasure_le_of_ell_stochOrderLe {μ : Measure ℝ}
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hst : StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁)) (x : ℝ) :
    oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x ≤
      oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x := by
  set u := oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x
  set u₁ := oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x
  have hu : 0 ≤ u := oddsFun_nonneg _ x
  have hu₁ : 0 ≤ u₁ := oddsFun_nonneg _ x
  have hsurv : survivalFun (ellMeasure α β θ) u₁ ≤ survivalFun (ellMeasure α₁ β₁ θ₁) u₁ :=
    stochOrderLe_iff.mp hst u₁
  have hodds_le : oddsFun (ellMeasure α₁ β₁ θ₁) u₁ ≤ oddsFun (ellMeasure α β θ) u₁ :=
    (survivalFun_le_iff_oddsFun_ge
      (survivalFun_ellMeasure_pos hα hβ hθ u₁)
      (survivalFun_ellMeasure_pos hα₁ hβ₁ hθ₁ u₁)).mp hsurv
  rw [oddsFun_ellMeasure_comp_dOmo hα₁ hβ₁ hθ₁ x,
    ← oddsFun_ellMeasure_comp_dOmo hα hβ hθ x,
    oddsFun_ellMeasure hα hβ hθ hu, oddsFun_ellMeasure hα hβ hθ hu₁] at hodds_le
  by_contra! hlt
  have hbase_nn : 0 ≤ u₁ / β + α ^ θ :=
    add_nonneg (div_nonneg hu₁ hβ.le) (Real.rpow_nonneg hα θ)
  have hbase_lt : u₁ / β + α ^ θ < u / β + α ^ θ :=
    add_lt_add_left (div_lt_div_of_pos_right hlt hβ) (α ^ θ)
  have hrpow : (u₁ / β + α ^ θ) ^ (1 / θ) < (u / β + α ^ θ) ^ (1 / θ) :=
    Real.rpow_lt_rpow hbase_nn hbase_lt (one_div_pos.mpr hθ)
  linarith

private theorem stochOrderLe_dOmoMeasure_of_oddsFun_le {μ : Measure ℝ}
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hodds : ∀ x : ℝ, oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x ≤
      oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x) :
    StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁)
      (dOmoMeasure μ α β θ hα hβ hθ) := by
  rw [stochOrderLe_iff]
  intro x
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · have hG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ.ne', zero_div]
    have hG₁0 : survivalFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ₁.ne', zero_div]
    rw [hG0, hG₁0]
  · have hG := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα hβ hθ x).mpr hx_pos
    have hG₁ := (survivalFun_dOmoMeasure_pos_iff μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁ x).mpr hx_pos
    exact (survivalFun_le_iff_oddsFun_ge hG₁ hG).mpr (hodds x)

/-- Pointwise odds-function ordering for `dOmoMeasure` under condition `(ST1)`. -/
theorem oddsFun_dOmoMeasure_le_of_st1 (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_lt : θ < θ₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁)
    (hlin : 0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) (x : ℝ) :
    oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x ≤
      oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x :=
  oddsFun_dOmoMeasure_le_of_ell_stochOrderLe hα hβ hθ hα₁ hβ₁ hθ₁
    (stochOrderLe_ellMeasure_of_st1 hα hβ hθ hα₁ hβ₁ hθ₁ hθ_lt hα_pos hprod hlin) x

/-- Pointwise odds-function ordering for `dOmoMeasure` under condition `(ST2)`. -/
theorem oddsFun_dOmoMeasure_le_of_st2 (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (hθ_eq : θ = θ₁) (hβ_lt : β < β₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁)
    (hdiff : 0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β)) (x : ℝ) :
    oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x ≤
      oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ (hθ_eq ▸ hθ)) x :=
  oddsFun_dOmoMeasure_le_of_ell_stochOrderLe hα hβ hθ hα₁ hβ₁ (hθ_eq ▸ hθ)
    (stochOrderLe_ellMeasure_of_st2 hα hβ hθ hα₁ hβ₁ hθ_eq hβ_lt hα_pos hprod hdiff) x

/-- Pointwise odds-function ordering for `dOmoMeasure` under `(ST1)` or `(ST2)`. -/
theorem oddsFun_dOmoMeasure_le (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hst : (θ < θ₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁ ∧
        0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) ∨
      (θ = θ₁ ∧ β < β₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁ ∧
        0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β))) (x : ℝ) :
    oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x ≤
      oddsFun (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁) x :=
  oddsFun_dOmoMeasure_le_of_ell_stochOrderLe hα hβ hθ hα₁ hβ₁ hθ₁
    (stochOrderLe_ellMeasure hα hβ hθ hα₁ hβ₁ hθ₁ hst) x

/-- Usual stochastic ordering `StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁) (dOmoMeasure μ α β θ)` under
condition `(ST1)`. -/
theorem stochOrderLe_dOmoMeasure_of_st1 (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_lt : θ < θ₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁)
    (hlin : 0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) :
    StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁)
      (dOmoMeasure μ α β θ hα hβ hθ) :=
  stochOrderLe_dOmoMeasure_of_oddsFun_le hα hβ hθ hα₁ hβ₁ hθ₁
    (oddsFun_dOmoMeasure_le_of_st1 μ hα hβ hθ hα₁ hβ₁ hθ₁ hθ_lt hα_pos hprod hlin)

/-- Usual stochastic ordering `StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁) (dOmoMeasure μ α β θ)` under
condition `(ST2)`. -/
theorem stochOrderLe_dOmoMeasure_of_st2 (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (hθ_eq : θ = θ₁) (hβ_lt : β < β₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁)
    (hdiff : 0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β)) :
    StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ (hθ_eq ▸ hθ))
      (dOmoMeasure μ α β θ hα hβ hθ) :=
  stochOrderLe_dOmoMeasure_of_oddsFun_le hα hβ hθ hα₁ hβ₁ (hθ_eq ▸ hθ)
    (oddsFun_dOmoMeasure_le_of_st2 μ hα hβ hθ hα₁ hβ₁ hθ_eq hβ_lt hα_pos hprod hdiff)

/-- Usual stochastic ordering `StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁) (dOmoMeasure μ α β θ)` under
`(ST1)` or `(ST2)`. -/
theorem stochOrderLe_dOmoMeasure (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hst : (θ < θ₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁ ∧
        0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) ∨
      (θ = θ₁ ∧ β < β₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁ ∧
        0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β))) :
    StochOrderLe (dOmoMeasure μ α₁ β₁ θ₁ hα₁ hβ₁ hθ₁)
      (dOmoMeasure μ α β θ hα hβ hθ) :=
  stochOrderLe_dOmoMeasure_of_oddsFun_le hα hβ hθ hα₁ hβ₁ hθ₁
    (oddsFun_dOmoMeasure_le μ hα hβ hθ hα₁ hβ₁ hθ₁ hst)

end DomoPointwiseOdds

/-! ### Hazard-rate orderings within the enlarged log-logistic family -/

section EllHazardRateOrder

private lemma monotoneOn_Ici_zero_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f (f' t) t)
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f' t) :
    MonotoneOn f (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hderiv t ht).deriv]
  rw [interior_Ici] at ht
  exact hnonneg t ht

private theorem inv_ellHazardRate_eq {α β θ x : ℝ}
    (hx : 0 ≤ x) (hw : 0 < x / β + α ^ θ) :
    (ellHazardRate α β θ x)⁻¹ =
      β * θ * (x / β + α ^ θ) + (1 - α) * β * θ * (x / β + α ^ θ) ^ (1 - 1 / θ) := by
  rw [ellHazardRate_of_nonneg hx, inv_div]
  set w := x / β + α ^ θ
  have h1 : w ^ (1 / θ) / w ^ (1 / θ - 1) = w := by
    rw [← Real.rpow_sub hw, sub_sub_cancel, Real.rpow_one]
  have h2 : (1 - α) / w ^ (1 / θ - 1) = (1 - α) * w ^ (1 - 1 / θ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hw.le, neg_sub]
  calc β * θ * (w ^ (1 / θ) + 1 - α) / w ^ (1 / θ - 1)
      = β * θ * (w ^ (1 / θ) / w ^ (1 / θ - 1) + (1 - α) / w ^ (1 / θ - 1)) := by ring
    _ = β * θ * w + (1 - α) * β * θ * w ^ (1 - 1 / θ) := by rw [h1, h2]; ring

private theorem inv_ellHazardRate_eq_alt {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 ≤ x) (hw : 0 < x / β + α ^ θ) :
    (ellHazardRate α β θ x)⁻¹ =
      θ * x + β * θ * α ^ θ + (1 - α) * θ * β ^ (1 / θ) * (x + β * α ^ θ) ^ (1 - 1 / θ) := by
  rw [inv_ellHazardRate_eq hx hw]
  have hlin : β * θ * (x / β + α ^ θ) = θ * x + β * θ * α ^ θ := by field_simp
  have hbase : x / β + α ^ θ = (x + β * α ^ θ) / β := by field_simp
  have hsum_nn : 0 ≤ x + β * α ^ θ :=
    add_nonneg hx (mul_nonneg hβ.le (Real.rpow_nonneg hα θ))
  have hrpow : β * (x / β + α ^ θ) ^ (1 - 1 / θ) =
      β ^ (1 / θ) * (x + β * α ^ θ) ^ (1 - 1 / θ) := by
    rw [hbase, Real.div_rpow hsum_nn hβ.le]
    have hβ_pow : β / β ^ (1 - 1 / θ) = β ^ (1 / θ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_sub hβ, sub_sub_cancel]
    calc β * ((x + β * α ^ θ) ^ (1 - 1 / θ) / β ^ (1 - 1 / θ))
        = (β / β ^ (1 - 1 / θ)) * (x + β * α ^ θ) ^ (1 - 1 / θ) := by ring
      _ = β ^ (1 / θ) * (x + β * α ^ θ) ^ (1 - 1 / θ) := by rw [hβ_pow]
  calc β * θ * (x / β + α ^ θ) + (1 - α) * β * θ * (x / β + α ^ θ) ^ (1 - 1 / θ)
      = (θ * x + β * θ * α ^ θ) + (1 - α) * θ * (β * (x / β + α ^ θ) ^ (1 - 1 / θ)) := by
          rw [hlin]; ring
    _ = θ * x + β * θ * α ^ θ +
          (1 - α) * θ * β ^ (1 / θ) * (x + β * α ^ θ) ^ (1 - 1 / θ) := by
          rw [hrpow]; ring

private theorem hazardRateLe_ellMeasure_of_inv_le
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hinv : ∀ x : ℝ, 0 < x → (ellHazardRate α β θ x)⁻¹ ≤ (ellHazardRate α₁ β₁ θ₁ x)⁻¹) :
    HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  have hν0 : 0 < survivalFun (ellMeasure α₁ β₁ θ₁) 0 :=
    survivalFun_ellMeasure_pos hα₁ hβ₁ hθ₁ 0
  rw [hazardRateLe_iff_monotoneOn_div hν0]
  refine ⟨fun t _ _ ↦ survivalFun_ellMeasure_pos hα₁ hβ₁ hθ₁ t, ?_⟩
  have hdom : {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (ellMeasure α β θ) t} = Set.Ici 0 := by
    ext t
    exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, survivalFun_ellMeasure_pos hα hβ hθ t⟩⟩
  rw [hdom]
  set μ := ellMeasure α β θ
  set ν := ellMeasure α₁ β₁ θ₁
  have hcont_μ : Continuous (survivalFun μ) := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact continuous_const.sub (continuous_cdf_ellMeasure hα hβ hθ)
  have hcont_ν : Continuous (survivalFun ν) := by
    rw [show survivalFun ν = fun t ↦ 1 - cdf ν t from funext (survivalFun_def ν)]
    exact continuous_const.sub (continuous_cdf_ellMeasure hα₁ hβ₁ hθ₁)
  have hcont : ContinuousOn (fun t ↦ survivalFun ν t / survivalFun μ t) (Set.Ici 0) :=
    (hcont_ν.div hcont_μ fun t ↦ (survivalFun_ellMeasure_pos hα hβ hθ t).ne').continuousOn
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun s ↦ survivalFun ν s / survivalFun μ s)
        ((-ellDensity α₁ β₁ θ₁ t * survivalFun μ t -
          survivalFun ν t * (-ellDensity α β θ t)) / survivalFun μ t ^ 2) t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    have hdμ : HasDerivAt (survivalFun μ) (-ellDensity α β θ t) t := by
      rw [show survivalFun μ = fun s ↦ 1 - cdf μ s from funext (survivalFun_def μ)]
      exact (hasDerivAt_cdf_ellMeasure hα hβ hθ ht).const_sub 1
    have hdν : HasDerivAt (survivalFun ν) (-ellDensity α₁ β₁ θ₁ t) t := by
      rw [show survivalFun ν = fun s ↦ 1 - cdf ν s from funext (survivalFun_def ν)]
      exact (hasDerivAt_cdf_ellMeasure hα₁ hβ₁ hθ₁ ht).const_sub 1
    exact hdν.fun_div hdμ (survivalFun_ellMeasure_pos hα hβ hθ t).ne'
  refine monotoneOn_Ici_zero_of_hasDerivAt_nonneg hcont hderiv fun t ht ↦ ?_
  have hSμ : 0 < survivalFun μ t := survivalFun_ellMeasure_pos hα hβ hθ t
  have hSν : 0 < survivalFun ν t := survivalFun_ellMeasure_pos hα₁ hβ₁ hθ₁ t
  have hhr_le : ellHazardRate α₁ β₁ θ₁ t ≤ ellHazardRate α β θ t :=
    (inv_le_inv₀ (ellHazardRate_pos hα hβ hθ ht) (ellHazardRate_pos hα₁ hβ₁ hθ₁ ht)).mp
      (hinv t ht)
  rw [ellHazardRate_eq_hazardRate hα hβ hθ ht,
    ellHazardRate_eq_hazardRate hα₁ hβ₁ hθ₁ ht,
    InformationTheory.hazardRate_def, InformationTheory.hazardRate_def] at hhr_le
  have hmul : ellDensity α₁ β₁ θ₁ t * survivalFun μ t ≤ ellDensity α β θ t * survivalFun ν t :=
    (div_le_div_iff₀ hSν hSμ).mp hhr_le
  exact div_nonneg (by linarith) (sq_nonneg _)

private theorem ratio_rpow_monotoneOn {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_lt : θ < θ₁) (hhr1_ii : β * θ * α ^ θ ≤ β₁ * θ₁ * α₁ ^ θ₁) :
    MonotoneOn
      (fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ) / (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁))
      (Set.Ici 0) := by
  let u : ℝ → ℝ := fun x ↦ x / β + α ^ θ
  let u₁ : ℝ → ℝ := fun x ↦ x / β₁ + α₁ ^ θ₁
  have hu_pos : ∀ x ≥ 0, 0 < u x := fun x hx ↦
    add_pos_of_nonneg_of_pos (div_nonneg hx hβ.le) (Real.rpow_pos_of_pos hα θ)
  have hu₁_pos : ∀ x ≥ 0, 0 < u₁ x := fun x hx ↦
    add_pos_of_nonneg_of_pos (div_nonneg hx hβ₁.le) (Real.rpow_pos_of_pos hα₁ θ₁)
  have hcont : ContinuousOn (fun x : ℝ ↦ u x ^ (1 / θ) / u₁ x ^ (1 / θ₁)) (Set.Ici 0) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ u x ^ (1 / θ)) (Set.Ici 0) :=
      ((continuous_id.div_const β).add continuous_const).continuousOn.rpow_const
        fun x (hx : 0 ≤ x) ↦ Or.inl (hu_pos x hx).ne'
    have hc2 : ContinuousOn (fun x : ℝ ↦ u₁ x ^ (1 / θ₁)) (Set.Ici 0) :=
      ((continuous_id.div_const β₁).add continuous_const).continuousOn.rpow_const
        fun x (hx : 0 ≤ x) ↦ Or.inl (hu₁_pos x hx).ne'
    exact hc1.div hc2 fun x (hx : 0 ≤ x) ↦ (Real.rpow_pos_of_pos (hu₁_pos x hx) _).ne'
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun t : ℝ ↦ u t ^ (1 / θ) / u₁ t ^ (1 / θ₁))
        (((1 / (β * θ)) * u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁) -
          u x ^ (1 / θ) * ((1 / (β₁ * θ₁)) * u₁ x ^ (1 / θ₁ - 1))) /
          (u₁ x ^ (1 / θ₁)) ^ 2) x := by
    intro x hx
    rw [interior_Ici] at hx
    change 0 < x at hx
    have hdu : HasDerivAt u (1 / β) x := by
      simpa [u, div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β⁻¹).add_const (α ^ θ)
    have hdu₁ : HasDerivAt u₁ (1 / β₁) x := by
      simpa [u₁, div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β₁⁻¹).add_const (α₁ ^ θ₁)
    have hd1 : HasDerivAt (fun t ↦ u t ^ (1 / θ)) ((1 / (β * θ)) * u x ^ (1 / θ - 1)) x :=
      (hdu.rpow_const (Or.inl (hu_pos x hx.le).ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ u₁ t ^ (1 / θ₁))
        ((1 / (β₁ * θ₁)) * u₁ x ^ (1 / θ₁ - 1)) x :=
      (hdu₁.rpow_const (Or.inl (hu₁_pos x hx.le).ne')).congr_deriv (by ring)
    exact hd1.fun_div hd2 (Real.rpow_pos_of_pos (hu₁_pos x hx.le) _).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [(hderiv x hx).deriv]
  rw [interior_Ici] at hx
  change 0 < x at hx
  have hux : 0 < u x := hu_pos x hx.le
  have hu₁x : 0 < u₁ x := hu₁_pos x hx.le
  have hu_split : u x ^ (1 / θ) = u x * u x ^ (1 / θ - 1) := by
    conv_lhs => rw [show (1 / θ : ℝ) = 1 + (1 / θ - 1) by ring]
    rw [Real.rpow_add hux, Real.rpow_one]
  have hu₁_split : u₁ x ^ (1 / θ₁) = u₁ x * u₁ x ^ (1 / θ₁ - 1) := by
    conv_lhs => rw [show (1 / θ₁ : ℝ) = 1 + (1 / θ₁ - 1) by ring]
    rw [Real.rpow_add hu₁x, Real.rpow_one]
  have hnum_eq : (1 / (β * θ)) * u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁) -
      u x ^ (1 / θ) * ((1 / (β₁ * θ₁)) * u₁ x ^ (1 / θ₁ - 1)) =
      u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁ - 1) *
        (((θ₁ - θ) * x + (β₁ * θ₁ * α₁ ^ θ₁ - β * θ * α ^ θ)) / (β * θ * β₁ * θ₁)) := by
    rw [hu_split, hu₁_split]
    have hdiff : u₁ x / (β * θ) - u x / (β₁ * θ₁) =
        ((θ₁ - θ) * x + (β₁ * θ₁ * α₁ ^ θ₁ - β * θ * α ^ θ)) / (β * θ * β₁ * θ₁) := by
      simp only [u, u₁]
      field_simp
      ring
    calc (1 / (β * θ)) * u x ^ (1 / θ - 1) * (u₁ x * u₁ x ^ (1 / θ₁ - 1)) -
          u x * u x ^ (1 / θ - 1) * ((1 / (β₁ * θ₁)) * u₁ x ^ (1 / θ₁ - 1))
        = u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁ - 1) * (u₁ x / (β * θ) - u x / (β₁ * θ₁)) := by
            ring
      _ = u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁ - 1) *
            (((θ₁ - θ) * x + (β₁ * θ₁ * α₁ ^ θ₁ - β * θ * α ^ θ)) / (β * θ * β₁ * θ₁)) := by
            rw [hdiff]
  rw [hnum_eq]
  have h1 : 0 < u x ^ (1 / θ - 1) * u₁ x ^ (1 / θ₁ - 1) :=
    mul_pos (Real.rpow_pos_of_pos hux _) (Real.rpow_pos_of_pos hu₁x _)
  have h2 : 0 ≤ (θ₁ - θ) * x + (β₁ * θ₁ * α₁ ^ θ₁ - β * θ * α ^ θ) := by
    nlinarith
  exact div_nonneg (mul_nonneg h1.le (div_nonneg h2 (by positivity))) (sq_nonneg _)

/-- General hazard-rate ordering `HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁)` under
`(HR1)`–`(HR4)`. -/
theorem hazardRateLe_ellMeasure {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hhr1_i : β * θ * α ^ (θ - 1) ≤ β₁ * θ₁ * α₁ ^ (θ₁ - 1))
    (hhr1_ii : β * θ * α ^ θ ≤ β₁ * θ₁ * α₁ ^ θ₁)
    (hhr2 : θ < θ₁)
    (hhr3 : 0 ≤ (1 - α₁) * (θ₁ - 1))
    (hhr4 : (1 / α - 1) * (θ - 1) ≤ (1 / α₁ - 1) * (θ₁ - 1)) :
    HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  refine hazardRateLe_ellMeasure_of_inv_le hα.le hβ hθ hα₁.le hβ₁ hθ₁ fun x hx ↦ ?_
  let u : ℝ → ℝ := fun t ↦ t / β + α ^ θ
  let u₁ : ℝ → ℝ := fun t ↦ t / β₁ + α₁ ^ θ₁
  have hu_pos : ∀ t ≥ 0, 0 < u t := fun t ht ↦
    add_pos_of_nonneg_of_pos (div_nonneg ht hβ.le) (Real.rpow_pos_of_pos hα θ)
  have hu₁_pos : ∀ t ≥ 0, 0 < u₁ t := fun t ht ↦
    add_pos_of_nonneg_of_pos (div_nonneg ht hβ₁.le) (Real.rpow_pos_of_pos hα₁ θ₁)
  let V : ℝ → ℝ := fun t ↦
    β₁ * θ₁ * u₁ t + (1 - α₁) * β₁ * θ₁ * u₁ t ^ (1 - 1 / θ₁) -
      β * θ * u t - (1 - α) * β * θ * u t ^ (1 - 1 / θ)
  have hcont : ContinuousOn V (Set.Ici 0) := by
    have hc1 : ContinuousOn (fun t ↦ u₁ t ^ (1 - 1 / θ₁)) (Set.Ici 0) :=
      ((continuous_id.div_const β₁).add continuous_const).continuousOn.rpow_const
        fun t (ht : 0 ≤ t) ↦ Or.inl (hu₁_pos t ht).ne'
    have hc2 : ContinuousOn (fun t ↦ u t ^ (1 - 1 / θ)) (Set.Ici 0) :=
      ((continuous_id.div_const β).add continuous_const).continuousOn.rpow_const
        fun t (ht : 0 ≤ t) ↦ Or.inl (hu_pos t ht).ne'
    have hlin₁ : ContinuousOn (fun t ↦ β₁ * θ₁ * u₁ t) (Set.Ici 0) :=
      continuousOn_const.mul ((continuous_id.div_const β₁).add continuous_const).continuousOn
    have hlin : ContinuousOn (fun t ↦ β * θ * u t) (Set.Ici 0) :=
      continuousOn_const.mul ((continuous_id.div_const β).add continuous_const).continuousOn
    exact ((hlin₁.add (continuousOn_const.mul hc1)).sub hlin).sub (continuousOn_const.mul hc2)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt V
        ((θ₁ - θ) + (1 - α₁) * (θ₁ - 1) * u₁ t ^ (-1 / θ₁) -
          (1 - α) * (θ - 1) * u t ^ (-1 / θ)) t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    have hdu : HasDerivAt u (1 / β) t := by
      simpa [u, div_eq_mul_inv] using ((hasDerivAt_id t).mul_const β⁻¹).add_const (α ^ θ)
    have hdu₁ : HasDerivAt u₁ (1 / β₁) t := by
      simpa [u₁, div_eq_mul_inv] using ((hasDerivAt_id t).mul_const β₁⁻¹).add_const (α₁ ^ θ₁)
    have hd_lin₁ : HasDerivAt (fun s ↦ β₁ * θ₁ * u₁ s) θ₁ t := by
      refine (hdu₁.const_mul (β₁ * θ₁)).congr_deriv ?_
      field_simp
    have hd_lin : HasDerivAt (fun s ↦ β * θ * u s) θ t := by
      refine (hdu.const_mul (β * θ)).congr_deriv ?_
      field_simp
    have hd_pow₁ : HasDerivAt (fun s ↦ (1 - α₁) * β₁ * θ₁ * u₁ s ^ (1 - 1 / θ₁))
        ((1 - α₁) * (θ₁ - 1) * u₁ t ^ (-1 / θ₁)) t := by
      have hp : HasDerivAt (fun s ↦ u₁ s ^ (1 - 1 / θ₁))
          ((1 - 1 / θ₁) * u₁ t ^ ((1 - 1 / θ₁) - 1) * (1 / β₁)) t :=
        (hdu₁.rpow_const (Or.inl (hu₁_pos t ht.le).ne')).congr_deriv (by ring)
      refine (hp.const_mul ((1 - α₁) * β₁ * θ₁)).congr_deriv ?_
      have hexp : (1 - 1 / θ₁ : ℝ) - 1 = -1 / θ₁ := by ring
      rw [hexp]
      field_simp
    have hd_pow : HasDerivAt (fun s ↦ (1 - α) * β * θ * u s ^ (1 - 1 / θ))
        ((1 - α) * (θ - 1) * u t ^ (-1 / θ)) t := by
      have hp : HasDerivAt (fun s ↦ u s ^ (1 - 1 / θ))
          ((1 - 1 / θ) * u t ^ ((1 - 1 / θ) - 1) * (1 / β)) t :=
        (hdu.rpow_const (Or.inl (hu_pos t ht.le).ne')).congr_deriv (by ring)
      refine (hp.const_mul ((1 - α) * β * θ)).congr_deriv ?_
      have hexp : (1 - 1 / θ : ℝ) - 1 = -1 / θ := by ring
      rw [hexp]
      field_simp
    refine (((hd_lin₁.add hd_pow₁).sub hd_lin).sub hd_pow).congr_deriv ?_
    ring
  have hmono : MonotoneOn V (Set.Ici 0) := by
    refine monotoneOn_Ici_zero_of_hasDerivAt_nonneg hcont hderiv fun t ht ↦ ?_
    have hut : 0 < u t := hu_pos t ht.le
    have hu₁t : 0 < u₁ t := hu₁_pos t ht.le
    have hterm₁ : 0 ≤ (1 - α₁) * (θ₁ - 1) * u₁ t ^ (-1 / θ₁) :=
      mul_nonneg hhr3 (Real.rpow_nonneg hu₁t.le _)
    rcases le_or_gt ((1 - α) * (θ - 1)) 0 with hle | hgt
    · have hterm : (1 - α) * (θ - 1) * u t ^ (-1 / θ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg hut.le _)
      linarith
    · have hhr4' : ((1 - α) * (θ - 1)) * α₁ ≤ ((1 - α₁) * (θ₁ - 1)) * α := by
        have hrew : (1 / α - 1) * (θ - 1) = ((1 - α) * (θ - 1)) / α := by field_simp
        have hrew₁ : (1 / α₁ - 1) * (θ₁ - 1) = ((1 - α₁) * (θ₁ - 1)) / α₁ := by field_simp
        rw [hrew, hrew₁, div_le_div_iff₀ hα hα₁] at hhr4
        exact hhr4
      have hratio_mono := ratio_rpow_monotoneOn hα hβ hθ hα₁ hβ₁ hθ₁ hhr2 hhr1_ii
      have h0t := hratio_mono le_rfl ht.le ht.le
      dsimp only at h0t
      have h0_eq : u 0 ^ (1 / θ) / u₁ 0 ^ (1 / θ₁) = α / α₁ := by
        simp only [u, u₁, zero_div, zero_add]
        rw [← Real.rpow_mul hα.le, mul_one_div_cancel hθ.ne', Real.rpow_one,
          ← Real.rpow_mul hα₁.le, mul_one_div_cancel hθ₁.ne', Real.rpow_one]
      rw [h0_eq, div_le_div_iff₀ hα₁ (Real.rpow_pos_of_pos hu₁t _)] at h0t
      change α * u₁ t ^ (1 / θ₁) ≤ u t ^ (1 / θ) * α₁ at h0t
      rw [mul_comm (u t ^ (1 / θ)) α₁] at h0t
      have hc₁_pos : 0 < (1 - α₁) * (θ₁ - 1) := by
        have hpos_lhs : 0 < ((1 - α) * (θ - 1)) * α₁ := mul_pos hgt hα₁
        have hpos_rhs : 0 < ((1 - α₁) * (θ₁ - 1)) * α := hpos_lhs.trans_le hhr4'
        exact pos_of_mul_pos_left hpos_rhs hα.le
      have hcross : (1 - α) * (θ - 1) * u₁ t ^ (1 / θ₁) ≤
          (1 - α₁) * (θ₁ - 1) * u t ^ (1 / θ) := by
        refine le_of_mul_le_mul_right ?_ (mul_pos hα hα₁)
        calc ((1 - α) * (θ - 1) * u₁ t ^ (1 / θ₁)) * (α * α₁)
            = (((1 - α) * (θ - 1)) * α₁) * (α * u₁ t ^ (1 / θ₁)) := by ring
          _ ≤ (((1 - α₁) * (θ₁ - 1)) * α) * (α₁ * u t ^ (1 / θ)) :=
              mul_le_mul hhr4' h0t (mul_nonneg hα.le (Real.rpow_nonneg hu₁t.le _))
                (mul_nonneg hc₁_pos.le hα.le)
          _ = ((1 - α₁) * (θ₁ - 1) * u t ^ (1 / θ)) * (α * α₁) := by ring
      have hneg_pow : ∀ w θ₀ : ℝ, 0 < w → w ^ (-1 / θ₀) = (w ^ (1 / θ₀))⁻¹ := fun w θ₀ hw ↦ by
        rw [← Real.rpow_neg hw.le]
        congr 1
        ring
      rw [hneg_pow _ θ hut, hneg_pow _ θ₁ hu₁t]
      have hp : 0 < u t ^ (1 / θ) := Real.rpow_pos_of_pos hut _
      have hp₁ : 0 < u₁ t ^ (1 / θ₁) := Real.rpow_pos_of_pos hu₁t _
      have hdiv_le : (1 - α) * (θ - 1) * (u t ^ (1 / θ))⁻¹ ≤
          (1 - α₁) * (θ₁ - 1) * (u₁ t ^ (1 / θ₁))⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp hp₁]
        exact hcross
      linarith
  have hV0 : 0 ≤ V 0 := by
    have hu0 : u 0 ^ (1 - 1 / θ) = α ^ (θ - 1) := by
      simp only [u, zero_div, zero_add]
      rw [← Real.rpow_mul hα.le]
      congr 1
      field_simp
    have hu₁0 : u₁ 0 ^ (1 - 1 / θ₁) = α₁ ^ (θ₁ - 1) := by
      simp only [u₁, zero_div, zero_add]
      rw [← Real.rpow_mul hα₁.le]
      congr 1
      field_simp
    have ha_self : α * α ^ (θ - 1) = α ^ θ := by
      conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
      rw [Real.rpow_add hα, Real.rpow_one]
    have ha₁_self : α₁ * α₁ ^ (θ₁ - 1) = α₁ ^ θ₁ := by
      conv_rhs => rw [show θ₁ = 1 + (θ₁ - 1) by ring]
      rw [Real.rpow_add hα₁, Real.rpow_one]
    have hV0_eq : V 0 = β₁ * θ₁ * α₁ ^ (θ₁ - 1) - β * θ * α ^ (θ - 1) := by
      dsimp only [V]
      rw [hu0, hu₁0]
      simp only [u, u₁, zero_div, zero_add]
      calc β₁ * θ₁ * α₁ ^ θ₁ + (1 - α₁) * β₁ * θ₁ * α₁ ^ (θ₁ - 1) -
            β * θ * α ^ θ - (1 - α) * β * θ * α ^ (θ - 1)
          = β₁ * θ₁ * (α₁ ^ θ₁ - α₁ * α₁ ^ (θ₁ - 1) + α₁ ^ (θ₁ - 1)) -
              β * θ * (α ^ θ - α * α ^ (θ - 1) + α ^ (θ - 1)) := by ring
        _ = β₁ * θ₁ * α₁ ^ (θ₁ - 1) - β * θ * α ^ (θ - 1) := by
            rw [ha_self, ha₁_self]; ring
    linarith
  have hVx : 0 ≤ V x := hV0.trans (hmono le_rfl hx.le hx.le)
  rw [inv_ellHazardRate_eq hx.le (hu_pos x hx.le),
    inv_ellHazardRate_eq hx.le (hu₁_pos x hx.le)]
  dsimp only [V, u, u₁] at hVx
  linarith

/-- Explicit counterexample to `cor:genGLLhr-alpha0` when `α = 0` and `0 < θ < 1`: for
`(α, β, θ) = (0, 1, 1/2)` and `(α₁, β₁, θ₁) = (1, 1, 2)`, `(HR2)` and `(HR3)` hold, yet
`¬ HazardRateLe (ellMeasure 0 1 (1 / 2)) (ellMeasure 1 1 2)`. -/
theorem not_hazardRateLe_ellMeasure_alpha0_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (1 / 2 : ℝ) < 2 ∧
      0 ≤ (1 - (1 : ℝ)) * ((2 : ℝ) - 1) ∧
      ¬ HazardRateLe (ellMeasure 0 1 (1 / 2)) (ellMeasure 1 1 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hhr ↦ ?_⟩
  have hineq := hazardRateLe_iff.mp hhr (s := 0) (t := 1 / 100) le_rfl (by norm_num)
  rw [survivalFun_ellMeasure_of_nonpos le_rfl one_pos (by norm_num) le_rfl,
    survivalFun_ellMeasure_of_nonpos zero_le_one one_pos two_pos le_rfl,
    survivalFun_ellMeasure_of_nonneg le_rfl one_pos (by norm_num) (by norm_num),
    survivalFun_ellMeasure_of_nonneg zero_le_one one_pos two_pos (by norm_num)] at hineq
  have h0_pow : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h1_pow : (1 : ℝ) ^ (2 : ℝ) = 1 := Real.one_rpow 2
  have hexp0 : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
  rw [h0_pow, h1_pow, hexp0] at hineq
  have hleft : 1 / (((1 / 100 : ℝ) / 1 + 0) ^ (2 : ℝ) + 1 - 0) * 1 = 10000 / 10001 := by
    norm_num
  have hright : 1 * (1 / (((1 / 100 : ℝ) / 1 + 1) ^ (1 / 2 : ℝ) + 1 - 1)) =
      1 / (101 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
    norm_num
  rw [hleft, hright] at hineq
  have hrpow_pos : 0 < (101 / 100 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_div_iff₀ (by norm_num) hrpow_pos] at hineq
  have hsq := Real.rpow_le_rpow hrpow_pos.le
    (show (101 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 10001 / 10000 by linarith)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-- Repaired boundary corollary for `cor:genGLLhr-alpha0` at `(α, θ) = (0, 1)`: when `β > 0`,
`α₁ > 0`, `β₁ > 0`, `θ₁ > 1`, `0 ≤ (1 - α₁) * (θ₁ - 1)`, and `β ≤ β₁ * θ₁ * α₁ ^ (θ₁ - 1)`,
one has `HazardRateLe (ellMeasure 0 β 1) (ellMeasure α₁ β₁ θ₁)`. -/
theorem hazardRateLe_ellMeasure_alpha0_one {β α₁ β₁ θ₁ : ℝ}
    (hβ : 0 < β) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hθ₁ : 1 < θ₁)
    (hhr3 : 0 ≤ (1 - α₁) * (θ₁ - 1))
    (hhr1 : β ≤ β₁ * θ₁ * α₁ ^ (θ₁ - 1)) :
    HazardRateLe (ellMeasure 0 β 1) (ellMeasure α₁ β₁ θ₁) := by
  have hθ₁_pos : 0 < θ₁ := zero_lt_one.trans hθ₁
  refine hazardRateLe_ellMeasure_of_inv_le le_rfl hβ one_pos hα₁.le hβ₁ hθ₁_pos fun x hx ↦ ?_
  have hw0 : 0 < x / β + (0 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, add_zero]
    exact div_pos hx hβ
  have hw₁ : ∀ t ≥ 0, 0 < t / β₁ + α₁ ^ θ₁ := fun t ht ↦
    add_pos_of_nonneg_of_pos (div_nonneg ht hβ₁.le) (Real.rpow_pos_of_pos hα₁ θ₁)
  let V : ℝ → ℝ := fun t ↦
    β₁ * θ₁ * (t / β₁ + α₁ ^ θ₁) +
      (1 - α₁) * β₁ * θ₁ * (t / β₁ + α₁ ^ θ₁) ^ (1 - 1 / θ₁) - (t + β)
  have hcont : ContinuousOn V (Set.Ici 0) := by
    have hc1 : ContinuousOn (fun t ↦ (t / β₁ + α₁ ^ θ₁) ^ (1 - 1 / θ₁)) (Set.Ici 0) :=
      ((continuous_id.div_const β₁).add continuous_const).continuousOn.rpow_const
        fun t (ht : 0 ≤ t) ↦ Or.inl (hw₁ t ht).ne'
    have hlin₁ : ContinuousOn (fun t ↦ β₁ * θ₁ * (t / β₁ + α₁ ^ θ₁)) (Set.Ici 0) :=
      continuousOn_const.mul ((continuous_id.div_const β₁).add continuous_const).continuousOn
    exact ((hlin₁.add (continuousOn_const.mul hc1)).sub
      (continuous_id.add continuous_const).continuousOn)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt V
        ((θ₁ - 1) + (1 - α₁) * (θ₁ - 1) * (t / β₁ + α₁ ^ θ₁) ^ (-1 / θ₁)) t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    have hdu₁ : HasDerivAt (fun s : ℝ ↦ s / β₁ + α₁ ^ θ₁) (1 / β₁) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const β₁⁻¹).add_const (α₁ ^ θ₁)
    have hd_lin₁ : HasDerivAt (fun s ↦ β₁ * θ₁ * (s / β₁ + α₁ ^ θ₁)) θ₁ t := by
      refine (hdu₁.const_mul (β₁ * θ₁)).congr_deriv ?_
      field_simp
    have hd_pow₁ : HasDerivAt (fun s ↦ (1 - α₁) * β₁ * θ₁ * (s / β₁ + α₁ ^ θ₁) ^ (1 - 1 / θ₁))
        ((1 - α₁) * (θ₁ - 1) * (t / β₁ + α₁ ^ θ₁) ^ (-1 / θ₁)) t := by
      have hp : HasDerivAt (fun s ↦ (s / β₁ + α₁ ^ θ₁) ^ (1 - 1 / θ₁))
          ((1 - 1 / θ₁) * (t / β₁ + α₁ ^ θ₁) ^ ((1 - 1 / θ₁) - 1) * (1 / β₁)) t :=
        (hdu₁.rpow_const (Or.inl (hw₁ t ht.le).ne')).congr_deriv (by ring)
      refine (hp.const_mul ((1 - α₁) * β₁ * θ₁)).congr_deriv ?_
      have hexp : (1 - 1 / θ₁ : ℝ) - 1 = -1 / θ₁ := by ring
      rw [hexp]
      field_simp
    have hd_sub : HasDerivAt (fun s : ℝ ↦ s + β) 1 t := (hasDerivAt_id t).add_const β
    refine ((hd_lin₁.add hd_pow₁).sub hd_sub).congr_deriv ?_
    ring
  have hmono : MonotoneOn V (Set.Ici 0) := by
    refine monotoneOn_Ici_zero_of_hasDerivAt_nonneg hcont hderiv fun t ht ↦ ?_
    have hterm := mul_nonneg hhr3 (Real.rpow_nonneg (hw₁ t ht.le).le (-1 / θ₁))
    linarith
  have hV0 : 0 ≤ V 0 := by
    have hu₁0 : ((0 : ℝ) / β₁ + α₁ ^ θ₁) ^ (1 - 1 / θ₁) = α₁ ^ (θ₁ - 1) := by
      rw [zero_div, zero_add, ← Real.rpow_mul hα₁.le]
      congr 1
      field_simp
    have ha₁_self : α₁ * α₁ ^ (θ₁ - 1) = α₁ ^ θ₁ := by
      conv_rhs => rw [show θ₁ = 1 + (θ₁ - 1) by ring]
      rw [Real.rpow_add hα₁, Real.rpow_one]
    have hV0_eq : V 0 = β₁ * θ₁ * α₁ ^ (θ₁ - 1) - β := by
      dsimp only [V]
      rw [hu₁0, zero_div, zero_add, zero_add]
      calc β₁ * θ₁ * α₁ ^ θ₁ + (1 - α₁) * β₁ * θ₁ * α₁ ^ (θ₁ - 1) - β
          = β₁ * θ₁ * (α₁ ^ θ₁ - α₁ * α₁ ^ (θ₁ - 1) + α₁ ^ (θ₁ - 1)) - β := by ring
        _ = β₁ * θ₁ * α₁ ^ (θ₁ - 1) - β := by rw [ha₁_self]; ring
    linarith
  have hVx : 0 ≤ V x := hV0.trans (hmono le_rfl hx.le hx.le)
  rw [inv_ellHazardRate_eq hx.le hw0, inv_ellHazardRate_eq hx.le (hw₁ x hx.le)]
  have hinv0 : β * 1 * (x / β + (0 : ℝ) ^ (1 : ℝ)) +
      (1 - 0) * β * 1 * (x / β + (0 : ℝ) ^ (1 : ℝ)) ^ (1 - 1 / (1 : ℝ)) = x + β := by
    rw [Real.rpow_one, add_zero, div_self one_ne_zero, sub_self, Real.rpow_zero]
    field_simp
    ring
  rw [hinv0]
  dsimp only [V] at hVx
  linarith

private theorem affine_ratio_monotoneOn {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) :
    MonotoneOn (fun x : ℝ ↦ (x + a) / (x + b)) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem affine_ratio_antitoneOn {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    AntitoneOn (fun x : ℝ ↦ (x + a) / (x + b)) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem tendsto_affine_ratio_atTop {a b : ℝ} :
    Tendsto (fun x : ℝ ↦ (x + a) / (x + b)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + (a - b) / (x + b)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (-b)] with x hx
  have hxb : x + b ≠ 0 := by linarith
  field_simp
  ring

private theorem tendsto_rpow_neg_atTop {c p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ (x + c) ^ p) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ x + c) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hpos : Tendsto (fun x : ℝ ↦ (x + c) ^ (-p)) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.mpr hp)).comp hlin
  have hinv : Tendsto (fun x : ℝ ↦ ((x + c) ^ (-p))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpos
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (-c)] with x hx
  rw [← Real.rpow_neg (by linarith), neg_neg]

/-- Equal-shape hazard-rate ordering `HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ)` for
`0 < α₁ < α` (`cor:genGLLhr-theta`, with the second branch relaxed to `θ < 1` to avoid overlap at
`θ = 1`). -/
theorem hazardRateLe_ellMeasure_of_theta_eq {α β θ α₁ β₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα_lt : α₁ < α)
    (h0 : β * α ^ (θ - 1) ≤ β₁ * α₁ ^ (θ - 1))
    (hge1 : 1 ≤ θ → (1 - α) * β ^ (1 / θ) ≤ (1 - α₁) * β₁ ^ (1 / θ))
    (hlt1 : θ < 1 → β * α ^ θ ≤ β₁ * α₁ ^ θ) :
    HazardRateLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ) := by
  refine hazardRateLe_ellMeasure_of_inv_le hα.le hβ hθ hα₁.le hβ₁ hθ fun x hx ↦ ?_
  have hw : ∀ t ≥ 0, 0 < t / β + α ^ θ := fun t ht ↦
    add_pos_of_nonneg_of_pos (div_nonneg ht hβ.le) (Real.rpow_pos_of_pos hα θ)
  have hw₁ : ∀ t ≥ 0, 0 < t / β₁ + α₁ ^ θ := fun t ht ↦
    add_pos_of_nonneg_of_pos (div_nonneg ht hβ₁.le) (Real.rpow_pos_of_pos hα₁ θ)
  let c : ℝ := β * α ^ θ
  let c₁ : ℝ := β₁ * α₁ ^ θ
  have hc : 0 < c := mul_pos hβ (Real.rpow_pos_of_pos hα θ)
  have hc₁ : 0 < c₁ := mul_pos hβ₁ (Real.rpow_pos_of_pos hα₁ θ)
  let A : ℝ := (1 - α) * β ^ (1 / θ)
  let A₁ : ℝ := (1 - α₁) * β₁ ^ (1 / θ)
  let W : ℝ → ℝ := fun t ↦
    (c₁ - c) + A₁ * (t + c₁) ^ (1 - 1 / θ) - A * (t + c) ^ (1 - 1 / θ)
  have hW_eq : ∀ t ≥ 0,
      (ellHazardRate α₁ β₁ θ t)⁻¹ - (ellHazardRate α β θ t)⁻¹ = θ * W t := by
    intro t ht
    rw [inv_ellHazardRate_eq_alt hα₁.le hβ₁ hθ ht (hw₁ t ht),
      inv_ellHazardRate_eq_alt hα.le hβ hθ ht (hw t ht)]
    dsimp only [W, A, A₁, c, c₁]
    ring
  have hW_cont : ContinuousOn W (Set.Ici 0) := by
    have hp₁ : ContinuousOn (fun t ↦ (t + c₁) ^ (1 - 1 / θ)) (Set.Ici 0) :=
      (continuousOn_id.add continuousOn_const).rpow_const
        fun t (ht : 0 ≤ t) ↦ Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith)
    have hp : ContinuousOn (fun t ↦ (t + c) ^ (1 - 1 / θ)) (Set.Ici 0) :=
      (continuousOn_id.add continuousOn_const).rpow_const
        fun t (ht : 0 ≤ t) ↦ Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith)
    exact ((continuousOn_const.add (continuousOn_const.mul hp₁)).sub
      (continuousOn_const.mul hp))
  have hW_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt W
        ((1 - 1 / θ) * (A₁ * (t + c₁) ^ (-1 / θ) - A * (t + c) ^ (-1 / θ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    have hd₁ : HasDerivAt (fun s ↦ (s + c₁) ^ (1 - 1 / θ))
        ((1 - 1 / θ) * (t + c₁) ^ (-1 / θ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s + c₁) 1 t := (hasDerivAt_id t).add_const c₁
      refine (hlin.rpow_const (Or.inl (by linarith : t + c₁ ≠ 0))).congr_deriv ?_
      have hexp : (1 - 1 / θ : ℝ) - 1 = -1 / θ := by ring
      rw [hexp]
      ring
    have hd : HasDerivAt (fun s ↦ (s + c) ^ (1 - 1 / θ))
        ((1 - 1 / θ) * (t + c) ^ (-1 / θ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s + c) 1 t := (hasDerivAt_id t).add_const c
      refine (hlin.rpow_const (Or.inl (by linarith : t + c ≠ 0))).congr_deriv ?_
      have hexp : (1 - 1 / θ : ℝ) - 1 = -1 / θ := by ring
      rw [hexp]
      ring
    refine (((hd₁.const_mul A₁).const_add (c₁ - c)).sub (hd.const_mul A)).congr_deriv ?_
    ring
  have hW0 : 0 ≤ W 0 := by
    have hpow_c : β ^ (1 / θ) * c ^ (1 - 1 / θ) = β * α ^ (θ - 1) := by
      dsimp only [c]
      rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hα.le θ),
        ← mul_assoc, ← Real.rpow_add hβ, ← Real.rpow_mul hα.le]
      have he1 : 1 / θ + (1 - 1 / θ) = 1 := by ring
      have he2 : θ * (1 - 1 / θ) = θ - 1 := by field_simp
      rw [he1, Real.rpow_one, he2]
    have hpow_c₁ : β₁ ^ (1 / θ) * c₁ ^ (1 - 1 / θ) = β₁ * α₁ ^ (θ - 1) := by
      dsimp only [c₁]
      rw [Real.mul_rpow hβ₁.le (Real.rpow_nonneg hα₁.le θ),
        ← mul_assoc, ← Real.rpow_add hβ₁, ← Real.rpow_mul hα₁.le]
      have he1 : 1 / θ + (1 - 1 / θ) = 1 := by ring
      have he2 : θ * (1 - 1 / θ) = θ - 1 := by field_simp
      rw [he1, Real.rpow_one, he2]
    have ha_self : α * α ^ (θ - 1) = α ^ θ := by
      conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
      rw [Real.rpow_add hα, Real.rpow_one]
    have ha₁_self : α₁ * α₁ ^ (θ - 1) = α₁ ^ θ := by
      conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
      rw [Real.rpow_add hα₁, Real.rpow_one]
    have hW0_eq : W 0 = β₁ * α₁ ^ (θ - 1) - β * α ^ (θ - 1) := by
      dsimp only [W, A, A₁]
      rw [zero_add, zero_add]
      calc (c₁ - c) + (1 - α₁) * β₁ ^ (1 / θ) * c₁ ^ (1 - 1 / θ) -
            (1 - α) * β ^ (1 / θ) * c ^ (1 - 1 / θ)
          = (c₁ - c) + (1 - α₁) * (β₁ ^ (1 / θ) * c₁ ^ (1 - 1 / θ)) -
              (1 - α) * (β ^ (1 / θ) * c ^ (1 - 1 / θ)) := by ring
        _ = (β₁ * α₁ ^ θ - β * α ^ θ) + (1 - α₁) * (β₁ * α₁ ^ (θ - 1)) -
              (1 - α) * (β * α ^ (θ - 1)) := by rw [hpow_c, hpow_c₁]
        _ = β₁ * (α₁ ^ θ - α₁ * α₁ ^ (θ - 1) + α₁ ^ (θ - 1)) -
              β * (α ^ θ - α * α ^ (θ - 1) + α ^ (θ - 1)) := by ring
        _ = β₁ * α₁ ^ (θ - 1) - β * α ^ (θ - 1) := by rw [ha_self, ha₁_self]; ring
    linarith
  have hneg : ∀ w : ℝ, 0 < w → w ^ (-1 / θ) = (w ^ (1 / θ))⁻¹ := fun w hw ↦ by
    rw [← Real.rpow_neg hw.le]
    congr 1
    ring
  have hAc_eq : A * c ^ (-1 / θ) = 1 / α - 1 := by
    have hpow_c : β ^ (1 / θ) * c ^ (-1 / θ) = α⁻¹ := by
      dsimp only [c]
      rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hα.le θ),
        ← mul_assoc, ← Real.rpow_add hβ, ← Real.rpow_mul hα.le,
        show (1 / θ + -1 / θ : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
        show θ * (-1 / θ) = -1 by field_simp, Real.rpow_neg_one]
    dsimp only [A]
    rw [mul_assoc, hpow_c]
    field_simp
  have hA0_lt : A * c ^ (-1 / θ) < A₁ * c₁ ^ (-1 / θ) := by
    have hpow_c₁ : β₁ ^ (1 / θ) * c₁ ^ (-1 / θ) = α₁⁻¹ := by
      dsimp only [c₁]
      rw [Real.mul_rpow hβ₁.le (Real.rpow_nonneg hα₁.le θ),
        ← mul_assoc, ← Real.rpow_add hβ₁, ← Real.rpow_mul hα₁.le,
        show (1 / θ + -1 / θ : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
        show θ * (-1 / θ) = -1 by field_simp, Real.rpow_neg_one]
    have heq2 : A₁ * c₁ ^ (-1 / θ) = 1 / α₁ - 1 := by
      dsimp only [A₁]
      rw [mul_assoc, hpow_c₁]
      field_simp
    rw [hAc_eq, heq2]
    linarith [one_div_lt_one_div_of_lt hα₁ hα_lt]
  have hcross_pos : ∀ {u v B B₁ : ℝ}, 0 < u → 0 < v → 0 < B → 0 < B₁ →
      (B / B₁ ≤ (u / v) ^ (1 / θ) ↔ B * u ^ (-1 / θ) ≤ B₁ * v ^ (-1 / θ)) ∧
      ((u / v) ^ (1 / θ) ≤ B / B₁ ↔ B₁ * v ^ (-1 / θ) ≤ B * u ^ (-1 / θ)) := by
    intro u v B B₁ hu hv hB_p hB₁_p
    rw [Real.div_rpow hu.le hv.le,
      div_le_div_iff₀ hB₁_p (Real.rpow_pos_of_pos hv _),
      div_le_div_iff₀ (Real.rpow_pos_of_pos hv _) hB₁_p,
      hneg u hu, hneg v hv]
    have hup : 0 < u ^ (1 / θ) := Real.rpow_pos_of_pos hu _
    have hvp : 0 < v ^ (1 / θ) := Real.rpow_pos_of_pos hv _
    constructor
    · constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hup.le)
        have h'' := mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr hvp.le)
        calc B * (u ^ (1 / θ))⁻¹
            = (B * v ^ (1 / θ)) * (u ^ (1 / θ))⁻¹ * (v ^ (1 / θ))⁻¹ := by field_simp
          _ ≤ (u ^ (1 / θ) * B₁) * (u ^ (1 / θ))⁻¹ * (v ^ (1 / θ))⁻¹ := h''
          _ = B₁ * (v ^ (1 / θ))⁻¹ := by field_simp
      · intro h
        have h' := mul_le_mul_of_nonneg_right h hup.le
        have h'' := mul_le_mul_of_nonneg_right h' hvp.le
        calc B * v ^ (1 / θ)
            = (B * (u ^ (1 / θ))⁻¹) * u ^ (1 / θ) * v ^ (1 / θ) := by field_simp
          _ ≤ (B₁ * (v ^ (1 / θ))⁻¹) * u ^ (1 / θ) * v ^ (1 / θ) := h''
          _ = u ^ (1 / θ) * B₁ := by field_simp
    · constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hup.le)
        have h'' := mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr hvp.le)
        calc B₁ * (v ^ (1 / θ))⁻¹
            = (u ^ (1 / θ) * B₁) * (u ^ (1 / θ))⁻¹ * (v ^ (1 / θ))⁻¹ := by field_simp
          _ ≤ (B * v ^ (1 / θ)) * (u ^ (1 / θ))⁻¹ * (v ^ (1 / θ))⁻¹ := h''
          _ = B * (u ^ (1 / θ))⁻¹ := by field_simp
      · intro h
        have h' := mul_le_mul_of_nonneg_right h hup.le
        have h'' := mul_le_mul_of_nonneg_right h' hvp.le
        calc u ^ (1 / θ) * B₁
            = (B₁ * (v ^ (1 / θ))⁻¹) * u ^ (1 / θ) * v ^ (1 / θ) := by field_simp
          _ ≤ (B * (u ^ (1 / θ))⁻¹) * u ^ (1 / θ) * v ^ (1 / θ) := h''
          _ = B * v ^ (1 / θ) := by field_simp
  have hWx : 0 ≤ W x := by
    rcases lt_trichotomy θ 1 with hθ_lt | rfl | h1θ
    · -- Case 1: `0 < θ < 1`
      have hcc₁ : c ≤ c₁ := hlt1 hθ_lt
      have hexp_neg : 1 - 1 / θ < 0 := sub_neg.mpr (one_lt_one_div hθ hθ_lt)
      have hlim : Tendsto W atTop (𝓝 (c₁ - c)) := by
        have h1 := (tendsto_const_nhds (x := A₁)).mul (tendsto_rpow_neg_atTop (c := c₁) hexp_neg)
        have h2 := (tendsto_const_nhds (x := A)).mul (tendsto_rpow_neg_atTop (c := c) hexp_neg)
        simpa [W] using ((tendsto_const_nhds (x := c₁ - c)).add h1).sub h2
      rcases le_or_gt (1 - α₁) 0 with hα₁_ge1 | hα₁_lt1
      · -- Subcase `1 ≤ α₁ < α`
        have hA_neg : A < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
        rcases hα₁_ge1.eq_or_lt with hα₁1 | hα₁_gt1
        · have hA₁0 : A₁ = 0 := by simp [A₁, hα₁1]
          have hanti : AntitoneOn W (Set.Ici 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont
              (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
            rw [(hW_deriv t ht).deriv]
            rw [interior_Ici] at ht
            change 0 < t at ht
            rw [hA₁0, zero_mul, zero_sub]
            have h2 : A * (t + c) ^ (-1 / θ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hA_neg.le (Real.rpow_nonneg (by linarith) _)
            exact mul_nonpos_of_nonpos_of_nonneg hexp_neg.le (by linarith)
          have hge_lim : c₁ - c ≤ W x := by
            refine le_of_tendsto hlim ?_
            filter_upwards [eventually_ge_atTop x] with t ht
            exact hanti hx.le (hx.le.trans ht) ht
          linarith
        · have hA₁_neg : A₁ < 0 := mul_neg_of_neg_of_pos hα₁_gt1 (by positivity)
          have hnegA_pos : 0 < -A := neg_pos.mpr hA_neg
          have hnegA₁_pos : 0 < -A₁ := neg_pos.mpr hA₁_neg
          let g : ℝ → ℝ := fun t ↦ (t + c) / (t + c₁)
          have hg_mono : MonotoneOn g (Set.Ici 0) := affine_ratio_monotoneOn hc₁ hcc₁
          have hg_lim : Tendsto g atTop (𝓝 1) := tendsto_affine_ratio_atTop
          let r : ℝ := ((-A) / (-A₁)) ^ θ
          have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hnegA_pos hnegA₁_pos) θ
          have hsign : ∀ t ≥ 0,
              (g t ≤ r → A * (t + c) ^ (-1 / θ) ≤ A₁ * (t + c₁) ^ (-1 / θ)) ∧
              (r ≤ g t → A₁ * (t + c₁) ^ (-1 / θ) ≤ A * (t + c) ^ (-1 / θ)) := by
            intro t ht
            have htc : 0 < t + c := by linarith
            have htc₁ : 0 < t + c₁ := by linarith
            have hr_iff : g t ≤ r ↔ ((t + c) / (t + c₁)) ^ (1 / θ) ≤ (-A) / (-A₁) := by
              dsimp only [r, g]
              rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hθ),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one]
            have hr_iff' : r ≤ g t ↔ (-A) / (-A₁) ≤ ((t + c) / (t + c₁)) ^ (1 / θ) := by
              dsimp only [r, g]
              rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hθ),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have h' := (hcross_pos htc htc₁ hnegA_pos hnegA₁_pos).2.mp (hr_iff.mp h)
              linarith
            · have h' := (hcross_pos htc htc₁ hnegA_pos hnegA₁_pos).1.mp (hr_iff'.mp h)
              linarith
          have hg0_lt_r : g 0 < r := by
            dsimp only [r, g]
            rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hθ),
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one,
              Real.div_rpow (by linarith) (by linarith),
              div_lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hnegA₁_pos]
            have h0' := hA0_lt
            rw [hneg c hc, hneg c₁ hc₁] at h0'
            have hcp : 0 < c ^ (1 / θ) := Real.rpow_pos_of_pos hc _
            have hc₁p : 0 < c₁ ^ (1 / θ) := Real.rpow_pos_of_pos hc₁ _
            have h0'' := mul_lt_mul_of_pos_right h0' hcp
            have h0''' := mul_lt_mul_of_pos_right h0'' hc₁p
            calc (0 + c) ^ (1 / θ) * (-A₁)
                = -(A₁ * (c₁ ^ (1 / θ))⁻¹ * c ^ (1 / θ) * c₁ ^ (1 / θ)) := by
                    rw [zero_add]; field_simp
              _ < -(A * (c ^ (1 / θ))⁻¹ * c ^ (1 / θ) * c₁ ^ (1 / θ)) := neg_lt_neg h0'''
              _ = (-A) * (0 + c₁) ^ (1 / θ) := by rw [zero_add]; field_simp
          rcases le_or_gt 1 r with h1r | hr1
          · have hanti : AntitoneOn W (Set.Ici 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont
                (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
              rw [(hW_deriv t ht).deriv]
              rw [interior_Ici] at ht
              change 0 < t at ht
              have hgt_lim : g t ≤ 1 := by
                refine ge_of_tendsto hg_lim ?_
                filter_upwards [eventually_ge_atTop t] with s hs
                exact hg_mono ht.le (ht.le.trans hs) hs
              have hle := (hsign t ht.le).1 (hgt_lim.trans h1r)
              exact mul_nonpos_of_nonpos_of_nonneg hexp_neg.le (by linarith)
            have hge_lim : c₁ - c ≤ W x := by
              refine le_of_tendsto hlim ?_
              filter_upwards [eventually_ge_atTop x] with t ht
              exact hanti hx.le (hx.le.trans ht) ht
            linarith
          · have hg_cont : ContinuousOn g (Set.Ici 0) :=
              (continuousOn_id.add continuousOn_const).div
                (continuousOn_id.add continuousOn_const)
                fun t (ht : 0 ≤ t) ↦ by linarith
            obtain ⟨b, hb⟩ :=
              eventually_atTop.mp (hg_lim.eventually (eventually_gt_nhds hr1))
            set b' : ℝ := max 0 b
            have hb'_nonneg : 0 ≤ b' := le_max_left 0 b
            have hb'_gt : r < g b' := hb b' (le_max_right 0 b)
            obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
              intermediate_value_Icc hb'_nonneg (hg_cont.mono Set.Icc_subset_Ici_self)
                ⟨hg0_lt_r.le, hb'_gt.le⟩
            have hx₀_nonneg : 0 ≤ x₀ := hx₀_mem.1
            have hA_eq_x₀ : A₁ * (x₀ + c₁) ^ (-1 / θ) = A * (x₀ + c) ^ (-1 / θ) := by
              have hle1 := (hsign x₀ hx₀_nonneg).1 hx₀_eq.le
              have hle2 := (hsign x₀ hx₀_nonneg).2 hx₀_eq.ge
              linarith
            have hWx₀ : 0 ≤ W x₀ := by
              have hx₀c : 0 < x₀ + c := by linarith
              have hx₀c₁ : 0 < x₀ + c₁ := by linarith
              have hsp : (x₀ + c) ^ (1 - 1 / θ) = (x₀ + c) ^ (-1 / θ) * (x₀ + c) := by
                conv_lhs => rw [show (1 - 1 / θ : ℝ) = -1 / θ + 1 by ring]
                rw [Real.rpow_add hx₀c, Real.rpow_one]
              have hsp₁ : (x₀ + c₁) ^ (1 - 1 / θ) = (x₀ + c₁) ^ (-1 / θ) * (x₀ + c₁) := by
                conv_lhs => rw [show (1 - 1 / θ : ℝ) = -1 / θ + 1 by ring]
                rw [Real.rpow_add hx₀c₁, Real.rpow_one]
              have hW_fac : W x₀ = (c₁ - c) * (1 + A * (x₀ + c) ^ (-1 / θ)) := by
                dsimp only [W]
                rw [hsp, hsp₁, ← mul_assoc, ← mul_assoc, hA_eq_x₀]
                ring
              have hrpow_le : (x₀ + c) ^ (-1 / θ) ≤ c ^ (-1 / θ) :=
                Real.rpow_le_rpow_of_nonpos hc (by linarith)
                  (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
              have hA_bound : A * c ^ (-1 / θ) ≤ A * (x₀ + c) ^ (-1 / θ) :=
                mul_le_mul_of_nonpos_left hrpow_le hA_neg.le
              have h1_pos : 0 < 1 + A * (x₀ + c) ^ (-1 / θ) := by
                have hα_inv : 0 < 1 / α := one_div_pos.mpr hα
                linarith
              rw [hW_fac]
              exact mul_nonneg (by linarith) h1_pos.le
            rcases le_or_gt x x₀ with hxx₀ | hx₀x
            · have hanti : AntitoneOn W (Set.Icc 0 x₀) := by
                refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀)
                  (hW_cont.mono Set.Icc_subset_Ici_self)
                  (fun t ht ↦ ?_) fun t ht ↦ ?_
                · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                    rw [interior_Ici]; rw [interior_Icc] at ht; exact ht.1
                  exact (hW_deriv t ht_int).differentiableAt.differentiableWithinAt
                · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                    rw [interior_Ici]; rw [interior_Icc] at ht; exact ht.1
                  rw [(hW_deriv t ht_int).deriv]
                  rw [interior_Icc] at ht
                  have hgt : g t ≤ r := hx₀_eq ▸ hg_mono ht.1.le hx₀_nonneg ht.2.le
                  have hle := (hsign t ht.1.le).1 hgt
                  exact mul_nonpos_of_nonpos_of_nonneg hexp_neg.le (by linarith)
              exact hWx₀.trans (hanti ⟨hx.le, hxx₀⟩ ⟨hx₀_nonneg, le_rfl⟩ hxx₀)
            · have hmono : MonotoneOn W (Set.Ici x₀) := by
                refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
                  (hW_cont.mono (Set.Ici_subset_Ici.mpr hx₀_nonneg))
                  (fun t ht ↦ ?_) fun t ht ↦ ?_
                · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                    rw [interior_Ici]; rw [interior_Ici] at ht; exact hx₀_nonneg.trans_lt ht
                  exact (hW_deriv t ht_int).differentiableAt.differentiableWithinAt
                · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                    rw [interior_Ici]; rw [interior_Ici] at ht; exact hx₀_nonneg.trans_lt ht
                  rw [(hW_deriv t ht_int).deriv]
                  rw [interior_Ici] at ht
                  have hgt : r ≤ g t := hx₀_eq ▸ hg_mono hx₀_nonneg (hx₀_nonneg.trans ht.le) ht.le
                  have hle := (hsign t (hx₀_nonneg.trans ht.le)).2 hgt
                  exact mul_nonneg_of_nonpos_of_nonpos hexp_neg.le (by linarith)
              exact hWx₀.trans (hmono le_rfl hx₀x.le hx₀x.le)
      · rcases le_or_gt (1 - α) 0 with hα_ge1 | hα_lt1
        · -- Subcase `α₁ < 1 ≤ α`: every summand of `W` is nonnegative directly
          have hA₁_nn : 0 ≤ A₁ := mul_nonneg hα₁_lt1.le (by positivity)
          have hA_le : A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_ge1 (by positivity)
          dsimp only [W]
          have h1 : 0 ≤ A₁ * (x + c₁) ^ (1 - 1 / θ) :=
            mul_nonneg hA₁_nn (Real.rpow_nonneg (by linarith) _)
          have h2 : A * (x + c) ^ (1 - 1 / θ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hA_le (Real.rpow_nonneg (by linarith) _)
          linarith
        · -- Subcase `α₁ < α < 1`: `A > 0` and `A₁ > 0`
          have hA_pos : 0 < A := mul_pos hα_lt1 (by positivity)
          have hA₁_pos : 0 < A₁ := mul_pos hα₁_lt1 (by positivity)
          let g : ℝ → ℝ := fun t ↦ (t + c) / (t + c₁)
          have hg_mono : MonotoneOn g (Set.Ici 0) := affine_ratio_monotoneOn hc₁ hcc₁
          have hg_lim : Tendsto g atTop (𝓝 1) := tendsto_affine_ratio_atTop
          let r : ℝ := (A / A₁) ^ θ
          have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hA_pos hA₁_pos) θ
          have hsign : ∀ t ≥ 0,
              (r ≤ g t → A * (t + c) ^ (-1 / θ) ≤ A₁ * (t + c₁) ^ (-1 / θ)) ∧
              (g t ≤ r → A₁ * (t + c₁) ^ (-1 / θ) ≤ A * (t + c) ^ (-1 / θ)) := by
            intro t ht
            have htc : 0 < t + c := by linarith
            have htc₁ : 0 < t + c₁ := by linarith
            have hr_iff : r ≤ g t ↔ A / A₁ ≤ ((t + c) / (t + c₁)) ^ (1 / θ) := by
              dsimp only [r, g]
              rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hθ),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one]
            have hr_iff' : g t ≤ r ↔ ((t + c) / (t + c₁)) ^ (1 / θ) ≤ A / A₁ := by
              dsimp only [r, g]
              rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hθ),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one]
            exact ⟨fun h ↦ (hcross_pos htc htc₁ hA_pos hA₁_pos).1.mp (hr_iff.mp h),
              fun h ↦ (hcross_pos htc htc₁ hA_pos hA₁_pos).2.mp (hr_iff'.mp h)⟩
          rcases le_or_gt r (g 0) with hrg0 | hg0r
          · have hanti : AntitoneOn W (Set.Ici 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont
                (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
              rw [(hW_deriv t ht).deriv]
              rw [interior_Ici] at ht
              change 0 < t at ht
              have hle := (hsign t ht.le).1 (hrg0.trans (hg_mono le_rfl ht.le ht.le))
              exact mul_nonpos_of_nonpos_of_nonneg hexp_neg.le (by linarith)
            have hge_lim : c₁ - c ≤ W x := by
              refine le_of_tendsto hlim ?_
              filter_upwards [eventually_ge_atTop x] with t ht
              exact hanti hx.le (hx.le.trans ht) ht
            linarith
          · rcases le_or_gt 1 r with h1r | hr1
            · have hmono : MonotoneOn W (Set.Ici 0) := by
                refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hW_cont
                  (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
                rw [(hW_deriv t ht).deriv]
                rw [interior_Ici] at ht
                change 0 < t at ht
                have hgt_lim : g t ≤ 1 := by
                  refine ge_of_tendsto hg_lim ?_
                  filter_upwards [eventually_ge_atTop t] with s hs
                  exact hg_mono ht.le (ht.le.trans hs) hs
                have hle := (hsign t ht.le).2 (hgt_lim.trans h1r)
                exact mul_nonneg_of_nonpos_of_nonpos hexp_neg.le (by linarith)
              exact hW0.trans (hmono le_rfl hx.le hx.le)
            · have hg_cont : ContinuousOn g (Set.Ici 0) :=
                (continuousOn_id.add continuousOn_const).div
                  (continuousOn_id.add continuousOn_const)
                  fun t (ht : 0 ≤ t) ↦ by linarith
              obtain ⟨b, hb⟩ :=
                eventually_atTop.mp (hg_lim.eventually (eventually_gt_nhds hr1))
              set b' : ℝ := max 0 b
              have hb'_nonneg : 0 ≤ b' := le_max_left 0 b
              have hb'_gt : r < g b' := hb b' (le_max_right 0 b)
              obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
                intermediate_value_Icc hb'_nonneg (hg_cont.mono Set.Icc_subset_Ici_self)
                  ⟨hg0r.le, hb'_gt.le⟩
              have hx₀_nonneg : 0 ≤ x₀ := hx₀_mem.1
              rcases le_or_gt x x₀ with hxx₀ | hx₀x
              · have hmono : MonotoneOn W (Set.Icc 0 x₀) := by
                  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
                    (hW_cont.mono Set.Icc_subset_Ici_self)
                    (fun t ht ↦ ?_) fun t ht ↦ ?_
                  · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                      rw [interior_Ici]; rw [interior_Icc] at ht; exact ht.1
                    exact (hW_deriv t ht_int).differentiableAt.differentiableWithinAt
                  · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                      rw [interior_Ici]; rw [interior_Icc] at ht; exact ht.1
                    rw [(hW_deriv t ht_int).deriv]
                    rw [interior_Icc] at ht
                    have hgt : g t ≤ r := hx₀_eq ▸ hg_mono ht.1.le hx₀_nonneg ht.2.le
                    have hle := (hsign t ht.1.le).2 hgt
                    exact mul_nonneg_of_nonpos_of_nonpos hexp_neg.le (by linarith)
                exact hW0.trans (hmono ⟨le_rfl, hx₀_nonneg⟩ ⟨hx.le, hxx₀⟩ hx.le)
              · have hanti : AntitoneOn W (Set.Ici x₀) := by
                  refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
                    (hW_cont.mono (Set.Ici_subset_Ici.mpr hx₀_nonneg))
                    (fun t ht ↦ ?_) fun t ht ↦ ?_
                  · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                      rw [interior_Ici]; rw [interior_Ici] at ht; exact hx₀_nonneg.trans_lt ht
                    exact (hW_deriv t ht_int).differentiableAt.differentiableWithinAt
                  · have ht_int : t ∈ interior (Set.Ici (0 : ℝ)) := by
                      rw [interior_Ici]; rw [interior_Ici] at ht; exact hx₀_nonneg.trans_lt ht
                    rw [(hW_deriv t ht_int).deriv]
                    rw [interior_Ici] at ht
                    have hgt : r ≤ g t := hx₀_eq ▸ hg_mono hx₀_nonneg (hx₀_nonneg.trans ht.le) ht.le
                    have hle := (hsign t (hx₀_nonneg.trans ht.le)).1 hgt
                    exact mul_nonpos_of_nonpos_of_nonneg hexp_neg.le (by linarith)
                have hge_lim : c₁ - c ≤ W x := by
                  refine le_of_tendsto hlim ?_
                  filter_upwards [eventually_ge_atTop x] with t ht
                  exact hanti hx₀x.le (hx₀x.le.trans ht) ht
                linarith
    · -- Case 2: `θ = 1`
      have hW_one : W x = β₁ - β := by
        dsimp only [W, A, A₁, c, c₁]
        simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
        ring
      rw [hW_one]
      have h0' : β ≤ β₁ := by simpa using h0
      linarith
    · -- Case 3: `1 < θ`
      have hA_le_A₁ : A ≤ A₁ := hge1 h1θ.le
      have hexp_pos : 0 < 1 - 1 / θ := sub_pos.mpr ((div_lt_one hθ).mpr h1θ)
      have hmono : MonotoneOn W (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hW_cont
          (fun t ht ↦ (hW_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hW_deriv t ht).deriv]
        rw [interior_Ici] at ht
        change 0 < t at ht
        refine mul_nonneg hexp_pos.le ?_
        rcases le_or_gt A₁ 0 with hA₁_le | hA₁_pos
        · -- Subcase `A ≤ A₁ ≤ 0`
          have hA_le : A ≤ 0 := hA_le_A₁.trans hA₁_le
          rcases le_or_gt c c₁ with hcc₁ | hc₁c
          · have hrpow : (t + c₁) ^ (-1 / θ) ≤ (t + c) ^ (-1 / θ) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
            nlinarith [Real.rpow_nonneg (show 0 ≤ t + c₁ by linarith) (-1 / θ)]
          · rcases hA₁_le.eq_or_lt with hA₁0 | hA₁_neg
            · rw [hA₁0, zero_mul, zero_sub]
              have hA_neg : A < 0 := by
                have hne : A ≠ 0 := by
                  dsimp only [A]
                  have : 1 - α ≠ 0 := by
                    have : 1 - α₁ ≤ 0 := nonpos_of_mul_nonpos_left hA₁0.le (by positivity)
                    linarith
                  exact mul_ne_zero this (by positivity)
                exact lt_of_le_of_ne hA_le hne
              exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hA_neg.le
                (Real.rpow_nonneg (by linarith) _))
            · have hnegA₁_pos : 0 < -A₁ := neg_pos.mpr hA₁_neg
              have hnegA_pos : 0 < -A := neg_pos.mpr (hA_le_A₁.trans_lt hA₁_neg)
              let g : ℝ → ℝ := fun s ↦ (s + c) / (s + c₁)
              have hg_anti : AntitoneOn g (Set.Ici 0) := affine_ratio_antitoneOn hc₁ hc₁c.le
              have hg0t : g t ≤ g 0 := hg_anti le_rfl ht.le ht.le
              have h0_pow : ((0 + c) / (0 + c₁)) ^ (1 / θ) < (-A) / (-A₁) := by
                rw [Real.div_rpow (by linarith) (by linarith),
                  div_lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hnegA₁_pos]
                have h0' := hA0_lt
                rw [hneg c hc, hneg c₁ hc₁] at h0'
                have hcp : 0 < c ^ (1 / θ) := Real.rpow_pos_of_pos hc _
                have hc₁p : 0 < c₁ ^ (1 / θ) := Real.rpow_pos_of_pos hc₁ _
                have h0'' := mul_lt_mul_of_pos_right h0' hcp
                have h0''' := mul_lt_mul_of_pos_right h0'' hc₁p
                calc (0 + c) ^ (1 / θ) * (-A₁)
                    = -(A₁ * (c₁ ^ (1 / θ))⁻¹ * c ^ (1 / θ) * c₁ ^ (1 / θ)) := by
                        rw [zero_add]; field_simp
                  _ < -(A * (c ^ (1 / θ))⁻¹ * c ^ (1 / θ) * c₁ ^ (1 / θ)) :=
                        neg_lt_neg h0'''
                  _ = (-A) * (0 + c₁) ^ (1 / θ) := by rw [zero_add]; field_simp
              have ht_pow : ((t + c) / (t + c₁)) ^ (1 / θ) ≤ (-A) / (-A₁) :=
                (Real.rpow_le_rpow (by positivity) hg0t (one_div_nonneg.mpr hθ.le)).trans h0_pow.le
              have hfin :=
                (hcross_pos (by linarith) (by linarith) hnegA_pos hnegA₁_pos).2.mp ht_pow
              linarith
        · -- Subcase `0 < A₁`
          rcases le_or_gt A 0 with hA_le | hA_pos
          · have h1 : 0 ≤ A₁ * (t + c₁) ^ (-1 / θ) :=
              mul_nonneg hA₁_pos.le (Real.rpow_nonneg (by linarith) _)
            have h2 : A * (t + c) ^ (-1 / θ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hA_le (Real.rpow_nonneg (by linarith) _)
            linarith
          · rcases le_or_gt c₁ c with hc₁c | hcc₁
            · have hrpow : (t + c) ^ (-1 / θ) ≤ (t + c₁) ^ (-1 / θ) :=
                Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
                  (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
              nlinarith [Real.rpow_nonneg (show 0 ≤ t + c by linarith) (-1 / θ)]
            · let g : ℝ → ℝ := fun s ↦ (s + c) / (s + c₁)
              have hg_mono : MonotoneOn g (Set.Ici 0) := affine_ratio_monotoneOn hc₁ hcc₁.le
              have hg0t : g 0 ≤ g t := hg_mono le_rfl ht.le ht.le
              have h0_pow : A / A₁ < ((0 + c) / (0 + c₁)) ^ (1 / θ) := by
                rw [Real.div_rpow (by linarith) (by linarith),
                  div_lt_div_iff₀ hA₁_pos (Real.rpow_pos_of_pos (by linarith) _)]
                have h0' := hA0_lt
                rw [hneg c hc, hneg c₁ hc₁] at h0'
                have hcp : 0 < c ^ (1 / θ) := Real.rpow_pos_of_pos hc _
                have hc₁p : 0 < c₁ ^ (1 / θ) := Real.rpow_pos_of_pos hc₁ _
                have h0'' := mul_lt_mul_of_pos_right h0' hcp
                have h0''' := mul_lt_mul_of_pos_right h0'' hc₁p
                calc A * (0 + c₁) ^ (1 / θ)
                    = (A * (c ^ (1 / θ))⁻¹) * c ^ (1 / θ) * c₁ ^ (1 / θ) := by
                        rw [zero_add]; field_simp
                  _ < (A₁ * (c₁ ^ (1 / θ))⁻¹) * c ^ (1 / θ) * c₁ ^ (1 / θ) := h0'''
                  _ = (0 + c) ^ (1 / θ) * A₁ := by rw [zero_add]; field_simp
              have ht_pow : A / A₁ ≤ ((t + c) / (t + c₁)) ^ (1 / θ) :=
                h0_pow.le.trans (Real.rpow_le_rpow (by positivity) hg0t (one_div_nonneg.mpr hθ.le))
              exact sub_nonneg.mpr
                ((hcross_pos (by linarith) (by linarith) hA_pos hA₁_pos).1.mp ht_pow)
      exact hW0.trans (hmono le_rfl hx.le hx.le)
  have hdiff_nn : 0 ≤ (ellHazardRate α₁ β₁ θ x)⁻¹ - (ellHazardRate α β θ x)⁻¹ := by
    rw [hW_eq x hx.le]
    exact mul_nonneg hθ.le hWx
  linarith

/-- Explicit counterexample to `cor:genGLLhr-theta-alpha0` when `α = 0` and `0 < θ < 1`: for
`(α, β, θ) = (0, 1/16, 1/2)` and `(α₁, β₁, θ₁) = (1/4, 1, 1/2)`,
`β ^ (1 / θ) ≤ (1 - α₁) * β₁ ^ (1 / θ)` and `(HR6)` (both in the literal $1 - \alpha_1^\theta$ form
and in the proof-intended $(1 - \alpha_1)^\theta$ form) hold, yet
`¬ HazardRateLe (ellMeasure 0 (1 / 16) (1 / 2)) (ellMeasure (1 / 4) 1 (1 / 2))`. -/
theorem not_hazardRateLe_ellMeasure_theta_alpha0_counterexample :
    (1 / 16 : ℝ) ^ (1 / (1 / 2 : ℝ)) ≤ (1 - 1 / 4) * (1 : ℝ) ^ (1 / (1 / 2 : ℝ)) ∧
      (1 - 1 / 4 : ℝ) * (1 / 2 - 1) < 0 ∧
      0 ≤ (1 / 4 : ℝ) + (1 - 1 / 4) * (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) *
        (((1 - (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - 1 / (1 / 2 : ℝ)) - 1 / 16) /
          ((1 * (1 - (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) - 1 / 16) ^ (1 - 1 / (1 / 2 : ℝ)))) ∧
      0 ≤ (1 / 4 : ℝ) + (1 - 1 / 4) * (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) *
        ((((1 - 1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - 1 / (1 / 2 : ℝ)) - 1 / 16) /
          ((1 * ((1 - 1 / 4 : ℝ) ^ (1 / 2 : ℝ)) - 1 / 16) ^ (1 - 1 / (1 / 2 : ℝ)))) ∧
      ¬ HazardRateLe (ellMeasure 0 (1 / 16) (1 / 2)) (ellMeasure (1 / 4) 1 (1 / 2)) := by
  have hexp : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
  have h14_pow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    calc (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_num
      _ = 1 / 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hhr6_lit :
      0 ≤ (1 / 4 : ℝ) + (1 - 1 / 4) * (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) *
        (((1 - (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - 1 / (1 / 2 : ℝ)) - 1 / 16) /
          ((1 * (1 - (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) - 1 / 16) ^ (1 - 1 / (1 / 2 : ℝ)))) := by
    rw [hexp, h14_pow, show (1 - 2 : ℝ) = -1 by norm_num]
    simp only [Real.rpow_neg_one]
    norm_num
  have hhr6_corr :
      0 ≤ (1 / 4 : ℝ) + (1 - 1 / 4) * (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) *
        ((((1 - 1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - 1 / (1 / 2 : ℝ)) - 1 / 16) /
          ((1 * ((1 - 1 / 4 : ℝ) ^ (1 / 2 : ℝ)) - 1 / 16) ^ (1 - 1 / (1 / 2 : ℝ)))) := by
    rw [hexp, show (1 - 2 : ℝ) = -1 by norm_num]
    simp only [Real.rpow_neg_one]
    set r : ℝ := (1 - 1 / 4 : ℝ) ^ (1 / 2 : ℝ)
    have hr_half : 1 / 2 < r := by
      rw [← h14_pow]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hr_lt_one : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hr_pos : 0 < r := by linarith
    have hnum_pos : 0 < r⁻¹ - 1 / 16 := by
      have : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt_one
      linarith
    have hden_pos : 0 < (1 * r - 1 / 16)⁻¹ := inv_pos.mpr (by linarith)
    positivity
  refine ⟨by rw [hexp]; norm_num, by norm_num, hhr6_lit, hhr6_corr, fun hhr ↦ ?_⟩
  have hineq := hazardRateLe_iff.mp hhr (s := 0) (t := 1 / 1000) le_rfl (by norm_num)
  rw [survivalFun_ellMeasure_of_nonpos le_rfl (by norm_num) (by norm_num) le_rfl,
    survivalFun_ellMeasure_of_nonpos (by norm_num) one_pos (by norm_num) le_rfl,
    survivalFun_ellMeasure_of_nonneg le_rfl (by norm_num) (by norm_num) (by norm_num),
    survivalFun_ellMeasure_of_nonneg (by norm_num) one_pos (by norm_num) (by norm_num)] at hineq
  have h0_pow : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h0_pow, h14_pow, hexp] at hineq
  norm_num at hineq

/-- Repaired equal-shape corollary for `cor:genGLLhr-theta-alpha0` when `α = 0` and `1 ≤ θ`: if
`β > 0`, `1 ≤ θ`, `α₁ > 0`, `β₁ > 0`, and `β ^ (1 / θ) ≤ (1 - α₁) * β₁ ^ (1 / θ)`, then
`HazardRateLe (ellMeasure 0 β θ) (ellMeasure α₁ β₁ θ)`. -/
theorem hazardRateLe_ellMeasure_theta_alpha0_of_one_le {β θ α₁ β₁ : ℝ}
    (hβ : 0 < β) (hθ : 1 ≤ θ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hcond : β ^ (1 / θ) ≤ (1 - α₁) * β₁ ^ (1 / θ)) :
    HazardRateLe (ellMeasure 0 β θ) (ellMeasure α₁ β₁ θ) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  refine hazardRateLe_ellMeasure_of_inv_le le_rfl hβ hθ_pos hα₁.le hβ₁ hθ_pos fun x hx ↦ ?_
  have hw0 : 0 < x / β + (0 : ℝ) ^ θ := by
    rw [Real.zero_rpow hθ_pos.ne', add_zero]
    exact div_pos hx hβ
  have hw₁ : 0 < x / β₁ + α₁ ^ θ :=
    add_pos_of_nonneg_of_pos (div_nonneg hx.le hβ₁.le) (Real.rpow_pos_of_pos hα₁ θ)
  rw [inv_ellHazardRate_eq_alt le_rfl hβ hθ_pos hx.le hw0,
    inv_ellHazardRate_eq_alt hα₁.le hβ₁ hθ_pos hx.le hw₁]
  simp only [Real.zero_rpow hθ_pos.ne', mul_zero, add_zero, sub_zero, one_mul]
  have hexp_nn : 0 ≤ 1 - 1 / θ := sub_nonneg.mpr (div_le_one_of_le₀ hθ hθ_pos.le)
  have hc₁_pos : 0 < β₁ * α₁ ^ θ := mul_pos hβ₁ (Real.rpow_pos_of_pos hα₁ θ)
  have hrpow_le : x ^ (1 - 1 / θ) ≤ (x + β₁ * α₁ ^ θ) ^ (1 - 1 / θ) :=
    Real.rpow_le_rpow hx.le (by linarith) hexp_nn
  have h1α₁_nn : 0 ≤ 1 - α₁ :=
    nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ β ^ (1 / θ)).trans hcond)
      (Real.rpow_pos_of_pos hβ₁ _)
  have hprod_le : θ * β ^ (1 / θ) * x ^ (1 - 1 / θ) ≤
      (1 - α₁) * θ * β₁ ^ (1 / θ) * (x + β₁ * α₁ ^ θ) ^ (1 - 1 / θ) := by
    have h1 : θ * β ^ (1 / θ) ≤ (1 - α₁) * θ * β₁ ^ (1 / θ) := by
      calc θ * β ^ (1 / θ) ≤ θ * ((1 - α₁) * β₁ ^ (1 / θ)) :=
            mul_le_mul_of_nonneg_left hcond hθ_pos.le
        _ = (1 - α₁) * θ * β₁ ^ (1 / θ) := by ring
    exact mul_le_mul h1 hrpow_le (Real.rpow_nonneg hx.le _) (by positivity)
  have hterm₁ : 0 ≤ β₁ * θ * α₁ ^ θ := mul_nonneg (mul_nonneg hβ₁.le hθ_pos.le)
    (Real.rpow_nonneg hα₁.le θ)
  linarith

end EllHazardRateOrder

end Papers.arxiv_2411_03828
