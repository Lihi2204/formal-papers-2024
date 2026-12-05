module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Geometric Area Decomposition for Double BPA Second-Order Sensitivity Integrals

Formalization of the Section 4.2 integration-domain classification, Algorithm 7 weights, exact
2D-to-1D area decompositions across all three piecewise regimes, step-function evaluation, and
algorithm-faithful discrepancy witnesses for Badolle–Gupta–Khammash (`arXiv:2410.11471`,
`main.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11471.SecondOrderDomain`,
  `Papers.arxiv_2410_11471.doubleIntegralWidth`,
  `Papers.arxiv_2410_11471.doubleIntegralArea`,
  `Papers.arxiv_2410_11471.diamond_algebraic_simplification`
* `Papers.arxiv_2410_11471.upperTriWidth`, `Papers.arxiv_2410_11471.rectWidth`,
  `Papers.arxiv_2410_11471.lowerTriWidth`, `Papers.arxiv_2410_11471.diamondWidth`,
  `Papers.arxiv_2410_11471.sliceWidth`
* `Papers.arxiv_2410_11471.integral_affine_midpoint`,
  `Papers.arxiv_2410_11471.integral_affine_trapezoid`,
  `Papers.arxiv_2410_11471.integral_upperTriWidth`,
  `Papers.arxiv_2410_11471.integral_rectWidth`,
  `Papers.arxiv_2410_11471.integral_lowerTriWidth`,
  `Papers.arxiv_2410_11471.integral_diamondWidth`,
  `Papers.arxiv_2410_11471.integral_sliceWidth`,
  `Papers.arxiv_2410_11471.integral_sliceWidth_mul_const`
* `Papers.arxiv_2410_11471.integral_before_switching_le`,
  `Papers.arxiv_2410_11471.integral_before_switching_gt`,
  `Papers.arxiv_2410_11471.integral_after_switching`,
  `Papers.arxiv_2410_11471.secondOrderPiecewiseIntegral`,
  `Papers.arxiv_2410_11471.integral_double_min_eq_piecewise`,
  `Papers.arxiv_2410_11471.integral_sliceWidth_mul_stepFun`
* `Papers.arxiv_2410_11471.literalAlg5SecondOrderDifference`,
  `Papers.arxiv_2410_11471.literalAlg3SecondOrderCall`,
  `Papers.arxiv_2410_11471.literal_alg3_phi1_bug_counterexample`,
  `Papers.arxiv_2410_11471.clampedEndpointTriggersUpdate`,
  `Papers.arxiv_2410_11471.literal_clamped_endpoint_update_bug`
* `Papers.arxiv_2410_11471.double_integral_witness_regime1`,
  `Papers.arxiv_2410_11471.double_integral_witness_regime2`,
  `Papers.arxiv_2410_11471.double_integral_witness_regime3`

## Source correspondence

* `main.tex`:
  * `\label{eq:before_switching}` (lines 615–620):
    `integral_before_switching_le`, `integral_before_switching_gt`.
  * `\label{eq:after_switching}` (lines 626–631): `integral_after_switching`.
  * `\label{fig:graphical_second_order_difference}` (lines 637–641):
    `SecondOrderDomain`, `secondOrderPiecewiseIntegral`, `integral_double_min_eq_piecewise`.
  * `\label{alg:algo_2}` (lines 536–549), Algorithm 3 (lines 553–595), and Algorithm 5
    (lines 644–674): `literalAlg5SecondOrderDifference`, `literalAlg3SecondOrderCall`.
  * `\label{alg:second_order_integral}` (lines 676–699) and Algorithm 7 (lines 704–730):
    `doubleIntegralWidth`, `doubleIntegralArea`, `integral_sliceWidth_mul_stepFun`.

## Source notes

* **Algorithm 3 line 576 (`main.tex:576`)**: passes `φ^{(1)}` instead of `T^{(1)}` to
  `SecondOrderDifference` (Algorithm 5, `main.tex:647`). On segment 1 (`φ^{(1)} = 0`,
  `T^{(1)} = T₀ - (t₀ + Δt₀)`), any non-final outer step skips both branches and returns `0`;
  on segment 2 (`φ^{(1)} = T₀ - (t₀ + Δt₀)`, `T^{(1)} = T₀ - t₀`), it enters the
  before-switching branch instead of after-switching (`literal_alg3_phi1_bug_counterexample`).
* **Algorithm 3 line 586 / Algorithm 6 line 691 (`main.tex:586, 691`)**: after clamping
  `Δt ← min Δt_raw (T - t)` and advancing `t ← t + Δt`, the literal guard `if t ≤ T` is
  tautologically true even when `t + Δt_raw > T`, firing a spurious state update at `T`
  (`clampedEndpointTriggersUpdate_always`, `literal_clamped_endpoint_update_bug`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2410_11471

/-! ### Domain Classification, Algorithm 7 Weights, and Slice Widths -/

/-- The four integration sub-domain shapes in Algorithm 5 and Algorithm 7 of `main.tex`. -/
inductive SecondOrderDomain : Type
  | upperTriangular
  | rectangular
  | lowerTriangular
  | diamond
  deriving DecidableEq, Repr

/-- Exact geometric width factor `U` in Algorithm 7 (`DoubleIntegralDifference`,
`main.tex:709-725`) for a sub-step `[t₂, t₂ + Δt₂]` in `r`-coordinates. -/
noncomputable def doubleIntegralWidth (domain : SecondOrderDomain)
    (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) : ℝ :=
  match domain with
  | .upperTriangular =>
    let uStarR := T₀ - (t₀ + Δt₀) - t₂
    let uStarL := T₀ - (t₀ + Δt₀) - (t₂ + Δt₂)
    u_max - uStarR + (uStarR - uStarL) / 2
  | .rectangular => u_max - u_min
  | .lowerTriangular =>
    let uStarR := T₀ - t₀ - t₂
    let uStarL := T₀ - t₀ - (t₂ + Δt₂)
    uStarL - u_min + (uStarR - uStarL) / 2
  | .diamond =>
    let uStarRB := T₀ - (t₀ + Δt₀) - t₂
    let uStarLB := T₀ - (t₀ + Δt₀) - (t₂ + Δt₂)
    let uStarRT := T₀ - t₀ - t₂
    let uStarLT := T₀ - t₀ - (t₂ + Δt₂)
    (uStarRB - uStarLB) / 2 + (uStarRT - uStarLT) / 2 + uStarLT - uStarRB

/-- Definitional equation for `doubleIntegralWidth`. -/
theorem doubleIntegralWidth_def (domain : SecondOrderDomain)
    (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralWidth domain t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      match domain with
      | .upperTriangular =>
        u_max - (T₀ - (t₀ + Δt₀) - t₂) +
          ((T₀ - (t₀ + Δt₀) - t₂) - (T₀ - (t₀ + Δt₀) - (t₂ + Δt₂))) / 2
      | .rectangular => u_max - u_min
      | .lowerTriangular =>
        (T₀ - t₀ - (t₂ + Δt₂)) - u_min +
          ((T₀ - t₀ - t₂) - (T₀ - t₀ - (t₂ + Δt₂))) / 2
      | .diamond =>
        ((T₀ - (t₀ + Δt₀) - t₂) - (T₀ - (t₀ + Δt₀) - (t₂ + Δt₂))) / 2 +
          ((T₀ - t₀ - t₂) - (T₀ - t₀ - (t₂ + Δt₂))) / 2 +
          (T₀ - t₀ - (t₂ + Δt₂)) - (T₀ - (t₀ + Δt₀) - t₂) := rfl

/-- Exact algebraic simplification of the `diamond` branch in Algorithm 7 (`main.tex:720-724`). -/
theorem diamond_algebraic_simplification (t₂ Δt₂ t₀ Δt₀ T₀ : ℝ) :
    let uStarRB := T₀ - (t₀ + Δt₀) - t₂
    let uStarLB := T₀ - (t₀ + Δt₀) - (t₂ + Δt₂)
    let uStarRT := T₀ - t₀ - t₂
    let uStarLT := T₀ - t₀ - (t₂ + Δt₂)
    (uStarRB - uStarLB) / 2 + (uStarRT - uStarLT) / 2 + uStarLT - uStarRB = Δt₀ := by
  ring

@[simp, grind =]
theorem doubleIntegralWidth_upperTriangular (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralWidth .upperTriangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      u_max - (T₀ - (t₀ + Δt₀) - (t₂ + Δt₂ / 2)) := by
  simp only [doubleIntegralWidth]; ring

@[simp, grind =]
theorem doubleIntegralWidth_rectangular (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralWidth .rectangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max = u_max - u_min := rfl

@[simp, grind =]
theorem doubleIntegralWidth_lowerTriangular (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralWidth .lowerTriangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      (T₀ - t₀ - (t₂ + Δt₂ / 2)) - u_min := by
  simp only [doubleIntegralWidth]; ring

@[simp, grind =]
theorem doubleIntegralWidth_diamond (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralWidth .diamond t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max = Δt₀ := by
  simp only [doubleIntegralWidth]; ring

/-- Exact output `f_d * U * Δt₂` returned by Algorithm 7 (`main.tex:726`). -/
noncomputable def doubleIntegralArea (domain : SecondOrderDomain)
    (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) : ℝ :=
  f_d * doubleIntegralWidth domain t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂

/-- Definitional equation for `doubleIntegralArea`. -/
theorem doubleIntegralArea_def (domain : SecondOrderDomain)
    (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralArea domain f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      f_d * doubleIntegralWidth domain t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := rfl

@[simp, grind =]
theorem doubleIntegralArea_upperTriangular (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralArea .upperTriangular f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      f_d * (u_max - (T₀ - (t₀ + Δt₀) - (t₂ + Δt₂ / 2))) * Δt₂ := by
  simp [doubleIntegralArea]

@[simp, grind =]
theorem doubleIntegralArea_rectangular (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralArea .rectangular f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      f_d * (u_max - u_min) * Δt₂ := rfl

@[simp, grind =]
theorem doubleIntegralArea_lowerTriangular (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralArea .lowerTriangular f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max =
      f_d * ((T₀ - t₀ - (t₂ + Δt₂ / 2)) - u_min) * Δt₂ := by
  simp [doubleIntegralArea]

@[simp, grind =]
theorem doubleIntegralArea_diamond (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    doubleIntegralArea .diamond f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max = f_d * Δt₀ * Δt₂ := by
  simp [doubleIntegralArea]

/-- Pointwise vertical slice width in `r`-coordinates for `upperTriangular`. -/
noncomputable def upperTriWidth (t₀ Δt₀ T₀ u_max r : ℝ) : ℝ := u_max - (T₀ - (t₀ + Δt₀) - r)

/-- Definitional equation for `upperTriWidth`. -/
theorem upperTriWidth_def (t₀ Δt₀ T₀ u_max r : ℝ) :
    upperTriWidth t₀ Δt₀ T₀ u_max r = u_max - (T₀ - (t₀ + Δt₀) - r) := rfl

/-- Pointwise vertical slice width in `r`-coordinates for `rectangular`. -/
noncomputable def rectWidth (u_min u_max : ℝ) : ℝ := u_max - u_min

/-- Definitional equation for `rectWidth`. -/
theorem rectWidth_def (u_min u_max : ℝ) : rectWidth u_min u_max = u_max - u_min := rfl

/-- Pointwise vertical slice width in `r`-coordinates for `lowerTriangular`. -/
noncomputable def lowerTriWidth (t₀ T₀ u_min r : ℝ) : ℝ := T₀ - t₀ - r - u_min

/-- Definitional equation for `lowerTriWidth`. -/
theorem lowerTriWidth_def (t₀ T₀ u_min r : ℝ) :
    lowerTriWidth t₀ T₀ u_min r = T₀ - t₀ - r - u_min := rfl

/-- Pointwise vertical slice width in `r`-coordinates for `diamond`. -/
noncomputable def diamondWidth (Δt₀ : ℝ) : ℝ := Δt₀

/-- Definitional equation for `diamondWidth`. -/
theorem diamondWidth_def (Δt₀ : ℝ) : diamondWidth Δt₀ = Δt₀ := rfl

/-- `diamondWidth` equals the vertical separation `(T₀ - t₀ - r) - (T₀ - (t₀ + Δt₀) - r)`. -/
theorem diamondWidth_eq_sub_top_bott (t₀ Δt₀ T₀ r : ℝ) :
    diamondWidth Δt₀ = (T₀ - t₀ - r) - (T₀ - (t₀ + Δt₀) - r) := by
  simp only [diamondWidth]; ring

/-- Unified pointwise vertical slice width in `r`-coordinates dispatched by `SecondOrderDomain`. -/
noncomputable def sliceWidth (domain : SecondOrderDomain) (t₀ Δt₀ T₀ u_min u_max r : ℝ) : ℝ :=
  match domain with
  | .upperTriangular => upperTriWidth t₀ Δt₀ T₀ u_max r
  | .rectangular => rectWidth u_min u_max
  | .lowerTriangular => lowerTriWidth t₀ T₀ u_min r
  | .diamond => diamondWidth Δt₀

/-- Definitional equation for `sliceWidth`. -/
theorem sliceWidth_def (domain : SecondOrderDomain) (t₀ Δt₀ T₀ u_min u_max r : ℝ) :
    sliceWidth domain t₀ Δt₀ T₀ u_min u_max r =
      match domain with
      | .upperTriangular => upperTriWidth t₀ Δt₀ T₀ u_max r
      | .rectangular => rectWidth u_min u_max
      | .lowerTriangular => lowerTriWidth t₀ T₀ u_min r
      | .diamond => diamondWidth Δt₀ := rfl

@[simp, grind =]
theorem sliceWidth_upperTriangular (t₀ Δt₀ T₀ u_min u_max r : ℝ) :
    sliceWidth .upperTriangular t₀ Δt₀ T₀ u_min u_max r = upperTriWidth t₀ Δt₀ T₀ u_max r := rfl

@[simp, grind =]
theorem sliceWidth_rectangular (t₀ Δt₀ T₀ u_min u_max r : ℝ) :
    sliceWidth .rectangular t₀ Δt₀ T₀ u_min u_max r = rectWidth u_min u_max := rfl

@[simp, grind =]
theorem sliceWidth_lowerTriangular (t₀ Δt₀ T₀ u_min u_max r : ℝ) :
    sliceWidth .lowerTriangular t₀ Δt₀ T₀ u_min u_max r = lowerTriWidth t₀ T₀ u_min r := rfl

@[simp, grind =]
theorem sliceWidth_diamond (t₀ Δt₀ T₀ u_min u_max r : ℝ) :
    sliceWidth .diamond t₀ Δt₀ T₀ u_min u_max r = diamondWidth Δt₀ := rfl

/-- Exact midpoint rule for integrating an affine function `r ↦ m * r + c` over `[a, b]`. -/
theorem integral_affine_midpoint (m c a b : ℝ) :
    ∫ r in a..b, (m * r + c) = (m * ((a + b) / 2) + c) * (b - a) := by
  have hint1 : IntervalIntegrable (fun r ↦ m * r) volume a b :=
    (by fun_prop : Continuous fun r ↦ m * r).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun _ ↦ c) volume a b := intervalIntegrable_const
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact trapezoid rule for integrating an affine function `r ↦ m * r + c` over `[a, b]`. -/
theorem integral_affine_trapezoid (m c a b : ℝ) :
    ∫ r in a..b, (m * r + c) = ((m * a + c) + (m * b + c)) / 2 * (b - a) := by
  rw [integral_affine_midpoint]; ring

/-- Integral of `upperTriWidth` over `[t₂, t₂ + Δt₂]` equals `doubleIntegralWidth * Δt₂`. -/
theorem integral_upperTriWidth (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ r in t₂..(t₂ + Δt₂), upperTriWidth t₀ Δt₀ T₀ u_max r =
      doubleIntegralWidth .upperTriangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := by
  rw [show (fun r ↦ upperTriWidth t₀ Δt₀ T₀ u_max r) = fun r ↦ 1 * r + (u_max - T₀ + t₀ + Δt₀)
      from funext fun r ↦ by simp only [upperTriWidth]; ring,
    integral_affine_midpoint, doubleIntegralWidth_upperTriangular]
  ring

/-- Integral of `rectWidth` over `[t₂, t₂ + Δt₂]` equals `doubleIntegralWidth * Δt₂`. -/
theorem integral_rectWidth (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ _ in t₂..(t₂ + Δt₂), rectWidth u_min u_max =
      doubleIntegralWidth .rectangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, doubleIntegralWidth_rectangular, rectWidth]
  ring

/-- Integral of `lowerTriWidth` over `[t₂, t₂ + Δt₂]` equals `doubleIntegralWidth * Δt₂`. -/
theorem integral_lowerTriWidth (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ r in t₂..(t₂ + Δt₂), lowerTriWidth t₀ T₀ u_min r =
      doubleIntegralWidth .lowerTriangular t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := by
  rw [show (fun r ↦ lowerTriWidth t₀ T₀ u_min r) = fun r ↦ (-1) * r + (T₀ - t₀ - u_min)
      from funext fun r ↦ by simp only [lowerTriWidth]; ring,
    integral_affine_midpoint, doubleIntegralWidth_lowerTriangular]
  ring

/-- Integral of `diamondWidth` over `[t₂, t₂ + Δt₂]` equals `doubleIntegralWidth * Δt₂`. -/
theorem integral_diamondWidth (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ _ in t₂..(t₂ + Δt₂), diamondWidth Δt₀ =
      doubleIntegralWidth .diamond t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, doubleIntegralWidth_diamond, diamondWidth]
  ring

/-- Unified slice-width integration identity across all four `SecondOrderDomain` constructors. -/
theorem integral_sliceWidth (domain : SecondOrderDomain) (t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ r in t₂..(t₂ + Δt₂), sliceWidth domain t₀ Δt₀ T₀ u_min u_max r =
      doubleIntegralWidth domain t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max * Δt₂ := by
  cases domain with
  | upperTriangular => exact integral_upperTriWidth t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max
  | rectangular => exact integral_rectWidth t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max
  | lowerTriangular => exact integral_lowerTriWidth t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max
  | diamond => exact integral_diamondWidth t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max

/-- Integrating constant `f_d` weighted by `sliceWidth` equals `doubleIntegralArea`. -/
theorem integral_sliceWidth_mul_const (domain : SecondOrderDomain)
    (f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    ∫ r in t₂..(t₂ + Δt₂), sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * f_d =
      doubleIntegralArea domain f_d t₂ Δt₂ t₀ Δt₀ T₀ u_min u_max := by
  rw [intervalIntegral.integral_mul_const, integral_sliceWidth, doubleIntegralArea_def]
  ring

/-! ### Exact 2D-to-1D Area Decomposition via Fubini and Change of Variables -/

private lemma integral_interval_fubini_slice
    {u_min u_max R_lo R_hi : ℝ} {a b α β g : ℝ → ℝ}
    (hu : u_min ≤ u_max) (hR : R_lo ≤ R_hi)
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_ge : ∀ u ∈ Ioc u_min u_max, R_lo ≤ a u)
    (hab : ∀ u ∈ Ioc u_min u_max, a u ≤ b u)
    (hb_le : ∀ u ∈ Ioc u_min u_max, b u ≤ R_hi)
    (hslice : ∀ r ∈ Ioc R_lo R_hi,
      {u : ℝ | u ∈ Ioc u_min u_max ∧ r ∈ Ioc (a u) (b u)} = Ioc (α r) (β r))
    (hg : IntervalIntegrable g volume R_lo R_hi) :
    (∫ u in u_min..u_max, ∫ r in (a u)..(b u), g r) =
      ∫ r in R_lo..R_hi, max (β r - α r) 0 * g r := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc u_min u_max ∧ p.2 ∈ Ioc (a p.1) (b p.1)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb_meas.comp measurable_fst)))
  have h_prod_int : Integrable
      (Function.uncurry fun u r ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (u, r))
      ((volume.restrict (Ioc u_min u_max)).prod (volume.restrict (Ioc R_lo R_hi))) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hg).comp_snd
      (volume.restrict (Ioc u_min u_max))).indicator hS_meas
  have h_inner_eq : ∀ u ∈ Ioc u_min u_max,
      (∫ r in (a u)..(b u), g r) =
        ∫ r in Ioc R_lo R_hi, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (u, r) := by
    intro u hu_mem
    have hsub : Ioc (a u) (b u) ⊆ Ioc R_lo R_hi :=
      fun r hr ↦ ⟨(ha_ge u hu_mem).trans_lt hr.1, hr.2.trans (hb_le u hu_mem)⟩
    rw [intervalIntegral.integral_of_le (hab u hu_mem), show (∫ r in Ioc (a u) (b u), g r) =
        ∫ r in Ioc R_lo R_hi, (Ioc (a u) (b u)).indicator g r by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub] ]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    by_cases hmem : r ∈ Ioc (a u) (b u)
    · simp only [Set.indicator_of_mem (show (u, r) ∈ S from ⟨hu_mem, hmem⟩),
        Set.indicator_of_mem hmem]
    · simp only [Set.indicator_of_notMem (show (u, r) ∉ S from fun h ↦ hmem h.2),
        Set.indicator_of_notMem hmem]
  rw [intervalIntegral.integral_of_le hu, setIntegral_congr_fun measurableSet_Ioc h_inner_eq]
  change (∫ u, ∫ r, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (u, r)
    ∂(volume.restrict (Ioc R_lo R_hi)) ∂(volume.restrict (Ioc u_min u_max))) = _
  rw [MeasureTheory.integral_integral_swap h_prod_int, intervalIntegral.integral_of_le hR]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have h_u_eq : (fun u ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (u, r)) =
      (Ioc (α r) (β r)).indicator (fun _ ↦ g r) := by
    ext u
    have h_iff : (u, r) ∈ S ↔ u ∈ Ioc (α r) (β r) := by rw [← hslice r hr]; rfl
    by_cases hmem : u ∈ Ioc (α r) (β r)
    · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (h_iff.mpr hmem)]
    · simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt h_iff.mp hmem)]
  have h_sub : Ioc (α r) (β r) ⊆ Ioc u_min u_max := fun u hu_m ↦ by
    rw [← hslice r hr] at hu_m; exact hu_m.1
  rw [congr_arg (fun f ↦ ∫ u in Ioc u_min u_max, f u) h_u_eq,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr h_sub, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]

private lemma integral_before_switching_piecewise_core
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max)
    (hg : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      ∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_min),
        max (min u_max (T₀ - t₀ - r) - max u_min (T₀ - (t₀ + Δt₀) - r)) 0 * g r := by
  have h_sub : (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      ∫ u in u_min..u_max, ∫ r in (T₀ - (t₀ + Δt₀) - u)..(T₀ - t₀ - u), g r := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show (fun s ↦ g (T₀ - s - u)) = fun s ↦ g ((T₀ - u) - s) from
      funext fun s ↦ by rw [sub_right_comm],
      intervalIntegral.integral_comp_sub_left (fun r ↦ g r) (T₀ - u),
      show T₀ - u - (t₀ + Δt₀) = T₀ - (t₀ + Δt₀) - u by ring,
      show T₀ - u - t₀ = T₀ - t₀ - u by ring]
  rw [h_sub]
  refine integral_interval_fubini_slice hu (by linarith) (by fun_prop) (by fun_prop)
    (fun u hm ↦ by linarith [hm.2]) (fun u _ ↦ by linarith) (fun u hm ↦ by linarith [hm.1]) ?_ hg
  intro r _
  ext u
  simp only [mem_ofPred_eq, mem_Ioc, max_lt_iff, le_min_iff]
  exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ↦ ⟨⟨a1, by linarith⟩, ⟨a2, by linarith⟩⟩,
    fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ ↦ ⟨⟨a1, a2⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma split_three_intervals_weighted {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {w w₁ w₂ w₃ g : ℝ → ℝ} (hw_cont : Continuous w)
    (hw₁ : EqOn w w₁ (Icc a b)) (hw₂ : EqOn w w₂ (Icc b c)) (hw₃ : EqOn w w₃ (Icc c d))
    (hg : IntervalIntegrable g volume a d) :
    (∫ r in a..d, w r * g r) =
      (∫ r in a..b, w₁ r * g r) + (∫ r in b..c, w₂ r * g r) + (∫ r in c..d, w₃ r * g r) := by
  have had : a ≤ d := hab.trans (hbc.trans hcd)
  have hg_ab : IntervalIntegrable g volume a b := hg.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le had]
    exact Icc_subset_Icc le_rfl (hbc.trans hcd))
  have hg_bc : IntervalIntegrable g volume b c := hg.mono_set (by
    rw [uIcc_of_le hbc, uIcc_of_le had]
    exact Icc_subset_Icc hab hcd)
  have hg_cd : IntervalIntegrable g volume c d := hg.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le had]
    exact Icc_subset_Icc (hab.trans hbc) le_rfl)
  have hi_ab : IntervalIntegrable (fun r ↦ w r * g r) volume a b :=
    hg_ab.continuousOn_mul hw_cont.continuousOn
  have hi_bc : IntervalIntegrable (fun r ↦ w r * g r) volume b c :=
    hg_bc.continuousOn_mul hw_cont.continuousOn
  have hi_cd : IntervalIntegrable (fun r ↦ w r * g r) volume c d :=
    hg_cd.continuousOn_mul hw_cont.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_ab (hi_bc.trans hi_cd),
    ← intervalIntegral.integral_add_adjacent_intervals hi_bc hi_cd, ← add_assoc]
  congr 1
  · congr 1
    · exact intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hab] at hr; rw [hw₁ hr]
    · exact intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hbc] at hr; rw [hw₂ hr]
  · exact intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hcd] at hr; rw [hw₃ hr]

/-- **Regime 1** (`\label{eq:before_switching}`, Fig. 3, Algorithm 5): when `0 ≤ Δt₀`,
`u_min ≤ u_max`, and `r_bott_left ≤ r_top_right`, the 2D integral splits into
upper-triangular, rectangular, and lower-triangular `r`-intervals. -/
theorem integral_before_switching_le
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max)
    (hreg : T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max)
    (hg : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - (t₀ + Δt₀) - u_min),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  rw [integral_before_switching_piecewise_core hΔt₀ hu hg]
  refine split_three_intervals_weighted
    (a := T₀ - (t₀ + Δt₀) - u_max) (b := T₀ - (t₀ + Δt₀) - u_min)
    (c := T₀ - t₀ - u_max) (d := T₀ - t₀ - u_min) (by linarith) hreg (by linarith)
    (w := fun r ↦ max (min u_max (T₀ - t₀ - r) - max u_min (T₀ - (t₀ + Δt₀) - r)) 0)
    (by fun_prop) ?_ ?_ ?_ hg
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = u_max := min_eq_left (by linarith [hr.2, hreg])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = T₀ - (t₀ + Δt₀) - r :=
      max_eq_right (by linarith [hr.2])
    rw [h1, h2, max_eq_left (by linarith [hr.1]), upperTriWidth]
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = u_max := min_eq_left (by linarith [hr.2])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = u_min := max_eq_left (by linarith [hr.1])
    rw [h1, h2, max_eq_left (by linarith), rectWidth]
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = T₀ - t₀ - r := min_eq_right (by linarith [hr.1])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = u_min :=
      max_eq_left (by linarith [hr.1, hreg])
    rw [h1, h2, max_eq_left (by linarith [hr.2]), lowerTriWidth]

/-- **Regime 2** (`\label{eq:before_switching}`, Fig. 3, Algorithm 5): when `0 ≤ Δt₀`,
`u_min ≤ u_max`, and `r_top_right < r_bott_left`, the 2D integral splits into
upper-triangular, diamond (width `Δt₀`), and lower-triangular `r`-intervals. -/
theorem integral_before_switching_gt
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max)
    (hreg : T₀ - t₀ - u_max < T₀ - (t₀ + Δt₀) - u_min)
    (hg : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_max),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - (t₀ + Δt₀) - u_min), diamondWidth Δt₀ * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_min),
        lowerTriWidth t₀ T₀ u_min r * g r) := by
  rw [integral_before_switching_piecewise_core hΔt₀ hu hg]
  refine split_three_intervals_weighted
    (a := T₀ - (t₀ + Δt₀) - u_max) (b := T₀ - t₀ - u_max)
    (c := T₀ - (t₀ + Δt₀) - u_min) (d := T₀ - t₀ - u_min) (by linarith) hreg.le (by linarith)
    (w := fun r ↦ max (min u_max (T₀ - t₀ - r) - max u_min (T₀ - (t₀ + Δt₀) - r)) 0)
    (by fun_prop) ?_ ?_ ?_ hg
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = u_max := min_eq_left (by linarith [hr.2])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = T₀ - (t₀ + Δt₀) - r :=
      max_eq_right (by linarith [hr.2, hreg])
    rw [h1, h2, max_eq_left (by linarith [hr.1]), upperTriWidth]
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = T₀ - t₀ - r := min_eq_right (by linarith [hr.1])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = T₀ - (t₀ + Δt₀) - r :=
      max_eq_right (by linarith [hr.2])
    rw [h1, h2, show (T₀ - t₀ - r) - (T₀ - (t₀ + Δt₀) - r) = Δt₀ by ring,
      max_eq_left hΔt₀, diamondWidth]
  · intro r hr; dsimp only
    have h1 : min u_max (T₀ - t₀ - r) = T₀ - t₀ - r := min_eq_right (by linarith [hr.1, hreg])
    have h2 : max u_min (T₀ - (t₀ + Δt₀) - r) = u_min := max_eq_left (by linarith [hr.1])
    rw [h1, h2, max_eq_left (by linarith [hr.2]), lowerTriWidth]

/-- **Regime 3** (`\label{eq:after_switching}`, Fig. 3, Algorithm 5): when `u_min ≤ u_max` and
`u_max ≤ T₀ - t₀`, the 2D integral over `s ∈ [t₀, T₀ - u]` splits into rectangular and
lower-triangular `r`-intervals. -/
theorem integral_after_switching
    {g : ℝ → ℝ} {t₀ T₀ u_min u_max : ℝ}
    (hu : u_min ≤ u_max) (hmax : u_max ≤ T₀ - t₀)
    (hg : IntervalIntegrable g volume 0 (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..(T₀ - u), g (T₀ - s - u)) =
      (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  have h_sub : (∫ u in u_min..u_max, ∫ s in t₀..(T₀ - u), g (T₀ - s - u)) =
      ∫ u in u_min..u_max, ∫ r in (0 : ℝ)..(T₀ - t₀ - u), g r := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show (fun s ↦ g (T₀ - s - u)) = fun s ↦ g ((T₀ - u) - s) from
      funext fun s ↦ by rw [sub_right_comm],
      intervalIntegral.integral_comp_sub_left (fun r ↦ g r) (T₀ - u),
      show T₀ - u - (T₀ - u) = 0 by ring, show T₀ - u - t₀ = T₀ - t₀ - u by ring]
  rw [h_sub]
  have h_fubini :
      (∫ u in u_min..u_max, ∫ r in (0 : ℝ)..(T₀ - t₀ - u), g r) =
        ∫ r in (0 : ℝ)..(T₀ - t₀ - u_min),
          max (min u_max (T₀ - t₀ - r) - u_min) 0 * g r := by
    refine integral_interval_fubini_slice hu (by linarith) measurable_const (by fun_prop)
      (fun _ _ ↦ le_rfl) (fun u hm ↦ by linarith [hm.2]) (fun u hm ↦ by linarith [hm.1]) ?_ hg
    intro r hr; ext u
    simp only [mem_ofPred_eq, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨a1, a2⟩, ⟨_, b2⟩⟩ ↦ ⟨a1, a2, by linarith⟩,
      fun ⟨a1, a2, b2⟩ ↦ ⟨⟨a1, a2⟩, ⟨hr.1, by linarith⟩⟩⟩
  rw [h_fubini]
  let w : ℝ → ℝ := fun r ↦ max (min u_max (T₀ - t₀ - r) - u_min) 0
  have hw_cont : Continuous w := by fun_prop
  have h0 : (0 : ℝ) ≤ T₀ - t₀ - u_max := by linarith
  have h1 : T₀ - t₀ - u_max ≤ T₀ - t₀ - u_min := by linarith
  have hg₁ : IntervalIntegrable g volume 0 (T₀ - t₀ - u_max) := hg.mono_set (by
    rw [uIcc_of_le h0, uIcc_of_le (h0.trans h1)]
    exact Icc_subset_Icc le_rfl h1)
  have hg₂ : IntervalIntegrable g volume (T₀ - t₀ - u_max) (T₀ - t₀ - u_min) := hg.mono_set (by
    rw [uIcc_of_le h1, uIcc_of_le (h0.trans h1)]
    exact Icc_subset_Icc h0 le_rfl)
  have hi₁ : IntervalIntegrable (fun r ↦ w r * g r) volume 0 (T₀ - t₀ - u_max) :=
    hg₁.continuousOn_mul hw_cont.continuousOn
  have hi₂ : IntervalIntegrable (fun r ↦ w r * g r) volume (T₀ - t₀ - u_max) (T₀ - t₀ - u_min) :=
    hg₂.continuousOn_mul hw_cont.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  congr 1
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le h0] at hr
    have hmin : min u_max (T₀ - t₀ - r) = u_max := min_eq_left (by linarith [hr.2])
    have hmax_w : max (u_max - u_min) 0 = u_max - u_min := max_eq_left (by linarith)
    simp only [w, hmin, hmax_w, rectWidth]
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le h1] at hr
    have hmin : min u_max (T₀ - t₀ - r) = T₀ - t₀ - r := min_eq_right (by linarith [hr.1])
    have hmax_w : max (T₀ - t₀ - r - u_min) 0 = T₀ - t₀ - r - u_min :=
      max_eq_left (by linarith [hr.2])
    simp only [w, hmin, hmax_w, lowerTriWidth]

/-- **Regime 3** with `min (t₀ + Δt₀) (T₀ - u)` as the inner upper limit. -/
theorem integral_after_switching_min
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hu : u_min ≤ u_max) (hmin : T₀ - (t₀ + Δt₀) ≤ u_min) (hmax : u_max ≤ T₀ - t₀)
    (hg : IntervalIntegrable g volume 0 (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..min (t₀ + Δt₀) (T₀ - u), g (T₀ - s - u)) =
      (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  rw [intervalIntegral.integral_congr (g := fun u ↦ ∫ s in t₀..(T₀ - u), g (T₀ - s - u))
    fun u hm ↦ by rw [uIcc_of_le hu] at hm; rw [min_eq_right (by linarith [hm.1])] ]
  exact integral_after_switching hu hmax hg

/-- Regime 1 specialized to `IntervalIntegrable g volume 0 T₀`. -/
theorem integral_before_switching_le_of_Icc
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (ht₀ : 0 ≤ t₀) (hΔt₀ : 0 ≤ Δt₀) (hu₀ : 0 ≤ u_min) (hu : u_min ≤ u_max)
    (hbefore : u_max ≤ T₀ - (t₀ + Δt₀))
    (hreg : T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max)
    (hg : IntervalIntegrable g volume 0 T₀) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - (t₀ + Δt₀) - u_min),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  exact integral_before_switching_le hΔt₀ hu hreg (hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) (by linarith)))

/-- Regime 2 specialized to `IntervalIntegrable g volume 0 T₀`. -/
theorem integral_before_switching_gt_of_Icc
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (ht₀ : 0 ≤ t₀) (hΔt₀ : 0 ≤ Δt₀) (hu₀ : 0 ≤ u_min) (hu : u_min ≤ u_max)
    (hbefore : u_max ≤ T₀ - (t₀ + Δt₀))
    (hreg : T₀ - t₀ - u_max < T₀ - (t₀ + Δt₀) - u_min)
    (hg : IntervalIntegrable g volume 0 T₀) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_max),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - (t₀ + Δt₀) - u_min), diamondWidth Δt₀ * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_min),
        lowerTriWidth t₀ T₀ u_min r * g r) := by
  exact integral_before_switching_gt hΔt₀ hu hreg (hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) (by linarith)))

/-- Regime 3 specialized to `IntervalIntegrable g volume 0 T₀`. -/
theorem integral_after_switching_of_Icc
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (ht₀ : 0 ≤ t₀) (hu₀ : 0 ≤ u_min) (hu : u_min ≤ u_max)
    (hmin : T₀ - (t₀ + Δt₀) ≤ u_min) (hmax : u_max ≤ T₀ - t₀)
    (hg : IntervalIntegrable g volume 0 T₀) :
    (∫ u in u_min..u_max, ∫ s in t₀..min (t₀ + Δt₀) (T₀ - u), g (T₀ - s - u)) =
      (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  exact integral_after_switching_min hu hmin hmax (hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)))

/-- Piecewise 1D representation of the second-order 2D integral across all 3 geometric regimes. -/
noncomputable def secondOrderPiecewiseIntegral
    (g : ℝ → ℝ) (t₀ Δt₀ T₀ u_min u_max : ℝ) : ℝ :=
  if u_max ≤ T₀ - (t₀ + Δt₀) then
    if T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max then
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - (t₀ + Δt₀) - u_min),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r)
    else
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_max),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - (t₀ + Δt₀) - u_min), diamondWidth Δt₀ * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_min),
        lowerTriWidth t₀ T₀ u_min r * g r)
  else
    (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
    (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r)

/-- Definitional equation for `secondOrderPiecewiseIntegral`. -/
theorem secondOrderPiecewiseIntegral_def (g : ℝ → ℝ) (t₀ Δt₀ T₀ u_min u_max : ℝ) :
    secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max =
      if u_max ≤ T₀ - (t₀ + Δt₀) then
        if T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max then
          (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - (t₀ + Δt₀) - u_min),
            upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
          (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
          (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r)
        else
          (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_max),
            upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
          (∫ r in (T₀ - t₀ - u_max)..(T₀ - (t₀ + Δt₀) - u_min), diamondWidth Δt₀ * g r) +
          (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_min),
            lowerTriWidth t₀ T₀ u_min r * g r)
      else
        (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
        (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := rfl

@[simp]
theorem secondOrderPiecewiseIntegral_regime1
    (g : ℝ → ℝ) {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hbefore : u_max ≤ T₀ - (t₀ + Δt₀))
    (hreg : T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max) :
    secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - (t₀ + Δt₀) - u_min),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  simp only [secondOrderPiecewiseIntegral, hbefore, ↓reduceIte, hreg]

@[simp]
theorem secondOrderPiecewiseIntegral_regime2
    (g : ℝ → ℝ) {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hbefore : u_max ≤ T₀ - (t₀ + Δt₀))
    (hreg : T₀ - t₀ - u_max < T₀ - (t₀ + Δt₀) - u_min) :
    secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max =
      (∫ r in (T₀ - (t₀ + Δt₀) - u_max)..(T₀ - t₀ - u_max),
        upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - (t₀ + Δt₀) - u_min), diamondWidth Δt₀ * g r) +
      (∫ r in (T₀ - (t₀ + Δt₀) - u_min)..(T₀ - t₀ - u_min),
        lowerTriWidth t₀ T₀ u_min r * g r) := by
  simp only [secondOrderPiecewiseIntegral, hbefore, ↓reduceIte, hreg.not_ge]

@[simp]
theorem secondOrderPiecewiseIntegral_regime3
    (g : ℝ → ℝ) {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hafter : T₀ - (t₀ + Δt₀) < u_max) :
    secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max =
      (∫ r in (0 : ℝ)..(T₀ - t₀ - u_max), rectWidth u_min u_max * g r) +
      (∫ r in (T₀ - t₀ - u_max)..(T₀ - t₀ - u_min), lowerTriWidth t₀ T₀ u_min r * g r) := by
  simp only [secondOrderPiecewiseIntegral, hafter.not_ge, ↓reduceIte]

/-- Unified 2D-to-1D area decomposition combining all 3 regimes on `[u_min, u_max]`. -/
theorem integral_double_min_eq_piecewise
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max) (hmax : u_max ≤ T₀ - t₀)
    (hsplit : u_max ≤ T₀ - (t₀ + Δt₀) ∨ T₀ - (t₀ + Δt₀) ≤ u_min)
    (hg : IntervalIntegrable g volume 0 (T₀ - t₀ - u_min)) :
    (∫ u in u_min..u_max, ∫ s in t₀..min (t₀ + Δt₀) (T₀ - u), g (T₀ - s - u)) =
      secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max := by
  rcases hsplit with hbefore | hmin
  · rw [intervalIntegral.integral_congr (g := fun u ↦ ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u))
      fun u hm ↦ by rw [uIcc_of_le hu] at hm; rw [min_eq_left (by linarith [hm.2])] ]
    have hg_sub : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_min) :=
      hg.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl)
    rcases le_or_gt (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_max) with hreg | hreg
    · rw [secondOrderPiecewiseIntegral_regime1 g hbefore hreg]
      exact integral_before_switching_le hΔt₀ hu hreg hg_sub
    · rw [secondOrderPiecewiseIntegral_regime2 g hbefore hreg]
      exact integral_before_switching_gt hΔt₀ hu hreg hg_sub
  · by_cases hbefore : u_max ≤ T₀ - (t₀ + Δt₀)
    · have hu_eq : u_min = u_max := le_antisymm hu (hbefore.trans hmin)
      subst hu_eq
      rw [intervalIntegral.integral_same,
        secondOrderPiecewiseIntegral_regime1 g hbefore (by linarith)]
      simp [rectWidth]
    · rw [secondOrderPiecewiseIntegral_regime3 g (lt_of_not_ge hbefore)]
      exact integral_after_switching_min hu hmin hmax hg

/-- Unified 2D-to-1D area decomposition specialized to `IntervalIntegrable g volume 0 T₀`. -/
theorem integral_double_min_eq_piecewise_of_Icc
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (ht₀ : 0 ≤ t₀) (hΔt₀ : 0 ≤ Δt₀) (hu₀ : 0 ≤ u_min)
    (hu : u_min ≤ u_max) (hmax : u_max ≤ T₀ - t₀)
    (hsplit : u_max ≤ T₀ - (t₀ + Δt₀) ∨ T₀ - (t₀ + Δt₀) ≤ u_min)
    (hg : IntervalIntegrable g volume 0 T₀) :
    (∫ u in u_min..u_max, ∫ s in t₀..min (t₀ + Δt₀) (T₀ - u), g (T₀ - s - u)) =
      secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max := by
  exact integral_double_min_eq_piecewise hΔt₀ hu hmax hsplit (hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)))

/-! ### Piecewise-Constant Step-Function Evaluation Matching Algorithm 7 -/

private lemma stepFun_intervalIntegrable
    {n : ℕ} {τ f_d : ℕ → ℝ} {g : ℝ → ℝ}
    (hτ : ∀ k < n, τ k ≤ τ (k + 1))
    (hg : ∀ k < n, ∀ r ∈ Ioo (τ k) (τ (k + 1)), g r = f_d k) :
    IntervalIntegrable g volume (τ 0) (τ n) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ m ih =>
    have ih' := ih (fun k hk ↦ hτ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))
    have h_ae : (fun _ : ℝ ↦ f_d m) =ᵐ[volume.restrict (Ι (τ m) (τ (m + 1)))] g := by
      rw [uIoc_of_le (hτ m (Nat.lt_succ_self m))]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (τ (m + 1)))] with r hr hne
      exact (hg m (Nat.lt_succ_self m) r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
    exact ih'.trans (intervalIntegrable_const.congr_ae h_ae)

/-- Integrating a step function `g` against `sliceWidth` over a partition `τ 0 ≤ ... ≤ τ n`
equals the exact sum of Algorithm 7 `doubleIntegralArea` values. -/
theorem integral_sliceWidth_mul_stepFun
    (domain : SecondOrderDomain) (t₀ Δt₀ T₀ u_min u_max : ℝ)
    {n : ℕ} (τ f_d : ℕ → ℝ) (g : ℝ → ℝ)
    (hτ : ∀ k < n, τ k ≤ τ (k + 1))
    (hg : ∀ k < n, ∀ r ∈ Ioo (τ k) (τ (k + 1)), g r = f_d k) :
    (∫ r in (τ 0)..(τ n), sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * g r) =
      ∑ k ∈ Finset.range n,
        doubleIntegralArea domain (f_d k) (τ k) (τ (k + 1) - τ k)
          t₀ Δt₀ T₀ u_min u_max := by
  have hint_k : ∀ k < n, IntervalIntegrable
      (fun r ↦ sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * g r) volume (τ k) (τ (k + 1)) := by
    intro k hk
    have h_ae : (fun r ↦ sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * f_d k) =ᵐ[
        volume.restrict (Ι (τ k) (τ (k + 1)))]
        (fun r ↦ sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * g r) := by
      rw [uIoc_of_le (hτ k hk)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (τ (k + 1)))] with r hr hne
      rw [hg k hk r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩]
    have h_cont : Continuous (fun r ↦ sliceWidth domain t₀ Δt₀ T₀ u_min u_max r * f_d k) := by
      cases domain <;> simp only [sliceWidth, upperTriWidth, rectWidth, lowerTriWidth,
        diamondWidth] <;> fun_prop
    exact (h_cont.intervalIntegrable (τ k) (τ (k + 1))).congr_ae h_ae
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  rw [intervalIntegral.integral_congr_Ioo_of_le (hτ k hkn) fun r hr ↦ by rw [hg k hkn r hr] ]
  simpa only [add_sub_cancel] using
    integral_sliceWidth_mul_const domain (f_d k) (τ k) (τ (k + 1) - τ k) t₀ Δt₀ T₀ u_min u_max

/-- Exact step-function evaluation of the 2D integral in Regime 1 matching Algorithm 5 + 6 + 7. -/
theorem integral_before_switching_le_stepFun
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max)
    (hreg : T₀ - (t₀ + Δt₀) - u_min ≤ T₀ - t₀ - u_max)
    {n₁ n₂ n₃ : ℕ} (τ₁ f₁ τ₂ f₂ τ₃ f₃ : ℕ → ℝ)
    (hτ₁_end : τ₁ 0 = T₀ - (t₀ + Δt₀) - u_max ∧ τ₁ n₁ = T₀ - (t₀ + Δt₀) - u_min)
    (hτ₂_end : τ₂ 0 = T₀ - (t₀ + Δt₀) - u_min ∧ τ₂ n₂ = T₀ - t₀ - u_max)
    (hτ₃_end : τ₃ 0 = T₀ - t₀ - u_max ∧ τ₃ n₃ = T₀ - t₀ - u_min)
    (hτ₁ : ∀ k < n₁, τ₁ k ≤ τ₁ (k + 1)) (hτ₂ : ∀ k < n₂, τ₂ k ≤ τ₂ (k + 1))
    (hτ₃ : ∀ k < n₃, τ₃ k ≤ τ₃ (k + 1))
    (hg₁ : ∀ k < n₁, ∀ r ∈ Ioo (τ₁ k) (τ₁ (k + 1)), g r = f₁ k)
    (hg₂ : ∀ k < n₂, ∀ r ∈ Ioo (τ₂ k) (τ₂ (k + 1)), g r = f₂ k)
    (hg₃ : ∀ k < n₃, ∀ r ∈ Ioo (τ₃ k) (τ₃ (k + 1)), g r = f₃ k) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∑ k ∈ Finset.range n₁, doubleIntegralArea .upperTriangular (f₁ k) (τ₁ k)
        (τ₁ (k + 1) - τ₁ k) t₀ Δt₀ T₀ u_min u_max) +
      (∑ k ∈ Finset.range n₂, doubleIntegralArea .rectangular (f₂ k) (τ₂ k)
        (τ₂ (k + 1) - τ₂ k) t₀ Δt₀ T₀ u_min u_max) +
      (∑ k ∈ Finset.range n₃, doubleIntegralArea .lowerTriangular (f₃ k) (τ₃ k)
        (τ₃ (k + 1) - τ₃ k) t₀ Δt₀ T₀ u_min u_max) := by
  have hi₁ : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - (t₀ + Δt₀) - u_min) :=
    hτ₁_end.1 ▸ hτ₁_end.2 ▸ stepFun_intervalIntegrable hτ₁ hg₁
  have hi₂ : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_max) :=
    hτ₂_end.1 ▸ hτ₂_end.2 ▸ stepFun_intervalIntegrable hτ₂ hg₂
  have hi₃ : IntervalIntegrable g volume (T₀ - t₀ - u_max) (T₀ - t₀ - u_min) :=
    hτ₃_end.1 ▸ hτ₃_end.2 ▸ stepFun_intervalIntegrable hτ₃ hg₃
  rw [integral_before_switching_le hΔt₀ hu hreg ((hi₁.trans hi₂).trans hi₃)]
  have e₁ := integral_sliceWidth_mul_stepFun .upperTriangular t₀ Δt₀ T₀ u_min u_max τ₁ f₁ g hτ₁ hg₁
  have e₂ := integral_sliceWidth_mul_stepFun .rectangular t₀ Δt₀ T₀ u_min u_max τ₂ f₂ g hτ₂ hg₂
  have e₃ := integral_sliceWidth_mul_stepFun .lowerTriangular t₀ Δt₀ T₀ u_min u_max τ₃ f₃ g hτ₃ hg₃
  rw [hτ₁_end.1, hτ₁_end.2] at e₁; rw [hτ₂_end.1, hτ₂_end.2] at e₂
  rw [hτ₃_end.1, hτ₃_end.2] at e₃
  simp only [sliceWidth] at e₁ e₂ e₃
  rw [e₁, e₂, e₃]

/-- Exact step-function evaluation of the 2D integral in Regime 2 matching Algorithm 5 + 6 + 7. -/
theorem integral_before_switching_gt_stepFun
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hΔt₀ : 0 ≤ Δt₀) (hu : u_min ≤ u_max)
    (hreg : T₀ - t₀ - u_max < T₀ - (t₀ + Δt₀) - u_min)
    {n₁ n₂ n₃ : ℕ} (τ₁ f₁ τ₂ f₂ τ₃ f₃ : ℕ → ℝ)
    (hτ₁_end : τ₁ 0 = T₀ - (t₀ + Δt₀) - u_max ∧ τ₁ n₁ = T₀ - t₀ - u_max)
    (hτ₂_end : τ₂ 0 = T₀ - t₀ - u_max ∧ τ₂ n₂ = T₀ - (t₀ + Δt₀) - u_min)
    (hτ₃_end : τ₃ 0 = T₀ - (t₀ + Δt₀) - u_min ∧ τ₃ n₃ = T₀ - t₀ - u_min)
    (hτ₁ : ∀ k < n₁, τ₁ k ≤ τ₁ (k + 1)) (hτ₂ : ∀ k < n₂, τ₂ k ≤ τ₂ (k + 1))
    (hτ₃ : ∀ k < n₃, τ₃ k ≤ τ₃ (k + 1))
    (hg₁ : ∀ k < n₁, ∀ r ∈ Ioo (τ₁ k) (τ₁ (k + 1)), g r = f₁ k)
    (hg₂ : ∀ k < n₂, ∀ r ∈ Ioo (τ₂ k) (τ₂ (k + 1)), g r = f₂ k)
    (hg₃ : ∀ k < n₃, ∀ r ∈ Ioo (τ₃ k) (τ₃ (k + 1)), g r = f₃ k) :
    (∫ u in u_min..u_max, ∫ s in t₀..(t₀ + Δt₀), g (T₀ - s - u)) =
      (∑ k ∈ Finset.range n₁, doubleIntegralArea .upperTriangular (f₁ k) (τ₁ k)
        (τ₁ (k + 1) - τ₁ k) t₀ Δt₀ T₀ u_min u_max) +
      (∑ k ∈ Finset.range n₂, doubleIntegralArea .diamond (f₂ k) (τ₂ k)
        (τ₂ (k + 1) - τ₂ k) t₀ Δt₀ T₀ u_min u_max) +
      (∑ k ∈ Finset.range n₃, doubleIntegralArea .lowerTriangular (f₃ k) (τ₃ k)
        (τ₃ (k + 1) - τ₃ k) t₀ Δt₀ T₀ u_min u_max) := by
  have hi₁ : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_max) :=
    hτ₁_end.1 ▸ hτ₁_end.2 ▸ stepFun_intervalIntegrable hτ₁ hg₁
  have hi₂ : IntervalIntegrable g volume (T₀ - t₀ - u_max) (T₀ - (t₀ + Δt₀) - u_min) :=
    hτ₂_end.1 ▸ hτ₂_end.2 ▸ stepFun_intervalIntegrable hτ₂ hg₂
  have hi₃ : IntervalIntegrable g volume (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_min) :=
    hτ₃_end.1 ▸ hτ₃_end.2 ▸ stepFun_intervalIntegrable hτ₃ hg₃
  rw [integral_before_switching_gt hΔt₀ hu hreg ((hi₁.trans hi₂).trans hi₃)]
  have e₁ := integral_sliceWidth_mul_stepFun .upperTriangular t₀ Δt₀ T₀ u_min u_max τ₁ f₁ g hτ₁ hg₁
  have e₂ := integral_sliceWidth_mul_stepFun .diamond t₀ Δt₀ T₀ u_min u_max τ₂ f₂ g hτ₂ hg₂
  have e₃ := integral_sliceWidth_mul_stepFun .lowerTriangular t₀ Δt₀ T₀ u_min u_max τ₃ f₃ g hτ₃ hg₃
  rw [hτ₁_end.1, hτ₁_end.2] at e₁; rw [hτ₂_end.1, hτ₂_end.2] at e₂
  rw [hτ₃_end.1, hτ₃_end.2] at e₃
  simp only [sliceWidth] at e₁ e₂ e₃
  rw [e₁, e₂, e₃]

/-- Exact step-function evaluation of the 2D integral in Regime 3 matching Algorithm 5 + 6 + 7. -/
theorem integral_after_switching_stepFun
    {g : ℝ → ℝ} {t₀ Δt₀ T₀ u_min u_max : ℝ}
    (hu : u_min ≤ u_max) (hmax : u_max ≤ T₀ - t₀)
    {n₁ n₂ : ℕ} (τ₁ f₁ τ₂ f₂ : ℕ → ℝ)
    (hτ₁_end : τ₁ 0 = 0 ∧ τ₁ n₁ = T₀ - t₀ - u_max)
    (hτ₂_end : τ₂ 0 = T₀ - t₀ - u_max ∧ τ₂ n₂ = T₀ - t₀ - u_min)
    (hτ₁ : ∀ k < n₁, τ₁ k ≤ τ₁ (k + 1)) (hτ₂ : ∀ k < n₂, τ₂ k ≤ τ₂ (k + 1))
    (hg₁ : ∀ k < n₁, ∀ r ∈ Ioo (τ₁ k) (τ₁ (k + 1)), g r = f₁ k)
    (hg₂ : ∀ k < n₂, ∀ r ∈ Ioo (τ₂ k) (τ₂ (k + 1)), g r = f₂ k) :
    (∫ u in u_min..u_max, ∫ s in t₀..(T₀ - u), g (T₀ - s - u)) =
      (∑ k ∈ Finset.range n₁, doubleIntegralArea .rectangular (f₁ k) (τ₁ k)
        (τ₁ (k + 1) - τ₁ k) t₀ Δt₀ T₀ u_min u_max) +
      (∑ k ∈ Finset.range n₂, doubleIntegralArea .lowerTriangular (f₂ k) (τ₂ k)
        (τ₂ (k + 1) - τ₂ k) t₀ Δt₀ T₀ u_min u_max) := by
  have hi₁ : IntervalIntegrable g volume 0 (T₀ - t₀ - u_max) :=
    hτ₁_end.1 ▸ hτ₁_end.2 ▸ stepFun_intervalIntegrable hτ₁ hg₁
  have hi₂ : IntervalIntegrable g volume (T₀ - t₀ - u_max) (T₀ - t₀ - u_min) :=
    hτ₂_end.1 ▸ hτ₂_end.2 ▸ stepFun_intervalIntegrable hτ₂ hg₂
  rw [integral_after_switching hu hmax (hi₁.trans hi₂)]
  have e₁ := integral_sliceWidth_mul_stepFun .rectangular t₀ Δt₀ T₀ u_min u_max τ₁ f₁ g hτ₁ hg₁
  have e₂ := integral_sliceWidth_mul_stepFun .lowerTriangular t₀ Δt₀ T₀ u_min u_max τ₂ f₂ g hτ₂ hg₂
  rw [hτ₁_end.1, hτ₁_end.2] at e₁; rw [hτ₂_end.1, hτ₂_end.2] at e₂
  simp only [sliceWidth] at e₁ e₂
  rw [e₁, e₂]

/-! ### Compiling Counterexamples to Literal Algorithm 3 and Algorithm 6 Bugs -/

/-- Literal formalization of Algorithm 5 (`SecondOrderDifference`, `main.tex:647-673`). -/
noncomputable def literalAlg5SecondOrderDifference
    (g : ℝ → ℝ) (T₁ t₀ Δt₀ T₀ r_bott_left r_top_left r_bott_right r_top_right
      u_min u_max : ℝ) : ℝ :=
  if T₁ = T₀ - (t₀ + Δt₀) then
    if r_bott_left ≤ r_top_right then
      (∫ r in r_bott_right..r_bott_left, upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in r_bott_left..r_top_right, rectWidth u_min u_max * g r) +
      (∫ r in r_top_right..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
    else
      (∫ r in r_bott_right..r_top_right, upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
      (∫ r in r_top_right..r_bott_left, diamondWidth Δt₀ * g r) +
      (∫ r in r_bott_left..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
  else if T₁ = T₀ - t₀ then
    (∫ r in (0 : ℝ)..r_top_right, rectWidth u_min u_max * g r) +
    (∫ r in r_top_right..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
  else 0

/-- Definitional equation for `literalAlg5SecondOrderDifference`. -/
theorem literalAlg5SecondOrderDifference_def
    (g : ℝ → ℝ) (T₁ t₀ Δt₀ T₀ r_bott_left r_top_left r_bott_right r_top_right
      u_min u_max : ℝ) :
    literalAlg5SecondOrderDifference g T₁ t₀ Δt₀ T₀ r_bott_left r_top_left r_bott_right
      r_top_right u_min u_max =
      if T₁ = T₀ - (t₀ + Δt₀) then
        if r_bott_left ≤ r_top_right then
          (∫ r in r_bott_right..r_bott_left, upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
          (∫ r in r_bott_left..r_top_right, rectWidth u_min u_max * g r) +
          (∫ r in r_top_right..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
        else
          (∫ r in r_bott_right..r_top_right, upperTriWidth t₀ Δt₀ T₀ u_max r * g r) +
          (∫ r in r_top_right..r_bott_left, diamondWidth Δt₀ * g r) +
          (∫ r in r_bott_left..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
      else if T₁ = T₀ - t₀ then
        (∫ r in (0 : ℝ)..r_top_right, rectWidth u_min u_max * g r) +
        (∫ r in r_top_right..r_top_left, lowerTriWidth t₀ T₀ u_min r * g r)
      else 0 := rfl

/-- When passed the actual segment end time `T₁`, Algorithm 5 agrees with
`secondOrderPiecewiseIntegral`. -/
theorem literalAlg5SecondOrderDifference_eq_piecewise
    (g : ℝ → ℝ) {t₀ Δt₀ T₀ u_min u_max T₁ : ℝ} (hΔt₀ : 0 < Δt₀)
    (hT₁ : (u_max ≤ T₀ - (t₀ + Δt₀) ∧ T₁ = T₀ - (t₀ + Δt₀)) ∨
      (T₀ - (t₀ + Δt₀) < u_max ∧ T₁ = T₀ - t₀)) :
    literalAlg5SecondOrderDifference g T₁ t₀ Δt₀ T₀
        (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_min)
        (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_max) u_min u_max =
      secondOrderPiecewiseIntegral g t₀ Δt₀ T₀ u_min u_max := by
  rcases hT₁ with ⟨hbefore, rfl⟩ | ⟨hafter, rfl⟩
  · simp [literalAlg5SecondOrderDifference, secondOrderPiecewiseIntegral, hbefore]
  · simp [literalAlg5SecondOrderDifference, secondOrderPiecewiseIntegral,
      (by linarith : T₀ - t₀ ≠ T₀ - (t₀ + Δt₀)), hafter.not_ge]

/-- Literal Algorithm 3 line 576 call (`main.tex:576`), passing `φ₁` instead of `T₁`. -/
noncomputable def literalAlg3SecondOrderCall
    (g : ℝ → ℝ) (φ₁ t₀ Δt₀ T₀ u_min u_max : ℝ) : ℝ :=
  literalAlg5SecondOrderDifference g φ₁ t₀ Δt₀ T₀
    (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_min)
    (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_max) u_min u_max

/-- Definitional equation for `literalAlg3SecondOrderCall`. -/
theorem literalAlg3SecondOrderCall_def
    (g : ℝ → ℝ) (φ₁ t₀ Δt₀ T₀ u_min u_max : ℝ) :
    literalAlg3SecondOrderCall g φ₁ t₀ Δt₀ T₀ u_min u_max =
      literalAlg5SecondOrderDifference g φ₁ t₀ Δt₀ T₀
        (T₀ - (t₀ + Δt₀) - u_min) (T₀ - t₀ - u_min)
        (T₀ - (t₀ + Δt₀) - u_max) (T₀ - t₀ - u_max) u_min u_max := rfl

private lemma integral_one_after_eval {u_min u_max : ℝ} (hu : u_min ≤ u_max)
    (h1 : 10 - u_min ≤ 1 + 2) :
    (∫ u in u_min..u_max, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) =
      ((-1) * ((u_min + u_max) / 2) + 9) * (u_max - u_min) := by
  have h_congr : ∀ u ∈ [[u_min, u_max]],
      (∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = (-1) * u + 9 := by
    intro u hm
    rw [uIcc_of_le hu] at hm
    rw [min_eq_right (by linarith [hm.1, h1]), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr h_congr, integral_affine_midpoint]

/-- Segment 1 counterexample (`φ^{(1)} = 0`, `T^{(1)} = 7`): true integral is `2`,
literal Algorithm 3 returns `0`. -/
theorem literal_alg3_phi1_bug_seg1 :
    (∫ u in (0 : ℝ)..1, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 0 1 2 10 0 1 = 0 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 0 1 2 10 0 1 ≠
        (∫ u in (0 : ℝ)..1, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) := by
  have h_in : ∀ u ∈ [[(0 : ℝ), 1]], (∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 2 := by
    intro u hm
    rw [uIcc_of_le (by norm_num)] at hm
    rw [min_eq_left (by linarith [hm.2]), intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h_true : (∫ u in (0 : ℝ)..1, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 2 := by
    rw [intervalIntegral.integral_congr h_in, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h_alg : literalAlg3SecondOrderCall (fun _ ↦ 1) 0 1 2 10 0 1 = 0 := by
    simp only [literalAlg3SecondOrderCall, literalAlg5SecondOrderDifference]; norm_num
  exact ⟨h_true, h_alg, by rw [h_true, h_alg]; norm_num⟩

/-- Segment 2 counterexample (`φ^{(1)} = 7`, `T^{(1)} = 9`, `u_min = 7`, `u_max = 8`): true
integral is `3 / 2`, literal Algorithm 3 enters the wrong branch and returns `2`. -/
theorem literal_alg3_phi1_bug_seg2 :
    (∫ u in (7 : ℝ)..8, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 3 / 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 7 8 = 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 7 8 ≠
        (∫ u in (7 : ℝ)..8, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) := by
  have h_true : (∫ u in (7 : ℝ)..8, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 3 / 2 := by
    rw [integral_one_after_eval (by norm_num) (by norm_num)]; norm_num
  have h_alg : literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 7 8 = 2 := by
    simp only [literalAlg3SecondOrderCall, literalAlg5SecondOrderDifference,
      upperTriWidth, rectWidth, lowerTriWidth, mul_one]
    norm_num
    rw [show (∫ x in (7 : ℝ)..8, (8 - x)) = ∫ x in (7 : ℝ)..8, ((-1) * x + 8) from
        intervalIntegral.integral_congr fun x _ ↦ by ring,
      show (∫ r in (1 : ℝ)..2, (9 - r - 7)) = ∫ r in (1 : ℝ)..2, ((-1) * r + 2) from
        intervalIntegral.integral_congr fun r _ ↦ by ring,
      integral_affine_midpoint, integral_affine_midpoint]
    norm_num
  exact ⟨h_true, h_alg, by rw [h_true, h_alg]; norm_num⟩

/-- Segment 2 counterexample (`φ^{(1)} = 7`, `T^{(1)} = 9`, `u_min = 8`, `u_max = 9`): true
integral is `1 / 2`, literal Algorithm 3 enters the wrong branch and returns `2`. -/
theorem literal_alg3_phi1_bug_seg2_alt :
    (∫ u in (8 : ℝ)..9, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 1 / 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 8 9 = 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 8 9 ≠
        (∫ u in (8 : ℝ)..9, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) := by
  have h_true : (∫ u in (8 : ℝ)..9, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 1 / 2 := by
    rw [integral_one_after_eval (by norm_num) (by norm_num)]; norm_num
  have h_alg : literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 8 9 = 2 := by
    simp only [literalAlg3SecondOrderCall, literalAlg5SecondOrderDifference,
      upperTriWidth, rectWidth, lowerTriWidth, mul_one]
    norm_num
    rw [show (∫ x in (8 : ℝ)..9, (9 - x)) = ∫ x in (8 : ℝ)..9, ((-1) * x + 9) from
        intervalIntegral.integral_congr fun x _ ↦ by ring,
      show (∫ r in (0 : ℝ)..1, (9 - r - 8)) = ∫ r in (0 : ℝ)..1, ((-1) * r + 1) from
        intervalIntegral.integral_congr fun r _ ↦ by ring,
      integral_affine_midpoint, integral_affine_midpoint]
    norm_num
  exact ⟨h_true, h_alg, by rw [h_true, h_alg]; norm_num⟩

/-- Combined counterexample refuting literal Algorithm 3 line 576 across both segments of
Algorithm 2 (`T₀ = 10, t₀ = 1, Δt₀ = 2, g ≡ 1`). -/
theorem literal_alg3_phi1_bug_counterexample :
    (∫ u in (0 : ℝ)..1, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 0 1 2 10 0 1 = 0 ∧
      (∫ u in (7 : ℝ)..8, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 3 / 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 7 8 = 2 ∧
      (∫ u in (8 : ℝ)..9, ∫ _ in (1 : ℝ)..min (1 + 2) (10 - u), (1 : ℝ)) = 1 / 2 ∧
      literalAlg3SecondOrderCall (fun _ ↦ 1) 7 1 2 10 8 9 = 2 :=
  ⟨literal_alg3_phi1_bug_seg1.1, literal_alg3_phi1_bug_seg1.2.1,
    literal_alg3_phi1_bug_seg2.1, literal_alg3_phi1_bug_seg2.2.1,
    literal_alg3_phi1_bug_seg2_alt.1, literal_alg3_phi1_bug_seg2_alt.2.1⟩

/-- Literal update guard in Algorithm 3 line 586 and Algorithm 6 line 691:
after clamping `Δt ← min ΔtRaw (T - t)` and advancing `tNext ← t + Δt`, it checks `tNext ≤ T`. -/
def clampedEndpointTriggersUpdate (t ΔtRaw T : ℝ) : Prop :=
  let Δt := min ΔtRaw (T - t)
  let tNext := t + Δt
  tNext ≤ T

/-- Definitional equation for `clampedEndpointTriggersUpdate`. -/
theorem clampedEndpointTriggersUpdate_def (t ΔtRaw T : ℝ) :
    clampedEndpointTriggersUpdate t ΔtRaw T = (t + min ΔtRaw (T - t) ≤ T) := rfl

@[simp, grind =]
theorem clampedEndpointTriggersUpdate_iff (t ΔtRaw T : ℝ) :
    clampedEndpointTriggersUpdate t ΔtRaw T ↔ t + min ΔtRaw (T - t) ≤ T := Iff.rfl

/-- Corrected strict-inequality guard `t + min ΔtRaw (T - t) < T` skipping endpoint `T`. -/
def clampedStrictTriggersUpdate (t ΔtRaw T : ℝ) : Prop :=
  t + min ΔtRaw (T - t) < T

/-- Definitional equation for `clampedStrictTriggersUpdate`. -/
theorem clampedStrictTriggersUpdate_def (t ΔtRaw T : ℝ) :
    clampedStrictTriggersUpdate t ΔtRaw T = (t + min ΔtRaw (T - t) < T) := rfl

@[simp, grind =]
theorem clampedStrictTriggersUpdate_iff (t ΔtRaw T : ℝ) :
    clampedStrictTriggersUpdate t ΔtRaw T ↔ t + min ΔtRaw (T - t) < T := Iff.rfl

/-- `clampedEndpointTriggersUpdate t ΔtRaw T` holds tautologically for every `t, ΔtRaw, T`. -/
theorem clampedEndpointTriggersUpdate_always (t ΔtRaw T : ℝ) :
    clampedEndpointTriggersUpdate t ΔtRaw T := by
  rw [clampedEndpointTriggersUpdate_iff]
  linarith [min_le_right ΔtRaw (T - t)]

/-- Whenever `T < t + ΔtRaw`, clamping sets `t + min ΔtRaw (T - t) = T`, yet
`clampedEndpointTriggersUpdate` evaluates to `True` while `t + ΔtRaw ≤ T` and
`clampedStrictTriggersUpdate` are both `False`. -/
theorem literal_clamped_endpoint_update_bug {t ΔtRaw T : ℝ} (h_over : T < t + ΔtRaw) :
    t + min ΔtRaw (T - t) = T ∧ clampedEndpointTriggersUpdate t ΔtRaw T ∧
      ¬ (t + ΔtRaw ≤ T) ∧ ¬ clampedStrictTriggersUpdate t ΔtRaw T := by
  have ht_eq : t + min ΔtRaw (T - t) = T := by rw [min_eq_right (by linarith)]; ring
  refine ⟨ht_eq, clampedEndpointTriggersUpdate_always t ΔtRaw T, by linarith, ?_⟩
  rw [clampedStrictTriggersUpdate_iff, ht_eq]
  exact lt_irrefl T

/-- Concrete witness (`t = 0, ΔtRaw = 5, T = 3`) inside `while t < T` for the clamped endpoint
update bug, alongside a positive witness (`t = 0, ΔtRaw = 1, T = 3`) for the strict guard. -/
theorem literal_clamped_endpoint_update_bug_witness :
    (∃ t ΔtRaw T : ℝ, t < T ∧ T < t + ΔtRaw ∧
      t + min ΔtRaw (T - t) = T ∧ clampedEndpointTriggersUpdate t ΔtRaw T ∧
      ¬ (t + ΔtRaw ≤ T) ∧ ¬ clampedStrictTriggersUpdate t ΔtRaw T) ∧
    (∃ t ΔtRaw T : ℝ, clampedStrictTriggersUpdate t ΔtRaw T) := by
  refine ⟨⟨0, 5, 3, by norm_num, by norm_num, literal_clamped_endpoint_update_bug (by norm_num)⟩,
    ⟨0, 1, 3, by simp [clampedStrictTriggersUpdate]⟩⟩

/-! ### Non-Vacuity and Concrete Evaluation Witnesses Across All Three Regimes -/

private lemma integral_quad_aux (a₂ a₁ a₀ a b : ℝ) :
    ∫ r in a..b, (a₂ * r ^ 2 + a₁ * r + a₀) =
      a₂ * ((b ^ 3 - a ^ 3) / 3) + a₁ * ((b ^ 2 - a ^ 2) / 2) + a₀ * (b - a) := by
  have h1 : IntervalIntegrable (fun r ↦ a₂ * r ^ 2) volume a b :=
    (by fun_prop : Continuous fun r ↦ a₂ * r ^ 2).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun r ↦ a₁ * r) volume a b :=
    (by fun_prop : Continuous fun r ↦ a₁ * r).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun _ ↦ a₀) volume a b := intervalIntegrable_const
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num; ring

/-- Non-vacuity witness in **Regime 1** (`g r = r`, `T₀ = 10, t₀ = 1, Δt₀ = 2, u ∈ [0, 1]`)
evaluating to `15`. -/
theorem double_integral_witness_regime1 :
    (∫ u in (0 : ℝ)..1, ∫ s in (1 : ℝ)..min (1 + 2) (10 - u), (10 - s - u)) = 15 := by
  rw [integral_double_min_eq_piecewise_of_Icc (g := fun r ↦ r) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (continuous_id.intervalIntegrable 0 10),
    secondOrderPiecewiseIntegral_regime1 _ (by norm_num) (by norm_num)]
  norm_num [upperTriWidth, rectWidth, lowerTriWidth]
  rw [show (∫ r in (6 : ℝ)..7, (1 - (7 - r)) * r) = ∫ r in (6 : ℝ)..7, (1 * r ^ 2 + (-6) * r + 0)
      from intervalIntegral.integral_congr fun r _ ↦ by ring,
    show (∫ r in (8 : ℝ)..9, (9 - r) * r) = ∫ r in (8 : ℝ)..9, ((-1) * r ^ 2 + 9 * r + 0) from
      intervalIntegral.integral_congr fun r _ ↦ by ring,
    integral_quad_aux, integral_quad_aux]
  norm_num

/-- Non-vacuity witness in **Regime 2** (`g r = r`, `T₀ = 10, t₀ = 1, Δt₀ = 2, u ∈ [0, 4]`)
evaluating to `48`. -/
theorem double_integral_witness_regime2 :
    (∫ u in (0 : ℝ)..4, ∫ s in (1 : ℝ)..min (1 + 2) (10 - u), (10 - s - u)) = 48 := by
  rw [integral_double_min_eq_piecewise_of_Icc (g := fun r ↦ r) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (continuous_id.intervalIntegrable 0 10),
    secondOrderPiecewiseIntegral_regime2 _ (by norm_num) (by norm_num)]
  norm_num [upperTriWidth, diamondWidth, lowerTriWidth]
  rw [show (∫ r in (3 : ℝ)..5, (4 - (7 - r)) * r) = ∫ r in (3 : ℝ)..5, (1 * r ^ 2 + (-3) * r + 0)
      from intervalIntegral.integral_congr fun r _ ↦ by ring,
    show (∫ r in (5 : ℝ)..7, 2 * r) = ∫ r in (5 : ℝ)..7, (0 * r ^ 2 + 2 * r + 0) from
      intervalIntegral.integral_congr fun r _ ↦ by ring,
    show (∫ r in (7 : ℝ)..9, (9 - r) * r) = ∫ r in (7 : ℝ)..9, ((-1) * r ^ 2 + 9 * r + 0) from
      intervalIntegral.integral_congr fun r _ ↦ by ring,
    integral_quad_aux, integral_quad_aux, integral_quad_aux]
  norm_num

/-- Non-vacuity witness in **Regime 3** (`g r = r`, `T₀ = 10, t₀ = 1, Δt₀ = 2, u ∈ [7, 8]`)
evaluating to `7 / 6`. -/
theorem double_integral_witness_regime3 :
    (∫ u in (7 : ℝ)..8, ∫ s in (1 : ℝ)..min (1 + 2) (10 - u), (10 - s - u)) = 7 / 6 := by
  rw [integral_double_min_eq_piecewise_of_Icc (g := fun r ↦ r) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
    (continuous_id.intervalIntegrable 0 10),
    secondOrderPiecewiseIntegral_regime3 _ (by norm_num)]
  norm_num [rectWidth, lowerTriWidth]
  rw [show (∫ r in (1 : ℝ)..2, (9 - r - 7) * r) = ∫ r in (1 : ℝ)..2, ((-1) * r ^ 2 + 2 * r + 0)
      from intervalIntegral.integral_congr fun r _ ↦ by ring,
    integral_quad_aux]
  norm_num

/-- Distinct-width witness across all four `SecondOrderDomain` constructors. -/
theorem secondOrderDomain_distinct_widths_witness :
    doubleIntegralWidth .upperTriangular 3 1 1 2 10 0 4 ≠
      doubleIntegralWidth .rectangular 3 1 1 2 10 0 4 ∧
    doubleIntegralWidth .rectangular 3 1 1 2 10 0 4 ≠
      doubleIntegralWidth .diamond 3 1 1 2 10 0 4 ∧
    doubleIntegralWidth .diamond 3 1 1 2 10 0 4 ≠
      doubleIntegralWidth .lowerTriangular 3 1 1 2 10 0 4 := by
  simp only [doubleIntegralWidth_upperTriangular, doubleIntegralWidth_rectangular,
    doubleIntegralWidth_diamond, doubleIntegralWidth_lowerTriangular]
  norm_num

end Papers.arxiv_2410_11471
