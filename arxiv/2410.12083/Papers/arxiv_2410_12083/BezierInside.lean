module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Right-Angle Crossing of a Diagonal of a Convex Quadrilateral

Formalizes Section 2.2 (`\label{lem:1-right}`, `\label{lem:1-zero}`, `\label{lem:1-conv}`,
and `\label{insidecurve}`, Theorem 3) of `arXiv:2410.12083`:

* `bezier_right_angle_crossing` (`\label{lem:1-right}`): constructs a regular simple cubic
  Bézier curve from `B = (0, 0)` to `A = (1, 0)` crossing `X = (x₀, 0)` vertically at
  `t₀ = (C₁ₓ - 2 D₁ₓ) / (-1 + 3 C₁ₓ - 3 D₁ₓ)`, staying inside any convex quadrilateral with
  diagonal `AB` and within either chosen pair of opposite quadrants around `X`.
* `bezier_zero_slope_crossing` (`\label{lem:1-zero}`): constructs a regular simple cubic Bézier
  curve monotonically tracing `BA` and passing through `X` at the same parameter `t₀`.
* `not_exists_curve_pos_slope_quadrants_II_IV`: counterexample showing that for `m > 0`, no
  differentiable curve passing through `X` with slope `m` can remain in quadrants II and IV
  (clarifying the "any pair of opposite quadrants" phrasing in `\label{lem:1-conv}`, line 575).
* `bezier_slope_crossing` (`\label{lem:1-conv}`, repaired): convex combination achieving any
  real slope `m` at `X`, remaining in the matching pair of opposite quadrants and within any
  convex quadrilateral with diagonal `AB`.
* `exists_inside_bezier_curve` (`\label{insidecurve}`, Theorem 3) and
  `exists_inside_bezier_rac_diagonal`: general convex quadrilateral diagonal replacement with
  right-angle crossing.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set Filter Topology

namespace Papers.arxiv_2410_12083

/-! ### 1. Exact Parameterization of `t₀`, `D₁`, and `C₁` -/

section InsideParams

/-- Exact crossing parameter `t₀(x₀) = x₀^(1/3) / (x₀^(1/3) + (1 - x₀)^(1/3)) ∈ (0, 1)` for
`x₀ ∈ (0, 1)`. Satisfies `t₀ = (C₁ₓ - 2 D₁ₓ) / (-1 + 3 C₁ₓ - 3 D₁ₓ)` across all of `(0, 1)`. -/
noncomputable def insideT0 (x0 : ℝ) : ℝ :=
  x0 ^ ((1 : ℝ) / 3) / (x0 ^ ((1 : ℝ) / 3) + (1 - x0) ^ ((1 : ℝ) / 3))

/-- Normalization denominator `S(t₀) = t₀³ + (1 - t₀)³`. -/
@[expose] def insideS (t0 : ℝ) : ℝ :=
  t0 ^ 3 + (1 - t0) ^ 3

/-- First control point `x`-coordinate `D₁ₓ = t₀² / S(t₀)`. -/
@[expose] noncomputable def insideD1x (t0 : ℝ) : ℝ :=
  t0 ^ 2 / insideS t0

/-- Second control point `x`-coordinate `C₁ₓ = t₀ (2 t₀ - 1) / S(t₀)`. -/
@[expose] noncomputable def insideC1x (t0 : ℝ) : ℝ :=
  t0 * (2 * t0 - 1) / insideS t0

/-- Second control point `y`-coordinate `C₁ᵧ = ((1 - t₀) / t₀) r`. -/
@[expose] noncomputable def insideC1y (t0 r : ℝ) : ℝ :=
  ((1 - t0) / t0) * r

theorem insideS_pos {t0 : ℝ} (h0 : 0 < t0) (h1 : t0 < 1) : 0 < insideS t0 := by
  unfold insideS
  have h1' : 0 < 1 - t0 := by linarith
  positivity

theorem insideT0_mem_Ioo {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    insideT0 x0 ∈ Ioo (0 : ℝ) 1 := by
  have ha : 0 < x0 ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0.1 _
  have hb : 0 < (1 - x0) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith [hx0.2]) _
  unfold insideT0
  constructor
  · exact div_pos ha (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem insideT0_cube_div_S {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    insideT0 x0 ^ 3 / insideS (insideT0 x0) = x0 := by
  set a := x0 ^ ((1 : ℝ) / 3)
  set b := (1 - x0) ^ ((1 : ℝ) / 3)
  have ha : 0 < a := Real.rpow_pos_of_pos hx0.1 _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith [hx0.2]) _
  have ha3 : a ^ 3 = x0 := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.1.le]
    norm_num
  have hb3 : b ^ 3 = 1 - x0 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hx0.2])]
    norm_num
  have hab : a + b ≠ 0 := by linarith
  have ht0 : insideT0 x0 = a / (a + b) := rfl
  have h1t0 : 1 - insideT0 x0 = b / (a + b) := by
    rw [ht0]; field_simp [hab]; ring
  rw [insideS, h1t0, ht0]
  have hS : (a / (a + b)) ^ 3 + (b / (a + b)) ^ 3 = 1 / (a + b) ^ 3 := by
    field_simp [hab]; linarith
  rw [hS]
  field_simp [hab]
  exact ha3

theorem insideT0_eq_control_ratio {t0 : ℝ} (h0 : 0 < t0) (h1 : t0 < 1) :
    t0 = (insideC1x t0 - 2 * insideD1x t0) / (-1 + 3 * insideC1x t0 - 3 * insideD1x t0) := by
  have hS : insideS t0 ≠ 0 := (insideS_pos h0 h1).ne'
  have hS_eq : insideS t0 = 1 - 3 * t0 + 3 * t0 ^ 2 := by unfold insideS; ring
  unfold insideC1x insideD1x
  have hden : -1 + 3 * (t0 * (2 * t0 - 1) / insideS t0) - 3 * (t0 ^ 2 / insideS t0) =
      -1 / insideS t0 := by
    field_simp [hS]; linear_combination -hS_eq
  rw [hden]
  field_simp [hS]
  ring

theorem insideD1x_pos {t0 : ℝ} (h0 : 0 < t0) (h1 : t0 < 1) : 0 < insideD1x t0 :=
  div_pos (sq_pos_of_pos h0) (insideS_pos h0 h1)

theorem one_sub_insideC1x {t0 : ℝ} (h0 : 0 < t0) (h1 : t0 < 1) :
    1 - insideC1x t0 = (1 - t0) ^ 2 / insideS t0 := by
  have hS : insideS t0 ≠ 0 := (insideS_pos h0 h1).ne'
  unfold insideC1x insideS at *
  field_simp [hS]; ring

theorem insideC1y_eq_paper_ratio {t0 r : ℝ} (h0 : 0 < t0) (h1 : t0 < 1) :
    insideC1y t0 r =
      ((1 - 2 * insideC1x t0 + insideD1x t0) / (2 * insideD1x t0 - insideC1x t0)) * r := by
  have hS : insideS t0 ≠ 0 := (insideS_pos h0 h1).ne'
  unfold insideC1y insideC1x insideD1x
  have hden : 2 * (t0 ^ 2 / insideS t0) - t0 * (2 * t0 - 1) / insideS t0 = t0 / insideS t0 := by
    field_simp [hS]; ring
  have hnum : 1 - 2 * (t0 * (2 * t0 - 1) / insideS t0) + t0 ^ 2 / insideS t0 =
      (1 - t0) / insideS t0 := by
    have hS_eq : insideS t0 = 1 - 3 * t0 + 3 * t0 ^ 2 := by unfold insideS; ring
    field_simp [hS]; linear_combination hS_eq
  rw [hnum, hden]
  field_simp [hS, h0.ne']

end InsideParams

/-! ### 2. Perpendicular Crossing Curve (`\label{lem:1-right}`) -/

section InsideRight

/-- The perpendicular crossing cubic Bézier curve `f₁` from `B = (0, 0)` to `A = (1, 0)`
constructed in Lemma `\label{lem:1-right}` (`main.tex` L506). -/
@[expose] noncomputable def insideRightCurve (x0 r : ℝ) : CubicBezier where
  p0 := mkPt 0 0
  p1 := mkPt (insideD1x (insideT0 x0)) (-r)
  p2 := mkPt (insideC1x (insideT0 x0)) (insideC1y (insideT0 x0) r)
  p3 := mkPt 1 0

theorem insideRightCurve_eval_zero (x0 r t : ℝ) (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    (insideRightCurve x0 r).eval t 0 =
      ((t - insideT0 x0) ^ 3 + insideT0 x0 ^ 3) / insideS (insideT0 x0) := by
  have ht := insideT0_mem_Ioo hx0
  have hS : insideS (insideT0 x0) ≠ 0 := (insideS_pos ht.1 ht.2).ne'
  rw [CubicBezier.eval_coord_zero]
  simp only [insideRightCurve, mkPt_zero, insideD1x, insideC1x]
  have hS_eq : insideS (insideT0 x0) = 1 - 3 * insideT0 x0 + 3 * insideT0 x0 ^ 2 := by
    unfold insideS; ring
  field_simp [hS]
  linear_combination t ^ 3 * hS_eq

theorem insideRightCurve_eval_one (x0 r t : ℝ) (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    (insideRightCurve x0 r).eval t 1 =
      (3 * r / insideT0 x0) * t * (1 - t) * (t - insideT0 x0) := by
  have ht := insideT0_mem_Ioo hx0
  rw [CubicBezier.eval_coord_one]
  simp only [insideRightCurve, mkPt_one, insideC1y]
  field_simp [ht.1.ne']
  ring

theorem insideRightCurve_eval_t0 {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    (insideRightCurve x0 r).eval (insideT0 x0) = mkPt x0 0 := by
  apply mkPt_ext
  · rw [insideRightCurve_eval_zero x0 r _ hx0]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact insideT0_cube_div_S hx0
  · rw [insideRightCurve_eval_one x0 r _ hx0]
    simp

theorem insideRightCurve_deriv_zero {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r t : ℝ) :
    deriv (insideRightCurve x0 r).eval t 0 =
      3 * (t - insideT0 x0) ^ 2 / insideS (insideT0 x0) := by
  have ht := insideT0_mem_Ioo hx0
  have hS : insideS (insideT0 x0) ≠ 0 := (insideS_pos ht.1 ht.2).ne'
  rw [CubicBezier.deriv_eval]
  simp only [CubicBezier.derivEval_eq, insideRightCurve, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, mkPt_zero, smul_eq_mul, insideD1x, insideC1x]
  have hS_eq : insideS (insideT0 x0) = 1 - 3 * insideT0 x0 + 3 * insideT0 x0 ^ 2 := by
    unfold insideS; ring
  field_simp [hS]
  linear_combination 3 * t ^ 2 * hS_eq

theorem insideRightCurve_deriv_one {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r t : ℝ) :
    deriv (insideRightCurve x0 r).eval t 1 =
      (3 * r / insideT0 x0) * ((1 - 2 * t) * (t - insideT0 x0) + t * (1 - t)) := by
  have ht := insideT0_mem_Ioo hx0
  rw [CubicBezier.deriv_eval]
  simp only [CubicBezier.derivEval_eq, insideRightCurve, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, mkPt_one, smul_eq_mul, insideC1y]
  field_simp [ht.1.ne']
  ring

theorem insideRightCurve_deriv_t0 {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    deriv (insideRightCurve x0 r).eval (insideT0 x0) =
      mkPt 0 (3 * r * (1 - insideT0 x0)) := by
  have ht := insideT0_mem_Ioo hx0
  apply mkPt_ext
  · rw [insideRightCurve_deriv_zero hx0]; simp
  · rw [insideRightCurve_deriv_one hx0]; simp only [mkPt_one, sub_self, mul_zero, zero_add]
    field_simp [ht.1.ne']

theorem insideRightCurve_x_strictMono {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    StrictMono (fun t ↦ (insideRightCurve x0 r).eval t 0) := by
  have ht := insideT0_mem_Ioo hx0
  have hS := insideS_pos ht.1 ht.2
  intro t₁ t₂ hlt
  change (insideRightCurve x0 r).eval t₁ 0 < (insideRightCurve x0 r).eval t₂ 0
  rw [insideRightCurve_eval_zero x0 r t₁ hx0, insideRightCurve_eval_zero x0 r t₂ hx0]
  apply div_lt_div_of_pos_right _ hS
  have hdiff : (t₂ - insideT0 x0) ^ 3 - (t₁ - insideT0 x0) ^ 3 =
      (t₂ - t₁) * ((t₂ - insideT0 x0) ^ 2 + (t₂ - insideT0 x0) * (t₁ - insideT0 x0) +
        (t₁ - insideT0 x0) ^ 2) := by ring
  have hq : 0 < (t₂ - insideT0 x0) ^ 2 + (t₂ - insideT0 x0) * (t₁ - insideT0 x0) +
      (t₁ - insideT0 x0) ^ 2 := by
    have : (t₂ - insideT0 x0) ^ 2 + (t₂ - insideT0 x0) * (t₁ - insideT0 x0) +
        (t₁ - insideT0 x0) ^ 2 =
        ((t₂ - insideT0 x0) + (t₁ - insideT0 x0) / 2) ^ 2 + 3 / 4 * (t₁ - insideT0 x0) ^ 2 := by
      ring
    by_cases h1 : t₁ - insideT0 x0 = 0
    · rw [h1]; have : t₂ - insideT0 x0 ≠ 0 := by linarith
      nlinarith [sq_pos_of_ne_zero this]
    · nlinarith [sq_pos_of_ne_zero h1]
  linarith [mul_pos (sub_pos.mpr hlt) hq]

theorem insideRightCurve_isSimple {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    (insideRightCurve x0 r).IsSimple := fun _ _ _ _ h ↦
  (insideRightCurve_x_strictMono hx0 r).injective (congrArg (fun p ↦ p 0) h)

theorem insideRightCurve_isRegular {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ≠ 0) :
    (insideRightCurve x0 r).IsRegular := by
  have ht := insideT0_mem_Ioo hx0
  have hS := insideS_pos ht.1 ht.2
  intro t _ hzero
  by_cases hteq : t = insideT0 x0
  · subst hteq
    have h1 := congrArg (fun p ↦ p 1) hzero
    rw [insideRightCurve_deriv_t0 hx0] at h1
    simp only [mkPt_one, PiLp.zero_apply] at h1
    have h1t : 1 - insideT0 x0 ≠ 0 := by linarith [ht.2]
    exact absurd h1 (mul_ne_zero (mul_ne_zero (by norm_num) hr) h1t)
  · have h0 := congrArg (fun p ↦ p 0) hzero
    rw [insideRightCurve_deriv_zero hx0] at h0
    simp only [PiLp.zero_apply] at h0
    have hpos : 0 < 3 * (t - insideT0 x0) ^ 2 / insideS (insideT0 x0) :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hteq))) hS
    linarith

/-- Quadrant localization for `insideRightCurve`: the sign of `(x - x₀) * y` matches `r`. -/
theorem insideRightCurve_quadrant {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ r * ((insideRightCurve x0 r).eval t 0 - x0) * (insideRightCurve x0 r).eval t 1 := by
  have ht0 := insideT0_mem_Ioo hx0
  have hS := insideS_pos ht0.1 ht0.2
  have hx0_eq := insideT0_cube_div_S hx0
  rw [insideRightCurve_eval_zero x0 r t hx0, insideRightCurve_eval_one x0 r t hx0]
  set t0 := insideT0 x0
  rw [← hx0_eq]
  have hfac : r * (((t - t0) ^ 3 + t0 ^ 3) / insideS t0 - t0 ^ 3 / insideS t0) *
      (3 * r / t0 * t * (1 - t) * (t - t0)) =
      (3 * r ^ 2 / (insideS t0 * t0)) * t * (1 - t) * (t - t0) ^ 4 := by
    field_simp [hS.ne', ht0.1.ne']; ring
  rw [hfac]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ t := ht.1
  have hSt : 0 < insideS t0 := hS
  have ht0p : 0 < t0 := ht0.1
  positivity

/-- Bounding-quadrilateral containment (`main.tex` L536): for any `r : ℝ` and `t ∈ [0, 1]`,
`insideRightCurve x0 r` lies inside the diamond with vertices `(0, 0)`, `(x₀, -M|r|)`, `(1, 0)`,
`(x₀, M|r|)` where `M = max (x₀ / D₁ₓ) ((1 - t₀)² / t₀)`. -/
theorem insideRightCurve_mem_bounding_diamond {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (r : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let t0 := insideT0 x0
    let M := max (x0 / insideD1x t0) ((1 - t0) ^ 2 / t0)
    (insideRightCurve x0 r).eval t ∈
      closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|))) (mkPt 1 0) (mkPt x0 (M * |r|)) := by
  intro t0 M
  have ht0 := insideT0_mem_Ioo hx0
  have ht0p : 0 < t0 := ht0.1
  have hS := insideS_pos ht0.1 ht0.2
  have hSt : 0 < insideS t0 := hS
  have hD := insideD1x_pos ht0.1 ht0.2
  have hM_ge1 : x0 / insideD1x t0 ≤ M := le_max_left _ _
  have hM_ge2 : (1 - t0) ^ 2 / t0 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hx0.1 hD) hM_ge1
  set px := (insideRightCurve x0 r).eval t 0
  set py := (insideRightCurve x0 r).eval t 1
  have hconv := convex_convexHull ℝ
    ({mkPt 0 0, mkPt x0 (-(M * |r|)), mkPt 1 0, mkPt x0 (M * |r|)} :
      Set (EuclideanSpace ℝ (Fin 2)))
  have hB : mkPt 0 0 ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
      (mkPt 1 0) (mkPt x0 (M * |r|)) := subset_convexHull ℝ _ (by simp)
  have hBot : mkPt x0 (-(M * |r|)) ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
      (mkPt 1 0) (mkPt x0 (M * |r|)) := subset_convexHull ℝ _ (by simp)
  have hA : mkPt 1 0 ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
      (mkPt 1 0) (mkPt x0 (M * |r|)) := subset_convexHull ℝ _ (by simp)
  have hTop : mkPt x0 (M * |r|) ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
      (mkPt 1 0) (mkPt x0 (M * |r|)) := subset_convexHull ℝ _ (by simp)
  have hX : mkPt x0 0 ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
      (mkPt 1 0) (mkPt x0 (M * |r|)) := by
    have heq : mkPt x0 0 = (1 - x0) • mkPt 0 0 + x0 • mkPt 1 0 := by
      apply mkPt_ext <;> simp
    rw [heq]
    exact hconv hB hA (by linarith [hx0.2]) hx0.1.le (by ring)
  -- Helper: any point (x, y) with 0 <= x <= x0 and |y| <= (M*|r|/x0) * x is in the diamond
  have hleft_tri : ∀ x y : ℝ, 0 ≤ x → x ≤ x0 → |y| ≤ (M * |r| / x0) * x →
      mkPt x y ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|))) (mkPt 1 0) (mkPt x0 (M * |r|)) := by
    intro x y hx_lo hx_hi hy_bd
    by_cases hr0 : r = 0
    · have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa [hr0] using hy_bd)
      rw [hy0]
      have heq : mkPt x 0 = (1 - x / x0) • mkPt 0 0 + (x / x0) • mkPt x0 0 := by
        apply mkPt_ext <;> simp [div_mul_cancel₀ _ hx0.1.ne']
      rw [heq]
      exact hconv hB hX (sub_nonneg.mpr ((div_le_one hx0.1).mpr hx_hi))
        (div_nonneg hx_lo hx0.1.le) (by ring)
    · have hMr : 0 < M * |r| := mul_pos hM_pos (abs_pos.mpr hr0)
      by_cases hx0_eq : x = 0
      · have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa [hx0_eq] using hy_bd)
        simpa [hx0_eq, hy0] using hB
      · have hx_pos : 0 < x := lt_of_le_of_ne hx_lo (Ne.symm hx0_eq)
        set y' := x0 / x * y
        have hy'_bd : |y'| ≤ M * |r| := by
          dsimp only [y']; rw [abs_mul, abs_of_pos (div_pos hx0.1 hx_pos)]
          have := mul_le_mul_of_nonneg_left hy_bd (div_pos hx0.1 hx_pos).le
          calc x0 / x * |y| ≤ x0 / x * (M * |r| / x0 * x) := this
            _ = M * |r| := by field_simp [hx0.1.ne', hx_pos.ne']
        have hY_mem : mkPt x0 y' ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
            (mkPt 1 0) (mkPt x0 (M * |r|)) := by
          let α := (M * |r| + y') / (2 * (M * |r|))
          let β := (M * |r| - y') / (2 * (M * |r|))
          have h1 : -(M * |r|) ≤ y' ∧ y' ≤ M * |r| := abs_le.mp hy'_bd
          have heq : mkPt x0 y' = α • mkPt x0 (M * |r|) + β • mkPt x0 (-(M * |r|)) := by
            apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
              smul_eq_mul, α, β] <;> field_simp [hMr.ne'] <;> ring
          rw [heq]
          exact hconv hTop hBot (div_nonneg (by linarith) (by linarith))
            (div_nonneg (by linarith) (by linarith)) (by dsimp [α, β]; field_simp [hMr.ne']; ring)
        have heq : mkPt x y = (1 - x / x0) • mkPt 0 0 + (x / x0) • mkPt x0 y' := by
          apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
            smul_eq_mul, y'] <;> field_simp [hx0.1.ne', hx_pos.ne'] <;> ring
        rw [heq]
        exact hconv hB hY_mem (sub_nonneg.mpr ((div_le_one hx0.1).mpr hx_hi))
          (div_nonneg hx_lo hx0.1.le) (by ring)
  -- Helper: symmetric right triangle for x0 <= x <= 1
  have hright_tri : ∀ x y : ℝ, x0 ≤ x → x ≤ 1 → |y| ≤ (M * |r| / (1 - x0)) * (1 - x) →
      mkPt x y ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|))) (mkPt 1 0) (mkPt x0 (M * |r|)) := by
    intro x y hx_lo hx_hi hy_bd
    have h1x0 : 0 < 1 - x0 := by linarith [hx0.2]
    by_cases hr0 : r = 0
    · have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa [hr0] using hy_bd)
      rw [hy0]
      have heq : mkPt x 0 = (1 - (1 - x) / (1 - x0)) • mkPt 1 0 +
          ((1 - x) / (1 - x0)) • mkPt x0 0 := by
        apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
          smul_eq_mul] <;> field_simp [h1x0.ne'] <;> ring
      rw [heq]
      exact hconv hA hX (sub_nonneg.mpr ((div_le_one h1x0).mpr (by linarith)))
        (div_nonneg (by linarith) h1x0.le) (by ring)
    · have hMr : 0 < M * |r| := mul_pos hM_pos (abs_pos.mpr hr0)
      by_cases hx1_eq : x = 1
      · have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa [hx1_eq] using hy_bd)
        simpa [hx1_eq, hy0] using hA
      · have h1x_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx_hi hx1_eq)
        set y' := (1 - x0) / (1 - x) * y
        have hy'_bd : |y'| ≤ M * |r| := by
          dsimp only [y']; rw [abs_mul, abs_of_pos (div_pos h1x0 h1x_pos)]
          have := mul_le_mul_of_nonneg_left hy_bd (div_pos h1x0 h1x_pos).le
          calc (1 - x0) / (1 - x) * |y| ≤ (1 - x0) / (1 - x) * (M * |r| / (1 - x0) * (1 - x)) :=
                this
            _ = M * |r| := by field_simp [h1x0.ne', h1x_pos.ne']
        have hY_mem : mkPt x0 y' ∈ closedQuad (mkPt 0 0) (mkPt x0 (-(M * |r|)))
            (mkPt 1 0) (mkPt x0 (M * |r|)) := by
          let α := (M * |r| + y') / (2 * (M * |r|))
          let β := (M * |r| - y') / (2 * (M * |r|))
          have h1 : -(M * |r|) ≤ y' ∧ y' ≤ M * |r| := abs_le.mp hy'_bd
          have heq : mkPt x0 y' = α • mkPt x0 (M * |r|) + β • mkPt x0 (-(M * |r|)) := by
            apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
              smul_eq_mul, α, β] <;> field_simp [hMr.ne'] <;> ring
          rw [heq]
          exact hconv hTop hBot (div_nonneg (by linarith) (by linarith))
            (div_nonneg (by linarith) (by linarith)) (by dsimp [α, β]; field_simp [hMr.ne']; ring)
        have heq : mkPt x y = (1 - (1 - x) / (1 - x0)) • mkPt 1 0 +
            ((1 - x) / (1 - x0)) • mkPt x0 y' := by
          apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
            smul_eq_mul, y'] <;> field_simp [h1x0.ne', h1x_pos.ne'] <;> ring
        rw [heq]
        exact hconv hA hY_mem (sub_nonneg.mpr ((div_le_one h1x0).mpr (by linarith)))
          (div_nonneg (by linarith) h1x0.le) (by ring)
  rw [← mkPt_eta ((insideRightCurve x0 r).eval t)]
  by_cases htle : t ≤ t0
  · apply hleft_tri
    · have h0 := (insideRightCurve_x_strictMono hx0 r).monotone ht.1
      dsimp only at h0
      simpa [CubicBezier.eval_zero, insideRightCurve] using h0
    · have h1 := (insideRightCurve_x_strictMono hx0 r).monotone htle
      dsimp only at h1
      simpa [t0, insideRightCurve_eval_t0 hx0] using h1
    · -- Bound |py| <= (|r| / D1x) * px <= (M * |r| / x0) * px
      have hpx_eq : px = t * (t ^ 2 - 3 * t0 * t + 3 * t0 ^ 2) / insideS t0 := by
        dsimp only [px]; rw [insideRightCurve_eval_zero x0 r t hx0]; ring
      have hpy_abs : |py| = (3 * |r| / t0) * t * (1 - t) * (t0 - t) := by
        dsimp only [py]; rw [insideRightCurve_eval_one x0 r t hx0]
        change |3 * r / t0 * t * (1 - t) * (t - t0)| = _
        have h1 : t - t0 = -(t0 - t) := by ring
        rw [h1]
        have hpos1 : 0 ≤ t := ht.1
        have hpos2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hpos3 : 0 ≤ t0 - t := sub_nonneg.mpr htle
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_pos ht0.1,
          abs_of_nonneg hpos1, abs_of_nonneg hpos2, abs_of_nonneg hpos3]
      have hslope : |py| ≤ (|r| / insideD1x t0) * px := by
        rw [hpy_abs, hpx_eq, insideD1x]
        have hdiff : |r| / (t0 ^ 2 / insideS t0) * (t * (t ^ 2 - 3 * t0 * t + 3 * t0 ^ 2) /
            insideS t0) - 3 * |r| / t0 * t * (1 - t) * (t0 - t) =
            (|r| * t / t0 ^ 2) * (t * (t * (1 - 3 * t0) + 3 * t0 ^ 2)) := by
          field_simp [hSt.ne', ht0p.ne']; ring
        have hlin : 0 ≤ t * (1 - 3 * t0) + 3 * t0 ^ 2 := by
          have : t * (1 - 3 * t0) + 3 * t0 ^ 2 =
              (t0 - t) * (3 * t0) + t * 1 := by ring
          nlinarith [ht.1, ht0.1, htle]
        have hnonneg : 0 ≤ (|r| * t / t0 ^ 2) * (t * (t * (1 - 3 * t0) + 3 * t0 ^ 2)) := by
          have h1 : 0 ≤ t := ht.1
          positivity
        linarith
      have hpx_nonneg : 0 ≤ px := by
        have h0 := (insideRightCurve_x_strictMono hx0 r).monotone ht.1
        dsimp only at h0
        simpa [px, CubicBezier.eval_zero, insideRightCurve] using h0
      have hcoef : |r| / insideD1x t0 ≤ M * |r| / x0 := by
        have : x0 / insideD1x t0 * |r| ≤ M * |r| :=
          mul_le_mul_of_nonneg_right hM_ge1 (abs_nonneg r)
        rw [le_div_iff₀ hx0.1]
        calc |r| / insideD1x t0 * x0 = x0 / insideD1x t0 * |r| := by ring
          _ ≤ M * |r| := this
      exact hslope.trans (mul_le_mul_of_nonneg_right hcoef hpx_nonneg)
  · push Not at htle
    apply hright_tri
    · have h0 := (insideRightCurve_x_strictMono hx0 r).monotone htle.le
      dsimp only at h0
      simpa [t0, insideRightCurve_eval_t0 hx0] using h0
    · have h1 := (insideRightCurve_x_strictMono hx0 r).monotone ht.2
      dsimp only at h1
      simpa [CubicBezier.eval_one, insideRightCurve] using h1
    · -- Symmetric bound using u = 1 - t, u0 = 1 - t0
      set u := 1 - t
      set u0 := 1 - t0
      have hu0 : 0 < u0 := by linarith [ht0.2]
      have hu_nonneg : 0 ≤ u := sub_nonneg.mpr ht.2
      have hu_le : u ≤ u0 := by linarith
      have h1x_eq : 1 - px = u * (u ^ 2 - 3 * u0 * u + 3 * u0 ^ 2) / insideS t0 := by
        dsimp only [px]; rw [insideRightCurve_eval_zero x0 r t hx0]
        change 1 - ((t - t0) ^ 3 + t0 ^ 3) / insideS t0 = _
        have hS_eq : insideS t0 = t0 ^ 3 + (1 - t0) ^ 3 := rfl
        have hS_ne' : t0 ^ 3 + (1 - t0) ^ 3 ≠ 0 := by rw [← hS_eq]; exact hSt.ne'
        have hu_def : u = 1 - t := rfl
        have hu0_def : u0 = 1 - t0 := rfl
        rw [hS_eq, hu_def, hu0_def]
        field_simp [hS_ne']; ring
      have hpy_abs : |py| = (3 * |r| / t0) * (1 - u) * u * (u0 - u) := by
        dsimp only [py]; rw [insideRightCurve_eval_one x0 r t hx0]
        change |3 * r / t0 * t * (1 - t) * (t - t0)| = _
        have h1 : t = 1 - u := by dsimp [u]; ring
        have h2 : 1 - t = u := rfl
        have h3 : t - t0 = u0 - u := by dsimp [u, u0]; ring
        rw [h2, h3, h1]
        have hpos1 : 0 ≤ 1 - u := by linarith [ht.1]
        have hpos2 : 0 ≤ u0 - u := sub_nonneg.mpr hu_le
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_pos ht0.1,
          abs_of_nonneg hpos1, abs_of_nonneg hu_nonneg, abs_of_nonneg hpos2]
      have h1x0_eq : 1 - x0 = u0 ^ 3 / insideS t0 := by
        have hx := insideT0_cube_div_S hx0
        change t0 ^ 3 / insideS t0 = x0 at hx
        have hS_eq : insideS t0 = t0 ^ 3 + u0 ^ 3 := rfl
        have hS_ne' : t0 ^ 3 + u0 ^ 3 ≠ 0 := by rw [← hS_eq]; exact hSt.ne'
        rw [← hx, hS_eq]; field_simp [hS_ne']; ring
      have hslope : |py| ≤ ((u0 ^ 2 / t0) * |r| / (1 - x0)) * (1 - px) := by
        rw [hpy_abs, h1x_eq, h1x0_eq]
        have hdiff : ((u0 ^ 2 / t0) * |r| / (u0 ^ 3 / insideS t0)) *
            (u * (u ^ 2 - 3 * u0 * u + 3 * u0 ^ 2) / insideS t0) -
            (3 * |r| / t0) * (1 - u) * u * (u0 - u) =
            (|r| * u / (t0 * u0)) * (u * (u * (1 - 3 * u0) + 3 * u0 ^ 2)) := by
          field_simp [hSt.ne', ht0p.ne', hu0.ne']; ring
        have hlin : 0 ≤ u * (1 - 3 * u0) + 3 * u0 ^ 2 := by
          have : u * (1 - 3 * u0) + 3 * u0 ^ 2 = (u0 - u) * (3 * u0) + u * 1 := by ring
          nlinarith [hu_nonneg, hu0, hu_le]
        have hnonneg : 0 ≤ (|r| * u / (t0 * u0)) * (u * (u * (1 - 3 * u0) + 3 * u0 ^ 2)) := by
          have ht0_pos : 0 < t0 := ht0.1
          positivity
        linarith
      have h1x_nonneg : 0 ≤ 1 - px := by
        have h1 := (insideRightCurve_x_strictMono hx0 r).monotone ht.2
        dsimp only at h1
        have : px ≤ 1 := by simpa [px, CubicBezier.eval_one, insideRightCurve] using h1
        linarith
      have hcoef : (u0 ^ 2 / t0) * |r| / (1 - x0) ≤ M * |r| / (1 - x0) := by
        have h1x0 : 0 < 1 - x0 := by linarith [hx0.2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_ge2 (abs_nonneg r)) h1x0.le
      exact hslope.trans (mul_le_mul_of_nonneg_right hcoef h1x_nonneg)

/-- Given a strictly convex quadrilateral `A E B F` with horizontal diagonal `B = (0, 0)`,
`A = (1, 0)` (so `E 1 < 0` and `F 1 > 0`), and `x₀ ∈ (0, 1)`, there exists `ε > 0` such that the
vertical diamond `(0, 0), (x₀, -ε), (1, 0), (x₀, ε)` lies inside `closedQuad (0,0) E (1,0) F`. -/
theorem exists_diamond_subset_stdQuad {E F : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad (mkPt 0 0) E (mkPt 1 0) F)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧
      closedQuad (mkPt 0 0) (mkPt x0 (-ε)) (mkPt 1 0) (mkPt x0 ε) ⊆
        closedQuad (mkPt 0 0) E (mkPt 1 0) F := by
  -- From strict convexity of (0,0)-E-(1,0)-F:
  -- Turn at (0,0) -> E -> (1,0): planarCross E ((1,0) - E) = -E 1 > 0 => E 1 < 0!
  -- Turn at (1,0) -> F -> (0,0): planarCross (F - (1,0)) (-F) = F 1 > 0 => F 1 > 0!
  have hE1 : E 1 < 0 := by
    have h1 := hQ.1
    rw [planarCross_def] at h1
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, sub_zero] at h1
    linarith
  have hF1 : 0 < F 1 := by
    have h3 := hQ.2.2.1
    rw [planarCross_def] at h3
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, zero_sub] at h3
    linarith
  have hconv := convex_convexHull ℝ
    ({mkPt 0 0, E, mkPt 1 0, F} : Set (EuclideanSpace ℝ (Fin 2)))
  have hB : mkPt 0 0 ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  have hE : E ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  have hA : mkPt 1 0 ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  have hF : F ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  -- For any point P = (p0, p1) with p1 != 0, find t in (0, 1) with x-coord x0 on segment to B or A
  -- Specifically, pick λ > 0 small enough so (x0, -ε) is a convex combination of B, A, E:
  --   (1 - λ - μ) (0,0) + μ (1,0) + λ E = (μ + λ E0, λ E1)!
  --   Need μ = x0 - λ E0 > 0 and 1 - λ - μ = 1 - x0 - λ (1 - E0) > 0!
  let δE := min x0 (1 - x0) / (2 * (|E 0| + |1 - E 0| + 1))
  let δF := min x0 (1 - x0) / (2 * (|F 0| + |1 - F 0| + 1))
  have hm : 0 < min x0 (1 - x0) := lt_min hx0.1 (by linarith [hx0.2])
  have hδE_pos : 0 < δE := div_pos hm (by positivity)
  have hδF_pos : 0 < δF := div_pos hm (by positivity)
  let ε := min (δE * (-E 1)) (δF * F 1)
  have hε_pos : 0 < ε := lt_min (mul_pos hδE_pos (by linarith)) (mul_pos hδF_pos hF1)
  refine ⟨ε, hε_pos, convexHull_min ?_ hconv⟩
  intro q hq
  simp only [mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hB
  · -- Show (x0, -ε) ∈ closedQuad (0,0) E (1,0) F
    let lam := ε / (-E 1)
    have hlam_pos : 0 < lam := div_pos hε_pos (by linarith)
    have hlam_le : lam ≤ δE := by
      dsimp only [lam]; rw [div_le_iff₀ (by linarith)]; exact min_le_left _ _
    have hdenE : 0 < 2 * (|E 0| + |1 - E 0| + 1) := by positivity
    have hlam_E0 : lam * |E 0| < x0 := by
      calc lam * |E 0| ≤ δE * |E 0| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ < min x0 (1 - x0) := by
          dsimp only [δE]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenE]
          nlinarith [abs_nonneg (E 0), abs_nonneg (1 - E 0)]
        _ ≤ x0 := min_le_left _ _
    have hlam_1E0 : lam * |1 - E 0| < 1 - x0 := by
      calc lam * |1 - E 0| ≤ δE * |1 - E 0| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ < min x0 (1 - x0) := by
          dsimp only [δE]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenE]
          nlinarith [abs_nonneg (E 0), abs_nonneg (1 - E 0)]
        _ ≤ 1 - x0 := min_le_right _ _
    let μ := x0 - lam * E 0
    let α := 1 - x0 - lam * (1 - E 0)
    have hμ0 : 0 < μ := by
      have : lam * E 0 ≤ lam * |E 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
      dsimp only [μ]; linarith
    have hα0 : 0 < α := by
      have : lam * (1 - E 0) ≤ lam * |1 - E 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
      dsimp only [α]; linarith
    have hsum : α + μ + lam = 1 := by dsimp only [α, μ]; ring
    have hαμ : 0 < α + μ := by linarith
    have hBA : (α / (α + μ)) • mkPt 0 0 + (μ / (α + μ)) • mkPt 1 0 ∈
        closedQuad (mkPt 0 0) E (mkPt 1 0) F :=
      hconv hB hA (div_nonneg hα0.le hαμ.le) (div_nonneg hμ0.le hαμ.le)
        (by field_simp [hαμ.ne'])
    have hmem := hconv hBA hE hαμ.le hlam_pos.le (by linarith)
    have heq_pt : mkPt x0 (-ε) = (α + μ) • ((α / (α + μ)) • mkPt 0 0 +
        (μ / (α + μ)) • mkPt 1 0) + lam • E := by
      apply mkPt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul]
        have hlin : (α + μ) * (α / (α + μ) * 0 + μ / (α + μ) * 1) + lam * E 0 =
            μ + lam * E 0 := by field_simp [hαμ.ne']; ring
        rw [hlin]; dsimp only [μ]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul]
        have hlin : (α + μ) * (α / (α + μ) * 0 + μ / (α + μ) * 0) + lam * E 1 =
            lam * E 1 := by ring
        rw [hlin]; dsimp only [lam]
        have hE1_ne : E 1 ≠ 0 := hE1.ne
        field_simp [hE1_ne]
    rw [heq_pt]; exact hmem
  · exact hA
  · -- Show (x0, ε) ∈ closedQuad (0,0) E (1,0) F
    let lam := ε / F 1
    have hlam_pos : 0 < lam := div_pos hε_pos hF1
    have hlam_le : lam ≤ δF := by
      dsimp only [lam]; rw [div_le_iff₀ hF1]; exact min_le_right _ _
    have hdenF : 0 < 2 * (|F 0| + |1 - F 0| + 1) := by positivity
    have hlam_F0 : lam * |F 0| < x0 := by
      calc lam * |F 0| ≤ δF * |F 0| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ < min x0 (1 - x0) := by
          dsimp only [δF]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenF]
          nlinarith [abs_nonneg (F 0), abs_nonneg (1 - F 0)]
        _ ≤ x0 := min_le_left _ _
    have hlam_1F0 : lam * |1 - F 0| < 1 - x0 := by
      calc lam * |1 - F 0| ≤ δF * |1 - F 0| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ < min x0 (1 - x0) := by
          dsimp only [δF]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenF]
          nlinarith [abs_nonneg (F 0), abs_nonneg (1 - F 0)]
        _ ≤ 1 - x0 := min_le_right _ _
    let μ := x0 - lam * F 0
    let α := 1 - x0 - lam * (1 - F 0)
    have hμ0 : 0 < μ := by
      have : lam * F 0 ≤ lam * |F 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
      dsimp only [μ]; linarith
    have hα0 : 0 < α := by
      have : lam * (1 - F 0) ≤ lam * |1 - F 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
      dsimp only [α]; linarith
    have hsum : α + μ + lam = 1 := by dsimp only [α, μ]; ring
    have hαμ : 0 < α + μ := by linarith
    have hBA : (α / (α + μ)) • mkPt 0 0 + (μ / (α + μ)) • mkPt 1 0 ∈
        closedQuad (mkPt 0 0) E (mkPt 1 0) F :=
      hconv hB hA (div_nonneg hα0.le hαμ.le) (div_nonneg hμ0.le hαμ.le)
        (by field_simp [hαμ.ne'])
    have hmem := hconv hBA hF hαμ.le hlam_pos.le (by linarith)
    have heq_pt : mkPt x0 ε = (α + μ) • ((α / (α + μ)) • mkPt 0 0 +
        (μ / (α + μ)) • mkPt 1 0) + lam • F := by
      apply mkPt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul]
        have hlin : (α + μ) * (α / (α + μ) * 0 + μ / (α + μ) * 1) + lam * F 0 =
            μ + lam * F 0 := by field_simp [hαμ.ne']; ring
        rw [hlin]; dsimp only [μ]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul]
        have hlin : (α + μ) * (α / (α + μ) * 0 + μ / (α + μ) * 0) + lam * F 1 =
            lam * F 1 := by ring
        rw [hlin]; dsimp only [lam]
        field_simp [hF1.ne']
    rw [heq_pt]; exact hmem

/-- **Lemma (`\label{lem:1-right}`, `main.tex` L495–503)**:
For `B = (0, 0)`, `A = (1, 0)`, `X = (x₀, 0)` with `x₀ ∈ (0, 1)`, any strictly convex
quadrilateral `B E A F` with diagonal `BA`, and either choice of opposite-quadrant sign
`s ∈ {1, -1}`, there exists a regular simple cubic Bézier curve from `B` to `A` passing through
`X` at right angle at `t₀ = (C₁ₓ - 2 D₁ₓ) / (-1 + 3 C₁ₓ - 3 D₁ₓ)`, contained in
`closedQuad B E A F`, and staying in the chosen pair of opposite quadrants
(`s * (x - x₀) * y ≥ 0`). -/
theorem bezier_right_angle_crossing {E F : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad (mkPt 0 0) E (mkPt 1 0) F)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ c : CubicBezier,
      c.p0 = mkPt 0 0 ∧ c.p3 = mkPt 1 0 ∧
      c.IsRegular ∧ c.IsSimple ∧
      insideT0 x0 = (c.p2 0 - 2 * c.p1 0) / (-1 + 3 * c.p2 0 - 3 * c.p1 0) ∧
      c.eval (insideT0 x0) = mkPt x0 0 ∧
      deriv c.eval (insideT0 x0) 0 = 0 ∧ deriv c.eval (insideT0 x0) 1 ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.eval t ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ s * (c.eval t 0 - x0) * c.eval t 1) := by
  obtain ⟨ε, hε, hdiam⟩ := exists_diamond_subset_stdQuad hQ hx0
  have ht0 := insideT0_mem_Ioo hx0
  have hD := insideD1x_pos ht0.1 ht0.2
  let M := max (x0 / insideD1x (insideT0 x0)) ((1 - insideT0 x0) ^ 2 / insideT0 x0)
  have hM : 0 < M := lt_of_lt_of_le (div_pos hx0.1 hD) (le_max_left _ _)
  let r := s * (ε / M)
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hr_ne : r ≠ 0 := mul_ne_zero hs_ne (div_pos hε hM).ne'
  have hr_abs : M * |r| = ε := by
    dsimp only [r]
    rw [abs_mul, abs_of_pos (div_pos hε hM)]
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs, one_mul, mul_div_cancel₀ _ hM.ne']
  refine ⟨insideRightCurve x0 r, rfl, rfl, insideRightCurve_isRegular hx0 hr_ne,
    insideRightCurve_isSimple hx0 r, insideT0_eq_control_ratio ht0.1 ht0.2,
    insideRightCurve_eval_t0 hx0 r, ?_, ?_, ?_, ?_⟩
  · rw [insideRightCurve_deriv_t0 hx0]; simp
  · rw [insideRightCurve_deriv_t0 hx0]; simp only [mkPt_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr_ne) (by linarith [ht0.2])
  · intro t ht
    have hmem := insideRightCurve_mem_bounding_diamond hx0 r ht
    dsimp only at hmem
    rw [hr_abs] at hmem
    exact hdiam hmem
  · intro t ht
    have hq := insideRightCurve_quadrant hx0 r ht
    have hfactor : s * ((insideRightCurve x0 r).eval t 0 - x0) * (insideRightCurve x0 r).eval t 1 =
        (M / ε) * (r * ((insideRightCurve x0 r).eval t 0 - x0) * (insideRightCurve x0 r).eval t 1)
        := by
      dsimp only [r]; field_simp [hM.ne', hε.ne']
    rw [hfactor]
    exact mul_nonneg (div_pos hM hε).le hq

end InsideRight

/-! ### 3. Zero-Slope Monotonic Straight-Line Curve (`\label{lem:1-zero}`) -/

section InsideZero

/-- The monotonic straight-line cubic Bézier curve `f₂` from `B = (0, 0)` to `A = (1, 0)` with
repeated control point `C₂ = D₂ = (x₀, 0)` (`main.tex` L551–552). -/
@[expose] noncomputable def insideZeroCurve (x0 : ℝ) : CubicBezier where
  p0 := mkPt 0 0
  p1 := mkPt x0 0
  p2 := mkPt x0 0
  p3 := mkPt 1 0

theorem insideZeroCurve_eval_zero (x0 t : ℝ) :
    (insideZeroCurve x0).eval t 0 = t ^ 3 + 3 * x0 * t * (1 - t) := by
  rw [CubicBezier.eval_coord_zero]
  simp only [insideZeroCurve, mkPt_zero]; ring

theorem insideZeroCurve_eval_one (x0 t : ℝ) :
    (insideZeroCurve x0).eval t 1 = 0 := by
  rw [CubicBezier.eval_coord_one]
  simp only [insideZeroCurve, mkPt_one]; ring

theorem insideZeroCurve_deriv_zero (x0 t : ℝ) :
    deriv (insideZeroCurve x0).eval t 0 = 3 * ((t - x0) ^ 2 + x0 * (1 - x0)) := by
  rw [CubicBezier.deriv_eval]
  simp only [CubicBezier.derivEval_eq, insideZeroCurve, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, mkPt_zero, smul_eq_mul]; ring

theorem insideZeroCurve_deriv_one (x0 t : ℝ) :
    deriv (insideZeroCurve x0).eval t 1 = 0 := by
  rw [CubicBezier.deriv_eval]
  simp only [CubicBezier.derivEval_eq, insideZeroCurve, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, mkPt_one, smul_eq_mul]; ring

theorem insideZeroCurve_eval_t0 {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    (insideZeroCurve x0).eval (insideT0 x0) = mkPt x0 0 := by
  have ht := insideT0_mem_Ioo hx0
  have hS := insideS_pos ht.1 ht.2
  have hx := insideT0_cube_div_S hx0
  apply mkPt_ext
  · rw [insideZeroCurve_eval_zero, mkPt_zero]
    have hS_eq : insideS (insideT0 x0) = 1 - 3 * insideT0 x0 * (1 - insideT0 x0) := by
      unfold insideS; ring
    have hcube : insideT0 x0 ^ 3 = x0 * insideS (insideT0 x0) := (div_eq_iff hS.ne').mp hx
    linear_combination hcube + x0 * hS_eq
  · exact insideZeroCurve_eval_one x0 _

theorem insideZeroCurve_x_strictMono {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    StrictMono (fun t ↦ (insideZeroCurve x0).eval t 0) := by
  intro t₁ t₂ hlt
  change (insideZeroCurve x0).eval t₁ 0 < (insideZeroCurve x0).eval t₂ 0
  rw [insideZeroCurve_eval_zero, insideZeroCurve_eval_zero]
  have hdiff : (t₂ ^ 3 + 3 * x0 * t₂ * (1 - t₂)) - (t₁ ^ 3 + 3 * x0 * t₁ * (1 - t₁)) =
      (t₂ - t₁) * ((1 / 2) * ((t₁ - x0) ^ 2 + (t₂ - x0) ^ 2 + (t₁ + t₂ - 2 * x0) ^ 2) +
        3 * x0 * (1 - x0)) := by ring
  have hpos : 0 < (1 / 2) * ((t₁ - x0) ^ 2 + (t₂ - x0) ^ 2 + (t₁ + t₂ - 2 * x0) ^ 2) +
      3 * x0 * (1 - x0) := by
    have h1 : 0 < x0 * (1 - x0) := mul_pos hx0.1 (by linarith [hx0.2])
    nlinarith [sq_nonneg (t₁ - x0), sq_nonneg (t₂ - x0), sq_nonneg (t₁ + t₂ - 2 * x0)]
  linarith [mul_pos (sub_pos.mpr hlt) hpos]

/-- **Lemma (`\label{lem:1-zero}`, `main.tex` L545–548)**:
For `B = (0, 0)`, `A = (1, 0)`, and `X = (x₀, 0)` with `x₀ ∈ (0, 1)`, there is a regular simple
cubic Bézier curve from `B` to `A` that reaches `X` at `t₀ = insideT0 x0` and monotonically
traces the straight line segment `BA`. -/
theorem bezier_zero_slope_crossing {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    ∃ c : CubicBezier,
      c.p0 = mkPt 0 0 ∧ c.p3 = mkPt 1 0 ∧
      c.IsRegular ∧ c.IsSimple ∧
      c.eval (insideT0 x0) = mkPt x0 0 ∧
      StrictMono (fun t ↦ c.eval t 0) ∧
      (∀ t : ℝ, c.eval t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.eval t 0 ∈ Icc (0 : ℝ) 1) := by
  refine ⟨insideZeroCurve x0, rfl, rfl, ?_, ?_, insideZeroCurve_eval_t0 hx0,
    insideZeroCurve_x_strictMono hx0, insideZeroCurve_eval_one x0, ?_⟩
  · intro t _ hzero
    have h0 := congrArg (fun p ↦ p 0) hzero
    rw [insideZeroCurve_deriv_zero] at h0
    simp only [PiLp.zero_apply] at h0
    have h1 : 0 < x0 * (1 - x0) := mul_pos hx0.1 (by linarith [hx0.2])
    nlinarith [sq_nonneg (t - x0)]
  · intro t₁ _ t₂ _ h
    exact (insideZeroCurve_x_strictMono hx0).injective (congrArg (fun p ↦ p 0) h)
  · intro t ht
    constructor
    · have := (insideZeroCurve_x_strictMono hx0).monotone ht.1
      simpa [CubicBezier.eval_zero, insideZeroCurve] using this
    · have := (insideZeroCurve_x_strictMono hx0).monotone ht.2
      simpa [CubicBezier.eval_one, insideZeroCurve] using this

end InsideZero

/-! ### 4. Counterexample to Literal "Any Pair of Opposite Quadrants" in `\label{lem:1-conv}` -/

section SlopeCounterexample

/-- **Counterexample to literal `\label{lem:1-conv}` (`main.tex` L575)**:
No differentiable curve `γ` passing through `(x₀, 0)` at `t₀ ∈ (0, 1)` with nonzero horizontal
velocity and positive slope `m = v₁ / v₀ > 0` can remain inside quadrants II and IV
(`(x - x₀) * y ≤ 0`) around `(x₀, 0)`. (For `m > 0`, only quadrants I and III are possible;
likewise for `m < 0`, only quadrants II and IV are possible.) -/
theorem not_exists_curve_pos_slope_quadrants_II_IV {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t0 x0 m : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (ht0 : t0 ∈ Ioo (0 : ℝ) 1) (hγt0 : γ t0 = mkPt x0 0)
    (hderiv : HasDerivAt γ v t0) (hv0 : v 0 ≠ 0) (hm : 0 < m) (hslope : v 1 / v 0 = m) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, (γ t 0 - x0) * γ t 1 ≤ 0 := by
  intro hall
  have hv1_eq : v 1 = m * v 0 := (div_eq_iff hv0).mp hslope
  have hv1 : v 1 ≠ 0 := by rw [hv1_eq]; exact mul_ne_zero hm.ne' hv0
  have hx : HasDerivAt (fun t ↦ γ t 0) (v 0) t0 :=
    (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t0 hderiv
  have hy : HasDerivAt (fun t ↦ γ t 1) (v 1) t0 :=
    (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t0 hderiv
  have hε : 0 < min (|v 0| / 2) (|v 1| / 2) :=
    lt_min (div_pos (abs_pos.mpr hv0) two_pos) (div_pos (abs_pos.mpr hv1) two_pos)
  set ε := min (|v 0| / 2) (|v 1| / 2)
  have hbx := Metric.eventually_nhds_iff.mp (hx.isLittleO.bound hε)
  have hby := Metric.eventually_nhds_iff.mp (hy.isLittleO.bound hε)
  rcases hbx with ⟨δx, hδx, hdx⟩
  rcases hby with ⟨δy, hδy, hdy⟩
  set δ := min (min δx δy / 2) ((1 - t0) / 2)
  have hδ : 0 < δ :=
    lt_min (div_pos (lt_min hδx hδy) two_pos) (div_pos (by linarith [ht0.2]) two_pos)
  set t := t0 + δ
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht0.1], by
    have : δ ≤ (1 - t0) / 2 := min_le_right _ _
    linarith [ht0.2]⟩
  have hdist_x : dist t t0 < δx := by
    rw [Real.dist_eq]; simp only [t, add_sub_cancel_left, abs_of_pos hδ]
    have : δ ≤ min δx δy / 2 := min_le_left _ _
    linarith [min_le_left δx δy]
  have hdist_y : dist t t0 < δy := by
    rw [Real.dist_eq]; simp only [t, add_sub_cancel_left, abs_of_pos hδ]
    have : δ ≤ min δx δy / 2 := min_le_left _ _
    linarith [min_le_right δx δy]
  have hbx_t := hdx hdist_x
  have hby_t := hdy hdist_y
  simp only [Real.norm_eq_abs, hγt0, mkPt_zero, mkPt_one, sub_zero, t, add_sub_cancel_left,
    abs_of_pos hδ, smul_eq_mul] at hbx_t hby_t
  have hε0 : ε ≤ |v 0| / 2 := min_le_left _ _
  have hε1 : ε ≤ |v 1| / 2 := min_le_right _ _
  have hle : (γ t 0 - x0) * γ t 1 ≤ 0 := hall t ht_Icc
  have hbx' := abs_le.mp hbx_t
  have hby' := abs_le.mp hby_t
  rcases lt_or_gt_of_ne hv0 with hneg | hpos
  · have hv1_neg : v 1 < 0 := by rw [hv1_eq]; nlinarith
    rw [abs_of_neg hneg] at hε0
    rw [abs_of_neg hv1_neg] at hε1
    have hx_neg : γ t 0 - x0 < 0 := by nlinarith
    have hy_neg : γ t 1 < 0 := by nlinarith
    nlinarith
  · have hv1_pos : 0 < v 1 := by rw [hv1_eq]; nlinarith
    rw [abs_of_pos hpos] at hε0
    rw [abs_of_pos hv1_pos] at hε1
    have hx_pos : 0 < γ t 0 - x0 := by nlinarith
    have hy_pos : 0 < γ t 1 := by nlinarith
    nlinarith

end SlopeCounterexample

/-! ### 5. Convex Combination for Prescribed Slope (`\label{lem:1-conv}` & `\label{insidecurve}`) -/

section InsideSlope

/-- **Lemma (`\label{lem:1-conv}`, repaired, `main.tex` L571–576)**:
For `B = (0, 0)`, `A = (1, 0)`, `X = (x₀, 0)` with `x₀ ∈ (0, 1)`, any real slope `m`, and any
strictly convex quadrilateral `B E A F` with diagonal `BA`, there exists a regular simple cubic
Bézier curve `c` from `B` to `A` such that:
1. `c(t₀) = X` with `t₀ = insideT0 x0`, `c'_x(t₀) > 0`, and `c'_y(t₀) / c'_x(t₀) = m`;
2. `c(t) ∈ closedQuad B E A F` for all `t ∈ [0, 1]`;
3. `c` stays in the matching pair of opposite quadrants around `X`:
   `(x - x₀) * y ≥ 0` if `m ≥ 0` and `(x - x₀) * y ≤ 0` if `m ≤ 0`;
4. If `m ≠ 0`, `c` intersects the horizontal line `y = 0` on `[0, 1]` only at `t ∈ {0, t₀, 1}`. -/
theorem bezier_slope_crossing {E F : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad (mkPt 0 0) E (mkPt 1 0) F)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (m : ℝ) :
    ∃ c : CubicBezier,
      c.p0 = mkPt 0 0 ∧ c.p3 = mkPt 1 0 ∧
      c.IsRegular ∧ c.IsSimple ∧
      c.eval (insideT0 x0) = mkPt x0 0 ∧
      0 < deriv c.eval (insideT0 x0) 0 ∧
      deriv c.eval (insideT0 x0) 1 / deriv c.eval (insideT0 x0) 0 = m ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.eval t ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F) ∧
      (0 ≤ m → ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (c.eval t 0 - x0) * c.eval t 1) ∧
      (m ≤ 0 → ∀ t ∈ Icc (0 : ℝ) 1, (c.eval t 0 - x0) * c.eval t 1 ≤ 0) ∧
      (m ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, c.eval t 1 = 0 → t = 0 ∨ t = insideT0 x0 ∨ t = 1) := by
  have ht0 := insideT0_mem_Ioo hx0
  have hconv := convex_convexHull ℝ
    ({mkPt 0 0, E, mkPt 1 0, F} : Set (EuclideanSpace ℝ (Fin 2)))
  have hB : mkPt 0 0 ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  have hA : mkPt 1 0 ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := subset_convexHull ℝ _ (by simp)
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨insideZeroCurve x0, rfl, rfl, ?_, ?_, insideZeroCurve_eval_t0 hx0, ?_, ?_, ?_,
      fun _ t _ ↦ by simp [insideZeroCurve_eval_one],
      fun _ t _ ↦ by simp [insideZeroCurve_eval_one], fun h ↦ absurd rfl h⟩
    · intro t _ hzero
      have h0 := congrArg (fun p ↦ p 0) hzero
      rw [insideZeroCurve_deriv_zero] at h0
      simp only [PiLp.zero_apply] at h0
      have h1 : 0 < x0 * (1 - x0) := mul_pos hx0.1 (by linarith [hx0.2])
      nlinarith [sq_nonneg (t - x0)]
    · intro t₁ _ t₂ _ h
      exact (insideZeroCurve_x_strictMono hx0).injective (congrArg (fun p ↦ p 0) h)
    · rw [insideZeroCurve_deriv_zero]
      have h1 : 0 < x0 * (1 - x0) := mul_pos hx0.1 (by linarith [hx0.2])
      nlinarith [sq_nonneg (insideT0 x0 - x0)]
    · rw [insideZeroCurve_deriv_one, zero_div]
    · intro t ht
      have hx0_le : 0 ≤ (insideZeroCurve x0).eval t 0 := by
        have h := (insideZeroCurve_x_strictMono hx0).monotone ht.1
        dsimp only at h
        simpa [CubicBezier.eval_zero, insideZeroCurve] using h
      have hx1_le : (insideZeroCurve x0).eval t 0 ≤ 1 := by
        have h := (insideZeroCurve_x_strictMono hx0).monotone ht.2
        dsimp only at h
        simpa [CubicBezier.eval_one, insideZeroCurve] using h
      have heq : (insideZeroCurve x0).eval t =
          (1 - (insideZeroCurve x0).eval t 0) • mkPt 0 0 +
            ((insideZeroCurve x0).eval t 0) • mkPt 1 0 := by
        apply mkPt_ext <;> simp [insideZeroCurve_eval_one]
      rw [heq]
      exact hconv hB hA (sub_nonneg.mpr hx1_le) hx0_le (by ring)
  · -- m ≠ 0: build convex combination k • insideRightCurve x0 r + (1 - k) • insideZeroCurve x0
    obtain ⟨ε, hε, hdiam⟩ := exists_diamond_subset_stdQuad hQ hx0
    have hD := insideD1x_pos ht0.1 ht0.2
    let M := max (x0 / insideD1x (insideT0 x0)) ((1 - insideT0 x0) ^ 2 / insideT0 x0)
    have hM : 0 < M := lt_of_lt_of_le (div_pos hx0.1 hD) (le_max_left _ _)
    let s : ℝ := if 0 < m then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    let r := s * (ε / M)
    have hr_abs : M * |r| = ε := by
      dsimp only [r]; rw [abs_mul, hs_abs, one_mul, abs_of_pos (div_pos hε hM),
        mul_div_cancel₀ _ hM.ne']
    let f1 := insideRightCurve x0 r
    let f2 := insideZeroCurve x0
    set d2x := deriv f2.eval (insideT0 x0) 0
    set d1y := deriv f1.eval (insideT0 x0) 1
    have hd2x_pos : 0 < d2x := by
      dsimp only [d2x, f2]; rw [insideZeroCurve_deriv_zero]
      have h1 : 0 < x0 * (1 - x0) := mul_pos hx0.1 (by linarith [hx0.2])
      nlinarith [sq_nonneg (insideT0 x0 - x0)]
    have hd1y_eq : d1y = 3 * r * (1 - insideT0 x0) := by
      dsimp only [d1y, f1]; rw [insideRightCurve_deriv_t0 hx0]; simp
    have hsm_pos : 0 < s * m := by
      dsimp only [s]
      split_ifs with hpos
      · linarith
      · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm0
        linarith
    have hmd1y_pos : 0 < m * d1y := by
      rw [hd1y_eq]
      have : m * (3 * r * (1 - insideT0 x0)) =
          (s * m) * (3 * (ε / M) * (1 - insideT0 x0)) := by dsimp only [r]; ring
      rw [this]
      exact mul_pos hsm_pos (mul_pos (mul_pos (by norm_num) (div_pos hε hM)) (by linarith [ht0.2]))
    -- Exact convex weight k = (m * d2x) / (m * d2x + d1y) ∈ (0, 1)
    let k := (m * d2x) / (m * d2x + d1y)
    have hden_ne : m * d2x + d1y ≠ 0 := by
      intro h0
      have : m * (m * d2x + d1y) = 0 := by rw [h0, mul_zero]
      have hpos : 0 < m ^ 2 * d2x + m * d1y := by
        nlinarith [sq_pos_of_ne_zero hm0, hd2x_pos, hmd1y_pos]
      linarith
    have hk_pos : 0 < k := by
      dsimp only [k]
      have heq : m * d2x / (m * d2x + d1y) = (m ^ 2 * d2x) / (m ^ 2 * d2x + m * d1y) := by
        field_simp [hm0, hden_ne]
      rw [heq]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hm0) hd2x_pos)
        (by nlinarith [sq_pos_of_ne_zero hm0, hd2x_pos, hmd1y_pos])
    have hk_lt1 : k < 1 := by
      dsimp only [k]
      have heq : 1 - m * d2x / (m * d2x + d1y) = (m * d1y) / (m ^ 2 * d2x + m * d1y) := by
        have hpos : 0 < m ^ 2 * d2x + m * d1y := by
          nlinarith [sq_pos_of_ne_zero hm0, hd2x_pos, hmd1y_pos]
        field_simp [hm0, hden_ne, hpos.ne']; ring
      have hpos : 0 < 1 - m * d2x / (m * d2x + d1y) := by
        rw [heq]
        exact div_pos hmd1y_pos (by nlinarith [sq_pos_of_ne_zero hm0, hd2x_pos, hmd1y_pos])
      linarith
    let f3 := CubicBezier.convexComb k f1 f2
    have hf3_p0 : f3.p0 = mkPt 0 0 := by
      simp only [f3, CubicBezier.convexComb_p0, f1, f2, insideRightCurve, insideZeroCurve]
      apply mkPt_ext <;> simp
    have hf3_p3 : f3.p3 = mkPt 1 0 := by
      simp only [f3, CubicBezier.convexComb_p3, f1, f2, insideRightCurve, insideZeroCurve]
      apply mkPt_ext <;> simp
    have hf3_deriv : ∀ t : ℝ, deriv f3.eval t =
        k • deriv f1.eval t + (1 - k) • deriv f2.eval t := fun t ↦ by
      rw [f3.deriv_eval, f1.deriv_eval, f2.deriv_eval]
      apply mkPt_ext <;>
        simp only [f3, CubicBezier.derivEval_eq, CubicBezier.convexComb_p0,
          CubicBezier.convexComb_p1, CubicBezier.convexComb_p2, CubicBezier.convexComb_p3,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hf3_x_mono : StrictMono (fun t ↦ f3.eval t 0) := by
      intro t₁ t₂ hlt
      change f3.eval t₁ 0 < f3.eval t₂ 0
      simp only [f3, CubicBezier.eval_convexComb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := insideRightCurve_x_strictMono hx0 r hlt
      have h2 := insideZeroCurve_x_strictMono hx0 hlt
      nlinarith
    have hf3_y : ∀ t : ℝ, f3.eval t 1 = k * f1.eval t 1 := fun t ↦ by
      simp only [f3, CubicBezier.eval_convexComb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        f2, insideZeroCurve_eval_one, mul_zero, add_zero]
    have hf3_d0_pos : ∀ t : ℝ, 0 < deriv f3.eval t 0 := fun t ↦ by
      rw [hf3_deriv t]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f1, f2,
        insideRightCurve_deriv_zero hx0, insideZeroCurve_deriv_zero]
      have hS := insideS_pos ht0.1 ht0.2
      have h1 : 0 ≤ 3 * (t - insideT0 x0) ^ 2 / insideS (insideT0 x0) := by positivity
      have h2 : 0 < 3 * ((t - x0) ^ 2 + x0 * (1 - x0)) := by
        have h1x : 0 < 1 - x0 := by linarith [hx0.2]
        have := mul_pos hx0.1 h1x
        nlinarith [sq_nonneg (t - x0)]
      nlinarith
    have hf3_t0 : f3.eval (insideT0 x0) = mkPt x0 0 := by
      simp only [f3, CubicBezier.eval_convexComb, f1, f2, insideRightCurve_eval_t0 hx0,
        insideZeroCurve_eval_t0 hx0]
      apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one,
        smul_eq_mul] <;> ring
    refine ⟨f3, hf3_p0, hf3_p3, ?_, ?_, hf3_t0, hf3_d0_pos (insideT0 x0), ?_, ?_, ?_, ?_, ?_⟩
    · intro t _ hzero
      have h0 := congrArg (fun p ↦ p 0) hzero
      simp only [PiLp.zero_apply] at h0
      linarith [hf3_d0_pos t]
    · intro t₁ _ t₂ _ h
      exact hf3_x_mono.injective (congrArg (fun p ↦ p 0) h)
    · rw [hf3_deriv (insideT0 x0)]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1x : deriv f1.eval (insideT0 x0) 0 = 0 := by
        dsimp only [f1]; rw [insideRightCurve_deriv_t0 hx0]; simp
      have h2y : deriv f2.eval (insideT0 x0) 1 = 0 := by
        dsimp only [f2]; exact insideZeroCurve_deriv_one x0 _
      rw [h1x, h2y]
      simp only [mul_zero, zero_add, add_zero]
      change k * d1y / ((1 - k) * d2x) = m
      have h1k : 1 - k = d1y / (m * d2x + d1y) := by
        dsimp only [k]; field_simp [hden_ne]; ring
      have hd1y_ne : d1y ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hmd1y_pos; exact lt_irrefl 0 hmd1y_pos
      rw [h1k]
      dsimp only [k]
      field_simp [hden_ne, hd2x_pos.ne', hd1y_ne]
    · intro t ht
      rw [CubicBezier.eval_convexComb]
      have h1_mem : f1.eval t ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := by
        have hmem := insideRightCurve_mem_bounding_diamond hx0 r ht
        dsimp only at hmem
        rw [hr_abs] at hmem
        exact hdiam hmem
      have h2_mem : f2.eval t ∈ closedQuad (mkPt 0 0) E (mkPt 1 0) F := by
        have h0 : 0 ≤ f2.eval t 0 := by
          have := (insideZeroCurve_x_strictMono hx0).monotone ht.1
          dsimp only at this
          simpa [CubicBezier.eval_zero, f2, insideZeroCurve] using this
        have h1 : f2.eval t 0 ≤ 1 := by
          have := (insideZeroCurve_x_strictMono hx0).monotone ht.2
          dsimp only at this
          simpa [CubicBezier.eval_one, f2, insideZeroCurve] using this
        have heq : f2.eval t = (1 - f2.eval t 0) • mkPt 0 0 + (f2.eval t 0) • mkPt 1 0 := by
          apply mkPt_ext <;> simp [f2, insideZeroCurve_eval_one]
        rw [heq]
        exact hconv hB hA (sub_nonneg.mpr h1) h0 (by ring)
      exact hconv h1_mem h2_mem hk_pos.le (by linarith) (by ring)
    · intro hm_ge t ht
      have hm_pos : 0 < m := lt_of_le_of_ne hm_ge (Ne.symm hm0)
      have hr_pos : 0 < r := by
        have hs1 : s = 1 := by dsimp only [s]; simp [hm_pos]
        dsimp only [r]; rw [hs1, one_mul]; exact div_pos hε hM
      rw [hf3_y t]
      by_cases htle : t ≤ insideT0 x0
      · have hx_le : f3.eval t 0 ≤ x0 := by
          have h := hf3_x_mono.monotone htle
          dsimp only at h
          rw [hf3_t0, mkPt_zero] at h; exact h
        have hy_le : f1.eval t 1 ≤ 0 := by
          dsimp only [f1]; rw [insideRightCurve_eval_one x0 r t hx0]
          have h1 : 0 ≤ 3 * r / insideT0 x0 * t * (1 - t) := by
            have ht_ge : 0 ≤ t := ht.1
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have ht0_p : 0 < insideT0 x0 := ht0.1
            positivity
          nlinarith
        have hky : k * f1.eval t 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hy_le
        nlinarith
      · push Not at htle
        have hx_ge : x0 ≤ f3.eval t 0 := by
          have h := hf3_x_mono.monotone htle.le
          dsimp only at h
          rw [hf3_t0, mkPt_zero] at h; exact h
        have hy_ge : 0 ≤ f1.eval t 1 := by
          dsimp only [f1]; rw [insideRightCurve_eval_one x0 r t hx0]
          have h1 : 0 ≤ 3 * r / insideT0 x0 * t * (1 - t) := by
            have ht_ge : 0 ≤ t := ht.1
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have ht0_p : 0 < insideT0 x0 := ht0.1
            positivity
          nlinarith
        have hky : 0 ≤ k * f1.eval t 1 := mul_nonneg hk_pos.le hy_ge
        nlinarith
    · intro hm_le t ht
      have hr_neg : r < 0 := by
        have hsm1 : s = -1 := by dsimp only [s]; simp [not_lt.mpr hm_le]
        dsimp only [r]; rw [hsm1, neg_one_mul]
        exact neg_lt_zero.mpr (div_pos hε hM)
      rw [hf3_y t]
      by_cases htle : t ≤ insideT0 x0
      · have hx_le : f3.eval t 0 ≤ x0 := by
          have h := hf3_x_mono.monotone htle
          dsimp only at h
          rw [hf3_t0, mkPt_zero] at h; exact h
        have hy_ge : 0 ≤ f1.eval t 1 := by
          dsimp only [f1]; rw [insideRightCurve_eval_one x0 r t hx0]
          have h1 : 3 * r / insideT0 x0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.1.le
          have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have h12 : 3 * r / insideT0 x0 * t * (1 - t) ≤ 0 := by
            rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg h1 h2
          nlinarith
        have hky : 0 ≤ k * f1.eval t 1 := mul_nonneg hk_pos.le hy_ge
        nlinarith
      · push Not at htle
        have hx_ge : x0 ≤ f3.eval t 0 := by
          have h := hf3_x_mono.monotone htle.le
          dsimp only at h
          rw [hf3_t0, mkPt_zero] at h; exact h
        have hy_le : f1.eval t 1 ≤ 0 := by
          dsimp only [f1]; rw [insideRightCurve_eval_one x0 r t hx0]
          have h1 : 3 * r / insideT0 x0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.1.le
          have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have h12 : 3 * r / insideT0 x0 * t * (1 - t) ≤ 0 := by
            rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg h1 h2
          nlinarith
        have hky : k * f1.eval t 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hy_le
        nlinarith
    · intro _ t _ hy0
      rw [hf3_y t] at hy0
      have hf1y : f1.eval t 1 = 0 := (mul_eq_zero.mp hy0).resolve_left hk_pos.ne'
      dsimp only [f1] at hf1y
      rw [insideRightCurve_eval_one x0 r t hx0] at hf1y
      have hr_ne : r ≠ 0 := by
        dsimp only [r]; exact mul_ne_zero (by dsimp [s]; split_ifs <;> norm_num) (div_pos hε hM).ne'
      have hc_ne : 3 * r / insideT0 x0 ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) hr_ne) ht0.1.ne'
      rcases mul_eq_zero.mp hf1y with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact Or.inl ((mul_eq_zero.mp h1a).resolve_left hc_ne)
        · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))

/-- **Theorem 3 (`\label{insidecurve}`, `main.tex` L414–421)**:
For any strictly convex quadrilateral `B E A F` with horizontal diagonal `BA` (`B 1 = A 1`,
`B 0 < A 0`), any interior point `X` on `openSegment ℝ B A`, and any real number `m`, there is a
regular simple cubic Bézier curve `c` with endpoints `B` and `A` contained in `closedQuad B E A F`
that passes through `X` with slope `m`, stays in a pair of opposite quadrants around `X`, and
(when `m ≠ 0`) meets the line `y = B 1` on `[0, 1]` only at `B`, `X`, and `A`. -/
theorem exists_inside_bezier_curve {B E A F X : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad B E A F) (hhoriz : B 1 = A 1) (hBA : B 0 < A 0)
    (hX : X ∈ openSegment ℝ B A) (m : ℝ) :
    ∃ c : CubicBezier,
      c.p0 = B ∧ c.p3 = A ∧
      c.IsRegular ∧ c.IsSimple ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.eval t ∈ closedQuad B E A F) ∧
      ∃ t₀ ∈ Ioo (0 : ℝ) 1,
        c.eval t₀ = X ∧
        0 < deriv c.eval t₀ 0 ∧
        deriv c.eval t₀ 1 / deriv c.eval t₀ 0 = m ∧
        ((∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (c.eval t 0 - X 0) * (c.eval t 1 - X 1)) ∨
          (∀ t ∈ Icc (0 : ℝ) 1, (c.eval t 0 - X 0) * (c.eval t 1 - X 1) ≤ 0)) ∧
        (m ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, c.eval t 1 = B 1 → t = 0 ∨ t = t₀ ∨ t = 1) := by
  set d := A 0 - B 0
  have hd : 0 < d := sub_pos.mpr hBA
  -- Similarity Φ(p) = B + d • p maps (0,0) ↦ B, (1,0) ↦ A
  let Φ := similarityAffine B d (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  have hΦ_apply : ∀ p, Φ p = B + d • p := fun _ ↦ rfl
  have hΦ0 : Φ (mkPt 0 0) = B := by apply mkPt_ext <;> simp [hΦ_apply]
  have hΦ1 : Φ (mkPt 1 0) = A := by
    apply mkPt_ext <;> simp [hΦ_apply, d, hhoriz]
  set E₀ := d⁻¹ • (E - B)
  set F₀ := d⁻¹ • (F - B)
  have hΦE : Φ E₀ = E := by
    simp only [hΦ_apply, E₀, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]; abel
  have hΦF : Φ F₀ = F := by
    simp only [hΦ_apply, F₀, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]; abel
  have hQ₀ : IsStrictConvexQuad (mkPt 0 0) E₀ (mkPt 1 0) F₀ := by
    have hcr : ∀ p q r : EuclideanSpace ℝ (Fin 2),
        planarCross (Φ q - Φ p) (Φ r - Φ q) = d ^ 2 * planarCross (q - p) (r - q) := by
      intro p q r
      have h1 : Φ q - Φ p = d • (q - p) := by simp only [hΦ_apply, smul_sub]; abel
      have h2 : Φ r - Φ q = d • (r - q) := by simp only [hΦ_apply, smul_sub]; abel
      rw [h1, h2, planarCross_smul_left, planarCross_smul_right]; ring
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hQ.1; rw [← hΦ0, ← hΦE, ← hΦ1, hcr] at this; nlinarith
    · have := hQ.2.1; rw [← hΦE, ← hΦ1, ← hΦF, hcr] at this; nlinarith
    · have := hQ.2.2.1; rw [← hΦ1, ← hΦF, ← hΦ0, hcr] at this; nlinarith
    · have := hQ.2.2.2; rw [← hΦF, ← hΦ0, ← hΦE, hcr] at this; nlinarith
  rcases hX with ⟨a, b, ha, hb, hab, hXeq⟩
  have hX0_mem : b ∈ Ioo (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hΦX : Φ (mkPt b 0) = X := by
    rw [← hXeq]
    apply mkPt_ext
    · simp only [hΦ_apply, PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul, d]
      linear_combination (B 0) * hab.symm
    · simp only [hΦ_apply, PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul, mul_zero,
        add_zero]
      rw [← hhoriz]; linear_combination (B 1) * hab.symm
  obtain ⟨c₀, hp0, hp3, hreg, hsimp, hev, hd0, hslope, hquad, hqpos, hqneg, honly⟩ :=
    bezier_slope_crossing hQ₀ hX0_mem m
  have hΦ_quad : Φ '' closedQuad (mkPt 0 0) E₀ (mkPt 1 0) F₀ = closedQuad B E A F := by
    rw [closedQuad_eq_convexHull, closedQuad_eq_convexHull, AffineMap.image_convexHull]
    simp [Set.image_insert_eq, Set.image_singleton, hΦ0, hΦE, hΦ1, hΦF]
  let c := c₀.mapAffine Φ
  refine ⟨c, by simp [c, hp0, hΦ0], by simp [c, hp3, hΦ1],
    hreg.mapSimilarity B hd.ne' _, hsimp.mapSimilarity B hd.ne' _, ?_,
    insideT0 b, insideT0_mem_Ioo hX0_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [CubicBezier.eval_mapAffine, ← hΦ_quad]
    exact ⟨_, hquad t ht, rfl⟩
  · rw [CubicBezier.eval_mapAffine, hev, hΦX]
  · rw [CubicBezier.deriv_mapSimilarity]
    simp only [LinearIsometryEquiv.coe_refl, id_eq, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos hd hd0
  · rw [CubicBezier.deriv_mapSimilarity]
    simp only [LinearIsometryEquiv.coe_refl, id_eq, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hd.ne', hslope]
  · have hcoord : ∀ t : ℝ,
        (c.eval t 0 - X 0) * (c.eval t 1 - X 1) =
          d ^ 2 * ((c₀.eval t 0 - b) * c₀.eval t 1) := fun t ↦ by
      rw [← hΦX, CubicBezier.eval_mapAffine]
      simp only [hΦ_apply, PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul]
      ring
    rcases le_total 0 m with hm | hm
    · left; intro t ht; rw [hcoord t]; exact mul_nonneg (sq_nonneg d) (hqpos hm t ht)
    · right; intro t ht; rw [hcoord t]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (hqneg hm t ht)
  · intro hm t ht hy
    rw [CubicBezier.eval_mapAffine, hΦ_apply] at hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy
    have hy0 : c₀.eval t 1 = 0 := by nlinarith
    exact honly hm t ht hy0

end InsideSlope

end Papers.arxiv_2410_12083
