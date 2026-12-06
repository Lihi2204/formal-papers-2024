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
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Right-Angle Crossing in a Triangle and Outside a Quadrilateral

Formalizes Section 2.1 (`\label{outside curve}`, Theorem 2) of `arXiv:2410.12083`:
for any non-degenerate triangle `A B C`, constructs a strictly convex trapezoid `A B E F`
contained in `closedTriangle A B C` together with a pair of regular simple cubic Bézier curves
with endpoints `{A, E}` and `{B, F}` that lie in `closedTriangle A B C`, stay outside
`closedQuad A B E F` on `(0, 1)`, and intersect at a unique interior point at a right angle.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

/-! ### 1. Standard Isosceles Triangle Construction -/

section StandardIsosceles

/-- Parameter `t₀ ∈ (0, 1/3)` where the two degree-elevated quadratic Bézier curves in the
standard isosceles triangle `(0, 0), (1, 0), (1/2, Cy)` cross at a right angle. -/
noncomputable def outsideT0 (Cy : ℝ) : ℝ :=
  (4 * Cy + 1 - Real.sqrt (4 * Cy ^ 2 + 8 * Cy + 1)) / (6 * Cy)

/-- Horizontal coordinate `E_x ∈ (1/2, 5/8)` of vertex `E = (E_x, Cy / 2)` in the standard
isosceles construction. -/
noncomputable def outsideEx (Cy : ℝ) : ℝ :=
  (1 / 2 - outsideT0 Cy * (1 - outsideT0 Cy)) / (1 - outsideT0 Cy) ^ 2

theorem outsideT0_pos {Cy : ℝ} (hCy : 0 < Cy) : 0 < outsideT0 Cy := by
  unfold outsideT0
  apply div_pos _ (by linarith)
  have hsq : 4 * Cy ^ 2 + 8 * Cy + 1 < (4 * Cy + 1) ^ 2 := by nlinarith
  have hlt : Real.sqrt (4 * Cy ^ 2 + 8 * Cy + 1) < 4 * Cy + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    exact hsq
  linarith

theorem outsideT0_lt_one_third {Cy : ℝ} (hCy : 0 < Cy) : outsideT0 Cy < 1 / 3 := by
  unfold outsideT0
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 6 * Cy) (by norm_num : (0 : ℝ) < 3)]
  have hsq : (2 * Cy + 1) ^ 2 < 4 * Cy ^ 2 + 8 * Cy + 1 := by nlinarith
  have hgt : 2 * Cy + 1 < Real.sqrt (4 * Cy ^ 2 + 8 * Cy + 1) := by
    rw [Real.lt_sqrt (by linarith)]
    exact hsq
  linarith

theorem outsideT0_quad_eq {Cy : ℝ} (hCy : 0 < Cy) :
    3 * Cy * outsideT0 Cy ^ 2 - (4 * Cy + 1) * outsideT0 Cy + Cy = 0 := by
  have hdisc : 0 ≤ 4 * Cy ^ 2 + 8 * Cy + 1 := by nlinarith
  have hsq : Real.sqrt (4 * Cy ^ 2 + 8 * Cy + 1) ^ 2 = 4 * Cy ^ 2 + 8 * Cy + 1 :=
    Real.sq_sqrt hdisc
  have hmul : (3 * Cy * outsideT0 Cy ^ 2 - (4 * Cy + 1) * outsideT0 Cy + Cy) * (12 * Cy) =
      Real.sqrt (4 * Cy ^ 2 + 8 * Cy + 1) ^ 2 - (4 * Cy ^ 2 + 8 * Cy + 1) := by
    unfold outsideT0
    field_simp [hCy.ne']
    ring
  rw [hsq, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (by positivity)

theorem outsideEx_eq_half_add {Cy : ℝ} (hCy : 0 < Cy) :
    outsideEx Cy = 1 / 2 + outsideT0 Cy ^ 2 / (2 * (1 - outsideT0 Cy) ^ 2) := by
  have ht1 : 1 - outsideT0 Cy ≠ 0 := by
    have := outsideT0_lt_one_third hCy; linarith
  unfold outsideEx
  field_simp [ht1]
  ring

theorem outsideEx_gt_half {Cy : ℝ} (hCy : 0 < Cy) : 1 / 2 < outsideEx Cy := by
  rw [outsideEx_eq_half_add hCy]
  have ht0 := outsideT0_pos hCy
  have ht1 : 0 < 1 - outsideT0 Cy := by have := outsideT0_lt_one_third hCy; linarith
  have hpos : 0 < outsideT0 Cy ^ 2 / (2 * (1 - outsideT0 Cy) ^ 2) := by positivity
  linarith

theorem outsideEx_lt_five_eighths {Cy : ℝ} (hCy : 0 < Cy) : outsideEx Cy < 5 / 8 := by
  rw [outsideEx_eq_half_add hCy]
  have ht0 := outsideT0_pos hCy
  have ht3 := outsideT0_lt_one_third hCy
  have h1 : 0 < 1 - outsideT0 Cy := by linarith
  have h2 : 2 * outsideT0 Cy < 1 - outsideT0 Cy := by linarith
  have hsq : 4 * outsideT0 Cy ^ 2 < (1 - outsideT0 Cy) ^ 2 := by nlinarith
  have hdiv : outsideT0 Cy ^ 2 / (2 * (1 - outsideT0 Cy) ^ 2) < 1 / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    linarith
  linarith

/-- Closed-form radical expression for `outsideEx Cy` (fixing the `+`/`-` sign typo in the proof
of `main.tex` line 377). -/
theorem outsideEx_closed_form {Cy : ℝ} (hCy : 0 < Cy) :
    outsideEx Cy =
      (4 * Cy ^ 2 + 6 * Cy + 3 -
        Real.sqrt (16 * Cy ^ 4 + 48 * Cy ^ 3 + 40 * Cy ^ 2 + 12 * Cy + 1)) / 4 := by
  set t := outsideT0 Cy
  set E := outsideEx Cy
  have hq := outsideT0_quad_eq hCy
  have ht1 : 1 - t ≠ 0 := by have := outsideT0_lt_one_third hCy; linarith
  have hE1 : E * (1 - t) ^ 2 = 1 / 2 - t * (1 - t) := by
    have ht_eq : outsideT0 Cy = t := rfl
    dsimp only [E]; unfold outsideEx; rw [ht_eq]; field_simp [ht1]
  have hE_quad : 4 * E ^ 2 - 2 * (4 * Cy ^ 2 + 6 * Cy + 3) * E +
      (5 * Cy ^ 2 + 6 * Cy + 2) = 0 := by
    have h1 : 2 * E * (1 - t) ^ 2 = 1 - 2 * t + 2 * t ^ 2 := by linarith
    have hElim : (4 * E ^ 2 - 2 * (4 * Cy ^ 2 + 6 * Cy + 3) * E + (5 * Cy ^ 2 + 6 * Cy + 2)) *
        (1 - t) ^ 4 =
        (1 - 2 * t + 2 * t ^ 2) ^ 2 -
          (4 * Cy ^ 2 + 6 * Cy + 3) * (1 - 2 * t + 2 * t ^ 2) * (1 - t) ^ 2 +
          (5 * Cy ^ 2 + 6 * Cy + 2) * (1 - t) ^ 4 := by
      linear_combination (2 * E * (1 - t) ^ 2 + (1 - 2 * t + 2 * t ^ 2) -
        (4 * Cy ^ 2 + 6 * Cy + 3) * (1 - t) ^ 2) * h1
    have hpoly : (1 - 2 * t + 2 * t ^ 2) ^ 2 -
        (4 * Cy ^ 2 + 6 * Cy + 3) * (1 - 2 * t + 2 * t ^ 2) * (1 - t) ^ 2 +
        (5 * Cy ^ 2 + 6 * Cy + 2) * (1 - t) ^ 4 =
        (3 * Cy * t ^ 2 - (4 * Cy + 1) * t + Cy) * (-(Cy + 2) * t ^ 2 + t + Cy) := by ring
    have hpow : (1 - t) ^ 4 ≠ 0 := pow_ne_zero 4 ht1
    rw [hq, zero_mul] at hpoly
    rw [hpoly] at hElim
    exact (mul_eq_zero.mp hElim).resolve_right hpow
  have hsq : (4 * E - (4 * Cy ^ 2 + 6 * Cy + 3)) ^ 2 =
      16 * Cy ^ 4 + 48 * Cy ^ 3 + 40 * Cy ^ 2 + 12 * Cy + 1 := by
    linear_combination 4 * hE_quad
  have hneg : 4 * E - (4 * Cy ^ 2 + 6 * Cy + 3) ≤ 0 := by
    have hlt := outsideEx_lt_five_eighths hCy
    nlinarith
  have hrt : Real.sqrt (16 * Cy ^ 4 + 48 * Cy ^ 3 + 40 * Cy ^ 2 + 12 * Cy + 1) =
      -(4 * E - (4 * Cy ^ 2 + 6 * Cy + 3)) := by
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
  linarith

/-- Standard curve `g₁` from `E = (E_x, Cy / 2)` to `A = (0, 0)` with control point
`C = (1/2, Cy)`. -/
@[expose] noncomputable def stdOutsideCurve1 (Cy : ℝ) : CubicBezier :=
  CubicBezier.ofQuadratic (mkPt (outsideEx Cy) (Cy / 2)) (mkPt (1 / 2) Cy) (mkPt 0 0)

/-- Standard curve `g₂` from `F = (1 - E_x, Cy / 2)` to `B = (1, 0)` with control point
`C = (1/2, Cy)`. -/
@[expose] noncomputable def stdOutsideCurve2 (Cy : ℝ) : CubicBezier :=
  CubicBezier.ofQuadratic (mkPt (1 - outsideEx Cy) (Cy / 2)) (mkPt (1 / 2) Cy) (mkPt 1 0)

theorem stdOutsideCurve1_eval_zero (Cy t : ℝ) :
    (stdOutsideCurve1 Cy).eval t 0 = (1 - t) ^ 2 * outsideEx Cy + (1 - t) * t := by
  simp only [stdOutsideCurve1, CubicBezier.eval_ofQuadratic, PiLp.add_apply, PiLp.smul_apply,
    mkPt_zero, smul_eq_mul]
  ring

theorem stdOutsideCurve1_eval_one (Cy t : ℝ) :
    (stdOutsideCurve1 Cy).eval t 1 = Cy / 2 * (1 - t) * (3 * t + 1) := by
  simp only [stdOutsideCurve1, CubicBezier.eval_ofQuadratic, PiLp.add_apply, PiLp.smul_apply,
    mkPt_one, smul_eq_mul]
  ring

theorem stdOutsideCurve2_eval_zero (Cy t : ℝ) :
    (stdOutsideCurve2 Cy).eval t 0 = 1 - (stdOutsideCurve1 Cy).eval t 0 := by
  rw [stdOutsideCurve1_eval_zero]
  simp only [stdOutsideCurve2, CubicBezier.eval_ofQuadratic, PiLp.add_apply, PiLp.smul_apply,
    mkPt_zero, smul_eq_mul]
  ring

theorem stdOutsideCurve2_eval_one (Cy t : ℝ) :
    (stdOutsideCurve2 Cy).eval t 1 = (stdOutsideCurve1 Cy).eval t 1 := by
  rw [stdOutsideCurve1_eval_one]
  simp only [stdOutsideCurve2, CubicBezier.eval_ofQuadratic, PiLp.add_apply, PiLp.smul_apply,
    mkPt_one, smul_eq_mul]
  ring

theorem stdOutsideCurve1_deriv_zero (Cy t : ℝ) :
    deriv (stdOutsideCurve1 Cy).eval t 0 = (1 - 2 * outsideEx Cy) * (1 - t) - t := by
  rw [CubicBezier.deriv_eval]
  simp only [stdOutsideCurve1, CubicBezier.derivEval_eq, CubicBezier.ofQuadratic_p0,
    CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul]
  ring

theorem stdOutsideCurve1_deriv_one (Cy t : ℝ) :
    deriv (stdOutsideCurve1 Cy).eval t 1 = Cy * (1 - 3 * t) := by
  rw [CubicBezier.deriv_eval]
  simp only [stdOutsideCurve1, CubicBezier.derivEval_eq, CubicBezier.ofQuadratic_p0,
    CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul]
  ring

theorem stdOutsideCurve2_deriv_zero (Cy t : ℝ) :
    deriv (stdOutsideCurve2 Cy).eval t 0 = -deriv (stdOutsideCurve1 Cy).eval t 0 := by
  rw [stdOutsideCurve1_deriv_zero, CubicBezier.deriv_eval]
  simp only [stdOutsideCurve2, CubicBezier.derivEval_eq, CubicBezier.ofQuadratic_p0,
    CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul]
  ring

theorem stdOutsideCurve2_deriv_one (Cy t : ℝ) :
    deriv (stdOutsideCurve2 Cy).eval t 1 = deriv (stdOutsideCurve1 Cy).eval t 1 := by
  rw [stdOutsideCurve1_deriv_one, CubicBezier.deriv_eval]
  simp only [stdOutsideCurve2, CubicBezier.derivEval_eq, CubicBezier.ofQuadratic_p0,
    CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul]
  ring

theorem stdOutsideCurve1_x_strictAnti {Cy : ℝ} (hCy : 0 < Cy) :
    StrictAntiOn (fun t ↦ (stdOutsideCurve1 Cy).eval t 0) (Icc 0 1) := by
  have hEx := outsideEx_gt_half hCy
  intro t₁ ht₁ t₂ ht₂ hlt
  change (stdOutsideCurve1 Cy).eval t₂ 0 < (stdOutsideCurve1 Cy).eval t₁ 0
  rw [stdOutsideCurve1_eval_zero, stdOutsideCurve1_eval_zero]
  have hdiff : ((1 - t₁) ^ 2 * outsideEx Cy + (1 - t₁) * t₁) -
      ((1 - t₂) ^ 2 * outsideEx Cy + (1 - t₂) * t₂) =
      (t₂ - t₁) * ((2 * outsideEx Cy - 1) * (1 - t₁) + (2 * outsideEx Cy - 1) * (1 - t₂) +
        (t₁ + t₂)) / 2 := by ring
  have hpos : 0 < (2 * outsideEx Cy - 1) * (1 - t₁) + (2 * outsideEx Cy - 1) * (1 - t₂) +
      (t₁ + t₂) := by
    have h1 : 0 < 2 * outsideEx Cy - 1 := by linarith
    have h2 : 0 ≤ 1 - t₂ := by linarith [ht₂.2]
    have h3 : 0 < 1 - t₁ := by linarith [ht₂.2]
    have h4 : 0 ≤ t₁ + t₂ := by linarith [ht₁.1, ht₂.1]
    nlinarith
  have : 0 < (t₂ - t₁) * ((2 * outsideEx Cy - 1) * (1 - t₁) + (2 * outsideEx Cy - 1) * (1 - t₂) +
      (t₁ + t₂)) / 2 := by nlinarith
  linarith

theorem stdOutsideCurve1_isSimple {Cy : ℝ} (hCy : 0 < Cy) :
    (stdOutsideCurve1 Cy).IsSimple := by
  intro t₁ ht₁ t₂ ht₂ h
  exact (stdOutsideCurve1_x_strictAnti hCy).injOn ht₁ ht₂ (congrArg (fun p ↦ p 0) h)

theorem stdOutsideCurve2_isSimple {Cy : ℝ} (hCy : 0 < Cy) :
    (stdOutsideCurve2 Cy).IsSimple := by
  intro t₁ ht₁ t₂ ht₂ h
  have hx := congrArg (fun p ↦ p 0) h
  rw [stdOutsideCurve2_eval_zero, stdOutsideCurve2_eval_zero] at hx
  exact (stdOutsideCurve1_x_strictAnti hCy).injOn ht₁ ht₂ (by linarith)

theorem stdOutsideCurve1_isRegular {Cy : ℝ} (hCy : 0 < Cy) :
    (stdOutsideCurve1 Cy).IsRegular := by
  intro t ht hzero
  have h0 := congrArg (fun p ↦ p 0) hzero
  rw [stdOutsideCurve1_deriv_zero] at h0
  simp only [PiLp.zero_apply] at h0
  have hEx := outsideEx_gt_half hCy
  have hlt : (1 - 2 * outsideEx Cy) * (1 - t) - t < 0 := by
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2]
  linarith

theorem stdOutsideCurve2_isRegular {Cy : ℝ} (hCy : 0 < Cy) :
    (stdOutsideCurve2 Cy).IsRegular := by
  intro t ht hzero
  have h0 := congrArg (fun p ↦ p 0) hzero
  rw [stdOutsideCurve2_deriv_zero] at h0
  simp only [PiLp.zero_apply, neg_eq_zero] at h0
  have hEx := outsideEx_gt_half hCy
  rw [stdOutsideCurve1_deriv_zero] at h0
  have hlt : (1 - 2 * outsideEx Cy) * (1 - t) - t < 0 := by
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2]
  linarith

theorem stdOutsideCurve_crossAtRightAngle {Cy : ℝ} (hCy : 0 < Cy) :
    CubicBezier.CrossAtRightAngle (stdOutsideCurve1 Cy) (stdOutsideCurve2 Cy)
      (outsideT0 Cy) (outsideT0 Cy) := by
  set t := outsideT0 Cy
  have ht0 := outsideT0_pos hCy
  have ht3 := outsideT0_lt_one_third hCy
  have ht1 : 1 - t ≠ 0 := by linarith
  have hq := outsideT0_quad_eq hCy
  have hx_half : (stdOutsideCurve1 Cy).eval t 0 = 1 / 2 := by
    have ht_eq : outsideT0 Cy = t := rfl
    rw [stdOutsideCurve1_eval_zero]
    unfold outsideEx; rw [ht_eq]
    field_simp [ht1]
    ring
  have hmeet : (stdOutsideCurve1 Cy).eval t = (stdOutsideCurve2 Cy).eval t := by
    apply mkPt_ext
    · rw [stdOutsideCurve2_eval_zero, hx_half]; norm_num
    · rw [stdOutsideCurve2_eval_one]
  have hd_sum :
      deriv (stdOutsideCurve1 Cy).eval t 0 + deriv (stdOutsideCurve1 Cy).eval t 1 = 0 := by
    rw [stdOutsideCurve1_deriv_zero, stdOutsideCurve1_deriv_one]
    have hEx : outsideEx Cy * (1 - t) ^ 2 = 1 / 2 - t * (1 - t) := by
      have ht_eq : outsideT0 Cy = t := rfl
      unfold outsideEx; rw [ht_eq]; field_simp [ht1]
    have hmul : ((1 - 2 * outsideEx Cy) * (1 - t) - t + Cy * (1 - 3 * t)) * (1 - t) = 0 := by
      linear_combination -2 * hEx + hq
    exact (mul_eq_zero.mp hmul).resolve_right ht1
  refine ⟨hmeet, stdOutsideCurve1_isRegular hCy t ⟨ht0.le, by linarith⟩,
    stdOutsideCurve2_isRegular hCy t ⟨ht0.le, by linarith⟩, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, stdOutsideCurve2_deriv_zero, stdOutsideCurve2_deriv_one]
  linear_combination (deriv (stdOutsideCurve1 Cy).eval t 1 -
    deriv (stdOutsideCurve1 Cy).eval t 0) * hd_sum

theorem stdOutsideCurve_unique_inter {Cy : ℝ} (hCy : 0 < Cy) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (h : (stdOutsideCurve1 Cy).eval t₁ = (stdOutsideCurve2 Cy).eval t₂) :
    t₁ = outsideT0 Cy ∧ t₂ = outsideT0 Cy := by
  have hx := congrArg (fun p ↦ p 0) h
  have hy := congrArg (fun p ↦ p 1) h
  rw [stdOutsideCurve2_eval_zero] at hx
  rw [stdOutsideCurve2_eval_one, stdOutsideCurve1_eval_one, stdOutsideCurve1_eval_one] at hy
  have hy_fac : (Cy / 2) * (t₁ - t₂) * (2 - 3 * (t₁ + t₂)) = 0 := by linarith
  have hcases : t₁ = t₂ ∨ t₁ + t₂ = 2 / 3 := by
    rcases mul_eq_zero.mp hy_fac with h1 | h2
    · rcases mul_eq_zero.mp h1 with hCy0 | hdiff
      · linarith
      · left; linarith
    · right; linarith
  rcases hcases with rfl | hsum
  · have hx_eq : (stdOutsideCurve1 Cy).eval t₁ 0 = (stdOutsideCurve1 Cy).eval (outsideT0 Cy) 0 := by
      have ht1' : 1 - outsideT0 Cy ≠ 0 := by have := outsideT0_lt_one_third hCy; linarith
      have hhalf : (stdOutsideCurve1 Cy).eval (outsideT0 Cy) 0 = 1 / 2 := by
        rw [stdOutsideCurve1_eval_zero]; unfold outsideEx; field_simp [ht1']; ring
      linarith
    have ht0_mem : outsideT0 Cy ∈ Icc (0 : ℝ) 1 :=
      ⟨(outsideT0_pos hCy).le, by linarith [outsideT0_lt_one_third hCy]⟩
    have heq := (stdOutsideCurve1_x_strictAnti hCy).injOn ht₁ ht0_mem hx_eq
    exact ⟨heq, heq⟩
  · exfalso
    rw [stdOutsideCurve1_eval_zero, stdOutsideCurve1_eval_zero] at hx
    have hEx := outsideEx_lt_five_eighths hCy
    have hsubst : ((1 - t₁) ^ 2 * outsideEx Cy + (1 - t₁) * t₁) +
        ((1 - t₂) ^ 2 * outsideEx Cy + (1 - t₂) * t₂) =
        (8 / 9 * outsideEx Cy + 4 / 9) + 2 * (outsideEx Cy - 1) * (t₁ - 1 / 3) ^ 2 := by
      have ht₂_eq : t₂ = 2 / 3 - t₁ := by linarith
      rw [ht₂_eq]; ring
    have hsq_nonpos : 2 * (outsideEx Cy - 1) * (t₁ - 1 / 3) ^ 2 ≤ 0 := by
      have : 0 ≤ (t₁ - 1 / 3) ^ 2 := sq_nonneg _
      nlinarith
    linarith

private lemma mem_stdClosedTriangle_iff_of_pos {Cy : ℝ} (hCy : 0 < Cy)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) ↔
      0 ≤ p 1 ∧ p 1 ≤ 2 * Cy * p 0 ∧ p 1 ≤ 2 * Cy * (1 - p 0) := by
  constructor
  · intro hp
    have hsub : closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) ⊆
        {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1 ∧ q 1 ≤ 2 * Cy * q 0 ∧ q 1 ≤ 2 * Cy * (1 - q 0)}
        := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [mem_ofPred_eq, mkPt_zero, mkPt_one] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, ?_⟩
        have : 1 - (a * x 0 + b * y 0) = a * (1 - x 0) + b * (1 - y 0) := by
          linear_combination -hab
        rw [this]; nlinarith
    exact hsub hp
  · rintro ⟨hy0, hyl, hyr⟩
    let γ := p 1 / Cy
    let β := p 0 - p 1 / (2 * Cy)
    let α := 1 - p 0 - p 1 / (2 * Cy)
    have hγ0 : 0 ≤ γ := div_nonneg hy0 hCy.le
    have hβ0 : 0 ≤ β := by
      dsimp only [β]
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    have hsum : α + β + γ = 1 := by
      dsimp only [α, β, γ]; field_simp [hCy.ne']; ring
    have hp_eq : p = α • mkPt 0 0 + β • mkPt 1 0 + γ • mkPt (1 / 2) Cy := by
      apply mkPt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul, α, β, γ]
        field_simp [hCy.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul, α, β, γ]
        field_simp [hCy.ne']; ring
    rw [hp_eq]
    have hconv := convex_convexHull ℝ
      ({mkPt 0 0, mkPt 1 0, mkPt (1 / 2) Cy} : Set (EuclideanSpace ℝ (Fin 2)))
    have hA : mkPt 0 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
      subset_convexHull ℝ _ (by simp)
    have hB : mkPt 1 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
      subset_convexHull ℝ _ (by simp)
    have hC : mkPt (1 / 2) Cy ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
      subset_convexHull ℝ _ (by simp)
    by_cases hαβ : α + β = 0
    · have hα_eq : α = 0 := by linarith
      have hβ_eq : β = 0 := by linarith
      have hγ_eq : γ = 1 := by linarith
      simpa [hα_eq, hβ_eq, hγ_eq] using hC
    · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
      have hAB : (α / (α + β)) • mkPt 0 0 + (β / (α + β)) • mkPt 1 0 ∈
          closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
        hconv hA hB (div_nonneg hα0 hpos.le) (div_nonneg hβ0 hpos.le)
          (by field_simp [hpos.ne'])
      have htot := hconv hAB hC hpos.le hγ0 (by linarith)
      have heq_pt : α • mkPt 0 0 + β • mkPt 1 0 + γ • mkPt (1 / 2) Cy =
          (α + β) • ((α / (α + β)) • mkPt 0 0 + (β / (α + β)) • mkPt 1 0) +
            γ • mkPt (1 / 2) Cy := by
        apply mkPt_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          field_simp [hpos.ne']
      rw [heq_pt]
      exact htot

theorem stdOutsideQuad_isStrictConvex {Cy : ℝ} (hCy : 0 < Cy) :
    IsStrictConvexQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
      (mkPt (1 - outsideEx Cy) (Cy / 2)) := by
  have h1 := outsideEx_gt_half hCy
  have h2 := outsideEx_lt_five_eighths hCy
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mkPt_sub, planarCross_mkPt] <;> nlinarith

theorem stdOutsideQuad_subset_triangle {Cy : ℝ} (hCy : 0 < Cy) :
    closedQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
      (mkPt (1 - outsideEx Cy) (Cy / 2)) ⊆
      closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
  have h1 := outsideEx_gt_half hCy
  have h2 := outsideEx_lt_five_eighths hCy
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro q hq
  simp only [mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · rw [mem_stdClosedTriangle_iff_of_pos hCy]
    simp only [mkPt_zero, mkPt_one]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · rw [mem_stdClosedTriangle_iff_of_pos hCy]
    simp only [mkPt_zero, mkPt_one]; exact ⟨by linarith, by nlinarith, by nlinarith⟩

theorem stdOutsideCurve1_mem_triangle {Cy : ℝ} (hCy : 0 < Cy) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stdOutsideCurve1 Cy).eval t ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
  have h1 := outsideEx_gt_half hCy
  have h2 := outsideEx_lt_five_eighths hCy
  have hE : mkPt (outsideEx Cy) (Cy / 2) ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy)
      := by
    rw [mem_stdClosedTriangle_iff_of_pos hCy]
    simp only [mkPt_zero, mkPt_one]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  have hC : mkPt (1 / 2) Cy ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
    subset_convexHull ℝ _ (by simp)
  have hA : mkPt 0 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ
    ({mkPt 0 0, mkPt 1 0, mkPt (1 / 2) Cy} : Set (EuclideanSpace ℝ (Fin 2)))
  have hsub : convexHull ℝ ({(stdOutsideCurve1 Cy).p0, (stdOutsideCurve1 Cy).p1,
      (stdOutsideCurve1 Cy).p2, (stdOutsideCurve1 Cy).p3} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
    refine convexHull_min ?_ hconv
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff, stdOutsideCurve1, CubicBezier.ofQuadratic_p0,
      CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hE
    · exact hconv hE hC (by norm_num) (by norm_num) (by norm_num)
    · exact hconv hC hA (by norm_num) (by norm_num) (by norm_num)
    · exact hA
  exact hsub ((stdOutsideCurve1 Cy).eval_mem_convexHull ht)

theorem stdOutsideCurve2_mem_triangle {Cy : ℝ} (hCy : 0 < Cy) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stdOutsideCurve2 Cy).eval t ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
  have h1 := outsideEx_gt_half hCy
  have h2 := outsideEx_lt_five_eighths hCy
  have hF : mkPt (1 - outsideEx Cy) (Cy / 2) ∈
      closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
    rw [mem_stdClosedTriangle_iff_of_pos hCy]
    simp only [mkPt_zero, mkPt_one]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  have hC : mkPt (1 / 2) Cy ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
    subset_convexHull ℝ _ (by simp)
  have hB : mkPt 1 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ
    ({mkPt 0 0, mkPt 1 0, mkPt (1 / 2) Cy} : Set (EuclideanSpace ℝ (Fin 2)))
  have hsub : convexHull ℝ ({(stdOutsideCurve2 Cy).p0, (stdOutsideCurve2 Cy).p1,
      (stdOutsideCurve2 Cy).p2, (stdOutsideCurve2 Cy).p3} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) := by
    refine convexHull_min ?_ hconv
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff, stdOutsideCurve2, CubicBezier.ofQuadratic_p0,
      CubicBezier.ofQuadratic_p1, CubicBezier.ofQuadratic_p2, CubicBezier.ofQuadratic_p3] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hF
    · exact hconv hF hC (by norm_num) (by norm_num) (by norm_num)
    · exact hconv hC hB (by norm_num) (by norm_num) (by norm_num)
    · exact hB
  exact hsub ((stdOutsideCurve2 Cy).eval_mem_convexHull ht)

private lemma mem_stdClosedQuad_bounds {Cy : ℝ} (hCy : 0 < Cy) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closedQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
      (mkPt (1 - outsideEx Cy) (Cy / 2))) :
    p 1 ≤ Cy / 2 ∧ (1 - outsideEx Cy) * p 1 ≤ (Cy / 2) * p 0 ∧
      (1 - outsideEx Cy) * p 1 ≤ (Cy / 2) * (1 - p 0) := by
  have h1 := outsideEx_gt_half hCy
  have h2 := outsideEx_lt_five_eighths hCy
  have hsub : closedQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
      (mkPt (1 - outsideEx Cy) (Cy / 2)) ⊆
      {q : EuclideanSpace ℝ (Fin 2) |
        q 1 ≤ Cy / 2 ∧ (1 - outsideEx Cy) * q 1 ≤ (Cy / 2) * q 0 ∧
          (1 - outsideEx Cy) * q 1 ≤ (Cy / 2) * (1 - q 0)} := by
    refine convexHull_min ?_ ?_
    · intro q hq
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [mem_ofPred_eq, mkPt_zero, mkPt_one]
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by nlinarith, by nlinarith⟩
      · exact ⟨by linarith, by nlinarith, by nlinarith⟩
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have : 1 - (a * x 0 + b * y 0) = a * (1 - x 0) + b * (1 - y 0) := by
        linear_combination -hab
      rw [this]; nlinarith
  exact hsub hp

theorem stdOutsideCurve1_notMem_quad {Cy : ℝ} (hCy : 0 < Cy) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (stdOutsideCurve1 Cy).eval t ∉
      closedQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
        (mkPt (1 - outsideEx Cy) (Cy / 2)) := by
  intro hmem
  obtain ⟨hy_le, hleft, _⟩ := mem_stdClosedQuad_bounds hCy hmem
  rw [stdOutsideCurve1_eval_one] at hy_le hleft
  rw [stdOutsideCurve1_eval_zero] at hleft
  by_cases ht23 : t < 2 / 3
  · have hgt : Cy / 2 < Cy / 2 * (1 - t) * (3 * t + 1) := by
      have : 0 < t * (2 - 3 * t) := mul_pos ht.1 (by linarith)
      nlinarith
    linarith
  · push Not at ht23
    have hEx := outsideEx_lt_five_eighths hCy
    have hdiff : (Cy / 2) * ((1 - t) ^ 2 * outsideEx Cy + (1 - t) * t) -
        (1 - outsideEx Cy) * (Cy / 2 * (1 - t) * (3 * t + 1)) =
        (Cy / 2) * (1 - t) * ((2 * outsideEx Cy - 1) - 2 * (1 - outsideEx Cy) * t) := by ring
    have hneg : (2 * outsideEx Cy - 1) - 2 * (1 - outsideEx Cy) * t < 0 := by nlinarith
    have hpos : 0 < (Cy / 2) * (1 - t) := mul_pos (by linarith) (by linarith [ht.2])
    nlinarith

theorem stdOutsideCurve2_notMem_quad {Cy : ℝ} (hCy : 0 < Cy) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (stdOutsideCurve2 Cy).eval t ∉
      closedQuad (mkPt 0 0) (mkPt 1 0) (mkPt (outsideEx Cy) (Cy / 2))
        (mkPt (1 - outsideEx Cy) (Cy / 2)) := by
  intro hmem
  obtain ⟨hy_le, _, hright⟩ := mem_stdClosedQuad_bounds hCy hmem
  rw [stdOutsideCurve2_eval_one, stdOutsideCurve1_eval_one] at hy_le hright
  rw [stdOutsideCurve2_eval_zero, stdOutsideCurve1_eval_zero] at hright
  by_cases ht23 : t < 2 / 3
  · have hgt : Cy / 2 < Cy / 2 * (1 - t) * (3 * t + 1) := by
      have : 0 < t * (2 - 3 * t) := mul_pos ht.1 (by linarith)
      nlinarith
    linarith
  · push Not at ht23
    have hEx := outsideEx_lt_five_eighths hCy
    have h1 : 1 - (1 - ((1 - t) ^ 2 * outsideEx Cy + (1 - t) * t)) =
        (1 - t) ^ 2 * outsideEx Cy + (1 - t) * t := by ring
    rw [h1] at hright
    have hdiff : (Cy / 2) * ((1 - t) ^ 2 * outsideEx Cy + (1 - t) * t) -
        (1 - outsideEx Cy) * (Cy / 2 * (1 - t) * (3 * t + 1)) =
        (Cy / 2) * (1 - t) * ((2 * outsideEx Cy - 1) - 2 * (1 - outsideEx Cy) * t) := by ring
    have hneg : (2 * outsideEx Cy - 1) - 2 * (1 - outsideEx Cy) * t < 0 := by nlinarith
    have hpos : 0 < (Cy / 2) * (1 - t) := mul_pos (by linarith) (by linarith [ht.2])
    nlinarith

end StandardIsosceles

/-! ### 2. General Triangle Theorem (`\label{outside curve}`) -/

section GeneralTriangle

/-- Linear isometry equivalence sending `(1, 0)` to unit vector `u` and `(0, 1)` to `s • rot90 u`
(`s = ±1`). -/
private noncomputable def frameIsometry (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (s : ℝ) (hs : s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • u + (s * v 1) • rot90 u
  invFun w := mkPt ⟪u, w⟫_ℝ (s * ⟪rot90 u, w⟫_ℝ)
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul, mul_add]; abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; ring_nf
  left_inv v := by
    have hru : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
    have hdot : ⟪u, rot90 u⟫_ℝ = 0 := inner_self_rot90 u
    have hdot' : ⟪rot90 u, u⟫_ℝ = 0 := inner_rot90_self u
    apply mkPt_ext
    · simp [inner_add_right, inner_smul_right, hdot, hu]
    · simp [inner_add_right, inner_smul_right, hdot', hru]
      linear_combination v 1 * hs
  right_inv w := by
    have hdec := eq_inner_smul_add_rot90_of_norm_eq_one hu w
    simp only [mkPt_zero, mkPt_one]
    have hmul : s * (s * ⟪rot90 u, w⟫_ℝ) = ⟪rot90 u, w⟫_ℝ := by
      linear_combination ⟪rot90 u, w⟫_ℝ * hs
    rw [hmul, real_inner_comm w u, real_inner_comm w (rot90 u)]
    exact hdec.symm
  norm_map' v := by
    have hru : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
    have hdot : ⟪u, rot90 u⟫_ℝ = 0 := inner_self_rot90 u
    have hsq : ‖v 0 • u + (s * v 1) • rot90 u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hu, hru, hdot, inner_rot90_self]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, one_pow, mul_zero, mul_one, add_zero, zero_add]
      linear_combination v 1 ^ 2 * hs
    change ‖v 0 • u + (s * v 1) • rot90 u‖ = ‖v‖
    nlinarith [norm_nonneg (v 0 • u + (s * v 1) • rot90 u), norm_nonneg v]

private lemma frameIsometry_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (s : ℝ) (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    frameIsometry u hu s hs v = v 0 • u + (s * v 1) • rot90 u := rfl

private lemma frameIsometry_symm_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (s : ℝ) (hs : s ^ 2 = 1) (w : EuclideanSpace ℝ (Fin 2)) :
    (frameIsometry u hu s hs).symm w = mkPt ⟪u, w⟫_ℝ (s * ⟪rot90 u, w⟫_ℝ) := rfl

private lemma planarCross_frameIsometry (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (s : ℝ) (_hs : s ^ 2 = 1) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarCross (frameIsometry u hu s _hs x) (frameIsometry u hu s _hs y) =
      s * planarCross x y := by
  have hru : planarCross (rot90 u) u = -planarCross u (rot90 u) := by
    simp only [planarCross_def]; ring
  rw [frameIsometry_apply, frameIsometry_apply, planarCross_add_left,
    planarCross_add_right, planarCross_add_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_self,
    planarCross_smul_left, planarCross_smul_right, planarCross_self_rot90,
    planarCross_smul_left, planarCross_smul_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_self,
    hru, planarCross_self_rot90, hu, one_pow, planarCross_def]
  ring

/-- **Theorem 2 (`\label{outside curve}`, `main.tex` L367–370)**:
For any non-degenerate triangle `A B C`, there exist points `E, F` forming a convex quadrilateral
`A B E F` contained in `closedTriangle A B C` and two regular simple cubic Bézier curves `c₁`
(from `A` to `E`) and `c₂` (from `B` to `F`) such that:
1. Both curves stay inside `closedTriangle A B C` on `[0, 1]`;
2. Both curves lie strictly outside `closedQuad A B E F` on `(0, 1)`;
3. `c₁` and `c₂` intersect at a unique point `(t₀, t₀) ∈ (0, 1)²` and cross there at a right angle.
Moreover, `E`, `F`, and the control points are given by closed-form algebraic formulas in
`A, B, C`. -/
theorem exists_outside_bezier_pair {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsNonDegenerateTriangle A B C) :
    ∃ (E F : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : CubicBezier),
      closedQuad A B E F ⊆ closedTriangle A B C ∧
      (0 < planarCross (B - A) (C - A) → IsStrictConvexQuad A B E F) ∧
      (planarCross (B - A) (C - A) < 0 → IsStrictConvexQuad B A F E) ∧
      c₁.p0 = A ∧ c₁.p3 = E ∧ c₂.p0 = B ∧ c₂.p3 = F ∧
      c₁.IsRegular ∧ c₂.IsRegular ∧ c₁.IsSimple ∧ c₂.IsSimple ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c₁.eval t ∈ closedTriangle A B C) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c₂.eval t ∈ closedTriangle A B C) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c₁.eval t ∉ closedQuad A B E F) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c₂.eval t ∉ closedQuad A B E F) ∧
      ∃ t₀ ∈ Ioo (0 : ℝ) 1,
        CubicBezier.CrossAtRightAngle c₁ c₂ t₀ t₀ ∧
        ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          c₁.eval t₁ = c₂.eval t₂ → t₁ = t₀ ∧ t₂ = t₀ := by
  have hAB : B - A ≠ 0 := by
    intro h0; exact hABC (by rw [h0, planarCross_zero_left])
  set d := ‖B - A‖
  have hd : 0 < d := norm_pos_iff.mpr hAB
  set u := d⁻¹ • (B - A)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  set s : ℝ := if 0 < planarCross (B - A) (C - A) then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  let L := frameIsometry u hu s hs_sq
  let Φ := similarityAffine A d L
  have hΦ0 : Φ (mkPt 0 0) = A := by
    simp [Φ, similarityAffine_apply, L, frameIsometry_apply]
  have hΦ1 : Φ (mkPt 1 0) = B := by
    simp only [Φ, similarityAffine_apply, L, frameIsometry_apply,
      mkPt_zero, mkPt_one, mul_zero, zero_smul, add_zero, u, smul_smul]
    rw [one_mul, mul_inv_cancel₀ hd.ne', one_smul]
    abel
  -- Express C in normalized frame: C = Φ(cx, cy) with cy > 0
  set C₀ := d⁻¹ • L.symm (C - A)
  have hΦC : Φ C₀ = C := by
    simp only [Φ, similarityAffine_apply, C₀, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    abel
  have hcy_pos : 0 < C₀ 1 := by
    have hLsymm : L.symm (C - A) 1 = s * ⟪rot90 u, C - A⟫_ℝ := by
      simp [L, frameIsometry_symm_apply]
    have hcr : ⟪rot90 u, C - A⟫_ℝ = d⁻¹ * planarCross (B - A) (C - A) := by
      rw [← planarCross_eq_inner_rot90, planarCross_smul_left]
    have hC01 : C₀ 1 = d⁻¹ * (s * (d⁻¹ * planarCross (B - A) (C - A))) := by
      simp only [C₀, PiLp.smul_apply, smul_eq_mul, hLsymm, hcr]
    rw [hC01]
    have hprod : 0 < s * planarCross (B - A) (C - A) := by
      dsimp only [s]
      split_ifs with hpos
      · linarith
      · have hneg : planarCross (B - A) (C - A) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hABC
        linarith
    have hd2 : 0 < d⁻¹ * d⁻¹ := mul_pos (inv_pos.mpr hd) (inv_pos.mpr hd)
    nlinarith
  set cx := C₀ 0
  set cy := C₀ 1
  set Cy := cy / (4 * (|cx| + |1 - cx| + 1))
  have hCy : 0 < Cy := div_pos hcy_pos (by positivity)
  -- Show (1/2, Cy) ∈ closedTriangle (0,0) (1,0) C₀
  have hCiso_mem : mkPt (1 / 2) Cy ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ := by
    let γ := 1 / (4 * (|cx| + |1 - cx| + 1))
    let β := 1 / 2 - γ * cx
    let α := 1 / 2 - γ * (1 - cx)
    have hden : 0 < 4 * (|cx| + |1 - cx| + 1) := by positivity
    have hγ_pos : 0 < γ := div_pos one_pos hden
    have hγ_cx : γ * |cx| < 1 / 4 := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_nonneg (1 - cx)]
    have hγ_1cx : γ * |1 - cx| < 1 / 4 := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_nonneg cx]
    have hβ0 : 0 < β := by
      have : γ * cx ≤ γ * |cx| := mul_le_mul_of_nonneg_left (le_abs_self cx) hγ_pos.le
      dsimp only [β]; linarith
    have hα0 : 0 < α := by
      have : γ * (1 - cx) ≤ γ * |1 - cx| :=
        mul_le_mul_of_nonneg_left (le_abs_self (1 - cx)) hγ_pos.le
      dsimp only [α]; linarith
    have hsum : α + β + γ = 1 := by dsimp only [α, β]; ring
    have heq : mkPt (1 / 2) Cy = α • mkPt 0 0 + β • mkPt 1 0 + γ • C₀ := by
      apply mkPt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul, β, cx]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul, Cy, γ, cy]
        field_simp [hden.ne']; ring
    rw [heq]
    have hconv := convex_convexHull ℝ
      ({mkPt 0 0, mkPt 1 0, C₀} : Set (EuclideanSpace ℝ (Fin 2)))
    have h0' : mkPt 0 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ :=
      subset_convexHull ℝ _ (by simp)
    have h1' : mkPt 1 0 ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ :=
      subset_convexHull ℝ _ (by simp)
    have h2' : C₀ ∈ closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ :=
      subset_convexHull ℝ _ (by simp)
    have hαβ : 0 < α + β := by linarith
    have hAB' : (α / (α + β)) • mkPt 0 0 + (β / (α + β)) • mkPt 1 0 ∈
        closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ :=
      hconv h0' h1' (div_nonneg hα0.le hαβ.le) (div_nonneg hβ0.le hαβ.le)
        (by field_simp [hαβ.ne'])
    have htot := hconv hAB' h2' hαβ.le hγ_pos.le (by linarith)
    have heq_pt : α • mkPt 0 0 + β • mkPt 1 0 + γ • C₀ =
        (α + β) • ((α / (α + β)) • mkPt 0 0 + (β / (α + β)) • mkPt 1 0) + γ • C₀ := by
      apply mkPt_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hαβ.ne']
    rw [heq_pt]
    exact htot
  have htri_sub : closedTriangle (mkPt 0 0) (mkPt 1 0) (mkPt (1 / 2) Cy) ⊆
      closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact hCiso_mem
  -- Push forward by Φ
  set E₀ := mkPt (outsideEx Cy) (Cy / 2)
  set F₀ := mkPt (1 - outsideEx Cy) (Cy / 2)
  set E := Φ E₀
  set F := Φ F₀
  set c₁ := ((stdOutsideCurve1 Cy).reverse).mapAffine Φ
  set c₂ := ((stdOutsideCurve2 Cy).reverse).mapAffine Φ
  have hΦ_inj : Function.Injective Φ := by
    intro x y h
    simp only [Φ, similarityAffine_apply] at h
    exact L.injective (smul_right_injective _ hd.ne' (add_left_cancel h))
  have hΦ_tri : Φ '' closedTriangle (mkPt 0 0) (mkPt 1 0) C₀ = closedTriangle A B C := by
    rw [closedTriangle_eq_convexHull, closedTriangle_eq_convexHull, AffineMap.image_convexHull]
    simp [Set.image_insert_eq, Set.image_singleton, hΦ0, hΦ1, hΦC]
  have hΦ_quad : Φ '' closedQuad (mkPt 0 0) (mkPt 1 0) E₀ F₀ = closedQuad A B E F := by
    rw [closedQuad_eq_convexHull, closedQuad_eq_convexHull, AffineMap.image_convexHull]
    simp [Set.image_insert_eq, Set.image_singleton, hΦ0, hΦ1, E, F]
  have hcross_L : ∀ x y : EuclideanSpace ℝ (Fin 2),
      planarCross (L x) (L y) = s * planarCross x y :=
    planarCross_frameIsometry u hu s hs_sq
  have hcross_Φ : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      planarCross (Φ y - Φ x) (Φ z - Φ y) = d ^ 2 * s * planarCross (y - x) (z - y) := by
    intro x y z
    have h1 : Φ y - Φ x = d • L (y - x) := by
      simp only [Φ, similarityAffine_apply, map_sub, smul_sub]; abel
    have h2 : Φ z - Φ y = d • L (z - y) := by
      simp only [Φ, similarityAffine_apply, map_sub, smul_sub]; abel
    rw [h1, h2, planarCross_smul_left, planarCross_smul_right, hcross_L]; ring
  refine ⟨E, F, c₁, c₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    1 - outsideT0 Cy, ⟨by linarith [outsideT0_lt_one_third hCy], by linarith [outsideT0_pos hCy]⟩,
    ?_, ?_⟩
  · rw [← hΦ_quad, ← hΦ_tri]
    exact Set.image_mono ((stdOutsideQuad_subset_triangle hCy).trans htri_sub)
  · intro hpos
    have hs1 : s = 1 := by dsimp only [s]; simp [hpos]
    have hq := stdOutsideQuad_isStrictConvex hCy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hΦ0, ← hΦ1, hcross_Φ, hs1, mul_one]; exact mul_pos (sq_pos_of_pos hd) hq.1
    · rw [← hΦ1, hcross_Φ, hs1, mul_one]; exact mul_pos (sq_pos_of_pos hd) hq.2.1
    · rw [← hΦ0, hcross_Φ, hs1, mul_one]; exact mul_pos (sq_pos_of_pos hd) hq.2.2.1
    · rw [← hΦ0, ← hΦ1, hcross_Φ, hs1, mul_one]; exact mul_pos (sq_pos_of_pos hd) hq.2.2.2
  · intro hneg
    have hsm1 : s = -1 := by dsimp only [s]; simp [not_lt.mpr hneg.le]
    have hq := stdOutsideQuad_isStrictConvex hCy
    have hswap : ∀ a b c : EuclideanSpace ℝ (Fin 2),
        planarCross (b - a) (c - b) = -planarCross (b - c) (a - b) := by
      intro a b c; simp only [planarCross_def, PiLp.sub_apply]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hswap, ← hΦ0, ← hΦ1, hcross_Φ, hsm1]
      dsimp only [E₀, F₀]; nlinarith [sq_pos_of_pos hd, hq.2.2.2]
    · rw [hswap, ← hΦ0, hcross_Φ, hsm1]
      dsimp only [E₀, F₀]; nlinarith [sq_pos_of_pos hd, hq.2.2.1]
    · rw [hswap, ← hΦ1, hcross_Φ, hsm1]
      dsimp only [E₀, F₀]; nlinarith [sq_pos_of_pos hd, hq.2.1]
    · rw [hswap, ← hΦ0, ← hΦ1, hcross_Φ, hsm1]
      dsimp only [E₀, F₀]; nlinarith [sq_pos_of_pos hd, hq.1]
  · simp [c₁, stdOutsideCurve1, hΦ0]
  · simp [c₁, stdOutsideCurve1, E, E₀]
  · simp [c₂, stdOutsideCurve2, hΦ1]
  · simp [c₂, stdOutsideCurve2, F, F₀]
  · exact (stdOutsideCurve1_isRegular hCy).reverse.mapSimilarity A hd.ne' L
  · exact (stdOutsideCurve2_isRegular hCy).reverse.mapSimilarity A hd.ne' L
  · exact (stdOutsideCurve1_isSimple hCy).reverse.mapSimilarity A hd.ne' L
  · exact (stdOutsideCurve2_isSimple hCy).reverse.mapSimilarity A hd.ne' L
  · intro t ht
    rw [CubicBezier.eval_mapAffine, CubicBezier.eval_reverse, ← hΦ_tri]
    exact ⟨_, htri_sub (stdOutsideCurve1_mem_triangle hCy
      ⟨by linarith [ht.2], by linarith [ht.1]⟩), rfl⟩
  · intro t ht
    rw [CubicBezier.eval_mapAffine, CubicBezier.eval_reverse, ← hΦ_tri]
    exact ⟨_, htri_sub (stdOutsideCurve2_mem_triangle hCy
      ⟨by linarith [ht.2], by linarith [ht.1]⟩), rfl⟩
  · intro t ht hmem
    rw [CubicBezier.eval_mapAffine, CubicBezier.eval_reverse, ← hΦ_quad] at hmem
    rcases hmem with ⟨q, hq, hqeq⟩
    rw [hΦ_inj hqeq] at hq
    exact stdOutsideCurve1_notMem_quad hCy ⟨by linarith [ht.2], by linarith [ht.1]⟩ hq
  · intro t ht hmem
    rw [CubicBezier.eval_mapAffine, CubicBezier.eval_reverse, ← hΦ_quad] at hmem
    rcases hmem with ⟨q, hq, hqeq⟩
    rw [hΦ_inj hqeq] at hq
    exact stdOutsideCurve2_notMem_quad hCy ⟨by linarith [ht.2], by linarith [ht.1]⟩ hq
  · exact ((stdOutsideCurve_crossAtRightAngle hCy).reverse_left.reverse_right).mapSimilarity
      A hd.ne' L
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [CubicBezier.eval_mapAffine, CubicBezier.eval_mapAffine,
      CubicBezier.eval_reverse, CubicBezier.eval_reverse] at heq
    have h0 := hΦ_inj heq
    obtain ⟨h1, h2⟩ := stdOutsideCurve_unique_inter hCy
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ h0
    exact ⟨by linarith, by linarith⟩

end GeneralTriangle

end Papers.arxiv_2410_12083
