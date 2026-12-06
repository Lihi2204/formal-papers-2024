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

public import Papers.arxiv_2410_12083.BezierInside

import Mathlib.Analysis.Convex.Combination

/-!
# General Strictly Convex Quadrilateral Right-Angle Diagonal Replacement

Rotates and shrinks `bezier_slope_crossing` (Section 2.2 of `arXiv:2410.12083`) to any
arbitrarily oriented strictly convex quadrilateral `B E A F`, producing a regular simple cubic
Bézier curve from `B` to `A` contained in an arbitrarily shrunk inner quadrilateral
`closedQuad B E_δ A F_δ` (leaving empty triangular collars along all four boundary edges) that
intersects the straight diagonal `E F` uniquely and at a right angle.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

/-- Construct the direct planar linear isometry sending `(1, 0) ↦ u` and `(0, 1) ↦ rot90 u`
for any unit vector `u : EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def unitFrameRot (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by rw [← mkPt_eta u, norm_sq_mkPt]; rfl
    linarith
  exact
    { toFun := fun p ↦ p 0 • u + p 1 • rot90 u
      invFun := fun q ↦ mkPt (q 0 * u 0 + q 1 * u 1) (-q 0 * u 1 + q 1 * u 0)
      map_add' := fun p q ↦ by
        apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rot90_apply_zero, rot90_apply_one] <;> ring
      map_smul' := fun c p ↦ by
        apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, rot90_apply_zero, rot90_apply_one] <;> ring
      left_inv := fun p ↦ by
        apply mkPt_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul, rot90_apply_zero,
            rot90_apply_one]
          linear_combination p 0 * hu2
        · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul, rot90_apply_zero,
            rot90_apply_one]
          linear_combination p 1 * hu2
      right_inv := fun q ↦ by
        apply mkPt_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul,
            rot90_apply_zero]
          linear_combination q 0 * hu2
        · simp only [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul,
            rot90_apply_one]
          linear_combination q 1 * hu2
      norm_map' := fun p ↦ by
        have hsq : ‖p 0 • u + p 1 • rot90 u‖ ^ 2 = ‖p‖ ^ 2 := by
          have h1 : ‖p 0 • u + p 1 • rot90 u‖ ^ 2 =
              (p 0 • u + p 1 • rot90 u) 0 ^ 2 + (p 0 • u + p 1 • rot90 u) 1 ^ 2 := by
            rw [← mkPt_eta (p 0 • u + p 1 • rot90 u), norm_sq_mkPt]; rfl
          have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [← mkPt_eta p, norm_sq_mkPt]; rfl
          rw [h1, h2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero,
            rot90_apply_one]
          linear_combination (p 0 ^ 2 + p 1 ^ 2) * hu2
        change ‖p 0 • u + p 1 • rot90 u‖ = ‖p‖
        nlinarith [norm_nonneg (p 0 • u + p 1 • rot90 u), norm_nonneg p] }

private theorem planarCross_unitFrameRot (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    planarCross (unitFrameRot u hu p) (unitFrameRot u hu q) = planarCross p q := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by rw [← mkPt_eta u, norm_sq_mkPt]; rfl
    linarith
  rw [planarCross_def, planarCross_def]
  change (p 0 • u + p 1 • rot90 u) 0 * (q 0 • u + q 1 • rot90 u) 1 -
      (p 0 • u + p 1 • rot90 u) 1 * (q 0 • u + q 1 • rot90 u) 0 =
    p 0 * q 1 - p 1 * q 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
  linear_combination (p 0 * q 1 - p 1 * q 0) * hu2

private lemma exists_std_inside_bezier_rac_diagonal {E₀ F₀ : EuclideanSpace ℝ (Fin 2)}
    (hQ₀ : IsStrictConvexQuad (mkPt 0 0) E₀ (mkPt 1 0) F₀) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ (x₀ s₀ : ℝ) (c₀ : CubicBezier),
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧
      (CubicBezier.line E₀ F₀).eval s₀ = mkPt x₀ 0 ∧
      c₀.p0 = mkPt 0 0 ∧ c₀.p3 = mkPt 1 0 ∧
      c₀.IsRegular ∧ c₀.IsSimple ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c₀.eval t ∈ closedQuad (mkPt 0 0) ((1 - δ) • mkPt x₀ 0 + δ • E₀)
          (mkPt 1 0) ((1 - δ) • mkPt x₀ 0 + δ • F₀)) ∧
      ∃ t₀ ∈ Ioo (0 : ℝ) 1,
        c₀.eval t₀ = mkPt x₀ 0 ∧
        CubicBezier.CrossAtRightAngle c₀ (CubicBezier.line E₀ F₀) t₀ s₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          c₀.eval t = (CubicBezier.line E₀ F₀).eval s → t = t₀ ∧ s = s₀) := by
  have hE1_neg : E₀ 1 < 0 := by
    have h1 := hQ₀.1
    rw [planarCross_def] at h1
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, sub_zero, zero_sub] at h1
    linarith
  have hF1_pos : 0 < F₀ 1 := by
    have h1 := hQ₀.2.2.1
    rw [planarCross_def] at h1
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, sub_zero, zero_sub] at h1
    linarith
  set dy := F₀ 1 - E₀ 1
  have hdy : 0 < dy := by linarith
  set s₀ := (-E₀ 1) / dy
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) hdy, ?_⟩
    rw [div_lt_one hdy]; linarith
  set x₀ := (E₀ 0 * F₀ 1 - F₀ 0 * E₀ 1) / dy
  have hnum_pos : 0 < E₀ 0 * F₀ 1 - F₀ 0 * E₀ 1 := by
    have h1 := hQ₀.2.2.2
    rw [planarCross_def] at h1
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, sub_zero, zero_sub] at h1
    linarith
  have hnum_lt : E₀ 0 * F₀ 1 - F₀ 0 * E₀ 1 < dy := by
    have h1 := hQ₀.2.1
    rw [planarCross_def] at h1
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, sub_zero, zero_sub] at h1
    dsimp only [dy]; linarith
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hnum_pos hdy, (div_lt_one hdy).mpr hnum_lt⟩
  set X₀ := mkPt x₀ 0
  have hline_s₀ : (CubicBezier.line E₀ F₀).eval s₀ = X₀ := by
    rw [CubicBezier.eval_line]
    apply mkPt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, X₀, mkPt_zero, s₀, x₀]
      field_simp [hdy.ne']; dsimp only [dy]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, X₀, mkPt_one, s₀]
      field_simp [hdy.ne']; dsimp only [dy]; ring
  set E_δ := (1 - δ) • X₀ + δ • E₀
  set F_δ := (1 - δ) • X₀ + δ • F₀
  have hQ_δ : IsStrictConvexQuad (mkPt 0 0) E_δ (mkPt 1 0) F_δ := by
    have hx₀_mul : x₀ * dy = E₀ 0 * F₀ 1 - F₀ 0 * E₀ 1 := div_mul_cancel₀ _ hdy.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [planarCross_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, E_δ, X₀, mkPt_zero, mkPt_one,
        smul_eq_mul, mul_zero, zero_add, sub_zero]
      nlinarith [hδ.1, hE1_neg]
    · rw [planarCross_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, E_δ, F_δ, X₀, mkPt_zero,
        mkPt_one, smul_eq_mul, mul_zero, zero_add, sub_zero, zero_sub]
      have hval : (1 - ((1 - δ) * x₀ + δ * E₀ 0)) * (δ * F₀ 1) -
          -(δ * E₀ 1) * ((1 - δ) * x₀ + δ * F₀ 0 - 1) =
          δ * (1 - x₀) * dy := by
        dsimp only [dy] at hx₀_mul ⊢
        linear_combination δ ^ 2 * hx₀_mul
      rw [hval]; exact mul_pos (mul_pos hδ.1 (sub_pos.mpr hx₀.2)) hdy
    · rw [planarCross_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, F_δ, X₀, mkPt_zero, mkPt_one,
        smul_eq_mul, mul_zero, zero_add, zero_sub]
      nlinarith [hδ.1, hF1_pos]
    · rw [planarCross_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, E_δ, F_δ, X₀, mkPt_zero,
        mkPt_one, smul_eq_mul, mul_zero, zero_add, zero_sub, sub_zero]
      have hval : -((1 - δ) * x₀ + δ * F₀ 0) * (δ * E₀ 1) -
          -(δ * F₀ 1) * ((1 - δ) * x₀ + δ * E₀ 0) =
          δ * x₀ * dy := by
        dsimp only [dy] at hx₀_mul ⊢
        linear_combination -δ ^ 2 * hx₀_mul
      rw [hval]; exact mul_pos (mul_pos hδ.1 hx₀.1) hdy
  have hline_deriv : deriv (CubicBezier.line E₀ F₀).eval s₀ = F₀ - E₀ := by
    rw [CubicBezier.deriv_eval]
    apply mkPt_ext <;>
      simp only [CubicBezier.derivEval_eq, CubicBezier.line_p0, CubicBezier.line_p1,
        CubicBezier.line_p2, CubicBezier.line_p3, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] <;> ring
  have hEF₀_ne : F₀ - E₀ ≠ 0 := by
    intro h0; have := congrArg (fun p ↦ p 1) h0; simp at this; linarith
  have hline_rel : ∀ s : ℝ, (CubicBezier.line E₀ F₀).eval s = X₀ + (s - s₀) • (F₀ - E₀) := by
    intro s
    rw [← hline_s₀, CubicBezier.eval_line, CubicBezier.eval_line]
    apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  by_cases hvert : F₀ 0 = E₀ 0
  · refine ⟨x₀, s₀, CubicBezier.line (mkPt 0 0) (mkPt 1 0), hx₀, hs₀, hline_s₀, rfl, rfl,
      CubicBezier.isRegular_line (by intro h; have := congrArg (fun p ↦ p 0) h; simp at this),
      CubicBezier.isSimple_line (by intro h; have := congrArg (fun p ↦ p 0) h; simp at this),
      ?_, x₀, hx₀, ?_, ?_, ?_⟩
    · intro t ht
      rw [CubicBezier.eval_line]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · rw [CubicBezier.eval_line]; apply mkPt_ext <;> simp
    · refine ⟨by rw [CubicBezier.eval_line, hline_s₀]; apply mkPt_ext <;> simp [X₀], ?_,
        by rw [hline_deriv]; exact hEF₀_ne, ?_⟩
      · exact CubicBezier.isRegular_line
          (by intro h; have := congrArg (fun p ↦ p 0) h; simp at this) x₀ ⟨hx₀.1.le, hx₀.2.le⟩
      · have hdL : deriv (CubicBezier.line (mkPt 0 0) (mkPt 1 0)).eval x₀ = mkPt 1 0 := by
          rw [CubicBezier.deriv_eval]
          apply mkPt_ext <;>
            simp only [CubicBezier.derivEval_eq, CubicBezier.line_p0, CubicBezier.line_p1,
              CubicBezier.line_p2, CubicBezier.line_p3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul] <;> ring
        rw [hdL, hline_deriv, ← mkPt_eta (F₀ - E₀), inner_mkPt]
        simp [PiLp.sub_apply, hvert]
    · intro t _ s _ heq
      rw [CubicBezier.eval_line, hline_rel] at heq
      have hy := congrArg (fun p ↦ p 1) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, X₀, mkPt_one,
        smul_eq_mul, mul_zero, add_zero, zero_add] at hy
      have hs_eq : s = s₀ := by nlinarith
      subst hs_eq
      have hx := congrArg (fun p ↦ p 0) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, X₀, mkPt_zero, smul_eq_mul,
        sub_self, zero_mul, add_zero, mul_zero, mul_one, zero_add] at hx
      exact ⟨hx, rfl⟩
  · set dx := F₀ 0 - E₀ 0
    have hdx_ne : dx ≠ 0 := sub_ne_zero.mpr hvert
    set m := -dx / dy
    obtain ⟨c₀, hp0, hp3, hreg, hsimp, hev, hd0, hslope, hquad, hqpos, hqneg, _⟩ :=
      bezier_slope_crossing hQ_δ hx₀ m
    refine ⟨x₀, s₀, c₀, hx₀, hs₀, hline_s₀, hp0, hp3, hreg, hsimp, hquad,
      insideT0 x₀, insideT0_mem_Ioo hx₀, hev, ?_, ?_⟩
    · refine ⟨hev.trans hline_s₀.symm, hreg _ ⟨(insideT0_mem_Ioo hx₀).1.le,
        (insideT0_mem_Ioo hx₀).2.le⟩, by rw [hline_deriv]; exact hEF₀_ne, ?_⟩
      rw [hline_deriv, ← mkPt_eta (deriv c₀.eval (insideT0 x₀)), ← mkPt_eta (F₀ - E₀), inner_mkPt]
      have hd1 : deriv c₀.eval (insideT0 x₀) 1 = m * deriv c₀.eval (insideT0 x₀) 0 :=
        (div_eq_iff hd0.ne').mp hslope
      simp only [PiLp.sub_apply]
      rw [hd1]
      have hdy_ne : F₀ 1 - E₀ 1 ≠ 0 := hdy.ne'
      dsimp only [m, dx, dy]
      field_simp [hdy_ne]; ring
    · intro t ht s _ heq
      have hprod : (c₀.eval t 0 - x₀) * c₀.eval t 1 = (s - s₀) ^ 2 * (dx * dy) := by
        rw [heq, hline_rel]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, X₀, mkPt_zero, mkPt_one,
          smul_eq_mul, zero_add, add_sub_cancel_left]
        dsimp only [dx, dy]; ring
      have hs_eq : s = s₀ := by
        rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
        · have hm_pos : 0 < m := div_pos (neg_pos.mpr hneg) hdy
          have h1 := hqpos hm_pos.le t ht
          rw [hprod] at h1
          have hdxdy : dx * dy < 0 := mul_neg_of_neg_of_pos hneg hdy
          have hsq0 : (s - s₀) ^ 2 = 0 := by nlinarith [sq_nonneg (s - s₀)]
          linarith [sq_eq_zero_iff.mp hsq0]
        · have hm_neg : m < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hdy
          have h1 := hqneg hm_neg.le t ht
          rw [hprod] at h1
          have hdxdy : 0 < dx * dy := mul_pos hpos hdy
          have hsq0 : (s - s₀) ^ 2 = 0 := by nlinarith [sq_nonneg (s - s₀)]
          linarith [sq_eq_zero_iff.mp hsq0]
      subst hs_eq
      rw [hline_s₀] at heq
      dsimp only [X₀] at heq
      rw [← hev] at heq
      exact ⟨hsimp ht ⟨(insideT0_mem_Ioo hx₀).1.le, (insideT0_mem_Ioo hx₀).2.le⟩ heq, rfl⟩

/-- **General Strictly Convex Quadrilateral RAC Diagonal Replacement** (corollary of Theorem 3):
for any strictly convex quadrilateral `B E A F` and any shrinking factor `δ ∈ (0, 1)`, let `X`
be the diagonal intersection `BA ∩ EF`, `E_δ = (1 - δ) • X + δ • E`, and
`F_δ = (1 - δ) • X + δ • F`. Then there exists a regular simple cubic Bézier curve `c` from `B`
to `A` contained in `closedQuad B E_δ A F_δ` (hence in `closedQuad B E A F` and leaving empty
triangular collars along all four boundary edges) that crosses the straight segment `E F` at a
unique point `X`, and crosses it at a right angle. -/
theorem exists_inside_bezier_rac_diagonal {B E A F : EuclideanSpace ℝ (Fin 2)}
    (hQ : IsStrictConvexQuad B E A F) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ (X : EuclideanSpace ℝ (Fin 2)) (c : CubicBezier),
      X ∈ openSegment ℝ B A ∧ X ∈ openSegment ℝ E F ∧
      c.p0 = B ∧ c.p3 = A ∧
      c.IsRegular ∧ c.IsSimple ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.eval t ∈ closedQuad B ((1 - δ) • X + δ • E) A ((1 - δ) • X + δ • F)) ∧
      ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
        c.eval t₀ = X ∧ (CubicBezier.line E F).eval s₀ = X ∧
        CubicBezier.CrossAtRightAngle c (CubicBezier.line E F) t₀ s₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          c.eval t = (CubicBezier.line E F).eval s → t = t₀ ∧ s = s₀) := by
  have hAB : A ≠ B := by
    intro hEq
    have h1 := hQ.1
    rw [hEq] at h1
    have h2 : planarCross (E - B) (B - E) = 0 := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith
  set d := ‖A - B‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  set u := d⁻¹ • (A - B)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  let R := unitFrameRot u hu
  let Φ := similarityAffine B d R
  have hΦ0 : Φ (mkPt 0 0) = B := by
    change B + d • R (mkPt 0 0) = B
    simp [R, unitFrameRot]
  have hΦ1 : Φ (mkPt 1 0) = A := by
    change B + d • R (mkPt 1 0) = A
    have hR1 : R (mkPt 1 0) = u := by simp [R, unitFrameRot]
    rw [hR1]; dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    abel
  set E₀ := d⁻¹ • R.symm (E - B)
  set F₀ := d⁻¹ • R.symm (F - B)
  have hΦE : Φ E₀ = E := by
    change B + d • R (d⁻¹ • R.symm (E - B)) = E
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hd.ne',
      one_smul]
    abel
  have hΦF : Φ F₀ = F := by
    change B + d • R (d⁻¹ • R.symm (F - B)) = F
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hd.ne',
      one_smul]
    abel
  have hcr : ∀ p q r : EuclideanSpace ℝ (Fin 2),
      planarCross (Φ q - Φ p) (Φ r - Φ q) = d ^ 2 * planarCross (q - p) (r - q) := by
    intro p q r
    have h1 : Φ q - Φ p = d • R (q - p) := by
      change (B + d • R q) - (B + d • R p) = d • R (q - p)
      rw [map_sub, smul_sub]; abel
    have h2 : Φ r - Φ q = d • R (r - q) := by
      change (B + d • R r) - (B + d • R q) = d • R (r - q)
      rw [map_sub, smul_sub]; abel
    rw [h1, h2, planarCross_smul_left, planarCross_smul_right, planarCross_unitFrameRot]
    ring
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hQ₀ : IsStrictConvexQuad (mkPt 0 0) E₀ (mkPt 1 0) F₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hQ.1; rw [← hΦ0, ← hΦE, ← hΦ1, hcr] at this; nlinarith
    · have := hQ.2.1; rw [← hΦE, ← hΦ1, ← hΦF, hcr] at this; nlinarith
    · have := hQ.2.2.1; rw [← hΦ1, ← hΦF, ← hΦ0, hcr] at this; nlinarith
    · have := hQ.2.2.2; rw [← hΦF, ← hΦ0, ← hΦE, hcr] at this; nlinarith
  obtain ⟨x₀, s₀, c₀, hx₀, hs₀, hline_s₀, hp0, hp3, hreg, hsimp, hquad,
    t₀, ht₀, hev, hrac, huniq⟩ := exists_std_inside_bezier_rac_diagonal hQ₀ hδ
  set X₀ := mkPt x₀ 0
  set E_δ := (1 - δ) • X₀ + δ • E₀
  set F_δ := (1 - δ) • X₀ + δ • F₀
  set X := Φ X₀
  have hΦ_line : (CubicBezier.line E₀ F₀).mapAffine Φ = CubicBezier.line E F := by
    apply CubicBezier.ext
    · simp only [CubicBezier.mapAffine_p0, CubicBezier.line_p0, hΦE]
    · change Φ ((2 / 3 : ℝ) • E₀ + (1 / 3 : ℝ) • F₀) = (2 / 3 : ℝ) • E + (1 / 3 : ℝ) • F
      rw [← hΦE, ← hΦF]
      have haff := AffineMap.apply_lineMap Φ E₀ F₀ (1 / 3 : ℝ)
      simp only [AffineMap.lineMap_apply_module] at haff
      convert haff using 2 <;> norm_num
    · change Φ ((1 / 3 : ℝ) • E₀ + (2 / 3 : ℝ) • F₀) = (1 / 3 : ℝ) • E + (2 / 3 : ℝ) • F
      rw [← hΦE, ← hΦF]
      have haff := AffineMap.apply_lineMap Φ E₀ F₀ (2 / 3 : ℝ)
      simp only [AffineMap.lineMap_apply_module] at haff
      convert haff using 2 <;> norm_num
    · simp only [CubicBezier.mapAffine_p3, CubicBezier.line_p3, hΦF]
  have hΦ_Eδ : Φ E_δ = (1 - δ) • X + δ • E := by
    change Φ ((1 - δ) • X₀ + δ • E₀) = (1 - δ) • Φ X₀ + δ • E
    rw [← hΦE]
    simpa [AffineMap.lineMap_apply_module] using AffineMap.apply_lineMap Φ X₀ E₀ δ
  have hΦ_Fδ : Φ F_δ = (1 - δ) • X + δ • F := by
    change Φ ((1 - δ) • X₀ + δ • F₀) = (1 - δ) • Φ X₀ + δ • F
    rw [← hΦF]
    simpa [AffineMap.lineMap_apply_module] using AffineMap.apply_lineMap Φ X₀ F₀ δ
  have hΦ_quad : Φ '' closedQuad (mkPt 0 0) E_δ (mkPt 1 0) F_δ =
      closedQuad B ((1 - δ) • X + δ • E) A ((1 - δ) • X + δ • F) := by
    rw [closedQuad_eq_convexHull, closedQuad_eq_convexHull, AffineMap.image_convexHull,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hΦ0, hΦ1, hΦ_Eδ, hΦ_Fδ]
  have hΦ_inj : Function.Injective Φ := by
    intro p q h
    change B + d • R p = B + d • R q at h
    exact R.injective (smul_right_injective _ hd.ne' (add_left_cancel h))
  refine ⟨X, c₀.mapAffine Φ, ?_, ?_, by simp only [CubicBezier.mapAffine_p0, hp0, hΦ0],
    by simp only [CubicBezier.mapAffine_p3, hp3, hΦ1],
    hreg.mapSimilarity B hd.ne' R, hsimp.mapSimilarity B hd.ne' R, ?_,
    t₀, ht₀, s₀, hs₀, by rw [CubicBezier.eval_mapAffine, hev],
    by rw [← hΦ_line, CubicBezier.eval_mapAffine, hline_s₀], ?_, ?_⟩
  · refine ⟨1 - x₀, x₀, sub_pos.mpr hx₀.2, hx₀.1, by ring, ?_⟩
    rw [← hΦ0, ← hΦ1]
    have haff := AffineMap.apply_lineMap Φ (mkPt 0 0) (mkPt 1 0) x₀
    simp only [AffineMap.lineMap_apply_module] at haff
    rw [← haff]; congr 1; apply mkPt_ext <;> simp [X₀]
  · refine ⟨1 - s₀, s₀, sub_pos.mpr hs₀.2, hs₀.1, by ring, ?_⟩
    have h1 := CubicBezier.eval_line E F s₀
    rw [← h1, ← hΦ_line, CubicBezier.eval_mapAffine, hline_s₀]
  · intro t ht
    rw [CubicBezier.eval_mapAffine, ← hΦ_quad]
    exact ⟨_, hquad t ht, rfl⟩
  · have hrac' := hrac.mapSimilarity B hd.ne' R
    rwa [hΦ_line] at hrac'
  · intro t ht s hs heq
    rw [← hΦ_line, CubicBezier.eval_mapAffine, CubicBezier.eval_mapAffine] at heq
    exact huniq t ht s hs (hΦ_inj heq)

end Papers.arxiv_2410_12083
