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

public import Papers.arxiv_2410_12083.OnePlanarGeom
public import Papers.arxiv_2410_12083.TutteConvexDrawing
public import Papers.arxiv_2410_12083.BezierOutside
public import Papers.arxiv_2410_12083.BezierQuadRAC

import Mathlib.Analysis.Convex.Combination

/-!
# Geometric Face Helpers for Three-Connected 1-Planar RAC Drawings

Supplies the polygon-to-quadrilateral convexity bridges, explicit length-3/4 face-cycle list
expansions, interior 4-face RAC diagonal and empty-collar bundles (`Face4Data`), interior 3-face
barycentric collar bundles (`Face3Data`), and orientation-invariant right-angle crossing helpers
used by `OnePlanarThreeConn.lean`.
-/

public section

open SimpleGraph Complex Set EuclideanGeometry Equiv
open scoped Real InnerProductSpace EuclideanSpace unitInterval

namespace Papers.arxiv_2410_12083

section ThreeConnectedHelpers

/-- A point lies on the closed segment `[a, b]` iff it equals `a`, equals `b`, or lies in the
open segment `(a, b)`. -/
lemma mem_segment_iff_eq_or_openSegment {a b p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ segment ℝ a b ↔ p = a ∨ p = b ∨ p ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    by_cases hr0 : r = 0
    · right; left; have hs1 : s = 1 := by linarith
      rw [hr0, hs1, zero_smul, one_smul, zero_add]
    · by_cases hs0 : s = 0
      · left; have hr1 : r = 1 := by linarith
        rw [hr1, hs0, one_smul, zero_smul, add_zero]
      · right; right
        exact ⟨r, s, lt_of_le_of_ne hr (Ne.symm hr0), lt_of_le_of_ne hs (Ne.symm hs0), hrs, rfl⟩
  · rintro (hp | hp | hp)
    · rw [hp]; exact left_mem_segment ℝ a b
    · rw [hp]; exact right_mem_segment ℝ a b
    · exact openSegment_subset_segment ℝ a b hp

/-- A nodup 4-vertex list whose images form a strictly convex CCW quadrilateral is a
`IsStrictConvexPoly`. -/
lemma isStrictConvexPoly_quad_of_isStrictConvexQuad {V : Type*} {ν : V → ℂ}
    {v₀ v₁ v₂ v₃ : V} (hnd : [v₀, v₁, v₂, v₃].Nodup)
    (hQ : IsStrictConvexQuad (complexToPlanar (ν v₀)) (complexToPlanar (ν v₁))
      (complexToPlanar (ν v₂)) (complexToPlanar (ν v₃))) :
    IsStrictConvexPoly ν [v₀, v₁, v₂, v₃] := by
  have h0 := hQ.1
  have h1 := hQ.2.1
  have h2 := hQ.2.2.1
  have h3 := hQ.2.2.2
  simp only [planarCross_def, PiLp.sub_apply, complexToPlanar_zero,
    complexToPlanar_one] at h0 h1 h2 h3
  refine ⟨by simp, hnd, fun i j hji hjn ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.mk_eq_mk, ne_eq, not_true_eq_false, Nat.reduceMod,
      List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem_cons_zero, List.getElem_cons_succ,
      cross2D_def, Complex.sub_re, Complex.sub_im] at hji hjn ⊢ <;>
    linarith

/-- The open straight diagonal `(ν v₁, ν v₃)` of a strictly convex CCW quadrilateral lies inside
`polyOpen ν [v₀, v₁, v₂, v₃]`. -/
lemma openSegment_diag13_mem_polyOpen {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ v₃ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂, v₃]) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (complexToPlanar (ν v₁)) (complexToPlanar (ν v₃))) :
    planarToComplex p ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
  rcases hp with ⟨r, s, hr, hs, hrs, rfl⟩
  intro i
  rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
    planarToComplex_complexToPlanar, planarToComplex_complexToPlanar]
  have hsub : (r • ν v₁ + s • ν v₃) - ν ([v₀, v₁, v₂, v₃][i.val]) =
      r • (ν v₁ - ν ([v₀, v₁, v₂, v₃][i.val])) + s • (ν v₃ - ν ([v₀, v₁, v₂, v₃][i.val])) := by
    have h1 : ν ([v₀, v₁, v₂, v₃][i.val]) = (r + s) • ν ([v₀, v₁, v₂, v₃][i.val]) := by
      rw [hrs, one_smul]
    rw [add_smul] at h1
    calc r • ν v₁ + s • ν v₃ - ν ([v₀, v₁, v₂, v₃][i.val])
        = r • ν v₁ + s • ν v₃ - (r • ν ([v₀, v₁, v₂, v₃][i.val]) +
          s • ν ([v₀, v₁, v₂, v₃][i.val])) := by rw [← h1]
      _ = _ := by simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  have h1 := hL.vertex_mem_polyClosed ⟨1, by simp⟩ i
  have h3 := hL.vertex_mem_polyClosed ⟨3, by simp⟩ i
  fin_cases i
  · have hp3 := hL.2.2 ⟨0, by simp⟩ ⟨3, by simp⟩ (by simp) (by simp)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le h1) (mul_pos hs hp3)
  · have hp3 := hL.2.2 ⟨1, by simp⟩ ⟨3, by simp⟩ (by simp) (by simp)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le h1) (mul_pos hs hp3)
  · have hp1 := hL.2.2 ⟨2, by simp⟩ ⟨1, by simp⟩ (by simp) (by simp)
    exact add_pos_of_pos_of_nonneg (mul_pos hr hp1) (mul_nonneg hs.le h3)
  · have hp1 := hL.2.2 ⟨3, by simp⟩ ⟨1, by simp⟩ (by simp) (by simp)
    exact add_pos_of_pos_of_nonneg (mul_pos hr hp1) (mul_nonneg hs.le h3)

/-- Explicit 3-element expansion of `outerCycle M d` when `faceLen M d = 3`. -/
lemma outerCycle_three_eq {V' : Type*} {H : SimpleGraph V'} (M : PlanarMap H)
    (d : H.Dart) (hlen : faceLen M d = 3) :
    outerCycle M d = [((M.facePerm ^ 2) d).fst, d.snd, d.fst] := by
  have hfc : faceCycle M d = [d.fst, d.snd, ((M.facePerm ^ 2) d).fst] := by
    apply List.ext_getElem (by rw [faceCycle_length, hlen]; rfl)
    intro i hi1 _
    rw [faceCycle_getElem]
    have hi3 : i < 3 := by rwa [faceCycle_length, hlen] at hi1
    interval_cases i
    · simp [pow_zero]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, pow_one, M.facePerm_fst]
    · rfl
  rw [outerCycle_eq_reverse, hfc]; rfl

/-- Explicit 4-element expansion of `outerCycle M d` when `faceLen M d = 4`. -/
lemma outerCycle_four_eq {V' : Type*} {H : SimpleGraph V'} (M : PlanarMap H)
    (d : H.Dart) (hlen : faceLen M d = 4) :
    outerCycle M d =
      [((M.facePerm ^ 3) d).fst, ((M.facePerm ^ 2) d).fst, d.snd, d.fst] := by
  have hfc : faceCycle M d =
      [d.fst, d.snd, ((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 3) d).fst] := by
    apply List.ext_getElem (by rw [faceCycle_length, hlen]; rfl)
    intro i hi1 _
    rw [faceCycle_getElem]
    have hi4 : i < 4 := by rwa [faceCycle_length, hlen] at hi1
    interval_cases i
    · simp [pow_zero]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, pow_one, M.facePerm_fst]
    · rfl
    · rfl
  rw [outerCycle_eq_reverse, hfc]; rfl

/-- Explicit 4-element expansion of `faceCycle M d` when `faceLen M d = 4`. -/
lemma faceCycle_four_eq {V' : Type*} {H : SimpleGraph V'} (M : PlanarMap H)
    (d : H.Dart) (hlen : faceLen M d = 4) :
    faceCycle M d =
      [d.fst, d.snd, ((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 3) d).fst] := by
  apply List.ext_getElem (by rw [faceCycle_length, hlen]; rfl)
  intro i hi1 _
  rw [faceCycle_getElem]
  have hi4 : i < 4 := by rwa [faceCycle_length, hlen] at hi1
  interval_cases i
  · simp [pow_zero]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, pow_one, M.facePerm_fst]
  · rfl
  · rfl

/-- Reversing a straight-line cubic Bézier curve swaps its endpoints. -/
lemma cubicBezier_reverse_line (p q : EuclideanSpace ℝ (Fin 2)) :
    (CubicBezier.line p q).reverse = CubicBezier.line q p :=
  CubicBezier.line_reverse p q

/-- Orientation-invariant right-angle crossing and unique intersection point for any choice of
forward/reversed orientations on a uniquely right-angle-crossing pair `(cA, cB)`. -/
lemma rac_unique_of_orientations (cA cB : CubicBezier) (ta tb : ℝ)
    (hrac : CubicBezier.CrossAtRightAngle cA cB ta tb)
    (huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, cA.eval t = cB.eval s → t = ta ∧ s = tb)
    (f1 f2 : Bool) :
    let γ1 := if f1 then cA else cA.reverse
    let γ2 := if f2 then cB else cB.reverse
    (∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, γ1.eval t₁ = γ2.eval t₂ →
      CubicBezier.CrossAtRightAngle γ1 γ2 t₁ t₂) ∧
    (∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
      γ1.eval t₁ = γ2.eval t₂ → γ1.eval s₁ = γ2.eval s₂ → γ1.eval t₁ = γ1.eval s₁) := by
  cases f1 <;> cases f2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ h1 h2 ↦ ?_⟩
    · rw [CubicBezier.eval_reverse, CubicBezier.eval_reverse] at hEq
      obtain ⟨ht1, ht2⟩ := huniq _ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ _
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ hEq
      rw [show t₁ = 1 - ta by linarith, show t₂ = 1 - tb by linarith]
      exact hrac.reverse_left.reverse_right
    · rw [CubicBezier.eval_reverse, CubicBezier.eval_reverse] at h1 h2
      obtain ⟨ht1, _⟩ := huniq _ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ _
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ h1
      obtain ⟨hs1, _⟩ := huniq _ ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ _
        ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ h2
      rw [show t₁ = s₁ by linarith]
  · refine ⟨fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ h1 h2 ↦ ?_⟩
    · rw [CubicBezier.eval_reverse] at hEq
      obtain ⟨ht1, ht2⟩ := huniq _ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ _
        ⟨ht₂.1.le, ht₂.2.le⟩ hEq
      rw [show t₁ = 1 - ta by linarith, ht2]; exact hrac.reverse_left
    · rw [CubicBezier.eval_reverse] at h1 h2
      obtain ⟨ht1, _⟩ := huniq _ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ _
        ⟨ht₂.1.le, ht₂.2.le⟩ h1
      obtain ⟨hs1, _⟩ := huniq _ ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ _
        ⟨hs₂.1.le, hs₂.2.le⟩ h2
      rw [show t₁ = s₁ by linarith]
  · refine ⟨fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ h1 h2 ↦ ?_⟩
    · rw [CubicBezier.eval_reverse] at hEq
      obtain ⟨ht1, ht2⟩ := huniq _ ⟨ht₁.1.le, ht₁.2.le⟩ _
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ hEq
      rw [ht1, show t₂ = 1 - tb by linarith]; exact hrac.reverse_right
    · rw [CubicBezier.eval_reverse] at h1 h2
      obtain ⟨ht1, _⟩ := huniq _ ⟨ht₁.1.le, ht₁.2.le⟩ _
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ h1
      obtain ⟨hs1, _⟩ := huniq _ ⟨hs₁.1.le, hs₁.2.le⟩ _
        ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ h2
      rw [ht1, hs1]
  · refine ⟨fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ h1 h2 ↦ ?_⟩
    · obtain ⟨ht1, ht2⟩ := huniq _ ⟨ht₁.1.le, ht₁.2.le⟩ _ ⟨ht₂.1.le, ht₂.2.le⟩ hEq
      rw [ht1, ht2]; exact hrac
    · obtain ⟨ht1, _⟩ := huniq _ ⟨ht₁.1.le, ht₁.2.le⟩ _ ⟨ht₂.1.le, ht₂.2.le⟩ h1
      obtain ⟨hs1, _⟩ := huniq _ ⟨hs₁.1.le, hs₁.2.le⟩ _ ⟨hs₂.1.le, hs₂.2.le⟩ h2
      rw [ht1, hs1]

/-- Bundled interior 4-face RAC diagonal and empty-collar data for a strictly convex CCW 4-face
`[w₀, w₁, w₂, w₃]`. -/
structure Face4Data {V' : Type*} (ν : V' → ℂ) (w₀ w₁ w₂ w₃ : V') where
  /-- Regular simple cubic Bézier curve connecting `w₀` to `w₂`. -/
  c02 : CubicBezier
  /-- Start endpoint of `c02` equals `w₀`. -/
  c02_p0 : c02.p0 = complexToPlanar (ν w₀)
  /-- End endpoint of `c02` equals `w₂`. -/
  c02_p3 : c02.p3 = complexToPlanar (ν w₂)
  /-- `c02` is regular. -/
  c02_reg : c02.IsRegular
  /-- `c02` is simple. -/
  c02_simp : c02.IsSimple
  /-- `c02` stays inside the closed face on `[0, 1]`. -/
  c02_mem_closed : ∀ t ∈ Icc (0 : ℝ) 1,
    planarToComplex (c02.eval t) ∈ polyClosed ν [w₀, w₁, w₂, w₃]
  /-- `c02` stays in the open interior of the face on `(0, 1)`. -/
  c02_mem_open : ∀ t ∈ Ioo (0 : ℝ) 1,
    planarToComplex (c02.eval t) ∈ polyOpen ν [w₀, w₁, w₂, w₃]
  /-- The straight diagonal `w₁ w₃` is regular. -/
  c13_reg : (CubicBezier.line (complexToPlanar (ν w₁)) (complexToPlanar (ν w₃))).IsRegular
  /-- The straight diagonal `w₁ w₃` is simple. -/
  c13_simp : (CubicBezier.line (complexToPlanar (ν w₁)) (complexToPlanar (ν w₃))).IsSimple
  /-- The straight diagonal `w₁ w₃` stays inside the closed face on `[0, 1]`. -/
  c13_mem_closed : ∀ t ∈ Icc (0 : ℝ) 1,
    planarToComplex ((CubicBezier.line (complexToPlanar (ν w₁))
      (complexToPlanar (ν w₃))).eval t) ∈ polyClosed ν [w₀, w₁, w₂, w₃]
  /-- The straight diagonal `w₁ w₃` stays in the open interior on `(0, 1)`. -/
  c13_mem_open : ∀ t ∈ Ioo (0 : ℝ) 1,
    planarToComplex ((CubicBezier.line (complexToPlanar (ν w₁))
      (complexToPlanar (ν w₃))).eval t) ∈ polyOpen ν [w₀, w₁, w₂, w₃]
  /-- Unique crossing parameter on `c02`. -/
  t₀ : ℝ
  /-- Unique crossing parameter on `line w₁ w₃`. -/
  s₀ : ℝ
  /-- `t₀ ∈ (0, 1)`. -/
  ht₀ : t₀ ∈ Ioo (0 : ℝ) 1
  /-- `s₀ ∈ (0, 1)`. -/
  hs₀ : s₀ ∈ Ioo (0 : ℝ) 1
  /-- Right-angle crossing between `c02` and `line w₁ w₃` at `(t₀, s₀)`. -/
  rac : CubicBezier.CrossAtRightAngle c02
    (CubicBezier.line (complexToPlanar (ν w₁)) (complexToPlanar (ν w₃))) t₀ s₀
  /-- Uniqueness of the intersection point between `c02` and `line w₁ w₃` on `[0, 1]²`. -/
  uniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    c02.eval t = (CubicBezier.line (complexToPlanar (ν w₁)) (complexToPlanar (ν w₃))).eval s →
    t = t₀ ∧ s = s₀
  /-- Collar apex for each of the 4 boundary edges of the 4-face. -/
  apex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  /-- Each boundary collar triangle is non-degenerate. -/
  col_nondeg : ∀ k : Fin 4,
    let p := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    IsNonDegenerateTriangle p q (apex k)
  /-- Each open collar triangle lies inside `polyOpen ν [w₀, w₁, w₂, w₃]`. -/
  col_open : ∀ k : Fin 4,
    let p := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    ∀ z ∈ openTriangle p q (apex k), planarToComplex z ∈ polyOpen ν [w₀, w₁, w₂, w₃]
  /-- Each open collar triangle is disjoint from `c02`. -/
  col_disj_c02 : ∀ k : Fin 4,
    let p := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    ∀ t ∈ Icc (0 : ℝ) 1, c02.eval t ∉ openTriangle p q (apex k)
  /-- Each open collar triangle is disjoint from `line w₁ w₃`. -/
  col_disj_c13 : ∀ k : Fin 4,
    let p := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    ∀ t ∈ Icc (0 : ℝ) 1,
      (CubicBezier.line (complexToPlanar (ν w₁)) (complexToPlanar (ν w₃))).eval t ∉
        openTriangle p q (apex k)
  /-- Distinct boundary edges of the 4-face receive pairwise-disjoint open collars. -/
  col_disj_col : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ →
    let p₁ := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k₁.val]))
    let q₁ := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k₁.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    let p₂ := complexToPlanar (ν ([w₀, w₁, w₂, w₃][k₂.val]))
    let q₂ := complexToPlanar (ν ([w₀, w₁, w₂, w₃][(k₂.val + 1) % 4]'(Nat.mod_lt _ (by omega))))
    Disjoint (openTriangle p₁ q₁ (apex k₁)) (openTriangle p₂ q₂ (apex k₂))

/-- Constructs `Face4Data` for any strictly convex CCW quadrilateral `[w₀, w₁, w₂, w₃]` using
Theorem 3 (`exists_inside_bezier_rac_diagonal`) with shrinking factor `δ = 1 / 2`. -/
theorem exists_face4Data {V' : Type*} {ν : V' → ℂ} {w₀ w₁ w₂ w₃ : V'}
    (hL : IsStrictConvexPoly ν [w₀, w₁, w₂, w₃]) :
    Nonempty (Face4Data ν w₀ w₁ w₂ w₃) := by
  let B := complexToPlanar (ν w₀)
  let E := complexToPlanar (ν w₁)
  let A := complexToPlanar (ν w₂)
  let F := complexToPlanar (ν w₃)
  have hQ : IsStrictConvexQuad B E A F := isStrictConvexQuad_of_isStrictConvexPoly hL
  have hδ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨X, c, hX_BA, hX_EF, hp0, hp3, hreg, hsimp, hc_quad,
    t₀, ht₀, s₀, hs₀, -, -, hrac, huniq⟩ := exists_inside_bezier_rac_diagonal hQ hδ
  let E_δ := (1 - (1 / 2 : ℝ)) • X + (1 / 2 : ℝ) • E
  let F_δ := (1 - (1 / 2 : ℝ)) • X + (1 / 2 : ℝ) • F
  have hEF_ne : E ≠ F := fun hEq ↦ by
    have h1 := hQ.2.1; rw [hEq] at h1
    have : planarCross (A - F) (F - A) = 0 := by simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith
  have hcol := quad_four_empty_collars hQ hX_BA hX_EF hδ
  have hdisj := quad_four_collars_disjoint hL hδ hX_BA hX_EF
  have hQ_sub : closedQuad B E_δ A F_δ ⊆ closedQuad B E A F := by
    have hX_mem : X ∈ closedQuad B E A F :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ B A hX_BA)
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact (convex_convexHull ℝ _) hX_mem (subset_convexHull ℝ _ (by simp))
        (by norm_num) (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ (by simp)
    · exact (convex_convexHull ℝ _) hX_mem (subset_convexHull ℝ _ (by simp))
        (by norm_num) (by norm_num) (by norm_num)
  let apex : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if k.val = 0 ∨ k.val = 1 then E_δ else F_δ
  refine ⟨{
    c02 := c
    c02_p0 := hp0
    c02_p3 := hp3
    c02_reg := hreg
    c02_simp := hsimp
    c02_mem_closed := fun t ht ↦
      (mem_polyClosed_quad_iff hL _).mpr (hQ_sub (hc_quad t ht))
    c02_mem_open := fun t ht ↦ by
      have hneB : c.eval t ≠ B := fun hEq ↦ by
        have h0 := hsimp ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩
          (hEq.trans (hp0.symm.trans c.eval_zero.symm))
        linarith [ht.1]
      have hneA : c.eval t ≠ A := fun hEq ↦ by
        have h1 := hsimp ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩
          (hEq.trans (hp3.symm.trans c.eval_one.symm))
        linarith [ht.2]
      exact mem_polyOpen_of_mem_shrunk_quad hL hδ hX_BA (hc_quad t ⟨ht.1.le, ht.2.le⟩) hneB hneA
    c13_reg := CubicBezier.isRegular_line hEF_ne
    c13_simp := CubicBezier.isSimple_line hEF_ne
    c13_mem_closed := fun t ht ↦ by
      rw [mem_polyClosed_quad_iff hL, CubicBezier.eval_line]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    c13_mem_open := fun t ht ↦ openSegment_diag13_mem_polyOpen hL
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, (CubicBezier.eval_line E F t).symm⟩
    t₀ := t₀
    s₀ := s₀
    ht₀ := ht₀
    hs₀ := hs₀
    rac := hrac
    uniq := huniq
    apex := apex
    col_nondeg := fun k ↦ by
      fin_cases k
      · exact hcol.1.1.ne'
      · exact hcol.2.1.1.ne'
      · exact hcol.2.2.1.1.ne'
      · exact hcol.2.2.2.1.ne'
    col_open := fun k z hz ↦ by
      fin_cases k
      · exact hdisj.1 z (Or.inl (Or.inl (Or.inl hz)))
      · exact hdisj.1 z (Or.inl (Or.inl (Or.inr hz)))
      · exact hdisj.1 z (Or.inl (Or.inr hz))
      · exact hdisj.1 z (Or.inr hz)
    col_disj_c02 := fun k t ht hz ↦ by
      fin_cases k
      · exact Set.disjoint_left.mp hcol.1.2.1 hz (hc_quad t ht)
      · exact Set.disjoint_left.mp hcol.2.1.2.1 hz (hc_quad t ht)
      · exact Set.disjoint_left.mp hcol.2.2.1.2.1 hz (hc_quad t ht)
      · exact Set.disjoint_left.mp hcol.2.2.2.2.1 hz (hc_quad t ht)
    col_disj_c13 := fun k t ht hz ↦ by
      have hseg : (CubicBezier.line E F).eval t ∈ segment ℝ E F :=
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, (CubicBezier.eval_line E F t).symm⟩
      fin_cases k
      · exact Set.disjoint_left.mp hcol.1.2.2 hz hseg
      · exact Set.disjoint_left.mp hcol.2.1.2.2 hz hseg
      · exact Set.disjoint_left.mp hcol.2.2.1.2.2 hz hseg
      · exact Set.disjoint_left.mp hcol.2.2.2.2.2 hz hseg
    col_disj_col := fun k₁ k₂ hne ↦ by
      fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · exact hdisj.2.1
      · exact hdisj.2.2.1
      · exact hdisj.2.2.2.1
      · exact hdisj.2.1.symm
      · exact (hne rfl).elim
      · exact hdisj.2.2.2.2.1
      · exact hdisj.2.2.2.2.2.1
      · exact hdisj.2.2.1.symm
      · exact hdisj.2.2.2.2.1.symm
      · exact (hne rfl).elim
      · exact hdisj.2.2.2.2.2.2
      · exact hdisj.2.2.2.1.symm
      · exact hdisj.2.2.2.2.2.1.symm
      · exact hdisj.2.2.2.2.2.2.symm
      · exact (hne rfl).elim }⟩

/-- Bundled interior 3-face barycentric collar data for a strictly convex CCW triangle
`[w₀, w₁, w₂]`. -/
structure Face3Data {V' : Type*} (ν : V' → ℂ) (w₀ w₁ w₂ : V') where
  /-- Barycenter of the triangle used as common apex of the three collars. -/
  M : EuclideanSpace ℝ (Fin 2)
  /-- Each of the three barycentric subtriangles is non-degenerate. -/
  col_nondeg : ∀ k : Fin 3,
    let p := complexToPlanar (ν ([w₀, w₁, w₂][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂][(k.val + 1) % 3]'(Nat.mod_lt _ (by omega))))
    IsNonDegenerateTriangle p q M
  /-- Each open barycentric subtriangle lies inside `polyOpen ν [w₀, w₁, w₂]`. -/
  col_open : ∀ k : Fin 3,
    let p := complexToPlanar (ν ([w₀, w₁, w₂][k.val]))
    let q := complexToPlanar (ν ([w₀, w₁, w₂][(k.val + 1) % 3]'(Nat.mod_lt _ (by omega))))
    ∀ z ∈ openTriangle p q M, planarToComplex z ∈ polyOpen ν [w₀, w₁, w₂]
  /-- Distinct edges of the triangle receive pairwise-disjoint open collars. -/
  col_disj_col : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ →
    let p₁ := complexToPlanar (ν ([w₀, w₁, w₂][k₁.val]))
    let q₁ := complexToPlanar (ν ([w₀, w₁, w₂][(k₁.val + 1) % 3]'(Nat.mod_lt _ (by omega))))
    let p₂ := complexToPlanar (ν ([w₀, w₁, w₂][k₂.val]))
    let q₂ := complexToPlanar (ν ([w₀, w₁, w₂][(k₂.val + 1) % 3]'(Nat.mod_lt _ (by omega))))
    Disjoint (openTriangle p₁ q₁ M) (openTriangle p₂ q₂ M)

/-- Constructs `Face3Data` for any strictly convex CCW triangle `[w₀, w₁, w₂]`. -/
theorem exists_face3Data {V' : Type*} {ν : V' → ℂ} {w₀ w₁ w₂ : V'}
    (hL : IsStrictConvexPoly ν [w₀, w₁, w₂]) :
    Nonempty (Face3Data ν w₀ w₁ w₂) := by
  let P0 := complexToPlanar (ν w₀)
  let P1 := complexToPlanar (ν w₁)
  let P2 := complexToPlanar (ν w₂)
  have hpos : 0 < planarCross (P1 - P0) (P2 - P0) := by
    rw [← complexToPlanar_sub, ← complexToPlanar_sub, planarCross_complexToPlanar]
    simpa using hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp) (by simp)
  let M := (1 / 3 : ℝ) • P0 + (1 / 3 : ℝ) • P1 + (1 / 3 : ℝ) • P2
  have hbar := triangle_barycentric_collars hpos
  have htri_open : ∀ z ∈ openTriangle P0 P1 P2, planarToComplex z ∈ polyOpen ν [w₀, w₁, w₂] := by
    rintro z ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ i
    rw [planarToComplex_add, planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
      planarToComplex_smul, planarToComplex_complexToPlanar, planarToComplex_complexToPlanar,
      planarToComplex_complexToPlanar]
    have hsub : (α • ν w₀ + β • ν w₁ + γ • ν w₂) - ν ([w₀, w₁, w₂][i.val]) =
        α • (ν w₀ - ν ([w₀, w₁, w₂][i.val])) + β • (ν w₁ - ν ([w₀, w₁, w₂][i.val])) +
        γ • (ν w₂ - ν ([w₀, w₁, w₂][i.val])) := by
      have h1 : ν ([w₀, w₁, w₂][i.val]) = (α + β + γ) • ν ([w₀, w₁, w₂][i.val]) := by
        rw [hsum, one_smul]
      rw [add_smul, add_smul] at h1
      calc α • ν w₀ + β • ν w₁ + γ • ν w₂ - ν ([w₀, w₁, w₂][i.val])
          = α • ν w₀ + β • ν w₁ + γ • ν w₂ -
            (α • ν ([w₀, w₁, w₂][i.val]) + β • ν ([w₀, w₁, w₂][i.val]) +
              γ • ν ([w₀, w₁, w₂][i.val])) := by rw [← h1]
        _ = _ := by simp only [smul_sub]; abel
    rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
      cross2D_smul_right]
    have hc0 := hL.vertex_mem_polyClosed ⟨0, by simp⟩ i
    have hc1 := hL.vertex_mem_polyClosed ⟨1, by simp⟩ i
    have hc2 := hL.vertex_mem_polyClosed ⟨2, by simp⟩ i
    fin_cases i
    · have hp := hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp) (by simp)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
        List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hc1 hp ⊢
      nlinarith [mul_nonneg hα.le hc0, mul_nonneg hβ.le hc1, mul_pos hγ hp]
    · have hp := hL.2.2 ⟨1, by simp⟩ ⟨0, by simp⟩ (by simp) (by simp)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
        List.getElem_cons_zero, List.getElem_cons_succ] at hc1 hc2 hp ⊢
      nlinarith [mul_pos hα hp, mul_nonneg hβ.le hc1, mul_nonneg hγ.le hc2]
    · have hp := hL.2.2 ⟨2, by simp⟩ ⟨1, by simp⟩ (by simp) (by simp)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
        List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hc2 hp ⊢
      nlinarith [mul_nonneg hα.le hc0, mul_pos hβ hp, mul_nonneg hγ.le hc2]
  refine ⟨{
    M := M
    col_nondeg := fun k ↦ by
      fin_cases k
      · exact hbar.1.1.ne'
      · exact hbar.1.2.1.ne'
      · exact hbar.1.2.2.ne'
    col_open := fun k z hz ↦ by
      fin_cases k
      · exact htri_open z (hbar.2.1.1 hz)
      · exact htri_open z (hbar.2.1.2.1 hz)
      · exact htri_open z (hbar.2.1.2.2 hz)
    col_disj_col := fun k₁ k₂ hne ↦ by
      fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · exact hbar.2.2.1
      · exact hbar.2.2.2.2.symm
      · exact hbar.2.2.1.symm
      · exact (hne rfl).elim
      · exact hbar.2.2.2.1
      · exact hbar.2.2.2.2
      · exact hbar.2.2.2.1.symm
      · exact (hne rfl).elim }⟩

end ThreeConnectedHelpers

end Papers.arxiv_2410_12083
