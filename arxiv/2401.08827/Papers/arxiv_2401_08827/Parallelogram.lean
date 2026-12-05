module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Quadrilateral

import Mathlib.Tactic.Linarith

/-!
# Planar Parallelograms and Equable Polygons

This module develops the affine, metric, and planar Euclidean geometry of parallelograms and
equable polygons in `EuclideanSpace ℝ (Fin 2)`, providing the foundational geometry for
Christian Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*
(`arXiv:2401.08827v1`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Parallelograms (`IsParallelogram`)**: `IsParallelogram`, `isParallelogram_def`,
  `isParallelogram_iff`, cyclic/reversal/affine symmetries (`isParallelogram_rotate_iff`,
  `isParallelogram_reverse_iff`, `IsParallelogram.map_affineEquiv`,
  `isParallelogram_map_affineIsometryEquiv_iff`), diagonal-midpoint bisection
  (`IsParallelogram.midpoint_diag_eq`), opposite-edge equalities, edge positivity
  (`IsParallelogram.edgeLength_pos`), perimeter formula (`IsParallelogram.perimeter_eq`),
  planar area/convexity theory (`isParallelogram_of_vectors`, `isParallelogram_of_span_vecs`,
  `IsParallelogram.signedArea_eq_areaForm`, `IsParallelogram.areaForm_ne_zero`,
  `IsParallelogram.isStrictlyPosConvex_or_reverse`, `IsParallelogram.enclosedRegion_eq_hull`,
  `IsParallelogram.measureReal_enclosedRegion_eq_abs_areaForm`,
  `IsParallelogram.measureReal_enclosedRegion_pos`), and the parallelogram law
  (`IsParallelogram.dist_diag_sq_add_diag_sq`).
- **Equable polygons (`IsEquable`)**: `IsEquable`, `isEquable_def`, `isEquable_iff`,
  `isEquable_rotate_iff`, `isEquable_reverse_iff`,
  `measureReal_enclosedRegion_map_affineIsometryEquiv`, `isEquable_map_affineIsometryEquiv_iff`,
  and `IsParallelogram.isEquable_iff_areaForm`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open Polygon EuclideanGeometry MeasureTheory Module
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Parallelograms in Real Affine Torsors -/

section ParallelogramAffine

variable {V V' P P' : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- A `4`-gon `poly : Polygon P 4` in a real affine torsor is a **parallelogram** if it is simple
over `ℝ` and its opposite directed edges `0` and `2` sum to zero (`edgeVec 0 + edgeVec 2 = 0`). -/
def IsParallelogram (poly : Polygon P 4) : Prop :=
  poly.IsSimple ℝ ∧ poly.edgeVec 0 + poly.edgeVec 2 = 0

/-- Definitional unfolding of `IsParallelogram`. -/
theorem isParallelogram_def (poly : Polygon P 4) :
    IsParallelogram poly ↔ poly.IsSimple ℝ ∧ poly.edgeVec 0 + poly.edgeVec 2 = 0 :=
  Iff.rfl

/-- Characterization of `IsParallelogram`. -/
@[simp, grind =]
theorem isParallelogram_iff {poly : Polygon P 4} :
    IsParallelogram poly ↔ poly.IsSimple ℝ ∧ poly.edgeVec 0 + poly.edgeVec 2 = 0 :=
  Iff.rfl

/-- A parallelogram is simple over `ℝ`. -/
theorem IsParallelogram.isSimple {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.IsSimple ℝ :=
  h.1

omit [Module ℝ V] in
private lemma edgeVec_zero_add_two_iff_one_add_three (poly : Polygon P 4) :
    poly.edgeVec 0 + poly.edgeVec 2 = 0 ↔ poly.edgeVec 1 + poly.edgeVec 3 = 0 := by
  have hsum := poly.sum_edgeVec
  rw [Fin.sum_univ_four] at hsum
  constructor <;> intro h
  · calc poly.edgeVec 1 + poly.edgeVec 3
        = (poly.edgeVec 0 + poly.edgeVec 1 + poly.edgeVec 2 + poly.edgeVec 3) -
            (poly.edgeVec 0 + poly.edgeVec 2) := by abel
      _ = 0 := by rw [hsum, h, sub_zero]
  · calc poly.edgeVec 0 + poly.edgeVec 2
        = (poly.edgeVec 0 + poly.edgeVec 1 + poly.edgeVec 2 + poly.edgeVec 3) -
            (poly.edgeVec 1 + poly.edgeVec 3) := by abel
      _ = 0 := by rw [hsum, h, sub_zero]

/-- In any parallelogram `poly`, the opposite directed edges `1` and `3` sum to zero. -/
theorem IsParallelogram.edgeVec_one_add_three {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.edgeVec 1 + poly.edgeVec 3 = 0 :=
  (edgeVec_zero_add_two_iff_one_add_three poly).mp h.2

/-- In any parallelogram `poly`, `poly.edgeVec 2 = -poly.edgeVec 0`. -/
theorem IsParallelogram.edgeVec_two {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.edgeVec 2 = -poly.edgeVec 0 :=
  eq_neg_of_add_eq_zero_right h.2

/-- In any parallelogram `poly`, `poly.edgeVec 3 = -poly.edgeVec 1`. -/
theorem IsParallelogram.edgeVec_three {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.edgeVec 3 = -poly.edgeVec 1 :=
  eq_neg_of_add_eq_zero_right h.edgeVec_one_add_three

/-- Cyclic relabelling preserves and reflects the parallelogram property. -/
theorem isParallelogram_rotate_iff (poly : Polygon P 4) :
    IsParallelogram poly.rotate ↔ IsParallelogram poly := by
  rw [isParallelogram_iff, isParallelogram_iff, isSimple_rotate_iff]
  refine and_congr_right fun _ ↦ ?_
  have hr0 : poly.rotate.edgeVec 0 = poly.edgeVec 1 := by
    simpa only [finRotate_apply, Fin.reduceAdd] using poly.edgeVec_rotate 0
  have hr2 : poly.rotate.edgeVec 2 = poly.edgeVec 3 := by
    simpa only [finRotate_apply, Fin.reduceAdd] using poly.edgeVec_rotate 2
  rw [hr0, hr2, ← edgeVec_zero_add_two_iff_one_add_three]

/-- Reversing the cyclic order of vertices preserves and reflects the parallelogram property. -/
theorem isParallelogram_reverse_iff (poly : Polygon P 4) :
    IsParallelogram poly.reverse ↔ IsParallelogram poly := by
  rw [isParallelogram_iff, isParallelogram_iff, isSimple_reverse_iff]
  refine and_congr_right fun _ ↦ ?_
  have hr0 : poly.reverse.edgeVec 0 = -poly.edgeVec 3 := by
    rw [poly.edgeVec_reverse 0, show -finRotate 4 0 = 3 by decide]
  have hr2 : poly.reverse.edgeVec 2 = -poly.edgeVec 1 := by
    rw [poly.edgeVec_reverse 2, show -finRotate 4 2 = 1 by decide]
  rw [hr0, hr2, ← neg_add, neg_eq_zero, add_comm, ← edgeVec_zero_add_two_iff_one_add_three]

/-- Every real affine equivalence preserves `IsParallelogram`. -/
theorem IsParallelogram.map_affineEquiv [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P']
    {poly : Polygon P 4} (h : IsParallelogram poly) (f : P ≃ᵃ[ℝ] P') :
    IsParallelogram (poly.map f) := by
  rw [isParallelogram_iff]
  refine ⟨(isSimple_map_iff (f := f.toAffineMap) f.injective).mpr h.isSimple, ?_⟩
  have hm : poly.map f = poly.map f.toAffineMap := rfl
  rw [hm, edgeVec_map_affineMap, edgeVec_map_affineMap, ← map_add, h.2, map_zero]

/-- The two diagonals of a parallelogram share the same midpoint. -/
theorem IsParallelogram.midpoint_diag_eq {poly : Polygon P 4} (h : IsParallelogram poly) :
    midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
  apply vsub_left_cancel (p := poly 0)
  rw [midpoint_vsub, midpoint_vsub, vsub_self, smul_zero, zero_add]
  have h10 : poly 1 -ᵥ poly 0 = poly.edgeVec 0 := by simp [edgeVec_def, finRotate_apply]
  have h20 : poly 2 -ᵥ poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
    rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
    rw [add_comm, vsub_add_vsub_cancel]
  have h30 : poly 3 -ᵥ poly 0 = poly.edgeVec 1 := by
    have h3 : poly.edgeVec 3 = poly 0 -ᵥ poly 3 := by simp [edgeVec_def, finRotate_apply]
    rw [← neg_vsub_eq_vsub_rev, ← h3, h.edgeVec_three, neg_neg]
  rw [h20, h10, h30, smul_add]

end ParallelogramAffine

section ParallelogramMetric

variable {V P : Type*}

/-- Opposite edges `0` and `2` of a parallelogram have equal length. -/
theorem IsParallelogram.edgeLength_zero_eq_two
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]
    {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.edgeLength 0 = poly.edgeLength 2 := by
  rw [poly.edgeLength_eq_norm_edgeVec 0, poly.edgeLength_eq_norm_edgeVec 2, h.edgeVec_two,
    norm_neg]

/-- Opposite edges `1` and `3` of a parallelogram have equal length. -/
theorem IsParallelogram.edgeLength_one_eq_three
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]
    {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.edgeLength 1 = poly.edgeLength 3 := by
  rw [poly.edgeLength_eq_norm_edgeVec 1, poly.edgeLength_eq_norm_edgeVec 3, h.edgeVec_three,
    norm_neg]

/-- Every edge of a parallelogram in a metric affine torsor has strictly positive length. -/
theorem IsParallelogram.edgeLength_pos
    [AddCommGroup V] [Module ℝ V] [MetricSpace P] [AddTorsor V P]
    {poly : Polygon P 4} (h : IsParallelogram poly) (i : Fin 4) :
    0 < poly.edgeLength i :=
  (poly.hasNondegenerateEdges_iff_edgeLength_pos.mp h.isSimple.hasNondegenerateEdges) i

/-- The perimeter of a parallelogram equals `2 * (poly.edgeLength 0 + poly.edgeLength 1)`. -/
theorem IsParallelogram.perimeter_eq
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]
    {poly : Polygon P 4} (h : IsParallelogram poly) :
    poly.perimeter = 2 * (poly.edgeLength 0 + poly.edgeLength 1) := by
  rw [perimeter_def, Fin.sum_univ_four, ← h.edgeLength_zero_eq_two, ← h.edgeLength_one_eq_three]
  ring

end ParallelogramMetric

/-! ### Planar Parallelogram Theory in `EuclideanSpace ℝ (Fin 2)` -/

section ParallelogramPlane

private lemma isStrictlyPosConvex_of_edgeVec_add_and_areaForm_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : poly.edgeVec 0 + poly.edgeVec 2 = 0)
    (hpos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  set u := poly.edgeVec 0
  set v := poly.edgeVec 1
  have he2 : poly.edgeVec 2 = -u := eq_neg_of_add_eq_zero_right h02
  have he3 : poly.edgeVec 3 = -v :=
    eq_neg_of_add_eq_zero_right ((edgeVec_zero_add_two_iff_one_add_three poly).mp h02)
  have hu : poly 1 -ᵥ poly 0 = u := by simp [u, edgeVec_def, finRotate_apply]
  have hv : poly 2 -ᵥ poly 1 = v := by simp [v, edgeVec_def, finRotate_apply]
  have hp1 : poly 1 = poly 0 + u := (eq_vadd_iff_vsub_eq _ _ _).mpr hu |>.trans (add_comm _ _)
  have hp2 : poly 2 = poly 0 + u + v := by
    have h20 : poly 2 -ᵥ poly 0 = u + v := by
      rw [← vsub_add_vsub_cancel (poly 2) (poly 1) (poly 0), hu, hv, add_comm]
    calc poly 2 = (u + v) +ᵥ poly 0 := (eq_vadd_iff_vsub_eq _ _ _).mpr h20
      _ = poly 0 + u + v := by rw [vadd_eq_add]; abel
  have hp3 : poly 3 = poly 0 + v := by
    have h3 : poly.edgeVec 3 = poly 0 -ᵥ poly 3 := by simp [edgeVec_def, finRotate_apply]
    have h30 : poly 3 -ᵥ poly 0 = v := by rw [← neg_vsub_eq_vsub_rev, ← h3, he3, neg_neg]
    exact ((eq_vadd_iff_vsub_eq _ _ _).mpr h30).trans (add_comm _ _)
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    try exact absurd rfl hki
  all_goals try exact absurd (by decide) hkr
  · rw [show poly.edgeVec 0 = u from rfl, hp2, vsub_eq_sub,
      show poly 0 + u + v - poly 0 = u + v by abel, map_add,
      stdPlaneOrientation.areaForm_apply_self, zero_add]
    exact hpos
  · rw [show poly.edgeVec 0 = u from rfl, hp3, vsub_eq_sub, add_sub_cancel_left]
    exact hpos
  · rw [show poly.edgeVec 1 = v from rfl, hp1, vsub_eq_sub, sub_add_cancel_left, map_neg,
      stdPlaneOrientation.areaForm_swap, neg_neg]
    exact hpos
  · rw [show poly.edgeVec 1 = v from rfl, hp1, hp3, vsub_eq_sub,
      show poly 0 + v - (poly 0 + u) = v - u by abel, map_sub,
      stdPlaneOrientation.areaForm_apply_self, zero_sub, stdPlaneOrientation.areaForm_swap,
      neg_neg]
    exact hpos
  · rw [he2, hp2, vsub_eq_sub, show poly 0 - (poly 0 + u + v) = -(u + v) by abel]
    simp only [map_neg, LinearMap.neg_apply, map_add, stdPlaneOrientation.areaForm_apply_self]
    linarith
  · rw [he2, hp1, hp2, vsub_eq_sub, show poly 0 + u - (poly 0 + u + v) = -v by abel]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact hpos
  · rw [he3, hp1, hp3, vsub_eq_sub, show poly 0 + u - (poly 0 + v) = u - v by abel,
      map_neg, LinearMap.neg_apply, map_sub, stdPlaneOrientation.areaForm_apply_self, sub_zero,
      stdPlaneOrientation.areaForm_swap, neg_neg]
    exact hpos
  · rw [he3, hp2, hp3, vsub_eq_sub, show poly 0 + u + v - (poly 0 + v) = u by abel,
      map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, neg_neg]
    exact hpos

/-- Construct a planar parallelogram from opposite-edge cancellation and nonvanishing `areaForm`. -/
theorem isParallelogram_of_vectors {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : poly.edgeVec 0 + poly.edgeVec 2 = 0)
    (harea : stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ≠ 0) :
    IsParallelogram poly := by
  refine ⟨?_, h02⟩
  rcases harea.lt_or_gt with hneg | hpos
  · have h13 := (edgeVec_zero_add_two_iff_one_add_three poly).mp h02
    have hrev0 : poly.reverse.edgeVec 0 = -poly.edgeVec 3 := by
      rw [poly.edgeVec_reverse 0, show -finRotate 4 0 = 3 by decide]
    have hrev1 : poly.reverse.edgeVec 1 = -poly.edgeVec 2 := by
      rw [poly.edgeVec_reverse 1, show -finRotate 4 1 = 2 by decide]
    have hrev2 : poly.reverse.edgeVec 2 = -poly.edgeVec 1 := by
      rw [poly.edgeVec_reverse 2, show -finRotate 4 2 = 1 by decide]
    have hrev02 : poly.reverse.edgeVec 0 + poly.reverse.edgeVec 2 = 0 := by
      rw [hrev0, hrev2, ← neg_add, add_comm, h13, neg_zero]
    have hrev_pos : 0 < stdPlaneOrientation.areaForm
        (poly.reverse.edgeVec 0) (poly.reverse.edgeVec 1) := by
      rw [hrev0, hrev1, eq_neg_of_add_eq_zero_right h02, eq_neg_of_add_eq_zero_right h13,
        neg_neg, neg_neg, stdPlaneOrientation.areaForm_swap]
      linarith
    exact (isSimple_reverse_iff poly).mp
      (isStrictlyPosConvex_of_edgeVec_add_and_areaForm_pos hrev02 hrev_pos).isSimple
  · exact (isStrictlyPosConvex_of_edgeVec_add_and_areaForm_pos h02 hpos).isSimple

/-- Construct the planar parallelogram spanned from basepoint `p₀` by linearly independent vectors
`u` and `v`, with vertices `![p₀, p₀ + u, p₀ + u + v, p₀ + v]`, `edgeVec 0 = u`, and
`edgeVec 1 = v`. -/
theorem isParallelogram_of_span_vecs (p₀ : EuclideanSpace ℝ (Fin 2))
    {u v : EuclideanSpace ℝ (Fin 2)} (harea : stdPlaneOrientation.areaForm u v ≠ 0) :
    IsParallelogram ⟨![p₀, p₀ + u, p₀ + u + v, p₀ + v]⟩ := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![p₀, p₀ + u, p₀ + u + v, p₀ + v]⟩
  have he0 : poly.edgeVec 0 = u := by
    simp [poly, edgeVec_def, finRotate_apply]
  have he1 : poly.edgeVec 1 = v := by
    simp [poly, edgeVec_def, finRotate_apply]
  have he2 : poly.edgeVec 2 = -u := by
    simp [poly, edgeVec_def, finRotate_apply]
  exact isParallelogram_of_vectors (by rw [he0, he2, add_neg_cancel])
    (by rw [he0, he1]; exact harea)

/-- For any planar parallelogram, `poly.signedArea stdPlaneOrientation` equals
`stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)`. -/
theorem IsParallelogram.signedArea_eq_areaForm {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    poly.signedArea stdPlaneOrientation =
      stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) := by
  rw [poly.signedArea_four_eq_adj stdPlaneOrientation]
  have he0 : poly 1 -ᵥ poly 0 = poly.edgeVec 0 := by simp [edgeVec_def, finRotate_apply]
  have he1 : poly 2 -ᵥ poly 1 = poly.edgeVec 1 := by simp [edgeVec_def, finRotate_apply]
  have he2 : poly 3 -ᵥ poly 2 = poly.edgeVec 2 := by simp [edgeVec_def, finRotate_apply]
  have he3 : poly 0 -ᵥ poly 3 = poly.edgeVec 3 := by simp [edgeVec_def, finRotate_apply]
  rw [he0, he1, he2, he3, h.edgeVec_two, h.edgeVec_three]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  ring

/-- The adjacent-edge area form of a planar parallelogram is nonzero. -/
theorem IsParallelogram.areaForm_ne_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ≠ 0 := by
  intro hzero
  set u := poly.edgeVec 0
  set v := poly.edgeVec 1
  have hu_eq : poly 1 -ᵥ poly 0 = u := by simp [u, edgeVec_def, finRotate_apply]
  have hv_eq0 : poly 2 -ᵥ poly 1 = v := by simp [v, edgeVec_def, finRotate_apply]
  have hu0 : u ≠ 0 := fun hu ↦ h.isSimple.hasNondegenerateEdges 0 (by
    have : poly 0 = poly 1 := (vsub_eq_zero_iff_eq.mp (hu_eq.trans hu)).symm
    simpa only [finRotate_apply, Fin.reduceAdd] using this)
  have hv0 : v ≠ 0 := fun hv ↦ h.isSimple.hasNondegenerateEdges 1 (by
    have : poly 1 = poly 2 := (vsub_eq_zero_iff_eq.mp (hv_eq0.trans hv)).symm
    simpa only [finRotate_apply, Fin.reduceAdd] using this)
  have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hdecomp : ‖u‖ ^ 2 • v = ⟪u, v⟫ • u +
      stdPlaneOrientation.areaForm u v • stdPlaneOrientation.rightAngleRotation u := by
    apply ext_inner_left ℝ
    intro y
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      stdPlaneOrientation.inner_rightAngleRotation_right, stdPlaneOrientation.areaForm_swap y u,
      neg_neg, real_inner_comm v y, real_inner_comm u y]
    linarith [stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u v y]
  rw [hzero, zero_smul, add_zero] at hdecomp
  set c : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2
  have hv_eq : v = c • u := by
    dsimp [c]
    rw [div_eq_inv_mul, mul_smul, ← hdecomp, smul_smul, inv_mul_cancel₀ hu_norm_pos.ne', one_smul]
  have hc_ne : c ≠ 0 := fun hc ↦ hv0 (by rwa [hc, zero_smul] at hv_eq)
  have hp1 : poly 1 = u +ᵥ poly 0 := (eq_vadd_iff_vsub_eq _ _ _).mpr hu_eq
  have hp2 : poly 2 = (1 + c) • u +ᵥ poly 0 := by
    calc poly 2 = c • u +ᵥ poly 1 := (eq_vadd_iff_vsub_eq _ _ _).mpr (hv_eq0.trans hv_eq)
      _ = (c • u + u) +ᵥ poly 0 := by rw [hp1, vadd_vadd]
      _ = (1 + c) • u +ᵥ poly 0 := by rw [add_smul, one_smul, add_comm]
  have hp3 : poly 3 = c • u +ᵥ poly 0 := by
    have h3 : poly.edgeVec 3 = poly 0 -ᵥ poly 3 := by simp [edgeVec_def, finRotate_apply]
    refine (eq_vadd_iff_vsub_eq _ _ _).mpr ?_
    rw [← neg_vsub_eq_vsub_rev, ← h3, h.edgeVec_three, neg_neg]; exact hv_eq
  have hline0 : ∀ t : ℝ, AffineMap.lineMap (poly 0) (poly 1) t = t • u +ᵥ poly 0 := fun t ↦ by
    rw [AffineMap.lineMap_apply, hp1, vadd_vsub]
  have hline1 : ∀ t : ℝ, AffineMap.lineMap (poly 1) (poly 2) t = (1 + t * c) • u +ᵥ poly 0 :=
    fun t ↦ by
      rw [AffineMap.lineMap_apply, hp2, hp1, vadd_vsub_vadd_cancel_right, vadd_vadd]
      congr 1; module
  have hline3 : ∀ t : ℝ, AffineMap.lineMap (poly 3) (poly 0) t = ((1 - t) * c) • u +ᵥ poly 0 :=
    fun t ↦ by
      rw [AffineMap.lineMap_apply, hp3, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, vadd_vadd]
      congr 1; module
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · by_cases hc1 : c < -1
    · have h0_mem1 : poly 0 ∈ poly.edgeSet ℝ 1 := by
        rw [edgeSet_eq_image_edgePath]
        refine ⟨-c⁻¹, ⟨by rw [← inv_neg]; exact inv_nonneg.mpr (by linarith),
          by rw [← inv_neg]; exact inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
        change AffineMap.lineMap (poly 1) (poly (finRotate 4 1)) (-c⁻¹) = poly 0
        rw [show finRotate 4 1 = 2 by decide, hline1,
          show 1 + (-c⁻¹) * c = 0 by field_simp [hc_neg.ne]; ring, zero_smul, zero_vadd]
      rcases h.isSimple.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 1)
          (poly.apply_mem_edgeSet_self ℝ 0) h0_mem1 with ⟨_, h01⟩ | ⟨h02', _⟩
      · exact h.isSimple.hasNondegenerateEdges 0 (by simpa [finRotate_apply] using h01)
      · exact absurd h02' (by decide)
    · have hc_ge : -1 ≤ c := le_of_not_gt hc1
      have h2_mem0 : poly 2 ∈ poly.edgeSet ℝ 0 := by
        rw [edgeSet_eq_image_edgePath]
        refine ⟨1 + c, ⟨by linarith, by linarith⟩, ?_⟩
        change AffineMap.lineMap (poly 0) (poly (finRotate 4 0)) (1 + c) = poly 2
        rw [show finRotate 4 0 = 1 by decide, hline0, hp2]
      have h2_mem1 : poly 2 ∈ poly.edgeSet ℝ 1 := by
        simpa only [finRotate_apply, Fin.reduceAdd] using poly.apply_finRotate_mem_edgeSet ℝ 1
      rcases h.isSimple.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 1)
          h2_mem0 h2_mem1 with ⟨_, h21⟩ | ⟨h02', _⟩
      · exact h.isSimple.hasNondegenerateEdges 1 (by simpa [finRotate_apply] using h21.symm)
      · exact absurd h02' (by decide)
  · by_cases hc1 : c ≤ 1
    · have h3_mem0 : poly 3 ∈ poly.edgeSet ℝ 0 := by
        rw [edgeSet_eq_image_edgePath]
        refine ⟨c, ⟨hc_pos.le, hc1⟩, ?_⟩
        change AffineMap.lineMap (poly 0) (poly (finRotate 4 0)) c = poly 3
        rw [show finRotate 4 0 = 1 by decide, hline0, hp3]
      have h3_mem2 : poly 3 ∈ poly.edgeSet ℝ 2 := by
        simpa only [finRotate_apply, Fin.reduceAdd] using poly.apply_finRotate_mem_edgeSet ℝ 2
      rcases h.isSimple.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 2)
          h3_mem0 h3_mem2 with ⟨h21, _⟩ | ⟨h03, _⟩
      · exact absurd h21 (by decide)
      · exact absurd h03 (by decide)
    · have hc_gt : 1 < c := lt_of_not_ge hc1
      have h1_mem3 : poly 1 ∈ poly.edgeSet ℝ 3 := by
        rw [edgeSet_eq_image_edgePath]
        refine ⟨1 - c⁻¹, ⟨by linarith [inv_le_one_of_one_le₀ hc_gt.le],
          by linarith [inv_nonneg.mpr hc_pos.le]⟩, ?_⟩
        change AffineMap.lineMap (poly 3) (poly (finRotate 4 3)) (1 - c⁻¹) = poly 1
        rw [show finRotate 4 3 = 0 by decide, hline3, hp1,
          show (1 - (1 - c⁻¹)) * c = 1 by field_simp [hc_pos.ne']; ring, one_smul]
      have h1_mem0 : poly 1 ∈ poly.edgeSet ℝ 0 := by
        simpa only [finRotate_apply, Fin.reduceAdd] using poly.apply_finRotate_mem_edgeSet ℝ 0
      rcases h.isSimple.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 3)
          h1_mem0 h1_mem3 with ⟨h31, _⟩ | ⟨_, h10⟩
      · exact absurd h31 (by decide)
      · exact h.isSimple.hasNondegenerateEdges 0 (by simpa [finRotate_apply] using h10.symm)

/-- Every planar parallelogram is strictly positively convex under `stdPlaneOrientation`, either
directly or after reversing vertex cyclic order. -/
theorem IsParallelogram.isStrictlyPosConvex_or_reverse
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) :
    poly.IsStrictlyPosConvex stdPlaneOrientation ∨
      poly.reverse.IsStrictlyPosConvex stdPlaneOrientation := by
  rcases h.areaForm_ne_zero.lt_or_gt with hneg | hpos
  · right
    have hrev : IsParallelogram poly.reverse := (isParallelogram_reverse_iff poly).mpr h
    have hrev_pos : 0 < stdPlaneOrientation.areaForm
        (poly.reverse.edgeVec 0) (poly.reverse.edgeVec 1) := by
      have hrev0 : poly.reverse.edgeVec 0 = -poly.edgeVec 3 := by
        rw [poly.edgeVec_reverse 0, show -finRotate 4 0 = 3 by decide]
      have hrev1 : poly.reverse.edgeVec 1 = -poly.edgeVec 2 := by
        rw [poly.edgeVec_reverse 1, show -finRotate 4 1 = 2 by decide]
      rw [hrev0, hrev1, h.edgeVec_two, h.edgeVec_three, neg_neg, neg_neg,
        stdPlaneOrientation.areaForm_swap]
      linarith
    exact isStrictlyPosConvex_of_edgeVec_add_and_areaForm_pos hrev.2 hrev_pos
  · left
    exact isStrictlyPosConvex_of_edgeVec_add_and_areaForm_pos h.2 hpos

/-- For any planar parallelogram, its closed Jordan enclosed region equals its convex hull. -/
theorem IsParallelogram.enclosedRegion_eq_hull {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    poly.enclosedRegion = poly.hull ℝ := by
  rcases h.isStrictlyPosConvex_or_reverse with hconv | hconv
  · exact hconv.enclosedRegion_eq_hull
  · rw [← poly.enclosedRegion_reverse, ← poly.hull_reverse]
    exact hconv.enclosedRegion_eq_hull

/-- The Lebesgue area of the enclosed region of a planar parallelogram equals
`|stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)|`. -/
theorem IsParallelogram.measureReal_enclosedRegion_eq_abs_areaForm
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) :
    MeasureTheory.volume.real poly.enclosedRegion =
      |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| := by
  rw [h.isSimple.measureReal_enclosedRegion_eq_abs_signedArea, h.signedArea_eq_areaForm]

/-- Every planar parallelogram has strictly positive enclosed Lebesgue area. -/
theorem IsParallelogram.measureReal_enclosedRegion_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) :
    0 < MeasureTheory.volume.real poly.enclosedRegion := by
  rw [h.measureReal_enclosedRegion_eq_abs_areaForm]
  exact abs_pos.mpr h.areaForm_ne_zero

/-- Characterization of planar parallelograms via opposite-edge cancellation and nonvanishing
adjacent-edge area form. -/
theorem isParallelogram_iff_edgeVec_add_and_areaForm_ne_zero
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsParallelogram poly ↔
      poly.edgeVec 0 + poly.edgeVec 2 = 0 ∧
        stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ≠ 0 :=
  ⟨fun h ↦ ⟨h.2, h.areaForm_ne_zero⟩, fun ⟨h02, harea⟩ ↦ isParallelogram_of_vectors h02 harea⟩

/-- **Parallelogram law**: the sum of the squared diagonal lengths equals twice the sum of the
squared adjacent side lengths. -/
theorem IsParallelogram.dist_diag_sq_add_diag_sq {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {poly : Polygon P 4} (h : IsParallelogram poly) :
    dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 =
      2 * (poly.edgeLength 0 ^ 2 + poly.edgeLength 1 ^ 2) := by
  have hsum := (sum_edgeLength_sq_four_eq_diag_sq_iff poly).mpr h.midpoint_diag_eq
  rw [Fin.sum_univ_four, ← h.edgeLength_zero_eq_two, ← h.edgeLength_one_eq_three] at hsum
  linarith

/-- Any affine isometric equivalence preserves and reflects `IsParallelogram`. -/
theorem isParallelogram_map_affineIsometryEquiv_iff
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsParallelogram (poly.map f) ↔ IsParallelogram poly :=
  ⟨fun hq ↦ by
    have hback := hq.map_affineEquiv f.symm.toAffineEquiv
    have heq : (poly.map f).map f.symm.toAffineEquiv = poly := by ext i; simp [map_apply]
    rwa [heq] at hback,
   fun hp ↦ hp.map_affineEquiv f.toAffineEquiv⟩

end ParallelogramPlane

/-! ### Equable Polygons -/

section Equable

/-- A planar polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` is **equable** if its
perimeter equals the Lebesgue area of its closed Jordan enclosed region. -/
def IsEquable {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  poly.perimeter = MeasureTheory.volume.real poly.enclosedRegion

/-- Definitional unfolding of `IsEquable`. -/
theorem isEquable_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEquable poly ↔ poly.perimeter = MeasureTheory.volume.real poly.enclosedRegion :=
  Iff.rfl

/-- Characterization of `IsEquable`. -/
@[simp, grind =]
theorem isEquable_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsEquable poly ↔ poly.perimeter = MeasureTheory.volume.real poly.enclosedRegion :=
  Iff.rfl

/-- Cyclic vertex relabelling preserves and reflects equability. -/
theorem isEquable_rotate_iff {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEquable poly.rotate ↔ IsEquable poly := by
  simp only [isEquable_iff, perimeter_rotate, enclosedRegion_rotate]

/-- Orientation reversal preserves and reflects equability. -/
theorem isEquable_reverse_iff {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEquable poly.reverse ↔ IsEquable poly := by
  simp only [isEquable_iff, perimeter_reverse, enclosedRegion_reverse]

private lemma measurePreserving_affineIsometryEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving f volume volume := by
  have hfun : (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (fun y ↦ f 0 + y) ∘ f.linearIsometryEquiv := by
    funext x
    have hv : f x - f 0 = f.linearIsometryEquiv x := by
      simpa [AffineIsometryEquiv.coe_toAffineEquiv] using
        (f.toAffineEquiv.toAffineMap.linear_apply_vsub x 0).symm
    exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)
  rw [hfun]
  exact (measurePreserving_add_left volume (f 0)).comp f.linearIsometryEquiv.measurePreserving

private lemma connectedComponentIn_image_homeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (s : Set α) (x : α) :
    connectedComponentIn (e '' s) (e x) = e '' connectedComponentIn s x := by
  by_cases hx : x ∈ s
  · apply Set.Subset.antisymm
    · have hsub : e.symm '' connectedComponentIn (e '' s) (e x) ⊆ connectedComponentIn s x := by
        have hx' : e x ∈ e '' s := Set.mem_image_of_mem e hx
        refine (isPreconnected_connectedComponentIn.image e.symm
          e.symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨e x, mem_connectedComponentIn hx', e.symm_apply_apply x⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨u, hu, huy⟩ := connectedComponentIn_subset _ _ hy
        rwa [← huy, e.symm_apply_apply]
      intro y hy
      exact ⟨e.symm y, hsub (Set.mem_image_of_mem e.symm hy), e.apply_symm_apply y⟩
    · exact (isPreconnected_connectedComponentIn.image e
        e.continuous.continuousOn).subset_connectedComponentIn
        (Set.mem_image_of_mem e (mem_connectedComponentIn hx))
        (Set.image_mono (connectedComponentIn_subset s x))
  · have hx' : e x ∉ e '' s := fun h ↦ hx ((e.injective.mem_set_image).mp h)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hx', Set.image_empty]

/-- Any affine isometric equivalence of `EuclideanSpace ℝ (Fin 2)` preserves the Lebesgue area
of `poly.enclosedRegion`. -/
theorem measureReal_enclosedRegion_map_affineIsometryEquiv {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume.real (poly.map f).enclosedRegion =
      MeasureTheory.volume.real poly.enclosedRegion := by
  let g : ℂ ≃ᵃⁱ[ℝ] ℂ :=
    planeToComplexL2.symm.toAffineIsometryEquiv.trans
      (f.trans planeToComplexL2.toAffineIsometryEquiv)
  have hg_comm : ∀ x : EuclideanSpace ℝ (Fin 2),
      planeToComplexL2 (f x) = g (planeToComplexL2 x) := fun x ↦ by simp [g]
  have hbd : ((poly.map f).map planeToComplexL2).boundary ℝ =
      g '' (poly.map planeToComplexL2).boundary ℝ := by
    have hpoly_eq : (poly.map f).map planeToComplexL2 =
        (poly.map planeToComplexL2).map g.toAffineMap := by ext i; simp [map_apply, hg_comm]
    rw [hpoly_eq, boundary_map]; rfl
  have hfilled : ∀ (K : Set ℂ) (z : ℂ),
      g z ∈ TauCeti.filledHull (g '' K) ↔ z ∈ TauCeti.filledHull K := fun K z ↦ by
    rw [TauCeti.mem_filledHull_iff, TauCeti.mem_filledHull_iff]
    have hcompl : (g '' K)ᶜ = g '' Kᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_image]
      refine ⟨fun hw ↦ ⟨g.symm w, fun hmem ↦ hw ⟨g.symm w, hmem, g.apply_symm_apply w⟩,
        g.apply_symm_apply w⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact hu (g.injective huv ▸ hv)
    rw [hcompl, show (g : ℂ → ℂ) = g.toHomeomorph from rfl,
      connectedComponentIn_image_homeomorph g.toHomeomorph Kᶜ z]
    refine ⟨fun hb ↦ ?_, fun hb ↦ g.isometry.lipschitzWith.isBounded_image hb⟩
    have hsub : connectedComponentIn Kᶜ z =
        g.symm '' (g.toHomeomorph '' connectedComponentIn Kᶜ z) := by
      ext u; simp [g.symm_apply_apply]
    rw [hsub]
    exact g.symm.isometry.lipschitzWith.isBounded_image hb
  have hreg : (poly.map f).enclosedRegion = f.symm ⁻¹' poly.enclosedRegion := by
    ext x
    rw [enclosedRegion_eq_preimage_filledHull, Set.mem_preimage, Set.mem_preimage,
      enclosedRegion_eq_preimage_filledHull, Set.mem_preimage, hbd]
    have hxg : planeToComplexL2 x = g (planeToComplexL2 (f.symm x)) := by
      rw [← hg_comm, f.apply_symm_apply]
    rw [hxg, hfilled]
  rw [hreg, measureReal_def, measureReal_def,
    (measurePreserving_affineIsometryEquiv f.symm).measure_preimage
      poly.isClosed_enclosedRegion.measurableSet.nullMeasurableSet]

/-- Any affine isometric equivalence preserves and reflects equability unconditionally. -/
theorem isEquable_map_affineIsometryEquiv_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsEquable (poly.map f) ↔ IsEquable poly := by
  rw [isEquable_iff, isEquable_iff, perimeter_map_isometry f.isometry,
    measureReal_enclosedRegion_map_affineIsometryEquiv]

/-- A planar parallelogram is equable if and only if
`2 * (poly.edgeLength 0 + poly.edgeLength 1) =
|stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)|`. -/
theorem IsParallelogram.isEquable_iff_areaForm
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) :
    IsEquable poly ↔
      2 * (poly.edgeLength 0 + poly.edgeLength 1) =
        |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| := by
  rw [isEquable_iff, h.perimeter_eq, h.measureReal_enclosedRegion_eq_abs_areaForm]

end Equable

end Papers.arxiv_2401_08827
