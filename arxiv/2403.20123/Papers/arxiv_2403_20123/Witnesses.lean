module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   "Shadoks Approach to Knapsack Polygonal Packing", arXiv:2403.20123,
   https://arxiv.org/abs/2403.20123, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2024.84. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20123.CrossingGrid
public import Papers.arxiv_2403_20123.IntegerProgramming

import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs genuine concrete `TauCeti.SimplePolygon ℝ ℂ` instances (axis-parallel
rectangles of arbitrary positive dimensions and a non-convex L-shaped polyomino) and proves
unconditional joint-hypothesis non-vacuity witnesses for every major structure and theorem in this
formalization:

- `Papers.arxiv_2403_20123.mkRectPolygon`: canonical 4-vertex simple polygon for any rectangle
  `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), with exact proofs of `polyClosed`, `polyInterior`,
  `IsConvexSimplePolygon`, and `polyArea`.
- `Papers.arxiv_2403_20123.lShapePolygon`: 6-vertex **non-convex** L-shaped simple polygon
  (matching the polyomino items in `main.tex:210`), with proof of `¬ IsConvexSimplePolygon`.
- `Papers.arxiv_2403_20123.sample_touching_packing_witness`: multi-item feasible packing with
  edge-touching placements, proving boundary contact is allowed while interiors stay disjoint.
- `Papers.arxiv_2403_20123.sample_push_sequence_witness`: non-trivial 2-step push sequence.
- `Papers.arxiv_2403_20123.sample_crossing_edges_witness`: concrete transverse edge crossing.
- `Papers.arxiv_2403_20123.sample_dig_replace_witness`: concrete value-improving dig replacement.
- `Papers.arxiv_2403_20123.sample_grid_partition_witness`: concrete 2-cell grid decomposition.
- `Papers.arxiv_2403_20123.sample_mwis_ip_witness`: concrete unit-quantity MWIS / IP equivalence.
-/

public section

namespace Papers.arxiv_2403_20123

open Set

/-! ### Helper Lemmas for Horizontal and Vertical Axis-Aligned Segments -/

private lemma mem_affineSegment_horiz_iff {x₀ x₁ y : ℝ} (hx : x₀ < x₁) {z : ℂ} :
    z ∈ affineSegment ℝ (⟨x₀, y⟩ : ℂ) ⟨x₁, y⟩ ↔ x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ z.im = y := by
  rw [affineSegment_eq_segment, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(z.re - x₀) / (x₁ - x₀),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · have hne : x₁ - x₀ ≠ 0 := by linarith
      field_simp [hne]
      ring
    · linarith

private lemma mem_affineSegment_horiz_rev_iff {x₀ x₁ y : ℝ} (hx : x₀ < x₁) {z : ℂ} :
    z ∈ affineSegment ℝ (⟨x₁, y⟩ : ℂ) ⟨x₀, y⟩ ↔ x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ z.im = y := by
  rw [affineSegment_comm]
  exact mem_affineSegment_horiz_iff hx

private lemma mem_affineSegment_vert_iff {x y₀ y₁ : ℝ} (hy : y₀ < y₁) {z : ℂ} :
    z ∈ affineSegment ℝ (⟨x, y₀⟩ : ℂ) ⟨x, y₁⟩ ↔ z.re = x ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ := by
  rw [affineSegment_eq_segment, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(z.im - y₀) / (y₁ - y₀),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · linarith
    · have hne : y₁ - y₀ ≠ 0 := by linarith
      field_simp [hne]
      ring

private lemma mem_affineSegment_vert_rev_iff {x y₀ y₁ : ℝ} (hy : y₀ < y₁) {z : ℂ} :
    z ∈ affineSegment ℝ (⟨x, y₁⟩ : ℂ) ⟨x, y₀⟩ ↔ z.re = x ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ := by
  rw [affineSegment_comm]
  exact mem_affineSegment_vert_iff hy

/-! ### Axis-Parallel Rectangle as a Canonical `TauCeti.SimplePolygon ℝ ℂ` -/

/-- The 4-vertex polygon of the axis-parallel rectangle `[x₀, x₁] × [y₀, y₁]` in counter-clockwise
order. -/
@[expose]
public def rectPolygon (x₀ x₁ y₀ y₁ : ℝ) : Polygon ℂ 4 where
  vertices i :=
    match i.1 with
    | 0 => ⟨x₀, y₀⟩
    | 1 => ⟨x₁, y₀⟩
    | 2 => ⟨x₁, y₁⟩
    | _ => ⟨x₀, y₁⟩

private lemma mem_edgeSet_rectPolygon_iff (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁)
    (i : Fin 4) (z : ℂ) :
    z ∈ (rectPolygon x₀ x₁ y₀ y₁).edgeSet ℝ i ↔
      match i.1 with
      | 0 => x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ z.im = y₀
      | 1 => z.re = x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁
      | 2 => x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ z.im = y₁
      | _ => z.re = x₀ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ := by
  fin_cases i
  · exact mem_affineSegment_horiz_iff hx
  · exact mem_affineSegment_vert_iff hy
  · exact mem_affineSegment_horiz_rev_iff hx
  · exact mem_affineSegment_vert_rev_iff hy

/-- Every non-degenerate axis-parallel rectangle is a simple polygon. -/
public theorem rectPolygon_isSimple {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (rectPolygon x₀ x₁ y₀ y₁).IsSimple ℝ := by
  constructor
  · intro i heq
    fin_cases i
    · change (rectPolygon x₀ x₁ y₀ y₁).vertices 0 =
        (rectPolygon x₀ x₁ y₀ y₁).vertices (finRotate 4 0) at heq
      have hr : finRotate 4 0 = 1 := by decide
      rw [hr] at heq
      have hre := congrArg Complex.re heq
      change x₀ = x₁ at hre
      linarith
    · change (rectPolygon x₀ x₁ y₀ y₁).vertices 1 =
        (rectPolygon x₀ x₁ y₀ y₁).vertices (finRotate 4 1) at heq
      have hr : finRotate 4 1 = 2 := by decide
      rw [hr] at heq
      have him := congrArg Complex.im heq
      change y₀ = y₁ at him
      linarith
    · change (rectPolygon x₀ x₁ y₀ y₁).vertices 2 =
        (rectPolygon x₀ x₁ y₀ y₁).vertices (finRotate 4 2) at heq
      have hr : finRotate 4 2 = 3 := by decide
      rw [hr] at heq
      have hre := congrArg Complex.re heq
      change x₁ = x₀ at hre
      linarith
    · change (rectPolygon x₀ x₁ y₀ y₁).vertices 3 =
        (rectPolygon x₀ x₁ y₀ y₁).vertices (finRotate 4 3) at heq
      have hr : finRotate 4 3 = 0 := by decide
      rw [hr] at heq
      have him := congrArg Complex.im heq
      change y₁ = y₀ at him
      linarith
  · intro i j z hij hzi hzj
    rw [mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy i z] at hzi
    rw [mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy j z] at hzj
    fin_cases i <;> fin_cases j <;> simp only at hzi hzj
    · exact (hij rfl).elim
    · left; refine ⟨by decide, Complex.ext hzj.1 hzi.2.2⟩
    · linarith [hzi.2.2, hzj.2.2]
    · right; refine ⟨by decide, Complex.ext hzj.1 hzi.2.2⟩
    · right; refine ⟨by decide, Complex.ext hzi.1 hzj.2.2⟩
    · exact (hij rfl).elim
    · left; refine ⟨by decide, Complex.ext hzi.1 hzj.2.2⟩
    · linarith [hzi.1, hzj.1]
    · linarith [hzi.2.2, hzj.2.2]
    · right; refine ⟨by decide, Complex.ext hzj.1 hzi.2.2⟩
    · exact (hij rfl).elim
    · left; refine ⟨by decide, Complex.ext hzj.1 hzi.2.2⟩
    · left; refine ⟨by decide, Complex.ext hzi.1 hzj.2.2⟩
    · linarith [hzi.1, hzj.1]
    · right; refine ⟨by decide, Complex.ext hzi.1 hzj.2.2⟩
    · exact (hij rfl).elim

/-- Canonical `TauCeti.SimplePolygon ℝ ℂ` for the axis-parallel rectangle
`[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
@[expose]
public def mkRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    TauCeti.SimplePolygon ℝ ℂ where
  numVertices := 4
  toPolygon := rectPolygon x₀ x₁ y₀ y₁
  isSimple := rectPolygon_isSimple hx hy

/-- Every open rectangle `rectOpen x₀ x₁ y₀ y₁` is open in `ℂ`. -/
public theorem isOpen_rectOpen (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (rectOpen x₀ x₁ y₀ y₁) := by
  have heq : rectOpen x₀ x₁ y₀ y₁ =
      (Complex.re ⁻¹' Set.Ioo x₀ x₁) ∩ (Complex.im ⁻¹' Set.Ioo y₀ y₁) := by
    ext z
    rw [mem_rectOpen_iff]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    tauto
  rw [heq]
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

/-- Exact interior of `rectBox x₀ x₁ y₀ y₁`. -/
public theorem interior_rectBox_eq (x₀ x₁ y₀ y₁ : ℝ) :
    interior (rectBox x₀ x₁ y₀ y₁) = rectOpen x₀ x₁ y₀ y₁ := by
  refine subset_antisymm (interior_rectBox_subset_rectOpen x₀ x₁ y₀ y₁) ?_
  refine interior_maximal ?_ (isOpen_rectOpen x₀ x₁ y₀ y₁)
  intro z hz
  rcases mem_rectOpen_iff.mp hz with ⟨h1, h2, h3, h4⟩
  exact mem_rectBox_iff.mpr ⟨h1.le, h2.le, h3.le, h4.le⟩

/-- Exact frontier of `rectBox x₀ x₁ y₀ y₁` equals the boundary of `mkRectPolygon hx hy`. -/
public theorem frontier_rectBox_eq_polyBoundary {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (rectBox x₀ x₁ y₀ y₁) = polyBoundary (mkRectPolygon hx hy) := by
  rw [frontier, (isClosed_rectBox x₀ x₁ y₀ y₁).closure_eq, interior_rectBox_eq, polyBoundary_eq,
    mkRectPolygon, Polygon.boundary]
  ext z
  simp only [Set.mem_sdiff, mem_rectBox_iff, mem_rectOpen_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
    push Not at hnot
    by_cases hre0 : z.re = x₀
    · exact ⟨3, (mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy 3 z).mpr ⟨hre0, h3, h4⟩⟩
    · by_cases hre1 : z.re = x₁
      · exact ⟨1, (mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy 1 z).mpr ⟨hre1, h3, h4⟩⟩
      · by_cases him0 : z.im = y₀
        · exact ⟨0, (mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy 0 z).mpr ⟨h1, h2, him0⟩⟩
        · have him1 : z.im = y₁ := by
            have hlt1 : x₀ < z.re := lt_of_le_of_ne h1 (Ne.symm hre0)
            have hlt2 : z.re < x₁ := lt_of_le_of_ne h2 hre1
            have hlt3 : y₀ < z.im := lt_of_le_of_ne h3 (Ne.symm him0)
            have hge := hnot hlt1 hlt2 hlt3
            linarith
          exact ⟨2, (mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy 2 z).mpr ⟨h1, h2, him1⟩⟩
  · rintro ⟨i, hi⟩
    rw [mem_edgeSet_rectPolygon_iff x₀ x₁ y₀ y₁ hx hy i z] at hi
    fin_cases i
    · rcases hi with ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h3.ge, by linarith⟩, fun h ↦ by linarith [h.2.2.1, h3]⟩
    · rcases hi with ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, h1.le, h2, h3⟩, fun h ↦ by linarith [h.2.1, h1]⟩
    · rcases hi with ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, by linarith, h3.le⟩, fun h ↦ by linarith [h.2.2.2, h3]⟩
    · rcases hi with ⟨h1, h2, h3⟩
      exact ⟨⟨h1.ge, by linarith, h2, h3⟩, fun h ↦ by linarith [h.1, h1]⟩

/-- The closed Jordan region of `mkRectPolygon hx hy` equals `rectBox x₀ x₁ y₀ y₁`. -/
public theorem polyClosed_mkRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    polyClosed (mkRectPolygon hx hy) = rectBox x₀ x₁ y₀ y₁ := by
  have hfr := frontier_rectBox_eq_polyBoundary hx hy
  have hJ : TauCeti.IsJordanCurve (frontier (rectBox x₀ x₁ y₀ y₁)) := by
    rw [hfr]
    exact polyBoundary_isJordanCurve (mkRectPolygon hx hy)
  have hcomp : IsCompact (rectBox x₀ x₁ y₀ y₁) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_rectBox x₀ x₁ y₀ y₁) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨|x₀| + |x₁| + |y₀| + |y₁|, fun z hz ↦ ?_⟩
    rcases mem_rectBox_iff.mp hz with ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ |x₀| + |x₁| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁],
        by linarith [le_abs_self x₁, abs_nonneg x₀]⟩
    have him : |z.im| ≤ |y₀| + |y₁| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le y₀, abs_nonneg y₁],
        by linarith [le_abs_self y₁, abs_nonneg y₀]⟩
    have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hint : (interior (rectBox x₀ x₁ y₀ y₁)).Nonempty := by
    rw [interior_rectBox_eq]
    refine ⟨⟨(x₀ + x₁) / 2, (y₀ + y₁) / 2⟩, mem_rectOpen_iff.mpr ⟨by linarith, by linarith,
      by linarith, by linarith⟩⟩
  rw [polyClosed_eq, ← hfr]
  exact hJ.filledHull_frontier_eq hcomp hint

/-- The open Jordan interior of `mkRectPolygon hx hy` equals `rectOpen x₀ x₁ y₀ y₁`. -/
public theorem polyInterior_mkRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    polyInterior (mkRectPolygon hx hy) = rectOpen x₀ x₁ y₀ y₁ := by
  rw [← interior_polyClosed_eq, polyClosed_mkRectPolygon hx hy, interior_rectBox_eq]

/-- Every axis-parallel rectangle `mkRectPolygon hx hy` is a convex simple polygon. -/
public theorem isConvexSimplePolygon_mkRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    IsConvexSimplePolygon (mkRectPolygon hx hy) := by
  rw [isConvexSimplePolygon_iff, polyClosed_mkRectPolygon hx hy]
  exact convex_rectBox x₀ x₁ y₀ y₁

/-- Exact area of `mkRectPolygon hx hy` equals `(x₁ - x₀) * (y₁ - y₀)`. -/
public theorem polyArea_mkRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    polyArea (mkRectPolygon hx hy) = (x₁ - x₀) * (y₁ - y₀) := by
  rw [polyArea_eq_volume_real, polyClosed_mkRectPolygon hx hy, volume_real_rectBox hx.le hy.le]

/-! ### Non-Convex L-Shaped Polyomino Simple Polygon (`main.tex:210`) -/

/-- A 6-vertex L-shaped polyomino with vertices `(0,0), (2,0), (2,1), (1,1), (1,2), (0,2)`. -/
@[expose]
public def lShapePoly : Polygon ℂ 6 where
  vertices i :=
    match i.1 with
    | 0 => ⟨0, 0⟩
    | 1 => ⟨2, 0⟩
    | 2 => ⟨2, 1⟩
    | 3 => ⟨1, 1⟩
    | 4 => ⟨1, 2⟩
    | _ => ⟨0, 2⟩

private lemma mem_edgeSet_lShapePoly_iff (i : Fin 6) (z : ℂ) :
    z ∈ lShapePoly.edgeSet ℝ i ↔
      match i.1 with
      | 0 => 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = 0
      | 1 => z.re = 2 ∧ 0 ≤ z.im ∧ z.im ≤ 1
      | 2 => 1 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = 1
      | 3 => z.re = 1 ∧ 1 ≤ z.im ∧ z.im ≤ 2
      | 4 => 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 2
      | _ => z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 2 := by
  fin_cases i
  · exact mem_affineSegment_horiz_iff (by norm_num : (0 : ℝ) < 2)
  · exact mem_affineSegment_vert_iff (by norm_num : (0 : ℝ) < 1)
  · exact mem_affineSegment_horiz_rev_iff (by norm_num : (1 : ℝ) < 2)
  · exact mem_affineSegment_vert_iff (by norm_num : (1 : ℝ) < 2)
  · exact mem_affineSegment_horiz_rev_iff (by norm_num : (0 : ℝ) < 1)
  · exact mem_affineSegment_vert_rev_iff (by norm_num : (0 : ℝ) < 2)

/-- The L-shaped polyomino `lShapePoly` is a genuine simple polygon (`main.tex:210`). -/
@[expose]
public def lShapePolygon : TauCeti.SimplePolygon ℝ ℂ where
  numVertices := 6
  toPolygon := lShapePoly
  isSimple := by
    constructor
    · intro i heq
      fin_cases i
      · change lShapePoly.vertices 0 = lShapePoly.vertices (finRotate 6 0) at heq
        have hr : finRotate 6 0 = 1 := by decide
        rw [hr] at heq; have h := congrArg Complex.re heq; change (0 : ℝ) = 2 at h; norm_num at h
      · change lShapePoly.vertices 1 = lShapePoly.vertices (finRotate 6 1) at heq
        have hr : finRotate 6 1 = 2 := by decide
        rw [hr] at heq; have h := congrArg Complex.im heq; change (0 : ℝ) = 1 at h; norm_num at h
      · change lShapePoly.vertices 2 = lShapePoly.vertices (finRotate 6 2) at heq
        have hr : finRotate 6 2 = 3 := by decide
        rw [hr] at heq; have h := congrArg Complex.re heq; change (2 : ℝ) = 1 at h; norm_num at h
      · change lShapePoly.vertices 3 = lShapePoly.vertices (finRotate 6 3) at heq
        have hr : finRotate 6 3 = 4 := by decide
        rw [hr] at heq; have h := congrArg Complex.im heq; change (1 : ℝ) = 2 at h; norm_num at h
      · change lShapePoly.vertices 4 = lShapePoly.vertices (finRotate 6 4) at heq
        have hr : finRotate 6 4 = 5 := by decide
        rw [hr] at heq; have h := congrArg Complex.re heq; change (1 : ℝ) = 0 at h; norm_num at h
      · change lShapePoly.vertices 5 = lShapePoly.vertices (finRotate 6 5) at heq
        have hr : finRotate 6 5 = 0 := by decide
        rw [hr] at heq; have h := congrArg Complex.im heq; change (2 : ℝ) = 0 at h; norm_num at h
    · intro i j z hij hzi hzj
      rw [mem_edgeSet_lShapePoly_iff i z] at hzi
      rw [mem_edgeSet_lShapePoly_iff j z] at hzj
      fin_cases i <;> fin_cases j <;>
        (try exact (hij rfl).elim) <;>
        rcases hzi with ⟨a1, a2, a3⟩ <;> rcases hzj with ⟨b1, b2, b3⟩
      all_goals first
        | (left; refine ⟨by decide, Complex.ext ?_ ?_⟩ <;> dsimp only [lShapePoly] <;>
            norm_num <;> linarith)
        | (right; refine ⟨by decide, Complex.ext ?_ ?_⟩ <;> dsimp only [lShapePoly] <;>
            norm_num <;> linarith)
        | linarith

/-- The L-shaped polyomino `lShapePolygon` is strictly **non-convex**: `(3/2, 3/2)` is the midpoint
of vertices `(2, 1)` and `(1, 2)` yet lies outside `polyClosed lShapePolygon`. -/
public theorem not_isConvexSimplePolygon_lShapePolygon :
    ¬ IsConvexSimplePolygon lShapePolygon := by
  intro hconv
  have hK := isConvexSimplePolygon_iff.mp hconv
  have hv2 : (⟨2, 1⟩ : ℂ) ∈ polyClosed lShapePolygon := by
    refine polyBoundary_subset_polyClosed lShapePolygon ?_
    rw [polyBoundary_eq, lShapePolygon, Polygon.boundary, Set.mem_iUnion]
    exact ⟨2, (mem_edgeSet_lShapePoly_iff 2 ⟨2, 1⟩).mpr ⟨by norm_num, by norm_num, rfl⟩⟩
  have hv4 : (⟨1, 2⟩ : ℂ) ∈ polyClosed lShapePolygon := by
    refine polyBoundary_subset_polyClosed lShapePolygon ?_
    rw [polyBoundary_eq, lShapePolygon, Polygon.boundary, Set.mem_iUnion]
    exact ⟨4, (mem_edgeSet_lShapePoly_iff 4 ⟨1, 2⟩).mpr ⟨by norm_num, by norm_num, rfl⟩⟩
  have hmid : (⟨3 / 2, 3 / 2⟩ : ℂ) ∈ polyClosed lShapePolygon := by
    have hcomb := hK hv2 hv4 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have heq : (1 / 2 : ℝ) • (⟨2, 1⟩ : ℂ) + (1 / 2 : ℝ) • (⟨1, 2⟩ : ℂ) = ⟨3 / 2, 3 / 2⟩ := by
      apply Complex.ext <;> simp [Complex.real_smul] <;> norm_num
    rwa [heq] at hcomb
  let Q : Set ℂ := { z : ℂ | 1 < z.re ∧ 1 < z.im }
  have hQ_disj : Q ⊆ (polyBoundary lShapePolygon)ᶜ := by
    intro z hz hbd
    rw [polyBoundary_eq, lShapePolygon, Polygon.boundary, Set.mem_iUnion] at hbd
    rcases hbd with ⟨i, hi⟩
    rw [mem_edgeSet_lShapePoly_iff i z] at hi
    fin_cases i <;> simp only at hi <;> linarith [hz.1, hz.2]
  have hQ_conn : IsPreconnected Q := by
    refine Convex.isPreconnected fun a ha b hb u v hu hv huv ↦ ?_
    simp only [Q, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at ha hb ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      rw [hv1]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · constructor
      · have h1 := mul_lt_mul_of_pos_left ha.1 hu'
        have h2 := mul_le_mul_of_nonneg_left hb.1.le hv
        linarith
      · have h1 := mul_lt_mul_of_pos_left ha.2 hu'
        have h2 := mul_le_mul_of_nonneg_left hb.2.le hv
        linarith
  have hmid_Q : (⟨3 / 2, 3 / 2⟩ : ℂ) ∈ Q := ⟨by norm_num, by norm_num⟩
  have hQ_sub : Q ⊆ connectedComponentIn (polyBoundary lShapePolygon)ᶜ ⟨3 / 2, 3 / 2⟩ :=
    hQ_conn.subset_connectedComponentIn hmid_Q hQ_disj
  have hbd_cc : Bornology.IsBounded
      (connectedComponentIn (polyBoundary lShapePolygon)ᶜ ⟨3 / 2, 3 / 2⟩) := by
    rw [polyClosed_eq, TauCeti.mem_filledHull_iff] at hmid
    exact hmid
  have hQ_bd : Bornology.IsBounded Q := hbd_cc.subset hQ_sub
  rcases hQ_bd.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  let zbig : ℂ := ⟨max R 1 + 2, 2⟩
  have hzbig_Q : zbig ∈ Q := ⟨by linarith [le_max_right R 1], by norm_num⟩
  have hnorm : ‖zbig‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzbig_Q
  have hre : max R 1 + 2 ≤ ‖zbig‖ := by
    have := Complex.re_le_norm zbig
    simpa [zbig] using this
  linarith [le_max_left R 1]

/-! ### Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

/-- A concrete two-item-type `PackingInstance (Fin 2)` with a `4 × 3` convex rectangular container,
item `0` a `2 × 1` rectangle (value `5`, quantity `2`), and item `1` a `1 × 2` rectangle (value
`4`, quantity `2`). -/
public def sampleInstance : PackingInstance (Fin 2) where
  container := mkRectPolygon (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 3)
  container_convex := isConvexSimplePolygon_mkRectPolygon (by norm_num) (by norm_num)
  shape i :=
    match i.1 with
    | 0 => mkRectPolygon (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    | _ => mkRectPolygon (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  value i := match i.1 with | 0 => 5 | _ => 4
  quantity _ := 2

private lemma sample_container_eq :
    sampleInstance.container =
      mkRectPolygon (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 3) :=
  rfl

private lemma sample_shape0_eq :
    sampleInstance.shape 0 =
      mkRectPolygon (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) :=
  rfl

private lemma sample_shape1_eq :
    sampleInstance.shape 1 =
      mkRectPolygon (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) :=
  rfl

private lemma itemCount_singleton (p : Placement (Fin 2)) (i : Fin 2) :
    itemCount {p} i = if p.item = i then 1 else 0 := by
  have h : ({p} : Finset (Placement (Fin 2))) = insert p ∅ := rfl
  rw [h, itemCount_insert_of_notMem (Finset.notMem_empty _), itemCount_empty, zero_add]

private lemma sample_fit0 {x y : ℤ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    FitsInContainer sampleInstance ⟨0, (x, y)⟩ := by
  rw [fitsInContainer_iff]
  intro z hz
  have hmem := mem_translatedClosed_iff.mp hz
  change z - gridVecToComplex (x, y) ∈ polyClosed (sampleInstance.shape 0) at hmem
  rw [sample_shape0_eq, polyClosed_mkRectPolygon, mem_rectBox_iff] at hmem
  rw [sample_container_eq, polyClosed_mkRectPolygon, mem_rectBox_iff]
  simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im] at hmem
  have hx0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hx2' : (x : ℝ) ≤ 2 := by exact_mod_cast hx2
  have hy0' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy2' : (y : ℝ) ≤ 2 := by exact_mod_cast hy2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sample_fit1 {x y : ℤ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    FitsInContainer sampleInstance ⟨1, (x, y)⟩ := by
  rw [fitsInContainer_iff]
  intro z hz
  have hmem := mem_translatedClosed_iff.mp hz
  change z - gridVecToComplex (x, y) ∈ polyClosed (sampleInstance.shape 1) at hmem
  rw [sample_shape1_eq, polyClosed_mkRectPolygon, mem_rectBox_iff] at hmem
  rw [sample_container_eq, polyClosed_mkRectPolygon, mem_rectBox_iff]
  simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im] at hmem
  have hx0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hx3' : (x : ℝ) ≤ 3 := by exact_mod_cast hx3
  have hy0' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Joint non-vacuity witness for `IsFeasiblePacking`, touching boundaries, `totalValue`, and
`sum_polyArea_le_container_area`: three rectangles packed inside the `4 × 3` container with
touching boundaries (`⟨0, (0,0)⟩`, `⟨0, (2,0)⟩`, `⟨1, (0,1)⟩`) form a feasible packing of value
`14` and container area `12`. -/
public theorem sample_touching_packing_witness :
    let S : Finset (Placement (Fin 2)) := {⟨0, (0, 0)⟩, ⟨0, (2, 0)⟩, ⟨1, (0, 1)⟩}
    IsFeasiblePacking sampleInstance S ∧
    totalValue sampleInstance S = 14 ∧
    polyArea sampleInstance.container = 12 := by
  intro S
  have hno00_20 : ¬ ItemsOverlap sampleInstance ⟨0, (0, 0)⟩ ⟨0, (2, 0)⟩ := by
    rw [itemsOverlap_iff, not_not, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_translatedInterior_iff.mp hz1
    have h2 := mem_translatedInterior_iff.mp hz2
    change z - gridVecToComplex (0, 0) ∈ polyInterior (sampleInstance.shape 0) at h1
    change z - gridVecToComplex (2, 0) ∈ polyInterior (sampleInstance.shape 0) at h2
    rw [sample_shape0_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h1 h2
    simp only [Complex.sub_re, gridVecToComplex_re, Int.cast_zero, Int.cast_ofNat, sub_zero]
      at h1 h2
    linarith
  have hno00_01 : ¬ ItemsOverlap sampleInstance ⟨0, (0, 0)⟩ ⟨1, (0, 1)⟩ := by
    rw [itemsOverlap_iff, not_not, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_translatedInterior_iff.mp hz1
    have h2 := mem_translatedInterior_iff.mp hz2
    change z - gridVecToComplex (0, 0) ∈ polyInterior (sampleInstance.shape 0) at h1
    change z - gridVecToComplex (0, 1) ∈ polyInterior (sampleInstance.shape 1) at h2
    rw [sample_shape0_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h1
    rw [sample_shape1_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h2
    simp only [Complex.sub_im, gridVecToComplex_im, Int.cast_zero, Int.cast_one, sub_zero] at h1 h2
    linarith
  have hno20_01 : ¬ ItemsOverlap sampleInstance ⟨0, (2, 0)⟩ ⟨1, (0, 1)⟩ := by
    rw [itemsOverlap_iff, not_not, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_translatedInterior_iff.mp hz1
    have h2 := mem_translatedInterior_iff.mp hz2
    change z - gridVecToComplex (2, 0) ∈ polyInterior (sampleInstance.shape 0) at h1
    change z - gridVecToComplex (0, 1) ∈ polyInterior (sampleInstance.shape 1) at h2
    rw [sample_shape0_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h1
    rw [sample_shape1_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h2
    simp only [Complex.sub_re, gridVecToComplex_re, Int.cast_zero, Int.cast_ofNat, sub_zero]
      at h1 h2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [isFeasiblePacking_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact sample_fit0 (by omega) (by omega) (by omega) (by omega)
      · exact sample_fit0 (by omega) (by omega) (by omega) (by omega)
      · exact sample_fit1 (by omega) (by omega) (by omega) (by omega)
    · intro p hp q hq hpq
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hno00_20
      · exact hno00_01
      · exact fun h ↦ hno00_20 (itemsOverlap_symm h)
      · exact (hpq rfl).elim
      · exact hno20_01
      · exact fun h ↦ hno00_01 (itemsOverlap_symm h)
      · exact fun h ↦ hno20_01 (itemsOverlap_symm h)
      · exact (hpq rfl).elim
    · intro i
      have h1 : (⟨0, (0, 0)⟩ : Placement (Fin 2)) ∉
          ({⟨0, (2, 0)⟩, ⟨1, (0, 1)⟩} : Finset (Placement (Fin 2))) := by simp
      have h2 : (⟨0, (2, 0)⟩ : Placement (Fin 2)) ∉
          ({⟨1, (0, 1)⟩} : Finset (Placement (Fin 2))) := by simp
      change itemCount S i ≤ 2
      dsimp only [S]
      rw [itemCount_insert_of_notMem h1, itemCount_insert_of_notMem h2, itemCount_singleton]
      fin_cases i <;> decide
  · rw [totalValue_eq_sum]
    simp [S, sampleInstance]
  · rw [sample_container_eq, polyArea_mkRectPolygon]
    norm_num

/-- Non-vacuity witness for `PushStep` (`main.tex:125`): pushing item `0` (`2 × 1` rectangle)
rightward from `(0, 0)` to `(1, 0)` to `(2, 0)` in direction `u = (1, 0)` inside the `4 × 3`
container forms a genuine 2-step push chain. -/
public theorem sample_push_sequence_witness :
    PushStep sampleInstance ∅ 0 (1, 0) (0, 0) (1, 0) ∧
    PushStep sampleInstance ∅ 0 (1, 0) (1, 0) (2, 0) := by
  rw [pushStep_iff, pushStep_iff, validItemPos_iff, validItemPos_iff, validItemPos_iff]
  exact ⟨⟨⟨sample_fit0 (by omega) (by omega) (by omega) (by omega), by simp⟩,
    ⟨sample_fit0 (by omega) (by omega) (by omega) (by omega), by simp⟩, by decide⟩,
   ⟨⟨sample_fit0 (by omega) (by omega) (by omega) (by omega), by simp⟩,
    ⟨sample_fit0 (by omega) (by omega) (by omega) (by omega), by simp⟩, by decide⟩⟩

/-- Non-vacuity witness for `EdgesCrossTransversely` and
`not_disjoint_polyInterior_of_crossing_edges` (`main.tex:369`): squares `[0, 2] × [0, 2]` and
`[1, 3] × [1, 3]` cross transversely at `(1, 2)`. -/
public theorem sample_crossing_edges_witness :
    let P₁ := mkRectPolygon (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    let P₂ := mkRectPolygon (by norm_num : (1 : ℝ) < 3) (by norm_num : (1 : ℝ) < 3)
    EdgesCrossTransversely P₁ P₂ 2 3 ∧
    ¬ Disjoint (polyInterior P₁) (polyInterior P₂) := by
  intro P₁ P₂
  have hcross : EdgesCrossTransversely P₁ P₂ 2 3 := by
    rw [edgesCrossTransversely_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · apply Complex.ext
      · simp only [P₁, P₂, mkRectPolygon, Polygon.edgePath, AffineMap.lineMap_apply_module,
          Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        change (1 - (1 / 2 : ℝ)) * 2 + (1 / 2 : ℝ) * 0 = (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 1
        norm_num
      · simp only [P₁, P₂, mkRectPolygon, Polygon.edgePath, AffineMap.lineMap_apply_module,
          Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        change (1 - (1 / 2 : ℝ)) * 2 + (1 / 2 : ℝ) * 2 = (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 1
        norm_num
    · change ((0 : ℝ) - 2) * (1 - 3) - (2 - 2) * (1 - 1) ≠ 0
      norm_num
  exact ⟨hcross, not_disjoint_polyInterior_of_crossing_edges hcross⟩

/-- Non-vacuity witness for `digReplace_feasible` and `digReplace_value_ge` (`main.tex:246`):
replacing packed item `⟨1, (0, 0)⟩` (value `4`) by overlapping higher-value item `⟨0, (0, 0)⟩`
(value `5`) yields a feasible packing with strictly increased total value `5 > 4`. -/
public theorem sample_dig_replace_witness :
    let S : Finset (Placement (Fin 2)) := {⟨1, (0, 0)⟩}
    let p : Placement (Fin 2) := ⟨0, (0, 0)⟩
    IsFeasiblePacking sampleInstance S ∧
    IsFeasiblePacking sampleInstance (digReplace sampleInstance S p) ∧
    totalValue sampleInstance S < totalValue sampleInstance (digReplace sampleInstance S p) := by
  intro S p
  have hS_feas : IsFeasiblePacking sampleInstance S := by
    rw [isFeasiblePacking_iff]
    refine ⟨fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]
      exact sample_fit1 (by omega) (by omega) (by omega) (by omega), by simp [S], ?_⟩
    intro i
    change itemCount S i ≤ 2
    dsimp only [S]
    rw [itemCount_singleton]
    fin_cases i <;> decide
  have hover : ItemsOverlap sampleInstance p ⟨1, (0, 0)⟩ := by
    rw [itemsOverlap_iff, Set.not_disjoint_iff]
    refine ⟨⟨1 / 2, 1 / 2⟩, ?_, ?_⟩
    · rw [mem_translatedInterior_iff]
      change (⟨1 / 2, 1 / 2⟩ : ℂ) - gridVecToComplex (0, 0) ∈ polyInterior (sampleInstance.shape 0)
      rw [sample_shape0_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff]
      simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im,
        Int.cast_zero, sub_zero]
      norm_num
    · rw [mem_translatedInterior_iff]
      change (⟨1 / 2, 1 / 2⟩ : ℂ) - gridVecToComplex (0, 0) ∈ polyInterior (sampleInstance.shape 1)
      rw [sample_shape1_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff]
      simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im,
        Int.cast_zero, sub_zero]
      norm_num
  have hconf : conflictingItems sampleInstance S p = S := by
    ext q
    rw [mem_conflictingItems_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hq
      have hqeq : q = ⟨1, (0, 0)⟩ := Finset.mem_singleton.mp hq
      exact ⟨hq, hqeq ▸ hover⟩
  have hunpacked : itemCount S p.item < sampleInstance.quantity p.item := by
    change itemCount S 0 < 2
    dsimp only [S]
    rw [itemCount_singleton]
    decide
  have hfeas' := digReplace_feasible_of_unpacked sampleInstance hS_feas
    (sample_fit0 (by omega) (by omega) (by omega) (by omega)) hunpacked
  have hval := digReplace_totalValue sampleInstance S p
  rw [hconf] at hval
  have hvalS : totalValue sampleInstance S = 4 := by
    rw [totalValue_eq_sum]
    simp [S, sampleInstance]
  have hvalp : sampleInstance.value p.item = 5 := rfl
  exact ⟨hS_feas, hfeas', by omega⟩

/-- Non-vacuity witness for `grid_partition_union_feasible` (`main.tex:107`): partitioning the
`4 × 3` container into left cell `[0, 2] × [0, 3]` and right cell `[2, 4] × [0, 3]` with unit
item budgets per cell yields a globally feasible packing of total value `10`. -/
public theorem sample_grid_partition_witness :
    let S : Fin 2 → Finset (Placement (Fin 2)) := fun a ↦
      match a.1 with
      | 0 => {⟨0, (0, 0)⟩}
      | _ => {⟨0, (2, 0)⟩}
    IsFeasiblePacking sampleInstance (Finset.univ.biUnion S) ∧
    totalValue sampleInstance (Finset.univ.biUnion S) = 10 := by
  intro S
  let cell : Fin 2 → Set ℂ := fun a ↦
    match a.1 with
    | 0 => rectBox 0 2 0 3
    | _ => rectBox 2 4 0 3
  let q : Fin 2 → Fin 2 → ℕ := fun _ _ ↦ 1
  have hcell_sub : ∀ a : Fin 2, cell a ⊆ polyClosed sampleInstance.container := by
    intro a z hz
    rw [sample_container_eq, polyClosed_mkRectPolygon, mem_rectBox_iff]
    fin_cases a
    · rcases mem_rectBox_iff.mp hz with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by linarith, h3, h4⟩
    · rcases mem_rectBox_iff.mp hz with ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, h2, h3, h4⟩
  have hcell_disj :
      Pairwise fun a b : Fin 2 ↦ Disjoint (interior (cell a)) (interior (cell b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · have ha := mem_rectOpen_iff.mp (interior_rectBox_subset_rectOpen 0 2 0 3 hza)
      have hb := mem_rectOpen_iff.mp (interior_rectBox_subset_rectOpen 2 4 0 3 hzb)
      linarith
    · have ha := mem_rectOpen_iff.mp (interior_rectBox_subset_rectOpen 2 4 0 3 hza)
      have hb := mem_rectOpen_iff.mp (interior_rectBox_subset_rectOpen 0 2 0 3 hzb)
      linarith
    · exact hab rfl
  have hq_sum : ∀ i : Fin 2, ∑ a : Fin 2, q a i ≤ sampleInstance.quantity i := by
    intro i
    simp [q, sampleInstance]
  have hlocal : ∀ a : Fin 2, IsCellFeasiblePacking sampleInstance (cell a) (q a) (S a) := by
    intro a
    rw [isCellFeasiblePacking_iff]
    fin_cases a
    · refine ⟨?_, by simp [S], ?_⟩
      · intro p hp z hz
        rw [Finset.mem_singleton.mp hp] at hz
        have hmem := mem_translatedClosed_iff.mp hz
        change z - gridVecToComplex (0, 0) ∈ polyClosed (sampleInstance.shape 0) at hmem
        rw [sample_shape0_eq, polyClosed_mkRectPolygon, mem_rectBox_iff] at hmem
        simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im,
          Int.cast_zero, sub_zero] at hmem
        exact mem_rectBox_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro i
        change itemCount ({⟨0, (0, 0)⟩} : Finset (Placement (Fin 2))) i ≤ 1
        rw [itemCount_singleton]
        fin_cases i <;> decide
    · refine ⟨?_, by simp [S], ?_⟩
      · intro p hp z hz
        rw [Finset.mem_singleton.mp hp] at hz
        have hmem := mem_translatedClosed_iff.mp hz
        change z - gridVecToComplex (2, 0) ∈ polyClosed (sampleInstance.shape 0) at hmem
        rw [sample_shape0_eq, polyClosed_mkRectPolygon, mem_rectBox_iff] at hmem
        simp only [Complex.sub_re, Complex.sub_im, gridVecToComplex_re, gridVecToComplex_im,
          Int.cast_ofNat, Int.cast_zero, sub_zero] at hmem
        exact mem_rectBox_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro i
        change itemCount ({⟨0, (2, 0)⟩} : Finset (Placement (Fin 2))) i ≤ 1
        rw [itemCount_singleton]
        fin_cases i <;> decide
  have hres := grid_partition_union_feasible sampleInstance cell q S hcell_sub hcell_disj hq_sum
    hlocal
  refine ⟨hres.2.1, ?_⟩
  rw [hres.2.2, Fin.sum_univ_two]
  simp [S, totalValue_eq_sum, sampleInstance]

/-- Concrete unit-quantity MWIS / IP non-vacuity witness (`main.tex:101-103`): with unit quantities,
candidate placements `{⟨0, (0, 0)⟩, ⟨1, (0, 1)⟩}` form a feasible packing, an independent set of
`conflictGraph`, and a feasible binary IP solution of objective value `9`. -/
public theorem sample_mwis_ip_witness :
    let I_unit : PackingInstance (Fin 2) :=
      { sampleInstance with quantity := fun _ ↦ 1 }
    let V : Finset (Placement (Fin 2)) := {⟨0, (0, 0)⟩, ⟨1, (0, 1)⟩}
    let x := packingToIP V V
    (conflictGraph I_unit V).IsIndepSet ((Finset.univ : Finset V) : Set V) ∧
    IsFeasibleIP I_unit V x ∧
    ipObjective I_unit V x = 9 := by
  intro I_unit V x
  have hV_fit : ∀ p ∈ V, FitsInContainer I_unit p := by
    intro p hp
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact fitsInContainer_iff.mpr
        ((fitsInContainer_iff (I := sampleInstance)).mp
          (sample_fit0 (x := 0) (y := 0) (by omega) (by omega) (by omega) (by omega)))
    · exact fitsInContainer_iff.mpr
        ((fitsInContainer_iff (I := sampleInstance)).mp
          (sample_fit1 (x := 0) (y := 1) (by omega) (by omega) (by omega) (by omega)))
  have hno : ¬ ItemsOverlap I_unit ⟨0, (0, 0)⟩ ⟨1, (0, 1)⟩ := by
    rw [itemsOverlap_iff, not_not, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_translatedInterior_iff.mp hz1
    have h2 := mem_translatedInterior_iff.mp hz2
    change z - gridVecToComplex (0, 0) ∈ polyInterior (sampleInstance.shape 0) at h1
    change z - gridVecToComplex (0, 1) ∈ polyInterior (sampleInstance.shape 1) at h2
    rw [sample_shape0_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h1
    rw [sample_shape1_eq, polyInterior_mkRectPolygon, mem_rectOpen_iff] at h2
    simp only [Complex.sub_im, gridVecToComplex_im, Int.cast_zero, Int.cast_one, sub_zero] at h1 h2
    linarith
  have hV_feas : IsFeasiblePacking I_unit V := by
    rw [isFeasiblePacking_iff]
    refine ⟨hV_fit, ?_, ?_⟩
    · intro p hp q hq hpq
      simp only [V, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hpq rfl).elim
      · exact hno
      · exact fun h ↦ hno (itemsOverlap_symm h)
      · exact (hpq rfl).elim
    · intro i
      have hne : (⟨0, (0, 0)⟩ : Placement (Fin 2)) ∉
          ({⟨1, (0, 1)⟩} : Finset (Placement (Fin 2))) := by simp
      change itemCount V i ≤ 1
      dsimp only [V]
      rw [itemCount_insert_of_notMem hne, itemCount_singleton]
      fin_cases i <;> decide
  have hlift : liftCandidateSet (Finset.univ : Finset V) = V := by
    ext p
    rw [mem_liftCandidateSet_iff]
    exact ⟨fun ⟨hpV, _⟩ ↦ hpV, fun hpV ↦ ⟨hpV, Finset.mem_univ _⟩⟩
  have hind : (conflictGraph I_unit V).IsIndepSet ((Finset.univ : Finset V) : Set V) :=
    (isFeasiblePacking_iff_isIndepSet_of_unit_quantity I_unit hV_fit
      (fun _ ↦ rfl) (Finset.univ : Finset V)).mp (by rw [hlift]; exact hV_feas)
  have hip : IsFeasibleIP I_unit V x := packingToIP_feasible I_unit Finset.Subset.rfl hV_feas
  have hobj : ipObjective I_unit V x = 9 := by
    rw [ipObjective_packingToIP I_unit Finset.Subset.rfl, totalValue_eq_sum]
    simp [V, I_unit, sampleInstance]
  exact ⟨hind, hip, hobj⟩

end Papers.arxiv_2403_20123
