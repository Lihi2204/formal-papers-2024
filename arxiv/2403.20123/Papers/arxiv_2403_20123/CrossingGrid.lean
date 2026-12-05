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

public import Papers.arxiv_2403_20123.ClustersLocalSearch

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Fast Crossing Detection, Bounding Boxes, Monotone Chains, and Spatial Grid (§4.1 & §4.2)

This module formalizes the geometric engineering invariants in Sections 4.1 and 4.2 of
da Fonseca and Gerard (`arXiv:2403.20123`, `main.tex:365-375`):

1. **Axis-parallel bounding box pruning (`main.tex:367`)**: every simple polygon (convex or
   non-convex) has its closed Jordan region contained in the axis-parallel bounding box (`AABB`) of
   its vertices, translation acts equivariantly on `AABB`, and interior-disjoint translated `AABB`s
   guarantee non-overlapping item interiors via an `O(1)` coordinate check.
2. **Monotone chain decomposition (`main.tex:369`)**: every simple polygon boundary decomposes into
   finitely many left-to-right `x`-monotone chains, each contained in its own `AABB`; moreover,
   every **convex** simple polygon decomposes into **two** left-to-right `x`-monotone chains
   connecting a leftmost boundary point to a rightmost boundary point.
3. **Transverse chain crossing implies overlap (`main.tex:369`)**: if two boundary edges of simple
   polygons cross transversely at an interior point of both edges, then the open Jordan interiors
   of the two polygons necessarily intersect (`¬ Disjoint`).
4. **Spatial grid pruning (`main.tex:371-375`)**: for any grid partition covering `ℂ` (including
   the standard square grid of side length `s > 0`), testing a candidate placement `p` for overlap
   against all packed items in `S` is equivalent to testing `p` only against the subset `I_C` of
   items sharing a grid cell with `p`.

## Main definitions

- `Papers.arxiv_2403_20123.AABB`, `polyAABB`, `AABB.InteriorsDisjoint`
- `Papers.arxiv_2403_20123.IsLeftToRightChain`, `cross2D`, `EdgesCrossTransversely`
- `Papers.arxiv_2403_20123.squareGridCell`, `gridCandidates`

## Main results

- `Papers.arxiv_2403_20123.polyClosed_subset_polyAABB`
- `Papers.arxiv_2403_20123.not_itemsOverlap_of_aabb_interiorsDisjoint`
- `Papers.arxiv_2403_20123.simplePolygon_edge_chain_decomposition`
- `Papers.arxiv_2403_20123.convex_simplePolygon_two_monotone_chains`
- `Papers.arxiv_2403_20123.not_disjoint_polyInterior_of_crossing_edges`
- `Papers.arxiv_2403_20123.itemsOverlap_of_translated_crossing_edges`
- `Papers.arxiv_2403_20123.exists_overlap_iff_exists_overlap_gridCandidates`
-/

public section

namespace Papers.arxiv_2403_20123

open Set

/-! ### Axis-Parallel Bounding Boxes and Pruning Soundness (`main.tex:367`) -/

/-- An axis-parallel bounding box `[xMin, xMax] × [yMin, yMax]` in `ℂ` (`main.tex:367`). -/
@[ext]
public structure AABB where
  /-- Minimum `x`-coordinate. -/
  xMin : ℝ
  /-- Maximum `x`-coordinate. -/
  xMax : ℝ
  /-- Minimum `y`-coordinate. -/
  yMin : ℝ
  /-- Maximum `y`-coordinate. -/
  yMax : ℝ
  /-- Horizontal interval validity `xMin ≤ xMax`. -/
  hx : xMin ≤ xMax
  /-- Vertical interval validity `yMin ≤ yMax`. -/
  hy : yMin ≤ yMax

/-- Closed rectangular region represented by an `AABB`. -/
public def AABB.toSet (B : AABB) : Set ℂ :=
  rectBox B.xMin B.xMax B.yMin B.yMax

/-- Open rectangular interior represented by an `AABB`. -/
public def AABB.toOpen (B : AABB) : Set ℂ :=
  rectOpen B.xMin B.xMax B.yMin B.yMax

/-- Translate an `AABB` by an integer grid vector `t : ℤ × ℤ`. -/
public def AABB.translate (t : ℤ × ℤ) (B : AABB) : AABB where
  xMin := B.xMin + (t.1 : ℝ)
  xMax := B.xMax + (t.1 : ℝ)
  yMin := B.yMin + (t.2 : ℝ)
  yMax := B.yMax + (t.2 : ℝ)
  hx := by linarith [B.hx]
  hy := by linarith [B.hy]

/-- `O(1)` coordinate check for interior-disjoint axis-parallel bounding boxes (`main.tex:367`). -/
public def AABB.InteriorsDisjoint (B₁ B₂ : AABB) : Prop :=
  B₁.xMax ≤ B₂.xMin ∨ B₂.xMax ≤ B₁.xMin ∨ B₁.yMax ≤ B₂.yMin ∨ B₂.yMax ≤ B₁.yMin

/-- Every closed rectangle `rectBox x₀ x₁ y₀ y₁` is closed in `ℂ`. -/
public theorem isClosed_rectBox (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (rectBox x₀ x₁ y₀ y₁) := by
  have heq : rectBox x₀ x₁ y₀ y₁ =
      (Complex.re ⁻¹' Set.Icc x₀ x₁) ∩ (Complex.im ⁻¹' Set.Icc y₀ y₁) := by
    ext z
    rw [mem_rectBox_iff]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    tauto
  rw [heq]
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

/-- The topological interior of `rectBox x₀ x₁ y₀ y₁` is contained in `rectOpen x₀ x₁ y₀ y₁`. -/
public theorem interior_rectBox_subset_rectOpen (x₀ x₁ y₀ y₁ : ℝ) :
    interior (rectBox x₀ x₁ y₀ y₁) ⊆ rectOpen x₀ x₁ y₀ y₁ := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hsub : Metric.ball z r ⊆ rectBox x₀ x₁ y₀ y₁ := hball.trans interior_subset
  have h1 : z - (r / 2 : ℝ) ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : z - (r / 2 : ℝ) - z = -((r / 2 : ℝ) : ℂ) := by ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2 : z + (r / 2 : ℝ) ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : z + (r / 2 : ℝ) - z = ((r / 2 : ℝ) : ℂ) := by ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : z - ((r / 2 : ℝ) : ℂ) * Complex.I - z = -(((r / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [heq, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have h4 : z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : z + ((r / 2 : ℝ) : ℂ) * Complex.I - z = ((r / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hm1 := (mem_rectBox_iff.mp (hsub h1)).1
  have hm2 := (mem_rectBox_iff.mp (hsub h2)).2.1
  have hm3 := (mem_rectBox_iff.mp (hsub h3)).2.2.1
  have hm4 := (mem_rectBox_iff.mp (hsub h4)).2.2.2
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero] at hm1 hm2 hm3 hm4
  rw [mem_rectOpen_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Translating an `AABB` corresponds to translating its planar set. -/
public theorem aabb_translate_toSet (t : ℤ × ℤ) (B : AABB) :
    (B.translate t).toSet = translateSet t B.toSet := by
  ext z
  rw [mem_translateSet_iff, AABB.toSet, AABB.toSet, mem_rectBox_iff, mem_rectBox_iff]
  simp only [AABB.translate, Complex.sub_re, Complex.sub_im, gridVecToComplex_re,
    gridVecToComplex_im]
  constructor <;>
    (intro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- Every simple polygon in `ℂ` has strictly positive vertex count (in fact `≥ 3`). -/
public theorem poly_numVertices_pos (P : TauCeti.SimplePolygon ℝ ℂ) : 0 < P.numVertices := by
  by_contra h0
  have hz : P.numVertices = 0 := by omega
  rcases (polyBoundary_isJordanCurve P).nonempty with ⟨z, hzmem⟩
  rw [polyBoundary_eq, Polygon.boundary, Set.mem_iUnion] at hzmem
  rcases hzmem with ⟨i, _⟩
  exact absurd i.2 (by omega)

/-- Canonical axis-parallel bounding box of a simple polygon `P` computed from its vertices
(`main.tex:367`). -/
public noncomputable def polyAABB (P : TauCeti.SimplePolygon ℝ ℂ) : AABB :=
  let hne : (Finset.univ : Finset (Fin P.numVertices)).Nonempty :=
    ⟨⟨0, poly_numVertices_pos P⟩, Finset.mem_univ _⟩
  let xMin := (Finset.univ.image (fun i : Fin P.numVertices ↦ (P.toPolygon i).re)).min'
    (hne.image _)
  let xMax := (Finset.univ.image (fun i : Fin P.numVertices ↦ (P.toPolygon i).re)).max'
    (hne.image _)
  let yMin := (Finset.univ.image (fun i : Fin P.numVertices ↦ (P.toPolygon i).im)).min'
    (hne.image _)
  let yMax := (Finset.univ.image (fun i : Fin P.numVertices ↦ (P.toPolygon i).im)).max'
    (hne.image _)
  { xMin := xMin
    xMax := xMax
    yMin := yMin
    yMax := yMax
    hx := Finset.min'_le _ _ (Finset.max'_mem _ _)
    hy := Finset.min'_le _ _ (Finset.max'_mem _ _) }

/-- Every vertex of a simple polygon `P` lies inside `(polyAABB P).toSet`. -/
public theorem vertex_mem_polyAABB (P : TauCeti.SimplePolygon ℝ ℂ) (i : Fin P.numVertices) :
    P.toPolygon i ∈ (polyAABB P).toSet := by
  classical
  rw [AABB.toSet, mem_rectBox_iff]
  unfold polyAABB
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun j : Fin P.numVertices ↦ (P.toPolygon j).re) (Finset.mem_univ i))
  · exact Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun j : Fin P.numVertices ↦ (P.toPolygon j).re) (Finset.mem_univ i))
  · exact Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun j : Fin P.numVertices ↦ (P.toPolygon j).im) (Finset.mem_univ i))
  · exact Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun j : Fin P.numVertices ↦ (P.toPolygon j).im) (Finset.mem_univ i))

/-- For any simple polygon `P` (convex or non-convex), its closed Jordan region `polyClosed P` is
contained in its axis-parallel bounding box `(polyAABB P).toSet` (`main.tex:367`). -/
public theorem polyClosed_subset_polyAABB (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyClosed P ⊆ (polyAABB P).toSet := by
  have hbd_sub : polyBoundary P ⊆ (polyAABB P).toSet := by
    intro z hz
    rw [polyBoundary_eq, Polygon.boundary, Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi⟩
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hi
    exact (convex_rectBox _ _ _ _).segment_subset (vertex_mem_polyAABB P i)
      (vertex_mem_polyAABB P (finRotate P.numVertices i)) hi
  have hclosed_hull : closedConvexHull ℝ (polyBoundary P) ⊆ (polyAABB P).toSet :=
    closedConvexHull_min hbd_sub (convex_rectBox _ _ _ _) (isClosed_rectBox _ _ _ _)
  rw [polyClosed_eq]
  exact (TauCeti.filledHull_subset_closedConvexHull (polyBoundary_isJordanCurve P).nonempty).trans
    hclosed_hull

/-- Translating a simple polygon places its open interior inside the open interior of its
translated `AABB` (`main.tex:367`). -/
public theorem translatedInterior_subset_translatedAABB_open (P : TauCeti.SimplePolygon ℝ ℂ)
    (t : ℤ × ℤ) :
    translatedInterior P t ⊆ ((polyAABB P).translate t).toOpen := by
  have hclosed : translatedClosed P t ⊆ ((polyAABB P).translate t).toSet := by
    rw [aabb_translate_toSet, translatedClosed_eq]
    exact translateSet_mono (polyClosed_subset_polyAABB P)
  rw [← interior_translatedClosed_eq]
  exact (interior_mono hclosed).trans (interior_rectBox_subset_rectOpen _ _ _ _)

/-- Bounding-box pruning soundness (`main.tex:367`: "Given the items positions, if the translated
bounding boxes do not overlap, further checks are unnecessary."): interior-disjoint translated
`AABB`s guarantee that two placements do not overlap. -/
public theorem not_itemsOverlap_of_aabb_interiorsDisjoint {ι : Type*} (I : PackingInstance ι)
    (p q : Placement ι)
    (hdisj : ((polyAABB (I.shape p.item)).translate p.shift).InteriorsDisjoint
      ((polyAABB (I.shape q.item)).translate q.shift)) :
    ¬ ItemsOverlap I p q := by
  rw [itemsOverlap_iff, not_not, Set.disjoint_left]
  intro z hzp hzq
  have hp := mem_rectOpen_iff.mp
    (translatedInterior_subset_translatedAABB_open (I.shape p.item) p.shift hzp)
  have hq := mem_rectOpen_iff.mp
    (translatedInterior_subset_translatedAABB_open (I.shape q.item) q.shift hzq)
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  rcases hdisj with h | h | h | h <;> linarith

/-! ### Monotone Chains and Two-Chain Decomposition of Convex Polygons (`main.tex:369`) -/

/-- A continuous planar curve `γ : ℝ → ℂ` on `[a, b]` is a left-to-right `x`-monotone chain if its
real part is non-decreasing on `[a, b]` (`main.tex:369`). -/
public def IsLeftToRightChain (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧ MonotoneOn (fun t ↦ (γ t).re) (Set.Icc a b)

/-- Every simple polygon boundary decomposes into finitely many left-to-right `x`-monotone chains
(one per edge, oriented left-to-right), each bounded by its own `AABB` (`main.tex:369`). -/
public theorem simplePolygon_edge_chain_decomposition (P : TauCeti.SimplePolygon ℝ ℂ) :
    ∃ γ : Fin P.numVertices → ℝ → ℂ,
      (∀ i, IsLeftToRightChain (γ i) 0 1) ∧
      polyBoundary P = ⋃ i : Fin P.numVertices, γ i '' Set.Icc (0 : ℝ) 1 := by
  classical
  let γ : Fin P.numVertices → ℝ → ℂ := fun i t ↦
    if (P.toPolygon i).re ≤ (P.toPolygon (finRotate P.numVertices i)).re then
      P.toPolygon.edgePath ℝ i t
    else
      P.toPolygon.edgePath ℝ i (1 - t)
  refine ⟨γ, ?_, ?_⟩
  · intro i
    dsimp only [γ]
    split_ifs with hle
    · refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ P.toPolygon.edgePath ℝ i t) :=
          AffineMap.continuous_of_finiteDimensional _
        exact hcont.continuousOn
      · intro s _ t _ hst
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.add_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        nlinarith
    · refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ P.toPolygon.edgePath ℝ i (1 - t)) :=
          (AffineMap.continuous_of_finiteDimensional _).comp (continuous_const.sub continuous_id)
        exact hcont.continuousOn
      · intro s _ t _ hst
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.add_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        nlinarith
  · rw [polyBoundary_eq, Polygon.boundary]
    refine Set.iUnion_congr fun i ↦ ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    dsimp only [γ]
    split_ifs with hle
    · rfl
    · ext z
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, ⟨by linarith, by linarith⟩, by simp⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩

/-- Any strict convex combination of an interior point `w ∈ interior K` and a point `b ∈ K` of a
convex set `K ⊆ ℂ` lies in `interior K`. -/
private lemma convex_combo_interior_mem_interior {K : Set ℂ} (hK : Convex ℝ K)
    {w b : ℂ} (hw : w ∈ interior K) (hb : b ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • w + t • b ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  have hballK : Metric.ball w r ⊆ K := hball.trans interior_subset
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • w + t • b) ((1 - t) * r), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos h1t hr)⟩
  intro u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  let w' : ℂ := w + (1 - t)⁻¹ • (u - ((1 - t) • w + t • b))
  have hw'_ball : w' ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w' - w = (1 - t)⁻¹ • (u - ((1 - t) • w + t • b)) := by simp [w']
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    have hlt : (1 - t)⁻¹ * ‖u - ((1 - t) • w + t • b)‖ < (1 - t)⁻¹ * ((1 - t) * r) :=
      mul_lt_mul_of_pos_left hu (inv_pos.mpr h1t)
    rwa [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul] at hlt
  have hcomb : (1 - t) • w' + t • b = u := by
    dsimp only [w']
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [← hcomb]
  exact hK (hballK hw'_ball) hb h1t.le ht0 (sub_add_cancel 1 t)

/-- Vertical-slice lemma for convex simple polygons: for any `x` strictly between the minimum and
maximum `x`-coordinates of a convex simple polygon `P`, at most two boundary points of `P` have
real part `x`. -/
private lemma convex_polygon_vertical_slice_at_most_two {P : TauCeti.SimplePolygon ℝ ℂ}
    (hconv : IsConvexSimplePolygon P) {pMin pMax : ℂ}
    (hpMin : pMin ∈ polyClosed P) (hpMax : pMax ∈ polyClosed P)
    {x : ℝ} (hxmin : pMin.re < x) (hxmax : x < pMax.re)
    {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ∈ polyBoundary P) (hz₂ : z₂ ∈ polyBoundary P)
    (hz₃ : z₃ ∈ polyBoundary P)
    (hx₁ : z₁.re = x) (hx₂ : z₂.re = x) (hx₃ : z₃.re = x) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  have hK : Convex ℝ (polyClosed P) := isConvexSimplePolygon_iff.mp hconv
  rcases polyInterior_nonempty P with ⟨z₀, hz₀_int⟩
  have hz₀ : z₀ ∈ interior (polyClosed P) := by rwa [interior_polyClosed_eq]
  -- Step 1: Produce an interior point `w ∈ interior (polyClosed P)` with `w.re = x`.
  have hex_w : ∃ w ∈ interior (polyClosed P), w.re = x := by
    rcases lt_trichotomy x z₀.re with hlt | heq | hgt
    · let t : ℝ := (z₀.re - x) / (z₀.re - pMin.re)
      have hden : 0 < z₀.re - pMin.re := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      refine ⟨(1 - t) • z₀ + t • pMin,
        convex_combo_interior_mem_interior hK hz₀ hpMin ht0 ht1, ?_⟩
      simp only [t, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hden.ne']
      ring
    · exact ⟨z₀, hz₀, heq.symm⟩
    · let t : ℝ := (x - z₀.re) / (pMax.re - z₀.re)
      have hden : 0 < pMax.re - z₀.re := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      refine ⟨(1 - t) • z₀ + t • pMax,
        convex_combo_interior_mem_interior hK hz₀ hpMax ht0 ht1, ?_⟩
      simp only [t, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hden.ne']
      ring
  rcases hex_w with ⟨w, hw_int, hwx⟩
  -- Step 2: Any two boundary points strictly on the same vertical side of `w` must coincide.
  have hsame_side : ∀ a b : ℂ, a ∈ polyBoundary P → b ∈ polyBoundary P →
      a.re = x → b.re = x → ((w.im < a.im ∧ a.im < b.im) ∨ (b.im < a.im ∧ a.im < w.im)) →
      False := by
    intro a b ha hb hax hbx horder
    have ha_not_int : a ∉ interior (polyClosed P) := by
      rw [interior_polyClosed_eq, mem_polyInterior_iff]
      intro hmem
      exact hmem.2 ha
    have hb_cl : b ∈ polyClosed P := polyBoundary_subset_polyClosed P hb
    let t : ℝ := (a.im - w.im) / (b.im - w.im)
    have ht0 : 0 ≤ t := by
      rcases horder with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t < 1 := by
      rcases horder with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (div_lt_one (by linarith)).mpr (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]
        linarith
    have ha_eq : (1 - t) • w + t • b = a := by
      have hden : b.im - w.im ≠ 0 := by
        rcases horder with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hwx, hbx, hax]
        ring
      · simp only [t, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hden]
        ring
    have ha_int : a ∈ interior (polyClosed P) := by
      rw [← ha_eq]
      exact convex_combo_interior_mem_interior hK hw_int hb_cl ht0 ht1
    exact ha_not_int ha_int
  have hne_w : ∀ z : ℂ, z ∈ polyBoundary P → z.re = x → z.im ≠ w.im := by
    intro z hz hzx him
    have hzw : z = w := Complex.ext (hzx.trans hwx.symm) him
    have hw' : w ∈ polyInterior P := by rwa [interior_polyClosed_eq] at hw_int
    exact (mem_polyInterior_iff.mp hw').2 (hzw ▸ hz)
  have h1w := hne_w z₁ hz₁ hx₁
  have h2w := hne_w z₂ hz₂ hx₂
  have h3w := hne_w z₃ hz₃ hx₃
  by_contra hdistinct
  push Not at hdistinct
  rcases hdistinct with ⟨h12, h13, h23⟩
  have h12i : z₁.im ≠ z₂.im := fun h ↦ h12 (Complex.ext (hx₁.trans hx₂.symm) h)
  have h13i : z₁.im ≠ z₃.im := fun h ↦ h13 (Complex.ext (hx₁.trans hx₃.symm) h)
  have h23i : z₂.im ≠ z₃.im := fun h ↦ h23 (Complex.ext (hx₂.trans hx₃.symm) h)
  rcases lt_or_gt_of_ne h1w with h1lt | h1gt <;>
    rcases lt_or_gt_of_ne h2w with h2lt | h2gt <;>
    rcases lt_or_gt_of_ne h3w with h3lt | h3gt
  · rcases lt_or_gt_of_ne h12i with h | h
    · exact hsame_side z₂ z₁ hz₂ hz₁ hx₂ hx₁ (Or.inr ⟨h, h2lt⟩)
    · exact hsame_side z₁ z₂ hz₁ hz₂ hx₁ hx₂ (Or.inr ⟨h, h1lt⟩)
  · rcases lt_or_gt_of_ne h12i with h | h
    · exact hsame_side z₂ z₁ hz₂ hz₁ hx₂ hx₁ (Or.inr ⟨h, h2lt⟩)
    · exact hsame_side z₁ z₂ hz₁ hz₂ hx₁ hx₂ (Or.inr ⟨h, h1lt⟩)
  · rcases lt_or_gt_of_ne h13i with h | h
    · exact hsame_side z₃ z₁ hz₃ hz₁ hx₃ hx₁ (Or.inr ⟨h, h3lt⟩)
    · exact hsame_side z₁ z₃ hz₁ hz₃ hx₁ hx₃ (Or.inr ⟨h, h1lt⟩)
  · rcases lt_or_gt_of_ne h23i with h | h
    · exact hsame_side z₂ z₃ hz₂ hz₃ hx₂ hx₃ (Or.inl ⟨h2gt, h⟩)
    · exact hsame_side z₃ z₂ hz₃ hz₂ hx₃ hx₂ (Or.inl ⟨h3gt, h⟩)
  · rcases lt_or_gt_of_ne h23i with h | h
    · exact hsame_side z₃ z₂ hz₃ hz₂ hx₃ hx₂ (Or.inr ⟨h, h3lt⟩)
    · exact hsame_side z₂ z₃ hz₂ hz₃ hx₂ hx₃ (Or.inr ⟨h, h2lt⟩)
  · rcases lt_or_gt_of_ne h13i with h | h
    · exact hsame_side z₁ z₃ hz₁ hz₃ hx₁ hx₃ (Or.inl ⟨h1gt, h⟩)
    · exact hsame_side z₃ z₁ hz₃ hz₁ hx₃ hx₁ (Or.inl ⟨h3gt, h⟩)
  · rcases lt_or_gt_of_ne h12i with h | h
    · exact hsame_side z₁ z₂ hz₁ hz₂ hx₁ hx₂ (Or.inl ⟨h1gt, h⟩)
    · exact hsame_side z₂ z₁ hz₂ hz₁ hx₂ hx₁ (Or.inl ⟨h2gt, h⟩)
  · rcases lt_or_gt_of_ne h12i with h | h
    · exact hsame_side z₁ z₂ hz₁ hz₂ hx₁ hx₂ (Or.inl ⟨h1gt, h⟩)
    · exact hsame_side z₂ z₁ hz₂ hz₁ hx₂ hx₁ (Or.inl ⟨h2gt, h⟩)

/-- Every convex simple polygon has its boundary decomposed into exactly two left-to-right
`x`-monotone chains connecting a leftmost boundary point to a rightmost boundary point
(`main.tex:369`: "Convex items have only two chains."). -/
public theorem convex_simplePolygon_two_monotone_chains {P : TauCeti.SimplePolygon ℝ ℂ}
    (hconv : IsConvexSimplePolygon P) :
    ∃ γ₁ γ₂ : ℝ → ℂ,
      IsLeftToRightChain γ₁ 0 1 ∧
      IsLeftToRightChain γ₂ 0 1 ∧
      γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 ∧
      polyBoundary P = (γ₁ '' Set.Icc (0 : ℝ) 1) ∪ (γ₂ '' Set.Icc (0 : ℝ) 1) := by
  have hn_pos : 0 < P.numVertices := poly_numVertices_pos P
  have : NeZero P.numVertices := ⟨hn_pos.ne'⟩
  let n : ℝ := (P.numVertices : ℝ)
  have hn_rpos : 0 < n := by
    change (0 : ℝ) < (P.numVertices : ℝ)
    exact_mod_cast hn_pos
  let f : ℝ → ℂ := P.toPolygon.boundaryParam
  have hf_cont : Continuous f := P.toPolygon.continuous_boundaryParam
  have hf_per : Function.Periodic f n := P.toPolygon.periodic_boundaryParam
  have hf_mem : ∀ t : ℝ, f t ∈ polyBoundary P := fun t ↦ by
    rw [polyBoundary_eq]
    exact P.toPolygon.boundaryParam_mem_boundary t
  have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ) n) := isCompact_Icc
  have hne_Icc : (Set.Icc (0 : ℝ) n).Nonempty := ⟨0, le_rfl, hn_rpos.le⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hcomp_Icc.exists_isMinOn hne_Icc
    (Complex.continuous_re.comp hf_cont).continuousOn
  have hcomp_s₀ : IsCompact (Set.Icc s₀ (s₀ + n)) := isCompact_Icc
  have hne_s₀ : (Set.Icc s₀ (s₀ + n)).Nonempty := ⟨s₀, le_rfl, by linarith⟩
  obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := hcomp_s₀.exists_isMaxOn hne_s₀
    (Complex.continuous_re.comp hf_cont).continuousOn
  -- Show `s₀` minimizes `re` globally over `polyBoundary P`, and `s₁` maximizes `re` globally.
  have hglobal_min : ∀ t : ℝ, (f s₀).re ≤ (f t).re := by
    intro t
    have hmem : f t ∈ P.toPolygon.boundary ℝ := P.toPolygon.boundaryParam_mem_boundary t
    obtain ⟨u, hu, hfu⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hmem
    change f u = f t at hfu
    have hu' : u ∈ Set.Icc (0 : ℝ) n := ⟨hu.1, le_of_lt hu.2⟩
    rw [← hfu]
    exact hs₀_min hu'
  have hglobal_max : ∀ t : ℝ, (f t).re ≤ (f s₁).re := by
    intro t
    have hmem : f t ∈ P.toPolygon.boundary ℝ := P.toPolygon.boundaryParam_mem_boundary t
    obtain ⟨u, hu, hfu⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hmem
    change f u = f t at hfu
    -- Shift `u` into `[s₀, s₀ + n]` using periodicity of `f`.
    have hex_shift : ∃ v ∈ Set.Icc s₀ (s₀ + n), f v = f u := by
      by_cases h1 : s₀ ≤ u
      · exact ⟨u, ⟨h1, by linarith [hs₀_mem.1, hu.2]⟩, rfl⟩
      · refine ⟨u + n, ⟨by linarith [hs₀_mem.2, hu.1], by linarith⟩, hf_per u⟩
    rcases hex_shift with ⟨v, hv, hfv⟩
    rw [← hfu, ← hfv]
    exact hs₁_max hv
  have hmin_lt_max : (f s₀).re < (f s₁).re := by
    rcases polyInterior_nonempty P with ⟨z₀, hz₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (polyInterior_isOpen P) z₀ hz₀
    have hball_cl : Metric.ball z₀ r ⊆ polyClosed P :=
      hball.trans (polyInterior_subset_polyClosed P)
    have hbox_bd : polyBoundary P ⊆ { z : ℂ | (f s₀).re ≤ z.re ∧ z.re ≤ (f s₁).re } := by
      intro z hz
      rw [polyBoundary_eq] at hz
      obtain ⟨t, _, rfl⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hz
      exact ⟨hglobal_min t, hglobal_max t⟩
    have hbox_conv : Convex ℝ { z : ℂ | (f s₀).re ≤ z.re ∧ z.re ≤ (f s₁).re } := by
      intro a ha b hb u v hu hv huv
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha.1 hu
      have h2 := mul_le_mul_of_nonneg_left hb.1 hv
      have h3 := mul_le_mul_of_nonneg_left ha.2 hu
      have h4 := mul_le_mul_of_nonneg_left hb.2 hv
      have h5 : u * (f s₀).re + v * (f s₀).re = (f s₀).re := by rw [← add_mul, huv, one_mul]
      have h6 : u * (f s₁).re + v * (f s₁).re = (f s₁).re := by rw [← add_mul, huv, one_mul]
      exact ⟨by linarith, by linarith⟩
    have hbox_closed : IsClosed { z : ℂ | (f s₀).re ≤ z.re ∧ z.re ≤ (f s₁).re } := by
      have heq : { z : ℂ | (f s₀).re ≤ z.re ∧ z.re ≤ (f s₁).re } =
          Complex.re ⁻¹' Set.Icc (f s₀).re (f s₁).re := by
        ext z
        simp [Set.mem_Icc]
      rw [heq]
      exact isClosed_Icc.preimage Complex.continuous_re
    have hcl_sub : polyClosed P ⊆ { z : ℂ | (f s₀).re ≤ z.re ∧ z.re ≤ (f s₁).re } := by
      rw [polyClosed_eq]
      exact (TauCeti.filledHull_subset_closedConvexHull
        (polyBoundary_isJordanCurve P).nonempty).trans
        (closedConvexHull_min hbox_bd hbox_conv hbox_closed)
    have hleft : z₀ - (r / 2 : ℝ) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : z₀ - (r / 2 : ℝ) - z₀ = -((r / 2 : ℝ) : ℂ) := by ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hright : z₀ + (r / 2 : ℝ) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : z₀ + (r / 2 : ℝ) - z₀ = ((r / 2 : ℝ) : ℂ) := by ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hl := (hcl_sub (hball_cl hleft)).1
    have hr' := (hcl_sub (hball_cl hright)).2
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hl hr'
    linarith
  have hs₀_lt_s₁ : s₀ < s₁ := by
    rcases eq_or_lt_of_le hs₁_mem.1 with rfl | hlt
    · exact absurd hmin_lt_max (lt_irrefl _)
    · exact hlt
  have hs₁_lt_end : s₁ < s₀ + n := by
    rcases eq_or_lt_of_le hs₁_mem.2 with heq | hlt
    · rw [heq, hf_per s₀] at hmin_lt_max
      exact absurd hmin_lt_max (lt_irrefl _)
    · exact hlt
  -- Helper: `f` is injective on any closed interval of length strictly less than `n`.
  have hf_inj_short : ∀ {a b : ℝ}, b - a < n → Set.InjOn f (Set.Icc a b) := by
    intro a b hlen u hu v hv hfu
    have hmod := (P.isSimple.boundaryParam_eq_boundaryParam_iff).mp hfu
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hmod
    rcases hmod with ⟨k, hk⟩
    have hmul : (k : ℝ) * n = u - v := by
      simpa [zsmul_eq_mul, n] using hk
    have hdiff_lt : |u - v| < n := by
      rw [abs_lt]
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        exact_mod_cast hk1
      have hge : n ≤ |u - v| := by
        rw [← hmul, abs_mul, abs_of_pos hn_rpos]
        nlinarith
      linarith
    rw [hk0, Int.cast_zero, zero_mul] at hmul
    linarith
  -- Helper: any continuous injective curve `γ` on `[0, 1]` inside `polyBoundary P` from `f s₀` to
  -- `f s₁` must be left-to-right `x`-monotone.
  have hmono_arc : ∀ γ : ℝ → ℂ, Continuous γ → Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyBoundary P) →
      γ 0 = f s₀ → γ 1 = f s₁ → IsLeftToRightChain γ 0 1 := by
    intro γ hγ_cont hγ_inj hγ_bd hγ0 hγ1
    refine ⟨hγ_cont.continuousOn, ?_⟩
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    by_contra hnot
    push Not at hnot
    let x : ℝ := ((γ t₁).re + (γ t₂).re) / 2
    have hx_def : x = ((γ t₁).re + (γ t₂).re) / 2 := rfl
    have hx_gt_min : (f s₀).re < x := by
      have hmin2 : (f s₀).re ≤ (γ t₂).re := by
        have hmem := hγ_bd t₂ ht₂
        rw [polyBoundary_eq] at hmem
        obtain ⟨u, _, hfu⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hmem
        rw [← hfu]
        exact hglobal_min u
      linarith
    have hx_lt_max : x < (f s₁).re := by
      have hmax1 : (γ t₁).re ≤ (f s₁).re := by
        have hmem := hγ_bd t₁ ht₁
        rw [polyBoundary_eq] at hmem
        obtain ⟨u, _, hfu⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hmem
        rw [← hfu]
        exact hglobal_max u
      linarith
    have hre_cont : Continuous (fun t ↦ (γ t).re) := Complex.continuous_re.comp hγ_cont
    have hx_in1 : x ∈ Set.Icc (γ 0).re (γ t₁).re := ⟨by rw [hγ0]; linarith, by linarith⟩
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc ht₁.1 hre_cont.continuousOn hx_in1
    have hx_in2 : x ∈ Set.Icc (γ t₂).re (γ t₁).re := ⟨by linarith, by linarith⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' ht₁₂ hre_cont.continuousOn hx_in2
    have hx_in3 : x ∈ Set.Icc (γ t₂).re (γ 1).re := ⟨by linarith, by rw [hγ1]; linarith⟩
    obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc ht₂.2 hre_cont.continuousOn hx_in3
    have hr₁_lt_t₁ : r₁ < t₁ := by
      rcases eq_or_lt_of_le hr₁_mem.2 with rfl | hlt
      · linarith
      · exact hlt
    have ht₁_lt_r₂ : t₁ < r₂ := by
      rcases eq_or_lt_of_le hr₂_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hr₂_lt_t₂ : r₂ < t₂ := by
      rcases eq_or_lt_of_le hr₂_mem.2 with rfl | hlt
      · linarith
      · exact hlt
    have ht₂_lt_r₃ : t₂ < r₃ := by
      rcases eq_or_lt_of_le hr₃_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hr₁_Icc : r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₁_mem.1, by linarith [ht₁.2]⟩
    have hr₂_Icc : r₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.1], by linarith [ht₂.2]⟩
    have hr₃_Icc : r₃ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.1], hr₃_mem.2⟩
    have htri := convex_polygon_vertical_slice_at_most_two hconv
      (polyBoundary_subset_polyClosed P (hf_mem s₀))
      (polyBoundary_subset_polyClosed P (hf_mem s₁))
      hx_gt_min hx_lt_max
      (hγ_bd r₁ hr₁_Icc) (hγ_bd r₂ hr₂_Icc) (hγ_bd r₃ hr₃_Icc)
      hr₁_eq hr₂_eq hr₃_eq
    rcases htri with h12 | h13 | h23
    · have := hγ_inj hr₁_Icc hr₂_Icc h12; linarith
    · have := hγ_inj hr₁_Icc hr₃_Icc h13; linarith
    · have := hγ_inj hr₂_Icc hr₃_Icc h23; linarith
  -- Define the two chains `γ₁` (forward `[s₀, s₁]`) and `γ₂` (backward `[s₁, s₀ + n]`).
  let γ₁ : ℝ → ℂ := fun t ↦ f ((1 - t) * s₀ + t * s₁)
  let γ₂ : ℝ → ℂ := fun t ↦ f ((1 - t) * (s₀ + n) + t * s₁)
  have hγ₁_chain : IsLeftToRightChain γ₁ 0 1 := by
    refine hmono_arc γ₁ (hf_cont.comp (by fun_prop)) ?_ (fun t _ ↦ hf_mem _)
      (by simp [γ₁]) (by simp [γ₁])
    intro u hu v hv huv
    have hsub : (1 - u) * s₀ + u * s₁ ∈ Set.Icc s₀ s₁ :=
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hsub' : (1 - v) * s₀ + v * s₁ ∈ Set.Icc s₀ s₁ :=
      ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    have heq := hf_inj_short (by linarith) hsub hsub' huv
    nlinarith
  have hγ₂_chain : IsLeftToRightChain γ₂ 0 1 := by
    refine hmono_arc γ₂ (hf_cont.comp (by fun_prop)) ?_ (fun t _ ↦ hf_mem _)
      (by simp [γ₂, hf_per s₀]) (by simp [γ₂])
    intro u hu v hv huv
    have hsub : (1 - u) * (s₀ + n) + u * s₁ ∈ Set.Icc s₁ (s₀ + n) :=
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hsub' : (1 - v) * (s₀ + n) + v * s₁ ∈ Set.Icc s₁ (s₀ + n) :=
      ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    have heq := hf_inj_short (by linarith) hsub hsub' huv
    nlinarith
  refine ⟨γ₁, γ₂, hγ₁_chain, hγ₂_chain, by simp [γ₁, γ₂, hf_per s₀], by simp [γ₁, γ₂], ?_⟩
  ext z
  constructor
  · intro hz
    rw [polyBoundary_eq] at hz
    obtain ⟨u, hu, hfu⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hz
    change f u = z at hfu
    rw [← hfu]
    have hex_v : ∃ v ∈ Set.Icc s₀ (s₀ + n), f v = f u := by
      by_cases h1 : s₀ ≤ u
      · exact ⟨u, ⟨h1, by linarith [hs₀_mem.1, hu.2]⟩, rfl⟩
      · exact ⟨u + n, ⟨by linarith [hs₀_mem.2, hu.1], by linarith⟩, hf_per u⟩
    rcases hex_v with ⟨v, hv, hfv⟩
    rw [← hfv]
    by_cases hvs₁ : v ≤ s₁
    · left
      let t : ℝ := (v - s₀) / (s₁ - s₀)
      refine ⟨t, ⟨div_nonneg (by linarith [hv.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only [γ₁, t]
      congr 1
      have hden : s₁ - s₀ ≠ 0 := by linarith
      field_simp [hden]
      ring
    · right
      let t : ℝ := (s₀ + n - v) / (s₀ + n - s₁)
      refine ⟨t, ⟨div_nonneg (by linarith [hv.2]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only [γ₂, t]
      congr 1
      have hden : s₀ + n - s₁ ≠ 0 := by linarith
      field_simp [hden]
      ring
  · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) <;> exact hf_mem _

/-! ### Transverse Chain Crossing Implies Overlapping Open Interiors (`main.tex:369`) -/

/-- Planar 2D cross product `a.re * b.im - a.im * b.re` on `ℂ`. -/
@[expose]
public def cross2D (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- Two edges `i₁` of `P₁` and `i₂` of `P₂` cross transversely when they meet at an interior point
of both segments with non-parallel edge directions (`main.tex:369`). -/
public def EdgesCrossTransversely (P₁ P₂ : TauCeti.SimplePolygon ℝ ℂ)
    (i₁ : Fin P₁.numVertices) (i₂ : Fin P₂.numVertices) : Prop :=
  ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1,
    P₁.toPolygon.edgePath ℝ i₁ t₁ = P₂.toPolygon.edgePath ℝ i₂ t₂ ∧
    cross2D (P₁.toPolygon (finRotate P₁.numVertices i₁) - P₁.toPolygon i₁)
      (P₂.toPolygon (finRotate P₂.numVertices i₂) - P₂.toPolygon i₂) ≠ 0

/-- Characterization of `EdgesCrossTransversely`. -/
public theorem edgesCrossTransversely_iff {P₁ P₂ : TauCeti.SimplePolygon ℝ ℂ}
    {i₁ : Fin P₁.numVertices} {i₂ : Fin P₂.numVertices} :
    EdgesCrossTransversely P₁ P₂ i₁ i₂ ↔
      ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1,
        P₁.toPolygon.edgePath ℝ i₁ t₁ = P₂.toPolygon.edgePath ℝ i₂ t₂ ∧
        cross2D (P₁.toPolygon (finRotate P₁.numVertices i₁) - P₁.toPolygon i₁)
          (P₂.toPolygon (finRotate P₂.numVertices i₂) - P₂.toPolygon i₂) ≠ 0 := by
  rfl

/-- Half-disk lemma: at any interior point `p` of an edge `i` of a simple polygon `P`, one of the
two open half-disks of a sufficiently small ball around `p` lies entirely inside
`polyInterior P`. -/
private lemma exists_open_half_disk_subset_polyInterior (P : TauCeti.SimplePolygon ℝ ℂ)
    (i : Fin P.numVertices) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let a := P.toPolygon i
    let b := P.toPolygon (finRotate P.numVertices i)
    let p := P.toPolygon.edgePath ℝ i t
    ∃ r > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      { z ∈ Metric.ball p r | 0 < σ * cross2D (b - a) (z - p) } ⊆ polyInterior P := by
  intro a b p
  have hab : a ≠ b := P.isSimple.hasNondegenerateEdges i
  have hd_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hd_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hd_ne
  -- Step 1: `p` does not lie on any other edge `j ≠ i`.
  have hp_not_other : ∀ j : Fin P.numVertices, j ≠ i → p ∉ P.toPolygon.edgeSet ℝ j := by
    intro j hji hpj
    have hpi : p ∈ P.toPolygon.edgeSet ℝ i := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    have hv := P.isSimple.eq_vertex_of_mem_edgeSet hji.symm hpi hpj
    rcases hv with ⟨hjeq, hpv⟩ | ⟨_, hpa⟩
    · have hpb : p = b := by rw [hpv, hjeq]
      have : (t - 1) • (b - a) = 0 := by
        have hp_eq : p - b = (t - 1) • (b - a) := by
          simp only [p, a, b, Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul]
          push_cast
          ring
        rw [← hp_eq, hpb, sub_self]
      rcases smul_eq_zero.mp this with ht1 | hba0
      · linarith [ht.2]
      · exact hd_ne hba0
    · have : t • (b - a) = 0 := by
        have hp_eq : p - a = t • (b - a) := by
          simp only [p, a, b, Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul]
          push_cast
          ring
        rw [← hp_eq, hpa, sub_self]
      rcases smul_eq_zero.mp this with ht0 | hba0
      · linarith [ht.1]
      · exact hd_ne hba0
  -- Step 2: The union of all other edges is closed and misses `p`.
  let K_other : Set ℂ := ⋃ j ∈ (Finset.univ.erase i), P.toPolygon.edgeSet ℝ j
  have hK_closed : IsClosed K_other := by
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun j _ ↦ ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact (isCompact_Icc.image (AffineMap.continuous_of_finiteDimensional _)).isClosed
  have hp_not_K : p ∉ K_other := by
    simp only [K_other, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro ⟨j, hji, hpj⟩
    exact hp_not_other j hji hpj
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl p hp_not_K
  let r : ℝ := min r₁ (min (t * ‖b - a‖) ((1 - t) * ‖b - a‖))
  have hr : 0 < r := lt_min hr₁ (lt_min (mul_pos ht.1 hd_pos) (mul_pos (sub_pos.mpr ht.2) hd_pos))
  -- Step 3: Both open half-disks inside `ball p r` are disjoint from `polyBoundary P`.
  have hdisj_half : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Disjoint { z ∈ Metric.ball p r | 0 < σ * cross2D (b - a) (z - p) } (polyBoundary P) := by
    intro σ hσ
    rw [Set.disjoint_left]
    intro z hz hzb
    rw [polyBoundary_eq, Polygon.boundary, Set.mem_iUnion] at hzb
    rcases hzb with ⟨j, hzj⟩
    by_cases hji : j = i
    · subst hji
      rw [Polygon.edgeSet_eq_image_edgePath] at hzj
      rcases hzj with ⟨s, _, rfl⟩
      have hdiff : P.toPolygon.edgePath ℝ j s - p = (s - t) • (b - a) := by
        simp only [p, a, b, Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul]
        push_cast
        ring
      have hcross0 : cross2D (b - a) (P.toPolygon.edgePath ℝ j s - p) = 0 := by
        rw [hdiff]
        simp only [cross2D, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      have hpos := hz.2
      rw [hcross0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hz_ball₁ : z ∈ Metric.ball p r₁ :=
        Metric.ball_subset_ball (min_le_left _ _) hz.1
      have hz_K : z ∈ K_other := by
        simp only [K_other, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨j, hji, hzj⟩
      exact hball₁ hz_ball₁ hz_K
  -- Step 4: Each open half-disk is convex, hence preconnected.
  have hpreconn_half : ∀ σ : ℝ,
      IsPreconnected { z ∈ Metric.ball p r | 0 < σ * cross2D (b - a) (z - p) } := by
    intro σ
    refine Convex.isPreconnected ?_
    intro x hx y hy u v hu hv huv
    refine ⟨convex_ball p r hx.1 hy.1 hu hv huv, ?_⟩
    have hlin : cross2D (b - a) ((u • x + v • y) - p) =
        u * cross2D (b - a) (x - p) + v * cross2D (b - a) (y - p) := by
      have hp_eq : p = u • p + v • p := by rw [← add_smul, huv, one_smul]
      have hsub : (u • x + v • y) - p = u • (x - p) + v • (y - p) := by
        calc (u • x + v • y) - p = (u • x + v • y) - (u • p + v • p) := by rw [← hp_eq]
          _ = u • (x - p) + v • (y - p) := by simp [smul_sub]; abel
      rw [hsub]
      simp only [cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hlin, mul_add]
    have h1 : σ * (u * cross2D (b - a) (x - p)) = u * (σ * cross2D (b - a) (x - p)) := by ring
    have h2 : σ * (v * cross2D (b - a) (y - p)) = v * (σ * cross2D (b - a) (y - p)) := by ring
    rw [h1, h2]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      rw [hv1]
      linarith [hy.2]
    · have hterm1 : 0 < u * (σ * cross2D (b - a) (x - p)) := mul_pos hu' hx.2
      have hterm2 : 0 ≤ v * (σ * cross2D (b - a) (y - p)) := mul_nonneg hv hy.2.le
      linarith
  -- Step 5: `p ∈ frontier (polyInterior P)` gives an interior point in one of the two half-disks.
  have hp_bd : p ∈ polyBoundary P := by
    rw [polyBoundary_eq, Polygon.boundary, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hp_fr : p ∈ frontier (polyInterior P) := by rwa [frontier_polyInterior_eq]
  have hmem_cl : p ∈ closure (polyInterior P) := hp_fr.1
  obtain ⟨q, hq_int, hq_ball⟩ := Metric.mem_closure_iff.mp hmem_cl r hr
  have hq_ball' : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm]
    exact hq_ball
  have hq_not_bd : q ∉ polyBoundary P := (mem_polyInterior_iff.mp hq_int).2
  have hq_cross_ne : cross2D (b - a) (q - p) ≠ 0 := by
    intro hzero
    -- Since `q ∈ ball p r` and `cross2D (b - a) (q - p) = 0`, `q` lies on edge `i`, contradiction.
    have hcol : ∃ s : ℝ, q - p = s • (b - a) := by
      by_cases hre : (b - a).re ≠ 0
      · refine ⟨(q - p).re / (b - a).re, Complex.ext ?_ ?_⟩
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          field_simp [hre]
        · simp only [cross2D] at hzero
          simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          field_simp [hre]
          linarith
      · push Not at hre
        have him : (b - a).im ≠ 0 := by
          intro him0
          exact hd_ne (Complex.ext hre him0)
        refine ⟨(q - p).im / (b - a).im, Complex.ext ?_ ?_⟩
        · simp only [cross2D, hre, zero_mul, zero_sub, neg_eq_zero] at hzero
          have hqre : (q - p).re = 0 := (mul_eq_zero.mp hzero).resolve_left him
          simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hqre, hre, mul_zero]
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          field_simp [him]
    rcases hcol with ⟨s, hs⟩
    have hs_abs : |s| < min t (1 - t) := by
      have hdist : ‖q - p‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hq_ball'
      have hnorm : ‖q - p‖ = |s| * ‖b - a‖ := by rw [hs, norm_smul, Real.norm_eq_abs]
      have hr_le : r ≤ min (t * ‖b - a‖) ((1 - t) * ‖b - a‖) := min_le_right _ _
      have h1 : |s| * ‖b - a‖ < t * ‖b - a‖ :=
        lt_of_lt_of_le (hnorm ▸ hdist) (hr_le.trans (min_le_left _ _))
      have h2 : |s| * ‖b - a‖ < (1 - t) * ‖b - a‖ :=
        lt_of_lt_of_le (hnorm ▸ hdist) (hr_le.trans (min_le_right _ _))
      exact lt_min ((mul_lt_mul_iff_left₀ hd_pos).mp h1) ((mul_lt_mul_iff_left₀ hd_pos).mp h2)
    have hts_Icc : t + s ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : |s| < t := lt_of_lt_of_le hs_abs (min_le_left _ _)
      have h2 : |s| < 1 - t := lt_of_lt_of_le hs_abs (min_le_right _ _)
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hq_edge : q = P.toPolygon.edgePath ℝ i (t + s) := by
      have hq_eq : q = p + s • (b - a) := eq_add_of_sub_eq' hs
      rw [hq_eq]
      simp only [p, a, b, Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul]
      push_cast
      ring
    apply hq_not_bd
    rw [polyBoundary_eq, Polygon.boundary, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨t + s, hts_Icc, hq_edge.symm⟩
  rcases lt_or_gt_of_ne hq_cross_ne with hneg | hpos
  · refine ⟨r, hr, -1, Or.inr rfl, ?_⟩
    have hq_half : q ∈ { z ∈ Metric.ball p r | 0 < (-1 : ℝ) * cross2D (b - a) (z - p) } :=
      ⟨hq_ball', by linarith⟩
    have hsub_cl : { z ∈ Metric.ball p r | 0 < (-1 : ℝ) * cross2D (b - a) (z - p) } ⊆
        polyClosed P := by
      rw [polyClosed_eq]
      exact (hpreconn_half (-1)).subset_filledHull (hdisj_half (-1) (Or.inr rfl))
        ⟨q, hq_half, polyClosed_eq P ▸ polyInterior_subset_polyClosed P hq_int⟩
    intro z hz
    rw [mem_polyInterior_iff]
    exact ⟨hsub_cl hz, Set.disjoint_left.mp (hdisj_half (-1) (Or.inr rfl)) hz⟩
  · refine ⟨r, hr, 1, Or.inl rfl, ?_⟩
    have hq_half : q ∈ { z ∈ Metric.ball p r | 0 < (1 : ℝ) * cross2D (b - a) (z - p) } :=
      ⟨hq_ball', by linarith⟩
    have hsub_cl : { z ∈ Metric.ball p r | 0 < (1 : ℝ) * cross2D (b - a) (z - p) } ⊆
        polyClosed P := by
      rw [polyClosed_eq]
      exact (hpreconn_half 1).subset_filledHull (hdisj_half 1 (Or.inl rfl))
        ⟨q, hq_half, polyClosed_eq P ▸ polyInterior_subset_polyClosed P hq_int⟩
    intro z hz
    rw [mem_polyInterior_iff]
    exact ⟨hsub_cl hz, Set.disjoint_left.mp (hdisj_half 1 (Or.inl rfl)) hz⟩

/-- Crossing chains imply overlapping items (`main.tex:369`: "If the chains of two items cross,
then the items overlap."): if two boundary edges of simple polygons `P₁` and `P₂` cross
transversely, then their open Jordan interiors intersect nontrivially. -/
public theorem not_disjoint_polyInterior_of_crossing_edges {P₁ P₂ : TauCeti.SimplePolygon ℝ ℂ}
    {i₁ : Fin P₁.numVertices} {i₂ : Fin P₂.numVertices}
    (hcross : EdgesCrossTransversely P₁ P₂ i₁ i₂) :
    ¬ Disjoint (polyInterior P₁) (polyInterior P₂) := by
  rcases hcross with ⟨t₁, ht₁, t₂, ht₂, hp_eq, hdet⟩
  let d₁ : ℂ := P₁.toPolygon (finRotate P₁.numVertices i₁) - P₁.toPolygon i₁
  let d₂ : ℂ := P₂.toPolygon (finRotate P₂.numVertices i₂) - P₂.toPolygon i₂
  let p : ℂ := P₁.toPolygon.edgePath ℝ i₁ t₁
  obtain ⟨r₁, hr₁, σ₁, hσ₁, hsub₁⟩ := exists_open_half_disk_subset_polyInterior P₁ i₁ ht₁
  obtain ⟨r₂, hr₂, σ₂, hσ₂, hsub₂⟩ := exists_open_half_disk_subset_polyInterior P₂ i₂ ht₂
  rw [← hp_eq] at hsub₂
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let Δ : ℝ := cross2D d₁ d₂
  have hΔ : Δ ≠ 0 := hdet
  have hΔ' : d₁.re * d₂.im - d₁.im * d₂.re ≠ 0 := hΔ
  -- Solve `cross2D d₁ w₀ = σ₁` and `cross2D d₂ w₀ = σ₂`.
  let w₀ : ℂ := (Δ⁻¹ * σ₁) • d₂ - (Δ⁻¹ * σ₂) • d₁
  have hw₀_1 : cross2D d₁ w₀ = σ₁ := by
    dsimp only [w₀, Δ, cross2D]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hΔ']
    ring
  have hw₀_2 : cross2D d₂ w₀ = σ₂ := by
    have hcalc : cross2D d₂ w₀ = Δ⁻¹ * Δ * σ₂ := by
      dsimp only [w₀, Δ, cross2D]
      simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hcalc, inv_mul_cancel₀ hΔ, one_mul]
  let ε : ℝ := r / (2 * (‖w₀‖ + 1))
  have hε : 0 < ε := div_pos hr (by positivity)
  let z : ℂ := p + ε • w₀
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z - p = ε • w₀ := by simp [z]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le]
    have hlt : ‖w₀‖ < 2 * (‖w₀‖ + 1) := by linarith [norm_nonneg w₀]
    calc ε * ‖w₀‖ < ε * (2 * (‖w₀‖ + 1)) := mul_lt_mul_of_pos_left hlt hε
      _ = r := by dsimp only [ε]; field_simp
  have hz_1 : z ∈ polyInterior P₁ := by
    refine hsub₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hz_ball, ?_⟩
    have hdiff : z - p = ε • w₀ := by simp [z]
    have hcr : cross2D d₁ (z - p) = ε * σ₁ := by
      rw [hdiff]
      have hscale : cross2D d₁ (ε • w₀) = ε * cross2D d₁ w₀ := by
        simp only [cross2D, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hscale, hw₀_1]
    rw [hcr]
    rcases hσ₁ with rfl | rfl <;> linarith
  have hz_2 : z ∈ polyInterior P₂ := by
    refine hsub₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz_ball, ?_⟩
    have hdiff : z - p = ε • w₀ := by simp [z]
    have hcr : cross2D d₂ (z - p) = ε * σ₂ := by
      rw [hdiff]
      have hscale : cross2D d₂ (ε • w₀) = ε * cross2D d₂ w₀ := by
        simp only [cross2D, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hscale, hw₀_2]
    rw [hcr]
    rcases hσ₂ with rfl | rfl <;> linarith
  intro hdisj
  exact Set.disjoint_left.mp hdisj hz_1 hz_2

/-- Translated simple polygon `P` shifted by integer vector `t : ℤ × ℤ`. -/
@[expose]
public noncomputable def translateSimplePolygon (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    TauCeti.SimplePolygon ℝ ℂ where
  numVertices := P.numVertices
  toPolygon := P.toPolygon.map (AffineEquiv.constVAdd ℝ ℂ (gridVecToComplex t)).toAffineMap
  isSimple := P.isSimple.map (AffineEquiv.constVAdd ℝ ℂ (gridVecToComplex t)).injective

/-- The boundary of `translateSimplePolygon P t` equals `translatedBoundary P t`. -/
public theorem polyBoundary_translateSimplePolygon (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    polyBoundary (translateSimplePolygon P t) = translatedBoundary P t := by
  have : NeZero P.numVertices := ⟨(poly_numVertices_pos P).ne'⟩
  have hmap : ∀ s : ℝ,
      (translateSimplePolygon P t).toPolygon.boundaryParam s =
        P.toPolygon.boundaryParam s + gridVecToComplex t := by
    intro s
    have h := P.toPolygon.boundaryParam_map
      (AffineEquiv.constVAdd ℝ ℂ (gridVecToComplex t)).toAffineMap s
    simpa [translateSimplePolygon, add_comm] using h
  ext z
  rw [translatedBoundary_eq, mem_translateSet_iff, polyBoundary_eq, polyBoundary_eq,
    ← Polygon.range_boundaryParam, ← Polygon.range_boundaryParam]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, by rw [hmap s]; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hmap s, hs]; ring⟩

/-- The open interior of `translateSimplePolygon P t` equals `translatedInterior P t`. -/
public theorem polyInterior_translateSimplePolygon (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    polyInterior (translateSimplePolygon P t) = translatedInterior P t := by
  ext z
  rw [mem_polyInterior_iff, polyClosed_eq, translatedInterior_eq_filledHull_sdiff,
    polyBoundary_translateSimplePolygon P t]
  rfl

/-- Translated crossing chains imply `ItemsOverlap` (`main.tex:369`). -/
public theorem itemsOverlap_of_translated_crossing_edges {ι : Type*} (I : PackingInstance ι)
    (p q : Placement ι)
    (i₁ : Fin (I.shape p.item).numVertices) (i₂ : Fin (I.shape q.item).numVertices)
    (hcross : EdgesCrossTransversely
      (translateSimplePolygon (I.shape p.item) p.shift)
      (translateSimplePolygon (I.shape q.item) q.shift) i₁ i₂) :
    ItemsOverlap I p q := by
  rw [itemsOverlap_iff, ← polyInterior_translateSimplePolygon,
    ← polyInterior_translateSimplePolygon]
  exact not_disjoint_polyInterior_of_crossing_edges hcross

/-! ### Spatial Grid Pruning Soundness and Completeness (`main.tex:371-375`) -/

/-- Closed square grid cell of side length `s > 0` indexed by `(gx, gy) : ℤ × ℤ`
(`main.tex:373`). -/
public def squareGridCell (s : ℝ) (g : ℤ × ℤ) : Set ℂ :=
  rectBox ((g.1 : ℝ) * s) (((g.1 : ℝ) + 1) * s) ((g.2 : ℝ) * s) (((g.2 : ℝ) + 1) * s)

/-- The square grid cells of side length `s > 0` cover the entire plane `ℂ` (`main.tex:373`). -/
public theorem iUnion_squareGridCell_eq_univ {s : ℝ} (hs : 0 < s) :
    (⋃ g : ℤ × ℤ, squareGridCell s g) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨(⌊z.re / s⌋, ⌊z.im / s⌋), ?_⟩
  rw [squareGridCell, mem_rectBox_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Int.floor_le (z.re / s)
    exact (le_div_iff₀ hs).mp h
  · have h := (Int.lt_floor_add_one (z.re / s)).le
    exact (div_le_iff₀ hs).mp h
  · have h := Int.floor_le (z.im / s)
    exact (le_div_iff₀ hs).mp h
  · have h := (Int.lt_floor_add_one (z.im / s)).le
    exact (div_le_iff₀ hs).mp h

/-- Subset `I_C` of packed items in `S` intersecting at least one grid cell crossed by candidate
placement `p` (`main.tex:373`). -/
public noncomputable def gridCandidates {ι G : Type*} (I : PackingInstance ι)
    (cell : G → Set ℂ) (S : Finset (Placement ι)) (p : Placement ι) : Finset (Placement ι) := by
  classical
  exact S.filter fun q ↦ ∃ c : G,
    (cell c ∩ translatedInterior (I.shape p.item) p.shift).Nonempty ∧
    (cell c ∩ translatedInterior (I.shape q.item) q.shift).Nonempty

/-- `gridCandidates` is a subset of `S`. -/
public theorem gridCandidates_subset {ι G : Type*} (I : PackingInstance ι) (cell : G → Set ℂ)
    (S : Finset (Placement ι)) (p : Placement ι) :
    gridCandidates I cell S p ⊆ S := by
  classical
  exact Finset.filter_subset _ S

/-- Spatial grid pruning soundness and completeness (`main.tex:373`: "To check if the new item `i`
can be placed at the considered position, we only need to test for intersections between `i` and
the items in `I_C`."): for any family of grid cells covering `ℂ`, candidate placement `p` overlaps
some packed item in `S` if and only if `p` overlaps some item in `gridCandidates I cell S p`. -/
public theorem exists_overlap_iff_exists_overlap_gridCandidates {ι G : Type*}
    (I : PackingInstance ι) (cell : G → Set ℂ) (hcover : (⋃ c : G, cell c) = Set.univ)
    (S : Finset (Placement ι)) (p : Placement ι) :
    (∃ q ∈ S, ItemsOverlap I p q) ↔
      (∃ q ∈ gridCandidates I cell S p, ItemsOverlap I p q) := by
  classical
  constructor
  · rintro ⟨q, hqS, hover⟩
    have hne : (translatedInterior (I.shape p.item) p.shift ∩
        translatedInterior (I.shape q.item) q.shift).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp (itemsOverlap_iff.mp hover)
    rcases hne with ⟨z, hzp, hzq⟩
    have hz_univ : z ∈ ⋃ c : G, cell c := by
      rw [hcover]
      exact Set.mem_univ z
    rcases Set.mem_iUnion.mp hz_univ with ⟨c, hzc⟩
    refine ⟨q, Finset.mem_filter.mpr ⟨hqS, ⟨c, ⟨z, hzc, hzp⟩, ⟨z, hzc, hzq⟩⟩⟩, hover⟩
  · rintro ⟨q, hqC, hover⟩
    exact ⟨q, gridCandidates_subset I cell S p hqC, hover⟩

/-- Corollary for the standard square grid of side length `s > 0` (`main.tex:373`). -/
public theorem exists_overlap_iff_exists_overlap_squareGrid {ι : Type*}
    (I : PackingInstance ι) {s : ℝ} (hs : 0 < s)
    (S : Finset (Placement ι)) (p : Placement ι) :
    (∃ q ∈ S, ItemsOverlap I p q) ↔
      (∃ q ∈ gridCandidates I (squareGridCell s) S p, ItemsOverlap I p q) :=
  exists_overlap_iff_exists_overlap_gridCandidates I (squareGridCell s)
    (iUnion_squareGridCell_eq_univ hs) S p

end Papers.arxiv_2403_20123
