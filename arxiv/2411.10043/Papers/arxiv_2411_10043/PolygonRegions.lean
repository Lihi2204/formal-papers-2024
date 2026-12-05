module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.PerimeterBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological Region Helpers for Convex and Notched Simple Polygons (`arXiv:2411.10043`)

This module collects reusable topological characterization lemmas for convex and triangle-notched
planar simple polygons built on `PerimeterBounds` and `eq_jordanInside_of_frontier_subset`, shared
across the counterexample modules `Section2Refutation`, `Section3Refutation`, and
`Section4Refutation` for Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`).

## Main results

- `notMem_closure_of_open_disjoint`: points in an open set disjoint from `S` do not lie in
  `closure S`.
- `frontier_sdiff_subset_of_closed`: frontier decomposition of `U \ D` for open `U` and closed `D`.
- `convex_interior_frontier_closure`: exact `interior`, `frontier`, and `closure` identities for a
  strictly CCW convex planar simple polygon.
- `region_subset_relInterior_of_vertices`: convex-hull containment criterion inside a convex
  polygon's relative interior.
- `triangle_subset_open_wedge`, `notMem_closure_sdiff_of_open_wedge`,
  `mem_boundary_of_open_base_edge`: open-wedge exclusion and base-edge frontier reduction for
  simple polygons obtained by excising triangular pockets or dents.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-- Any point of an open set `W` disjoint from `S` lies outside `closure S`. -/
theorem notMem_closure_of_open_disjoint {W S : Set ℂ} (hW : IsOpen W)
    (hdisj : Disjoint W S) {x : ℂ} (hxW : x ∈ W) : x ∉ closure S := by
  intro hxcl
  have hsub : closure S ⊆ Wᶜ :=
    closure_minimal (fun y hy hyW ↦ Set.disjoint_left.mp hdisj hyW hy) hW.isClosed_compl
  exact hsub hxcl hxW

/-- The map `z ↦ cross2D a b z` is continuous on `ℂ`. -/
theorem continuous_cross2D_right (a b : ℂ) : Continuous fun z : ℂ ↦ cross2D a b z := by
  have hfun : (fun z : ℂ ↦ cross2D a b z) =
      fun z ↦ (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) :=
    funext fun z ↦ cross2D_eq a b z
  rw [hfun]
  fun_prop

/-- Frontier inclusion for the set difference `U \ D` of an open set `U` and a closed set `D`. -/
theorem frontier_sdiff_subset_of_closed {U D : Set ℂ} (hU : IsOpen U) (hD : IsClosed D) :
    frontier (U \ D) ⊆ (frontier U \ interior D) ∪ (closure U ∩ frontier D) := by
  intro x hx
  have hcl : x ∈ closure U := closure_mono sdiff_subset hx.1
  have hnot : x ∉ U \ D := by
    have h2 := hx.2
    rwa [(hU.sdiff hD).interior_eq] at h2
  have hnot_intD : x ∉ interior D := by
    intro hxD
    have hdisj : Disjoint (interior D) (U \ D) :=
      Set.disjoint_left.mpr fun y hyD hy ↦ hy.2 (interior_subset hyD)
    exact notMem_closure_of_open_disjoint isOpen_interior hdisj hxD hx.1
  by_cases hxU : x ∈ U
  · right
    have hxD : x ∈ D := by
      by_contra hnD
      exact hnot ⟨hxU, hnD⟩
    exact ⟨hcl, ⟨subset_closure hxD, hnot_intD⟩⟩
  · left
    exact ⟨⟨hcl, by rwa [hU.interior_eq]⟩, hnot_intD⟩

/-- Exact `interior`, `frontier`, and `closure` identities for a strictly CCW convex planar simple
polygon `D`. -/
theorem convex_interior_frontier_closure {D : PlanarSimplePolygon}
    (hU : polygonRelInterior D = {z : ℂ | ∀ i : Fin D.numVertices,
      0 < cross2D (D.toPolygon i) (D.toPolygon (finRotate D.numVertices i)) z})
    (hR : polygonRegion D = {z : ℂ | ∀ i : Fin D.numVertices,
      0 ≤ cross2D (D.toPolygon i) (D.toPolygon (finRotate D.numVertices i)) z}) :
    interior (polygonRegion D) = polygonRelInterior D ∧
    frontier (polygonRegion D) = D.toPolygon.boundary ℝ ∧
    closure (polygonRelInterior D) = polygonRegion D ∧
    frontier (polygonRelInterior D) ⊆ D.toPolygon.boundary ℝ := by
  have hint : interior (polygonRegion D) = polygonRelInterior D := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      obtain ⟨ε, hε, hball⟩ := hx
      rw [hU]
      intro i
      have hxR : x ∈ polygonRegion D := hball (Metric.mem_ball_self hε)
      rw [hR] at hxR
      have hge := hxR i
      by_contra hle
      push Not at hle
      have h0 : cross2D (D.toPolygon i) (D.toPolygon (finRotate D.numVertices i)) x = 0 :=
        le_antisymm hle hge
      set a := D.toPolygon i
      set b := D.toPolygon (finRotate D.numVertices i)
      have hab : a ≠ b := D.isSimple.hasNondegenerateEdges i
      set w : ℂ := ⟨b.im - a.im, -(b.re - a.re)⟩
      have hw0 : w ≠ 0 := by
        intro hw
        apply hab
        apply Complex.ext
        · have := congrArg Complex.im hw; simp [w] at this; linarith
        · have := congrArg Complex.re hw; simp [w] at this; linarith
      have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      set δ : ℝ := ε / (2 * ‖w‖)
      have hδ : 0 < δ := by positivity
      set z : ℂ := x + (δ : ℂ) * w
      have hz_ball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ)]
        have : δ * ‖w‖ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hw_norm]
        linarith
      have hzR := hball hz_ball
      rw [hR] at hzR
      have hz_ge := hzR i
      rw [cross2D_eq] at h0 hz_ge
      have hw2 : 0 < (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
        by_contra h
        push Not at h
        exact hab (Complex.ext (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])
          (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])).symm
      have hcalc : (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) =
          ((b.re - a.re) * (x.im - a.im) - (b.im - a.im) * (x.re - a.re)) -
          δ * ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) := by
        simp [z, w]; ring
      have hneg : 0 < δ * ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) := mul_pos hδ hw2
      linarith
    · exact interior_maximal (relInterior_subset_region D) (isOpen_relInterior D)
  have hfr : frontier (polygonRegion D) = D.toPolygon.boundary ℝ := by
    rw [frontier, (isClosed_region D).closure_eq, hint]
    ext x
    constructor
    · rintro ⟨hxR, hxU⟩
      rw [← relInterior_union_boundary] at hxR
      exact hxR.resolve_left hxU
    · intro hxB
      exact ⟨boundary_subset_region D hxB,
        Set.disjoint_right.mp (disjoint_relInterior_boundary D) hxB⟩
  have hfr_U : frontier (polygonRelInterior D) ⊆ D.toPolygon.boundary ℝ := by
    intro x hx
    have hxR : x ∈ polygonRegion D :=
      closure_minimal (relInterior_subset_region D) (isClosed_region D) hx.1
    have hxNotU : x ∉ polygonRelInterior D := by
      have h2 := hx.2
      rwa [(isOpen_relInterior D).interior_eq] at h2
    rw [← relInterior_union_boundary] at hxR
    exact hxR.resolve_left hxNotU
  have hcl : closure (polygonRelInterior D) = polygonRegion D := by
    have ⟨_, hcl_eq⟩ := eq_jordanInside_of_frontier_subset (isJordanCurve_boundary D)
      (isOpen_relInterior D)
      ((isCompact_region D).isBounded.subset (relInterior_subset_region D))
      (isConnected_relInterior D).nonempty (disjoint_relInterior_boundary D) hfr_U
    rw [polygonRegion_eq, hcl_eq]
  exact ⟨hint, hfr, hcl, hfr_U⟩

/-- If every vertex of a convex polygon `P` lies in the open relative interior of a convex polygon
`Q`, then `polygonRegion P ⊆ polygonRelInterior Q`. -/
theorem region_subset_relInterior_of_vertices {P Q : PlanarSimplePolygon}
    (hP_hull : polygonRegion P = convexHull ℝ (polygonVertices P.toPolygon))
    (hQ_U : polygonRelInterior Q = {z : ℂ | ∀ i : Fin Q.numVertices,
      0 < cross2D (Q.toPolygon i) (Q.toPolygon (finRotate Q.numVertices i)) z})
    (hverts : ∀ j : Fin P.numVertices, P.toPolygon j ∈ polygonRelInterior Q) :
    polygonRegion P ⊆ polygonRelInterior Q := by
  rw [hP_hull]
  have hconv : Convex ℝ (polygonRelInterior Q) := by
    rw [hQ_U]
    intro x hx y hy a b ha hb hab i
    have ha' : a = 1 - b := by linarith
    have hcomb := cross2D_lineMap (Q.toPolygon i) (Q.toPolygon (finRotate Q.numVertices i)) x y b
    rw [AffineMap.lineMap_apply_module, ← ha'] at hcomb
    rw [hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha0
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith [hy i]
    · nlinarith [hx i, hy i, hb]
  refine convexHull_min ?_ hconv
  intro x hx
  obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hx
  exact hverts j

/-- If every vertex of a convex polygon `N` lies strictly inside the open wedge
`{y | 0 < cross2D a b y ∧ 0 < cross2D b c y}`, then `polygonRegion N` lies in that open wedge. -/
theorem triangle_subset_open_wedge {N : PlanarSimplePolygon}
    (hN_hull : polygonRegion N = convexHull ℝ (polygonVertices N.toPolygon))
    {a b c : ℂ}
    (hverts : ∀ j : Fin N.numVertices,
      0 < cross2D a b (N.toPolygon j) ∧ 0 < cross2D b c (N.toPolygon j)) :
    polygonRegion N ⊆ {y : ℂ | 0 < cross2D a b y ∧ 0 < cross2D b c y} := by
  rw [hN_hull]
  refine convexHull_min ?_ ?_
  · intro y hy
    obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hy
    exact hverts j
  · intro x hx y hy s t hs ht hst
    have hs' : s = 1 - t := by linarith
    constructor
    · have hc := cross2D_lineMap a b x y t
      rw [AffineMap.lineMap_apply_module, ← hs'] at hc
      rw [hc]
      rcases eq_or_lt_of_le hs with rfl | hs0
      · have ht1 : t = 1 := by linarith
        rw [ht1]
        linarith [hy.1]
      · nlinarith [hx.1, hy.1, ht]
    · have hc := cross2D_lineMap b c x y t
      rw [AffineMap.lineMap_apply_module, ← hs'] at hc
      rw [hc]
      rcases eq_or_lt_of_le hs with rfl | hs0
      · have ht1 : t = 1 := by linarith
        rw [ht1]
        linarith [hy.2]
      · nlinarith [hx.2, hy.2, ht]

/-- Exclusion of open-wedge points of an excised triangle `D` from `closure (U \ D_all)`. -/
theorem notMem_closure_sdiff_of_open_wedge {U D_all : Set ℂ}
    {D : PlanarSimplePolygon} (hD3 : D.numVertices = 3)
    (hD_sub : polygonRegion D ⊆ D_all)
    (hD_R : polygonRegion D =
      {z : ℂ | ∀ i : Fin D.numVertices,
        0 ≤ cross2D (D.toPolygon i) (D.toPolygon (finRotate D.numVertices i)) z})
    {p₀ p₁ p₂ : ℂ}
    (hp₀ : D.toPolygon ⟨0, by omega⟩ = p₀)
    (hp₁ : D.toPolygon ⟨1, by omega⟩ = p₁)
    (hp₂ : D.toPolygon ⟨2, by omega⟩ = p₂)
    (hU_edge : ∀ y ∈ U, 0 < cross2D p₂ p₀ y)
    {x : ℂ} (hx0 : 0 < cross2D p₀ p₁ x) (hx1 : 0 < cross2D p₁ p₂ x) :
    x ∉ closure (U \ D_all) := by
  set W : Set ℂ := {y | 0 < cross2D p₀ p₁ y ∧ 0 < cross2D p₁ p₂ y}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_cross2D_right p₀ p₁)).inter
      (isOpen_lt continuous_const (continuous_cross2D_right p₁ p₂))
  have hW_disj : Disjoint W (U \ D_all) := by
    rw [Set.disjoint_left]
    intro y hyW ⟨hyU, hyNot⟩
    apply hyNot
    apply hD_sub
    rw [hD_R]
    cases D with
    | mk nv poly hsim =>
      dsimp only at hD3 hp₀ hp₁ hp₂ ⊢
      subst hD3
      intro k
      fin_cases k
      · change 0 ≤ cross2D (poly ⟨0, by decide⟩) (poly ⟨1, by decide⟩) y
        rw [hp₀, hp₁]; exact le_of_lt hyW.1
      · change 0 ≤ cross2D (poly ⟨1, by decide⟩) (poly ⟨2, by decide⟩) y
        rw [hp₁, hp₂]; exact le_of_lt hyW.2
      · change 0 ≤ cross2D (poly ⟨2, by decide⟩) (poly ⟨0, by decide⟩) y
        rw [hp₂, hp₀]; exact le_of_lt (hU_edge y hyU)
  exact notMem_closure_of_open_disjoint hW_open hW_disj ⟨hx0, hx1⟩

/-- Membership of an affine edge point in `poly.boundary ℝ` (forward orientation). -/
theorem edge_eq_boundary_mem {n : ℕ} {poly : Polygon ℂ n} {i : Fin n} {a b : ℂ}
    (ha : poly i = a) (hb : poly (finRotate n i) = b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ poly.boundary ℝ := by
  rw [← ha, ← hb]
  exact Set.mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩

/-- Membership of an affine edge point in `poly.boundary ℝ` (reversed orientation). -/
theorem edge_eq_boundary_mem_rev {n : ℕ} {poly : Polygon ℂ n} {i : Fin n} {a b : ℂ}
    (ha : poly (finRotate n i) = a) (hb : poly i = b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ poly.boundary ℝ := by
  rw [← ha, ← hb]
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [Polygon.edgeSet, affineSegment_comm]
  exact ⟨t, ht, rfl⟩

/-- Any point on the closed base edge `[p₂, p₀]` of an excised triangle `D` that lies in
`closure (U \ D_all)` must be one of the endpoints `p₀` or `p₂`, hence lies on `P.boundary`. -/
theorem mem_boundary_of_open_base_edge {U D_all : Set ℂ} {P D : PlanarSimplePolygon}
    (hD3 : D.numVertices = 3)
    (hD_sub : polygonRegion D ⊆ D_all)
    (hD_R : polygonRegion D =
      {z : ℂ | ∀ i : Fin D.numVertices,
        0 ≤ cross2D (D.toPolygon i) (D.toPolygon (finRotate D.numVertices i)) z})
    {p₀ p₁ p₂ : ℂ}
    (hp₀ : D.toPolygon ⟨0, by omega⟩ = p₀)
    (hp₁ : D.toPolygon ⟨1, by omega⟩ = p₁)
    (hp₂ : D.toPolygon ⟨2, by omega⟩ = p₂)
    (hp₀_P : p₀ ∈ P.toPolygon.boundary ℝ)
    (hp₂_P : p₂ ∈ P.toPolygon.boundary ℝ)
    (hU_edge : ∀ y ∈ U, 0 < cross2D p₂ p₀ y)
    (hpos0 : 0 < cross2D p₀ p₁ p₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hcl : AffineMap.lineMap p₂ p₀ t ∈ closure (U \ D_all)) :
    AffineMap.lineMap p₂ p₀ t ∈ P.toPolygon.boundary ℝ := by
  by_cases ht0 : t = 0
  · simpa [ht0] using hp₂_P
  · by_cases ht1 : t = 1
    · simpa [ht1] using hp₀_P
    · exfalso
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have h0 : 0 < cross2D p₀ p₁ (AffineMap.lineMap p₂ p₀ t) := by
        rw [cross2D_lineMap, cross2D_self_right, mul_zero, add_zero]
        exact mul_pos (by linarith) hpos0
      have h1 : 0 < cross2D p₁ p₂ (AffineMap.lineMap p₂ p₀ t) := by
        rw [cross2D_lineMap, cross2D_self_mid, mul_zero, zero_add, cross2D_cycle]
        exact mul_pos ht_pos hpos0
      exact notMem_closure_sdiff_of_open_wedge hD3 hD_sub hD_R hp₀ hp₁ hp₂ hU_edge h0 h1 hcl

/-- Variant of `ccw_of_intPolygonConvexCCWB` stated directly on `(intPolygon D v) i` so callers do
not need to rewrite `intPolygon_apply` manually. -/
theorem ccw_intPolygon_of_check {D n : ℕ} (hD : (0 : ℝ) < D) {v : Fin n → ℤ × ℤ}
    (hcheck : intPolygonConvexCCWB v = true) :
    ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i →
      0 < cross2D ((intPolygon D v) i) ((intPolygon D v) (finRotate n i)) ((intPolygon D v) j) := by
  intro i j h1 h2
  simp only [intPolygon_apply]
  exact ccw_of_intPolygonConvexCCWB hD hcheck i j h1 h2

/-- Any point on an edge of `P` coinciding with an edge of a convex polygon `B` lies outside
`polygonRelInterior B`. -/
theorem edge_notMem_convex_relInterior {B P : PlanarSimplePolygon}
    (hB_U : polygonRelInterior B = {z : ℂ | ∀ i : Fin B.numVertices,
      0 < cross2D (B.toPolygon i) (B.toPolygon (finRotate B.numVertices i)) z})
    {j : Fin B.numVertices} {k : Fin P.numVertices}
    (h1 : P.toPolygon k = B.toPolygon j)
    (h2 : P.toPolygon (finRotate P.numVertices k) = B.toPolygon (finRotate B.numVertices j))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.toPolygon.edgePath ℝ k t ∉ polygonRelInterior B := by
  rw [hB_U]
  intro hmem
  have h0 : cross2D (B.toPolygon j) (B.toPolygon (finRotate B.numVertices j))
      (P.toPolygon.edgePath ℝ k t) = 0 := by
    rw [Polygon.edgePath, h1, h2]
    exact cross2D_eq_zero_of_mem_affineSegment ⟨t, ht, rfl⟩
  linarith [hmem j]

/-- Disjointness of a polygon edge from a grid segment via `intSegsDisjointB`. -/
theorem edgeSet_disjoint_affineSegment_of_check {D : ℕ} (hD : (0 : ℝ) < D)
    {P : PlanarSimplePolygon} {k : Fin P.numVertices} {a b c d : ℤ × ℤ}
    (ha : P.toPolygon k = intPt D a)
    (hb : P.toPolygon (finRotate P.numVertices k) = intPt D b)
    (hcheck : intSegsDisjointB a b c d = true) :
    Disjoint (P.toPolygon.edgeSet ℝ k) (affineSegment ℝ (intPt D c) (intPt D d)) := by
  rw [Polygon.edgeSet, ha, hb]
  exact disjoint_affineSegment_of_intSegsDisjointB hD hcheck

/-- Value of `finRotate n k` when `n = m` is known by an explicit equality `h`. -/
theorem finRotate_val_of_eq {n m : ℕ} (h : n = m) (k : Fin n) :
    ((finRotate n k : Fin n) : ℕ) = (k.val + 1) % m := by
  subst h
  cases n with
  | zero => exact Fin.elim0 k
  | succ m' =>
    cases m' with
    | zero => simp
    | succ m'' =>
      rw [finRotate_apply, Fin.val_add, Fin.val_one]

/-- Euclidean distance on `ℂ` expressed via `Real.sqrt` of squared coordinate differences. -/
theorem dist_complex_eq_sqrt (p q : ℂ) :
    dist p q = Real.sqrt ((p.re - q.re) ^ 2 + (p.im - q.im) ^ 2) := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq]

private theorem exists_delta_outside {n : ℕ} [NeZero n] {R : Polygon ℂ n}
    {v : ℂ} (hv : v ∉ weakRegion R) :
    ∃ δ > 0, ∀ q : Polygon ℂ n, q.IsSimple ℝ →
      (∀ i : Fin n, dist (q i) (R i) ≤ δ) → v ∈ TauCeti.jordanOutside (q.boundary ℝ) := by
  have hv_bd : v ∉ R.boundary ℝ := fun h ↦ hv (mem_weakRegion_iff.mpr (Or.inl h))
  have hv_int : v ∉ weakRelInterior R := fun h ↦ hv (mem_weakRegion_iff.mpr (Or.inr h))
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  have hcomp : IsCompact (R.boundary ℝ) := by
    rw [← R.range_boundaryParamCircle]
    exact isCompact_range R.continuous_boundaryParamCircle
  have hne : (R.boundary ℝ).Nonempty :=
    ⟨R ⟨0, Nat.pos_of_neZero n⟩, R.apply_mem_boundary ℝ _⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
  have hpos : 0 < dist x₀ v := dist_pos.mpr fun h ↦ hv_bd (h ▸ hx₀)
  refine ⟨dist x₀ v / 2, half_pos hpos, fun q hq hpq ↦ ?_⟩
  have hε : ∀ x ∈ R.boundary ℝ, dist x₀ v / 2 < dist x v := fun x hx ↦
    lt_of_lt_of_le (half_lt_self hpos) (hmin hx)
  obtain ⟨hq_not, hwpq⟩ := polyWindingNumber_eq_of_perturbation hv_bd hε hpq
  have hnot_in : v ∉ TauCeti.jordanInside (q.boundary ℝ) := by
    intro hvin
    exact hv_int (mem_weakRelInterior_of_perturbation hq hv_bd (half_pos hpos) hε hpq hvin)
  rw [TauCeti.mem_jordanOutside_iff]
  intro hfh
  exact hnot_in (TauCeti.mem_jordanInside_iff.mpr ⟨hfh, hq_not⟩)

/-- Simultaneous simple `ε`-perturbation of a weakly simple polygon `R` that stays within `ε` of
every vertex (and boundary point) of `R`, places a finite list of `weakRelInterior R` points in
`jordanInside`, and places a finite list of `(weakRegion R)ᶜ` points in `jordanOutside`. -/
theorem exists_perturbation_for_weaklySimple {n : ℕ} {R : Polygon ℂ n}
    (hws : IsWeaklySimple R) (insidePts outsidePts : List ℂ)
    (hIn : ∀ u ∈ insidePts, u ∈ weakRelInterior R)
    (hOut : ∀ v ∈ outsidePts, v ∉ weakRegion R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polygon ℂ n, q.IsSimple ℝ ∧
      (∀ i : Fin n, dist (q i) (R i) ≤ ε) ∧
      |polygonPerimeter q - polygonPerimeter R| ≤ 2 * (n : ℝ) * ε ∧
      (∀ p ∈ q.boundary ℝ, ∃ p₀ ∈ R.boundary ℝ, dist p p₀ ≤ ε) ∧
      (∀ p₀ ∈ R.boundary ℝ, ∃ p ∈ q.boundary ℝ, dist p p₀ ≤ ε) ∧
      (∀ u ∈ insidePts, u ∈ TauCeti.jordanInside (q.boundary ℝ)) ∧
      (∀ v ∈ outsidePts, v ∈ TauCeti.jordanOutside (q.boundary ℝ)) := by
  have hws' := isWeaklySimple_iff.mp hws
  have : NeZero n := ⟨by have := hws'.1; omega⟩
  have hexIn : ∃ δ₁ > 0, ∀ u ∈ insidePts, ∀ q : Polygon ℂ n, q.IsSimple ℝ →
      (∀ i : Fin n, dist (q i) (R i) ≤ δ₁) → u ∈ TauCeti.jordanInside (q.boundary ℝ) := by
    induction insidePts with
    | nil => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | cons a l ih =>
      obtain ⟨δl, hδl, hl⟩ := ih (fun u hu ↦ hIn u (List.mem_cons_of_mem a hu))
      obtain ⟨_, δa, hδa, ha⟩ := mem_weakRelInterior_iff.mp (hIn a (List.mem_cons_self ..))
      refine ⟨min δa δl, lt_min hδa hδl, fun u hu q hq hpq ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hul
      · exact ha q hq (fun i ↦ (hpq i).trans (min_le_left _ _))
      · exact hl u hul q hq (fun i ↦ (hpq i).trans (min_le_right _ _))
  have hexOut : ∃ δ₂ > 0, ∀ v ∈ outsidePts, ∀ q : Polygon ℂ n, q.IsSimple ℝ →
      (∀ i : Fin n, dist (q i) (R i) ≤ δ₂) → v ∈ TauCeti.jordanOutside (q.boundary ℝ) := by
    induction outsidePts with
    | nil => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | cons a l ih =>
      obtain ⟨δl, hδl, hl⟩ := ih (fun v hv ↦ hOut v (List.mem_cons_of_mem a hv))
      obtain ⟨δa, hδa, ha⟩ := exists_delta_outside (hOut a (List.mem_cons_self ..))
      refine ⟨min δa δl, lt_min hδa hδl, fun v hv q hq hpq ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvl
      · exact ha q hq (fun i ↦ (hpq i).trans (min_le_left _ _))
      · exact hl v hvl q hq (fun i ↦ (hpq i).trans (min_le_right _ _))
  obtain ⟨δ₁, hδ₁, hallIn⟩ := hexIn
  obtain ⟨δ₂, hδ₂, hallOut⟩ := hexOut
  set δ := min ε (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hε (lt_min hδ₁ hδ₂)
  obtain ⟨q, hq, hpq⟩ := hws'.2 δ hδ
  have hpqε : ∀ i : Fin n, dist (q i) (R i) ≤ ε :=
    fun i ↦ (hpq i).trans (min_le_left _ _)
  have hedge_dist : ∀ (i : Fin n) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      dist (q.edgePath ℝ i s) (R.edgePath ℝ i s) ≤ ε := by
    intro i s hs
    rw [Polygon.edgePath, Polygon.edgePath, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, dist_eq_norm]
    have hsub : ((1 - s) • q i + s • q (finRotate n i)) -
        ((1 - s) • R i + s • R (finRotate n i)) =
        (1 - s) • (q i - R i) + s • (q (finRotate n i) - R (finRotate n i)) := by module
    rw [hsub]
    calc
      ‖(1 - s) • (q i - R i) + s • (q (finRotate n i) - R (finRotate n i))‖
        ≤ ‖(1 - s) • (q i - R i)‖ + ‖s • (q (finRotate n i) - R (finRotate n i))‖ :=
          norm_add_le _ _
      _ = (1 - s) * dist (q i) (R i) + s * dist (q (finRotate n i)) (R (finRotate n i)) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
            Real.norm_of_nonneg hs.1, ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ (1 - s) * ε + s * ε := by
          have h1 := hpqε i
          have h2 := hpqε (finRotate n i)
          nlinarith [hs.1, hs.2]
      _ = ε := by ring
  refine ⟨q, hq, hpqε, abs_polygonPerimeter_sub_le hpqε, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Polygon.mem_boundary_iff] at hp
    obtain ⟨i, s, hs, rfl⟩ := hp
    exact ⟨R.edgePath ℝ i s, Polygon.mem_boundary_iff.mpr ⟨i, s, hs, rfl⟩, hedge_dist i hs⟩
  · intro p₀ hp₀
    rw [Polygon.mem_boundary_iff] at hp₀
    obtain ⟨i, s, hs, rfl⟩ := hp₀
    exact ⟨q.edgePath ℝ i s, Polygon.mem_boundary_iff.mpr ⟨i, s, hs, rfl⟩, hedge_dist i hs⟩
  · intro u hu
    exact hallIn u hu q hq (fun i ↦ (hpq i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro v hv
    exact hallOut v hv q hq (fun i ↦ (hpq i).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Every point `p ∈ q.boundary ℝ` is attained by `q.boundaryParam t` for some `t ∈ [0, n]`. -/
theorem exists_param_in_zero_n {n : ℕ} [NeZero n] (q : Polygon ℂ n) {p : ℂ}
    (hp : p ∈ q.boundary ℝ) : ∃ t ∈ Icc (0 : ℝ) (n : ℝ), q.boundaryParam t = p := by
  rw [Polygon.mem_boundary_iff] at hp
  obtain ⟨i, s, hs, rfl⟩ := hp
  refine ⟨(i : ℕ) + s, ⟨add_nonneg (Nat.cast_nonneg _) hs.1, ?_⟩, q.boundaryParam_natCast_add i hs⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  linarith [hs.2]

/-- Every point `p ∈ q.boundary ℝ` is attained by `q.boundaryParam t` inside any shifted period
`[t₀, t₀ + n]` with `t₀ ∈ [0, n]`. -/
theorem exists_param_in_shift {n : ℕ} [NeZero n] (q : Polygon ℂ n) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) (n : ℝ)) {p : ℂ} (hp : p ∈ q.boundary ℝ) :
    ∃ t ∈ Icc t₀ (t₀ + (n : ℝ)), q.boundaryParam t = p := by
  obtain ⟨u, hu, hqu⟩ := exists_param_in_zero_n q hp
  by_cases htu : t₀ ≤ u
  · exact ⟨u, ⟨htu, by linarith [hu.2, ht₀.1]⟩, hqu⟩
  · refine ⟨u + (n : ℝ), ⟨by linarith [hu.1, ht₀.2], by linarith⟩, ?_⟩
    rw [q.periodic_boundaryParam, hqu]

/-- If `x` lies strictly on the open shared edge `a–b` between two strictly CCW convex polygons
`A` (edge `iA` runs `a → b`) and `B` (edge `iB` runs `b → a`), and `x` lies strictly inside all
other open left half-planes of `A` and `B`, then `x ∈ interior (polygonRegion A ∪ polygonRegion B)`.
-/
theorem mem_interior_union_of_shared_edge {A B : PlanarSimplePolygon}
    (hA : polygonRegion A = {z : ℂ | ∀ i : Fin A.numVertices,
      0 ≤ cross2D (A.toPolygon i) (A.toPolygon (finRotate A.numVertices i)) z})
    (hB : polygonRegion B = {z : ℂ | ∀ i : Fin B.numVertices,
      0 ≤ cross2D (B.toPolygon i) (B.toPolygon (finRotate B.numVertices i)) z})
    {iA : Fin A.numVertices} {iB : Fin B.numVertices}
    (h1 : A.toPolygon iA = B.toPolygon (finRotate B.numVertices iB))
    (h2 : A.toPolygon (finRotate A.numVertices iA) = B.toPolygon iB)
    {x : ℂ}
    (hxA : ∀ i : Fin A.numVertices, i ≠ iA →
      0 < cross2D (A.toPolygon i) (A.toPolygon (finRotate A.numVertices i)) x)
    (hxB : ∀ i : Fin B.numVertices, i ≠ iB →
      0 < cross2D (B.toPolygon i) (B.toPolygon (finRotate B.numVertices i)) x) :
    x ∈ interior (polygonRegion A ∪ polygonRegion B) := by
  set W : Set ℂ :=
    (⋂ i : Fin A.numVertices, if i = iA then univ else
      {z : ℂ | 0 < cross2D (A.toPolygon i) (A.toPolygon (finRotate A.numVertices i)) z}) ∩
    (⋂ i : Fin B.numVertices, if i = iB then univ else
      {z : ℂ | 0 < cross2D (B.toPolygon i) (B.toPolygon (finRotate B.numVertices i)) z})
  have hW_open : IsOpen W := by
    refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (isOpen_iInter_of_finite fun i ↦ ?_)
    · split_ifs
      · exact isOpen_univ
      · exact isOpen_lt continuous_const (continuous_cross2D_right _ _)
    · split_ifs
      · exact isOpen_univ
      · exact isOpen_lt continuous_const (continuous_cross2D_right _ _)
  have hxW : x ∈ W := by
    refine ⟨mem_iInter.mpr fun i ↦ ?_, mem_iInter.mpr fun i ↦ ?_⟩
    · split_ifs with h
      · trivial
      · exact hxA i h
    · split_ifs with h
      · trivial
      · exact hxB i h
  have hW_sub : W ⊆ polygonRegion A ∪ polygonRegion B := by
    intro z hz
    by_cases hsign : 0 ≤ cross2D (A.toPolygon iA) (A.toPolygon (finRotate A.numVertices iA)) z
    · left
      rw [hA]
      intro i
      by_cases hi : i = iA
      · exact hi ▸ hsign
      · have := mem_iInter.mp hz.1 i
        simp only [hi, ↓reduceIte] at this
        exact le_of_lt this
    · right
      rw [hB]
      intro i
      by_cases hi : i = iB
      · subst hi
        rw [← h2, ← h1]
        have hswap : cross2D (A.toPolygon (finRotate A.numVertices iA)) (A.toPolygon iA) z =
            -cross2D (A.toPolygon iA) (A.toPolygon (finRotate A.numVertices iA)) z := by
          rw [cross2D_eq, cross2D_eq]; ring
        linarith
      · have := mem_iInter.mp hz.2 i
        simp only [hi, ↓reduceIte] at this
        exact le_of_lt this
  exact interior_maximal hW_sub hW_open hxW

/-- Jordan-interior and region identification for a simple polygon `P` decomposed into the closed
union of three convex simple polygons `A₁, A₂, A₃`. -/
theorem union3_relInterior_and_region {P A₁ A₂ A₃ : PlanarSimplePolygon}
    (h1 : closure (polygonRelInterior A₁) = polygonRegion A₁)
    (h2 : closure (polygonRelInterior A₂) = polygonRegion A₂)
    (h3 : closure (polygonRelInterior A₃) = polygonRegion A₃)
    (hdisj : Disjoint (interior (polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃))
      (P.toPolygon.boundary ℝ))
    (hfr : frontier (interior (polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃)) ⊆
      P.toPolygon.boundary ℝ) :
    polygonRelInterior P = interior (polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃) ∧
    polygonRegion P = polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃ := by
  set K := polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃
  have hK_closed : IsClosed K :=
    ((isClosed_region A₁).union (isClosed_region A₂)).union (isClosed_region A₃)
  have hU_bdd : Bornology.IsBounded (interior K) :=
    (((isCompact_region A₁).union (isCompact_region A₂)).union
      (isCompact_region A₃)).isBounded.subset interior_subset
  have hA1_sub : polygonRelInterior A₁ ⊆ interior K :=
    interior_maximal ((relInterior_subset_region A₁).trans (subset_union_left.trans
      subset_union_left)) (isOpen_relInterior A₁)
  have hA2_sub : polygonRelInterior A₂ ⊆ interior K :=
    interior_maximal ((relInterior_subset_region A₂).trans (subset_union_right.trans
      subset_union_left)) (isOpen_relInterior A₂)
  have hA3_sub : polygonRelInterior A₃ ⊆ interior K :=
    interior_maximal ((relInterior_subset_region A₃).trans subset_union_right)
      (isOpen_relInterior A₃)
  have hU_ne : (interior K).Nonempty := (isConnected_relInterior A₁).nonempty.mono hA1_sub
  have ⟨hU_eq, hcl_eq⟩ := eq_jordanInside_of_frontier_subset (isJordanCurve_boundary P)
    isOpen_interior hU_bdd hU_ne hdisj hfr
  have hclK : closure (interior K) = K := by
    apply Subset.antisymm (closure_minimal interior_subset hK_closed)
    change polygonRegion A₁ ∪ polygonRegion A₂ ∪ polygonRegion A₃ ⊆ closure (interior K)
    rw [← h1, ← h2, ← h3]
    exact union_subset (union_subset (closure_mono hA1_sub) (closure_mono hA2_sub))
      (closure_mono hA3_sub)
  exact ⟨by rw [polygonRelInterior_eq, ← hU_eq], by rw [polygonRegion_eq, ← hcl_eq, hclK]⟩

/-- A point `x` that admits a ray direction `w ≠ 0` escaping `K` for all arbitrarily small positive
steps cannot belong to `interior K`. -/
theorem notMem_interior_of_escape_dir {K : Set ℂ} {x w : ℂ} (hw : w ≠ 0)
    (hesc : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → x + (δ : ℂ) * w ∉ K) : x ∉ interior K := by
  intro hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr, hball⟩ := hx
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set δ : ℝ := min 1 (r / (2 * ‖w‖))
  have hδpos : 0 < δ := lt_min one_pos (div_pos hr (by positivity))
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hmem : x + (δ : ℂ) * w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hδpos)]
    have hle : δ ≤ r / (2 * ‖w‖) := min_le_right _ _
    have hmul : δ * (2 * ‖w‖) ≤ r := (le_div_iff₀ (by positivity)).mp hle
    linarith
  exact hesc δ hδpos hδle1 (hball hmem)

/-- Frontier of `interior (K₁ ∪ K₂ ∪ K₃)` is contained in `frontier K₁ ∪ frontier K₂ ∪ frontier K₃`.
-/
theorem frontier_interior_union3_subset (K₁ K₂ K₃ : Set ℂ) :
    frontier (interior (K₁ ∪ K₂ ∪ K₃)) ⊆ frontier K₁ ∪ frontier K₂ ∪ frontier K₃ := by
  set K := K₁ ∪ K₂ ∪ K₃
  have hsub1 : frontier (interior K) ⊆ frontier K := by
    intro x hx
    have hx2 := hx.2
    rw [interior_interior] at hx2
    exact ⟨closure_mono interior_subset hx.1, hx2⟩
  have hf1 := (frontier_union_subset (K₁ ∪ K₂) K₃).trans
    (union_subset_union inter_subset_left inter_subset_right)
  have hf2 := (frontier_union_subset K₁ K₂).trans
    (union_subset_union inter_subset_left inter_subset_right)
  exact hsub1.trans (hf1.trans (union_subset_union_left _ hf2))

end Papers.arxiv_2411_10043
