module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Path.Variation

/-!
# Core Definitions for Multirobot Watchman Routes in a Simple Polygon

This module introduces the canonical geometric carriers for `arXiv:2405.21034`
(*Multirobot Watchman Routes in a Simple Polygon*, Joseph S. B. Mitchell and Linh Nguyen,
Section 2, `main.tex:46-52`), built directly on
`TauCeti.SimplePolygon`, `TauCeti.filledHull`, `TauCeti.intrinsicEDist`, `Path`,
`eVariationOn`, and `MeasureTheory.volume` on `ℂ`:

- Simple polygon boundary, closed region (`polygonRegion`), interior (`polygonInterior`),
  and Lebesgue area (`polygonArea`).
- Simple orthogonal polygons (`IsOrthogonalPolygon`) and integer vertex coordinates
  (`HasIntegerVertices`).
- Line-of-sight visibility (`Sees`, `visibilityRegion`), including monotonicity, union
  additivity, and the Jordan enclosure visibility theorem (`visibilityRegion_subset_of_filledHull`).
- Anchored watchman tours (`AnchoredTour`), Euclidean arclength (`tourLength`), geodesic disks
  (`geodesicDisk`), multirobot full-visibility and quota watchman routes (`IsWatchmanRoutes`,
  `IsQuotaWatchmanRoutes`), and optimal route lengths (`quotaOptLength`, `singleQuotaOptLength`,
  `minQuotaRadius`).
- Rectilinear (axis-parallel) paths and tours (`RectilinearPath`, `RectilinearTour`), L1 length
  (`rectLength`), L1 geodesic distance (`l1GeodesicEDist`), and L1/L2 `k`-WRP optima
  (`kWRPOptL1`, `kWRPOptL2`, `singleOrthOptL1`).
-/

public section

namespace Papers.arxiv_2405_21034

open MeasureTheory Set Topology TauCeti
open scoped ENNReal unitInterval

/-! ### Simple Polygon Regions and Orthogonal Polygons -/

section PolygonRegions

/-- The boundary polygonal chain $\partial P \subseteq \mathbb{C}$ of a planar simple polygon. -/
noncomputable def polygonBoundary (P : SimplePolygon ℝ ℂ) : Set ℂ :=
  P.toPolygon.boundary ℝ

/-- The closed simple polygon region $P \subseteq \mathbb{C}$, defined as the Jordan filled hull
of its boundary $\partial P$. -/
noncomputable def polygonRegion (P : SimplePolygon ℝ ℂ) : Set ℂ :=
  filledHull (polygonBoundary P)

/-- The open interior $\mathrm{int}(P) = P \setminus \partial P$ of a simple polygon. -/
noncomputable def polygonInterior (P : SimplePolygon ℝ ℂ) : Set ℂ :=
  polygonRegion P \ polygonBoundary P

/-- The two-dimensional Lebesgue area $|P|$ of a simple polygon in $\mathbb{C}$. -/
noncomputable def polygonArea (P : SimplePolygon ℝ ℂ) : ℝ≥0∞ :=
  volume (polygonRegion P)

/-- The boundary of a nonempty simple planar polygon is a Jordan curve. -/
theorem isJordanCurve_polygonBoundary (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsJordanCurve (polygonBoundary P) :=
  P.isSimple.isJordanCurve_boundary

/-- The boundary $\partial P$ equals `P.toPolygon.boundary ℝ`. -/
theorem polygonBoundary_eq_boundary (P : SimplePolygon ℝ ℂ) :
    polygonBoundary P = P.toPolygon.boundary ℝ := by
  rfl

/-- The closed polygon region equals `filledHull (polygonBoundary P)`. -/
theorem polygonRegion_eq_filledHull (P : SimplePolygon ℝ ℂ) :
    polygonRegion P = filledHull (polygonBoundary P) := by
  rfl

/-- The open polygon interior equals `polygonRegion P \ polygonBoundary P`. -/
theorem polygonInterior_eq_sdiff (P : SimplePolygon ℝ ℂ) :
    polygonInterior P = polygonRegion P \ polygonBoundary P := by
  rfl

/-- The interior $\mathrm{int}(P)$ is a subset of the closed polygon region $P$. -/
theorem polygonInterior_subset_polygonRegion (P : SimplePolygon ℝ ℂ) :
    polygonInterior P ⊆ polygonRegion P :=
  sdiff_subset

/-- The boundary $\partial P$ is a subset of the closed polygon region $P$. -/
theorem polygonBoundary_subset_polygonRegion (P : SimplePolygon ℝ ℂ) :
    polygonBoundary P ⊆ polygonRegion P :=
  subset_filledHull

/-- Every vertex of a simple polygon lies on its boundary. -/
theorem vertex_mem_polygonBoundary (P : SimplePolygon ℝ ℂ)
    (i : Fin P.numVertices) :
    P.toPolygon i ∈ polygonBoundary P := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [Polygon.edgePath]⟩

/-- Every vertex of a simple polygon belongs to its closed region. -/
theorem vertex_mem_polygonRegion (P : SimplePolygon ℝ ℂ)
    (i : Fin P.numVertices) :
    P.toPolygon i ∈ polygonRegion P :=
  polygonBoundary_subset_polygonRegion P (vertex_mem_polygonBoundary P i)

/-- The closed region of a nonempty simple polygon is compact. -/
theorem isCompact_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsCompact (polygonRegion P) :=
  Metric.isCompact_of_isClosed_isBounded
    (isJordanCurve_polygonBoundary P).isClosed.isClosed_filledHull
    (isBounded_filledHull.mpr (isJordanCurve_polygonBoundary P).isCompact.isBounded)

/-- The closed region of a nonempty simple polygon is closed. -/
theorem isClosed_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsClosed (polygonRegion P) :=
  (isCompact_polygonRegion P).isClosed

/-- The closed region of a nonempty simple polygon is bounded. -/
theorem isBounded_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    Bornology.IsBounded (polygonRegion P) :=
  (isCompact_polygonRegion P).isBounded

/-- The frontier of the closed region of a nonempty simple polygon is its boundary. -/
theorem frontier_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    frontier (polygonRegion P) = polygonBoundary P :=
  (isJordanCurve_polygonBoundary P).frontier_filledHull

/-- The interior of the closed region of a nonempty simple polygon is `polygonInterior P`. -/
theorem interior_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    interior (polygonRegion P) = polygonInterior P :=
  (isJordanCurve_polygonBoundary P).interior_filledHull

/-- The interior of a nonempty simple polygon is open. -/
theorem isOpen_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsOpen (polygonInterior P) :=
  (isJordanCurve_polygonBoundary P).isClosed.isOpen_filledHull_sdiff

/-- The interior of a nonempty simple polygon is connected. -/
theorem isConnected_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsConnected (polygonInterior P) :=
  (isJordanCurve_polygonBoundary P).isConnected_filledHull_sdiff

/-- The interior of a nonempty simple polygon is path-connected. -/
theorem isPathConnected_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsPathConnected (polygonInterior P) :=
  (isOpen_polygonInterior P).isConnected_iff_isPathConnected.mp (isConnected_polygonInterior P)

/-- The interior of a nonempty simple polygon has positive Lebesgue area. -/
theorem volume_polygonInterior_pos (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    0 < volume (polygonInterior P) :=
  (isJordanCurve_polygonBoundary P).measure_filledHull_sdiff_pos

/-- The closed region of a nonempty simple polygon has positive Lebesgue area. -/
theorem polygonArea_pos (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    0 < polygonArea P :=
  lt_of_lt_of_le (volume_polygonInterior_pos P)
    (measure_mono (by rw [← interior_polygonRegion P]; exact interior_subset))

/-- The closed region of a nonempty simple polygon has finite Lebesgue area. -/
theorem polygonArea_lt_top (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    polygonArea P < ⊤ :=
  (isCompact_polygonRegion P).measure_lt_top

/-- `polygonArea P` equals the planar Lebesgue measure `volume (polygonRegion P)`. -/
theorem polygonArea_eq_volume (P : SimplePolygon ℝ ℂ) :
    polygonArea P = volume (polygonRegion P) := by
  rfl

/-- A simple polygon is **orthogonal** if it has vertices (`NeZero P.numVertices`) and consecutive
edges alternate between horizontal and vertical segments (so every vertex has internal angle
$90^\circ$ or $270^\circ$). -/
def IsOrthogonalPolygon (P : SimplePolygon ℝ ℂ) : Prop :=
  0 < P.numVertices ∧
    ∀ i : Fin P.numVertices,
      let u := P.toPolygon i
      let v := P.toPolygon (finRotate P.numVertices i)
      let w := P.toPolygon (finRotate P.numVertices (finRotate P.numVertices i))
      (u.re = v.re ∧ v.im = w.im) ∨ (u.im = v.im ∧ v.re = w.re)

/-- Characterization of `IsOrthogonalPolygon`. -/
theorem isOrthogonalPolygon_iff {P : SimplePolygon ℝ ℂ} :
    IsOrthogonalPolygon P ↔
      0 < P.numVertices ∧
        ∀ i : Fin P.numVertices,
          let u := P.toPolygon i
          let v := P.toPolygon (finRotate P.numVertices i)
          let w := P.toPolygon (finRotate P.numVertices (finRotate P.numVertices i))
          (u.re = v.re ∧ v.im = w.im) ∨ (u.im = v.im ∧ v.re = w.re) := by
  rfl

/-- Every vertex of a simple polygon has integer Cartesian coordinates $(x, y) \in \mathbb{Z}^2$. -/
def HasIntegerVertices (P : SimplePolygon ℝ ℂ) : Prop :=
  ∀ i : Fin P.numVertices,
    (∃ a : ℤ, (P.toPolygon i).re = a) ∧ (∃ b : ℤ, (P.toPolygon i).im = b)

/-- Characterization of `HasIntegerVertices`. -/
theorem hasIntegerVertices_iff {P : SimplePolygon ℝ ℂ} :
    HasIntegerVertices P ↔
      ∀ i : Fin P.numVertices,
        (∃ a : ℤ, (P.toPolygon i).re = a) ∧ (∃ b : ℤ, (P.toPolygon i).im = b) := by
  rfl

/-- Every edge of an orthogonal polygon is either horizontal or vertical. -/
theorem IsOrthogonalPolygon.edge_axisAligned {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (i : Fin P.numVertices) :
    (P.toPolygon i).re = (P.toPolygon (finRotate P.numVertices i)).re ∨
      (P.toPolygon i).im = (P.toPolygon (finRotate P.numVertices i)).im := by
  rcases hP.2 i with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The maximum Euclidean (= L1) edge length $D$ of a simple polygon. -/
noncomputable def maxEdgeLength (P : SimplePolygon ℝ ℂ) : ℝ :=
  if h : 0 < P.numVertices then
    Finset.univ.sup'
      ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i : Fin P.numVertices ↦ dist (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)))
  else 0

/-- Upper bound on `maxEdgeLength P` from a uniform bound on all edge lengths. -/
theorem maxEdgeLength_le_of_forall {P : SimplePolygon ℝ ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : Fin P.numVertices,
      dist (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) ≤ D) :
    maxEdgeLength P ≤ D := by
  unfold maxEdgeLength
  split_ifs
  · exact Finset.sup'_le _ _ fun i _ ↦ h i
  · exact hD

/-- The perimeter $|\partial P|$ of a simple polygon, equal to the sum of its edge lengths. -/
noncomputable def polygonPerimeter (P : SimplePolygon ℝ ℂ) : ℝ :=
  ∑ i : Fin P.numVertices, dist (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i))

/-- `polygonPerimeter P` equals the sum of its Euclidean edge lengths. -/
theorem polygonPerimeter_eq_sum_dist (P : SimplePolygon ℝ ℂ) :
    polygonPerimeter P =
      ∑ i : Fin P.numVertices, dist (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) := by
  rfl

/-- The perimeter of a polygon is bounded above by $n D$, where $n$ is its vertex count and $D$ is
its longest edge length. -/
theorem polygonPerimeter_le_mul_maxEdgeLength (P : SimplePolygon ℝ ℂ) :
    polygonPerimeter P ≤ (P.numVertices : ℝ) * maxEdgeLength P := by
  by_cases h : 0 < P.numVertices
  · have hsum :
        polygonPerimeter P ≤ ∑ _i : Fin P.numVertices, maxEdgeLength P := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [maxEdgeLength, h, ↓reduceDIte]
      exact Finset.le_sup'
        (f := fun j : Fin P.numVertices ↦
          dist (P.toPolygon j) (P.toPolygon (finRotate P.numVertices j)))
        (Finset.mem_univ i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  · have h0 : P.numVertices = 0 := Nat.eq_zero_of_not_pos h
    have hper : polygonPerimeter P = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)
    rw [hper, h0, Nat.cast_zero, zero_mul]

end PolygonRegions

/-! ### Line-of-Sight Visibility and Enclosure -/

section Visibility

/-- Two points `x, y` **see each other** within a region `R ⊆ ℂ` when both lie in `R` and the
closed line segment `[x, y]` is contained in `R`. -/
def Sees (R : Set ℂ) (x y : ℂ) : Prop :=
  x ∈ R ∧ y ∈ R ∧ segment ℝ x y ⊆ R

/-- Unfolding lemma for line-of-sight visibility. -/
theorem sees_iff {R : Set ℂ} {x y : ℂ} :
    Sees R x y ↔ x ∈ R ∧ y ∈ R ∧ segment ℝ x y ⊆ R :=
  Iff.rfl

/-- Visibility is reflexive on `R`. -/
theorem sees_self {R : Set ℂ} {x : ℂ} (hx : x ∈ R) : Sees R x x :=
  ⟨hx, hx, by simp [segment_same, hx]⟩

/-- Visibility is symmetric. -/
theorem Sees.symm {R : Set ℂ} {x y : ℂ} (h : Sees R x y) : Sees R y x :=
  ⟨h.2.1, h.1, by rw [segment_symm]; exact h.2.2⟩

/-- The visibility region $V(X)$ of a subset $X \subseteq \mathbb{C}$ within `R`: all points of `R`
visible from at least one point of `X`. -/
def visibilityRegion (R X : Set ℂ) : Set ℂ :=
  {y | ∃ x ∈ X, Sees R x y}

/-- Characterization of membership in `visibilityRegion`. -/
theorem mem_visibilityRegion_iff {R X : Set ℂ} {y : ℂ} :
    y ∈ visibilityRegion R X ↔ ∃ x ∈ X, Sees R x y :=
  Iff.rfl

/-- Every point of `visibilityRegion R X` lies in `R`. -/
theorem visibilityRegion_subset (R X : Set ℂ) : visibilityRegion R X ⊆ R :=
  fun _ ⟨_, _, h⟩ ↦ h.2.1

/-- Every point of `X ∩ R` sees itself and therefore lies in `visibilityRegion R X`. -/
theorem inter_subset_visibilityRegion (R X : Set ℂ) : X ∩ R ⊆ visibilityRegion R X :=
  fun x ⟨hxX, hxR⟩ ↦ ⟨x, hxX, sees_self hxR⟩

/-- Visibility is monotone in the observer set `X`. -/
@[gcongr]
theorem visibilityRegion_mono {R X Y : Set ℂ} (hXY : X ⊆ Y) :
    visibilityRegion R X ⊆ visibilityRegion R Y :=
  fun _ ⟨x, hx, hsee⟩ ↦ ⟨x, hXY hx, hsee⟩

/-- Visibility distributes over arbitrary unions of observer sets. -/
theorem visibilityRegion_iUnion {ι : Sort*} (R : Set ℂ) (X : ι → Set ℂ) :
    visibilityRegion R (⋃ i, X i) = ⋃ i, visibilityRegion R (X i) := by
  ext y
  simp only [visibilityRegion, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hsee⟩ ↦ ⟨i, x, hxi, hsee⟩,
    fun ⟨i, x, hxi, hsee⟩ ↦ ⟨x, ⟨i, hxi⟩, hsee⟩⟩

/-- Visibility distributes over binary unions. -/
theorem visibilityRegion_union (R X Y : Set ℂ) :
    visibilityRegion R (X ∪ Y) = visibilityRegion R X ∪ visibilityRegion R Y := by
  ext y
  simp only [visibilityRegion, mem_ofPred_eq, mem_union]
  exact ⟨fun ⟨x, hx, hsee⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hsee⟩) (fun h ↦ Or.inr ⟨x, h, hsee⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hsee⟩ ↦ ⟨x, Or.inl hx, hsee⟩)
      (fun ⟨x, hx, hsee⟩ ↦ ⟨x, Or.inr hx, hsee⟩)⟩

private lemma segment_inter_frontier_of_mem_notMem {S : Set ℂ} {x y : ℂ}
    (hx : x ∈ S) (hy : y ∉ S) :
    (segment ℝ x y ∩ frontier S).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hdisj : Disjoint (segment ℝ x y) (frontier S) := Set.disjoint_iff_inter_eq_empty.mpr h
  have hconn : IsConnected (segment ℝ x y) :=
    (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩
  have hsub : segment ℝ x y ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact Set.disjoint_left.mp hdisj hz ⟨hnot.2, hnot.1⟩
  have hne1 : (segment ℝ x y ∩ interior S).Nonempty := by
    refine ⟨x, left_mem_segment ℝ x y, ?_⟩
    by_contra hxint
    exact Set.disjoint_left.mp hdisj (left_mem_segment ℝ x y) ⟨subset_closure hx, hxint⟩
  have hne2 : (segment ℝ x y ∩ (closure S)ᶜ).Nonempty := by
    refine ⟨y, right_mem_segment ℝ x y, ?_⟩
    intro hycl
    have hyint : y ∉ interior S := fun h' ↦ hy (interior_subset h')
    exact Set.disjoint_left.mp hdisj (right_mem_segment ℝ x y) ⟨hycl, hyint⟩
  obtain ⟨z, _, hz1, hz2⟩ :=
    hconn.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl hsub hne1 hne2
  exact hz2 (subset_closure (interior_subset hz1))

private lemma frontier_filledHull_subset_of_isClosed {K : Set ℂ} (hK : IsClosed K) :
    frontier (filledHull K) ⊆ K := by
  intro z hz
  by_contra hzK
  have hcl : filledHull K = closure (filledHull K) := hK.isClosed_filledHull.closure_eq.symm
  have hzF : z ∈ filledHull K := hcl ▸ hz.1
  have hzInt : z ∈ interior (filledHull K) :=
    interior_maximal sdiff_subset (hK.isOpen_filledHull_sdiff) ⟨hzF, hzK⟩
  exact hz.2 hzInt

/-- **Jordan Enclosure Visibility Theorem**: inside a simple polygon $P$, if a closed subset
$K \subseteq P$ encloses $X$ (in the sense that $X \subseteq \mathrm{filledHull}(K)$), then every
point of $P$ seen by $X$ is also seen by $K$. -/
theorem visibilityRegion_subset_of_filledHull {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {K X : Set ℂ} (hKclosed : IsClosed K) (hKR : K ⊆ polygonRegion P) (hXK : X ⊆ filledHull K) :
    visibilityRegion (polygonRegion P) X ⊆ visibilityRegion (polygonRegion P) K := by
  have hFKsub : filledHull K ⊆ polygonRegion P := by
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    have hconn : IsPreconnected (polygonRegion P)ᶜ :=
      (isConnected_compl_filledHull hrank
        (isJordanCurve_polygonBoundary P).isCompact.isBounded).isPreconnected
    have hunb : ¬ Bornology.IsBounded (polygonRegion P)ᶜ := by
      intro hbd
      have htot : Bornology.IsBounded (univ : Set ℂ) := by
        simpa [union_compl_self] using (isBounded_polygonRegion P).union hbd
      obtain ⟨R, hR⟩ := htot.subset_closedBall (0 : ℂ)
      have hmem := Metric.mem_closedBall.mp (hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ)))
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [le_max_right R 0])] at hmem
      linarith [le_max_left R 0]
    calc filledHull K ⊆ filledHull (polygonRegion P) := filledHull_mono hKR
      _ = polygonRegion P := filledHull_eq_self hconn hunb
  intro y ⟨x, hxX, hxR, hyR, hseg⟩
  have hxF : x ∈ filledHull K := hXK hxX
  by_cases hyK : y ∈ K
  · exact ⟨y, hyK, sees_self hyR⟩
  · by_cases hyF : y ∈ filledHull K
    · have hbd : Bornology.IsBounded (filledHull K) := (isBounded_polygonRegion P).subset hFKsub
      obtain ⟨R0, hR0⟩ := hbd.subset_closedBall y
      let T : ℝ := max R0 0 + 1
      have hTpos : 0 < T := by positivity
      have hyT : y + (T : ℂ) ∉ filledHull K := by
        intro hmem
        have hd : dist (y + (T : ℂ)) y ≤ R0 := Metric.mem_closedBall.mp (hR0 hmem)
        have hdist : dist (y + (T : ℂ)) y = T := by
          rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hTpos]
        linarith [le_max_left R0 (0 : ℝ)]
      let S : Set ℝ := Icc (0 : ℝ) T ∩ (fun t : ℝ ↦ y + (t : ℂ)) ⁻¹' K
      have hScompact : IsCompact S :=
        isCompact_Icc.inter_right
          (hKclosed.preimage (continuous_const.add Complex.continuous_ofReal))
      have hSne : S.Nonempty := by
        obtain ⟨z, hzseg, hzfr⟩ := segment_inter_frontier_of_mem_notMem hyF hyT
        have hzK : z ∈ K := frontier_filledHull_subset_of_isClosed hKclosed hzfr
        rw [segment_eq_image_lineMap] at hzseg
        obtain ⟨u, huIcc, rfl⟩ := hzseg
        refine ⟨u * T, ⟨⟨mul_nonneg huIcc.1 hTpos.le,
          by nlinarith [huIcc.2, hTpos]⟩, ?_⟩⟩
        have hlm : AffineMap.lineMap y (y + (T : ℂ)) u = y + ((u * T : ℝ) : ℂ) := by
          simp only [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_mul]
          ring
        change y + ((u * T : ℝ) : ℂ) ∈ K
        rwa [← hlm]
      obtain ⟨t0, ht0S, ht0min⟩ := hScompact.exists_isMinOn hSne continuousOn_id
      have ht0pos : 0 < t0 := by
        rcases lt_or_eq_of_le ht0S.1.1 with hlt | heq
        · exact hlt
        · exfalso; apply hyK; simpa [S, ← heq] using ht0S.2
      refine ⟨y + (t0 : ℂ), ht0S.2, hKR ht0S.2, hyR, ?_⟩
      intro w hw
      rw [segment_symm, segment_eq_image_lineMap] at hw
      obtain ⟨u, huIcc, rfl⟩ := hw
      have hlm : AffineMap.lineMap y (y + (t0 : ℂ)) u = y + ((u * t0 : ℝ) : ℂ) := by
        simp only [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_mul]
        ring
      rw [hlm]
      rcases eq_or_lt_of_le huIcc.2 with rfl | hult
      · simpa using hKR ht0S.2
      · have hray : (fun s : ℝ ↦ y + (s : ℂ)) '' Ico 0 t0 ⊆ filledHull K := by
          refine IsPreconnected.subset_filledHull
            (isPreconnected_Ico.image _
              (continuous_const.add Complex.continuous_ofReal).continuousOn)
            ?_ ⟨y, ⟨⟨0, left_mem_Ico.mpr ht0pos, by simp⟩, hyF⟩⟩
          rw [Set.disjoint_left]
          rintro _ ⟨s, hs, rfl⟩ hsK
          have hsT : s ≤ T := hs.2.le.trans ht0S.1.2
          have hle : t0 ≤ s := ht0min ⟨⟨hs.1, hsT⟩, hsK⟩
          exact not_lt.mpr hle hs.2
        exact hFKsub (hray ⟨u * t0, ⟨mul_nonneg huIcc.1 ht0pos.le,
          (mul_lt_iff_lt_one_left ht0pos).mpr hult⟩, rfl⟩)
    · obtain ⟨z, hzseg, hzfr⟩ := segment_inter_frontier_of_mem_notMem hxF hyF
      have hzK : z ∈ K := frontier_filledHull_subset_of_isClosed hKclosed hzfr
      refine ⟨z, hzK, hKR hzK, hyR, ?_⟩
      exact ((convex_segment x y).segment_subset hzseg (right_mem_segment ℝ x y)).trans hseg

end Visibility

/-! ### Tours, Geodesic Disks, and Watchman Problems -/

section ToursAndProblems

variable (P : SimplePolygon ℝ ℂ)

/-- An **anchored tour** in a simple polygon $P$ based at a starting point $s \in P$:
a continuous closed path $\gamma : [0, 1] \to P$ with $\gamma(0) = \gamma(1) = s$. -/
abbrev AnchoredTour (s : ℂ) (hs : s ∈ polygonRegion P) : Type :=
  Path (⟨s, hs⟩ : ↥(polygonRegion P)) ⟨s, hs⟩

/-- The image of an anchored tour as a subset of $\mathbb{C}$. -/
def tourImage {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : Set ℂ :=
  range (fun t : I ↦ (γ t : ℂ))

/-- The geometric image `tourImage γ` is the range of the underlying path in `ℂ`. -/
theorem mem_tourImage_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {γ : AnchoredTour P s hs} {z : ℂ} :
    z ∈ tourImage γ ↔ ∃ t : I, (γ t : ℂ) = z :=
  Iff.rfl

/-- The starting point belongs to `tourImage γ`. -/
theorem start_mem_tourImage {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : s ∈ tourImage γ :=
  ⟨0, by simp [γ.source]⟩

/-- Every point of `tourImage γ` lies in `polygonRegion P`. -/
theorem tourImage_subset_polygonRegion {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : tourImage γ ⊆ polygonRegion P := by
  rintro _ ⟨t, rfl⟩
  exact (γ t).2

/-- The image of an anchored tour is compact. -/
theorem isCompact_tourImage {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : IsCompact (tourImage γ) :=
  isCompact_range (continuous_subtype_val.comp γ.continuous)

/-- The image of an anchored tour is closed. -/
theorem isClosed_tourImage {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : IsClosed (tourImage γ) :=
  (isCompact_tourImage γ).isClosed

/-- The Euclidean (L2) arclength $|\gamma|$ of an anchored tour, measured by total variation. -/
noncomputable def tourLength {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) : ℝ≥0∞ :=
  eVariationOn γ univ

/-- `tourLength γ` equals `eVariationOn γ univ`. -/
theorem tourLength_eq_eVariationOn {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ : AnchoredTour P s hs) :
    tourLength γ = eVariationOn γ univ := by
  rfl

/-- The trivial stationary tour at $s$ has length $0$. -/
@[simp]
theorem tourLength_refl {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} :
    tourLength (P := P) (s := s) (hs := hs) (Path.refl (⟨s, hs⟩ : ↥(polygonRegion P))) = 0 :=
  Path.eVariationOn_refl (⟨s, hs⟩ : ↥(polygonRegion P))

/-- Concatenation of two anchored tours adds their lengths. -/
theorem tourLength_trans {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ₁ γ₂ : AnchoredTour P s hs) :
    tourLength (γ₁.trans γ₂) = tourLength γ₁ + tourLength γ₂ :=
  Path.eVariationOn_trans γ₁ γ₂

/-- The image of a concatenated tour is the union of the images. -/
theorem tourImage_trans {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    (γ₁ γ₂ : AnchoredTour P s hs) :
    tourImage (γ₁.trans γ₂) = tourImage γ₁ ∪ tourImage γ₂ := by
  ext z
  simp only [tourImage, mem_range, mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · left
      refine ⟨⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩, ?_⟩
      simp only [Path.trans_apply, ht, ↓reduceDIte]
    · right
      refine ⟨⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩, ?_⟩
      simp only [Path.trans_apply, ht, ↓reduceDIte]
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩, ?_⟩
      have ht : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [t.2.2]
      simp only [Path.trans_apply, ht, ↓reduceDIte]
      congr 2; ext; ring
    · refine ⟨⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩, ?_⟩
      by_cases ht : (t : ℝ) = 0
      · have hle : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := by linarith
        have h0 : t = 0 := Subtype.ext ht
        simp only [Path.trans_apply, hle, ↓reduceDIte]
        have h1 : (⟨2 * (((t : ℝ) + 1) / 2), by constructor <;> linarith [t.2.1, t.2.2]⟩ : I) = 1 :=
          Subtype.ext (by simp [ht])
        rw [h1, h0, γ₁.target, γ₂.source]
      · have hgt : ¬(((t : ℝ) + 1) / 2 ≤ 1 / 2) := by
          have : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
          linarith
        simp only [Path.trans_apply, hgt, ↓reduceDIte]
        congr 2; ext; ring

/-- The concatenation of a finite family of `k` anchored tours into a single anchored tour. -/
noncomputable def concatTours {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} :
    {k : ℕ} → (Fin k → AnchoredTour P s hs) → AnchoredTour P s hs
  | 0, _ => Path.refl (⟨s, hs⟩ : ↥(polygonRegion P))
  | _ + 1, Γ => (Γ 0).trans (concatTours fun i ↦ Γ i.succ)

/-- The length of `concatTours Γ` equals the sum of the lengths of the `k` tours. -/
theorem tourLength_concatTours {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} :
    ∀ {k : ℕ} (Γ : Fin k → AnchoredTour P s hs),
      tourLength (concatTours Γ) = ∑ i : Fin k, tourLength (Γ i)
  | 0, _ => by simp only [concatTours, tourLength_refl, Finset.univ_eq_empty, Finset.sum_empty]
  | _ + 1, Γ => by
    rw [concatTours, tourLength_trans, tourLength_concatTours, Fin.sum_univ_succ]

/-- The image of `concatTours Γ` covers the union of the images of all `k` tours (and equals it
when `0 < k`). -/
theorem iUnion_tourImage_subset_concatTours {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} :
    ∀ {k : ℕ} (Γ : Fin k → AnchoredTour P s hs),
      (⋃ i : Fin k, tourImage (Γ i)) ⊆ tourImage (concatTours Γ)
  | 0, _ => by simp
  | _ + 1, Γ => by
    intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    rw [concatTours, tourImage_trans]
    refine Fin.cases ?_ ?_ i hi
    · intro h0; exact Or.inl h0
    · intro j hj; exact Or.inr (iUnion_tourImage_subset_concatTours _ (mem_iUnion.mpr ⟨j, hj⟩))

/-- The image of `concatTours Γ` is contained in the union of the images of `Γ` when `0 < k`. -/
theorem tourImage_concatTours_eq_iUnion {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} {k : ℕ} (hk : 0 < k) (Γ : Fin k → AnchoredTour P s hs) :
    tourImage (concatTours Γ) = ⋃ i : Fin k, tourImage (Γ i) := by
  refine subset_antisymm ?_ (iUnion_tourImage_subset_concatTours Γ)
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro z hz
      rw [concatTours, tourImage_trans] at hz
      rcases hz with h0 | h1
      · exact mem_iUnion.mpr ⟨0, h0⟩
      · rcases h1 with ⟨_, rfl⟩
        exact mem_iUnion.mpr ⟨0, start_mem_tourImage (Γ 0)⟩
    · intro z hz
      rw [concatTours, tourImage_trans] at hz
      rcases hz with h0 | hrest
      · exact mem_iUnion.mpr ⟨0, h0⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (ih hm (fun i ↦ Γ i.succ) hrest)
        exact mem_iUnion.mpr ⟨j.succ, hj⟩

/-- The geodesic disk $C_g(r)$ of radius $r \ge 0$ centered at $s$ inside `polygonRegion P`: all
points within L2 geodesic distance `≤ ENNReal.ofReal r` of `s`. -/
def geodesicDisk {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P) (r : ℝ) : Set ℂ :=
  {x | ∃ hx : x ∈ polygonRegion P,
    intrinsicEDist (⟨s, hs⟩ : ↥(polygonRegion P)) ⟨x, hx⟩ ≤ ENNReal.ofReal r}

/-- Membership characterization for `geodesicDisk`. -/
theorem mem_geodesicDisk_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {r : ℝ} {x : ℂ} :
    x ∈ geodesicDisk s hs r ↔
      ∃ hx : x ∈ polygonRegion P,
        intrinsicEDist (⟨s, hs⟩ : ↥(polygonRegion P)) ⟨x, hx⟩ ≤ ENNReal.ofReal r :=
  Iff.rfl

/-- Every point of the geodesic disk lies in `polygonRegion P`. -/
theorem geodesicDisk_subset_polygonRegion {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} (r : ℝ) :
    geodesicDisk s hs r ⊆ polygonRegion P :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- The anchor point `s` belongs to `geodesicDisk s hs r` for every `r`. -/
theorem start_mem_geodesicDisk {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} (r : ℝ) :
    s ∈ geodesicDisk s hs r :=
  ⟨hs, by simp⟩

/-- Geodesic disks are monotone in the radius `r`. -/
@[gcongr]
theorem geodesicDisk_mono {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    geodesicDisk s hs r₁ ⊆ geodesicDisk s hs r₂ :=
  fun _ ⟨hx, hd⟩ ↦ ⟨hx, hd.trans (ENNReal.ofReal_le_ofReal hr)⟩

/-- Every point on an anchored tour `γ` lies within geodesic distance `tourLength γ / 2` of `s`
(because `γ` splits at `γ t` into a prefix and suffix whose lengths sum to `tourLength γ`). -/
theorem intrinsicEDist_le_half_tourLength {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} (γ : AnchoredTour P s hs) (t : I) :
    2 * intrinsicEDist (⟨s, hs⟩ : ↥(polygonRegion P)) (γ t) ≤ tourLength γ := by
  have h0t : (0 : I) ≤ t := t.2.1
  have ht1 : t ≤ (1 : I) := t.2.2
  have h1 : intrinsicEDist ⟨s, hs⟩ (γ t) ≤ eVariationOn γ (Icc 0 t) := by
    have hsub := (γ.subpath 0 t).intrinsicEDist_le_eVariationOn
    rw [Path.eVariationOn_subpath, Set.uIcc_of_le h0t] at hsub
    simpa [γ.source] using hsub
  have h2 : intrinsicEDist ⟨s, hs⟩ (γ t) ≤ eVariationOn γ (Icc t 1) := by
    have hsub := (γ.subpath t 1).intrinsicEDist_le_eVariationOn
    rw [intrinsicEDist_comm, Path.eVariationOn_subpath, Set.uIcc_of_le ht1] at hsub
    simpa [γ.target] using hsub
  have hadd : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) = eVariationOn γ univ := by
    have h := eVariationOn.Icc_add_Icc (s := (univ : Set I)) γ h0t ht1 (mem_univ t)
    have hIcc : Icc (0 : I) 1 = univ := Set.Icc_bot_top
    simpa [hIcc] using h
  calc 2 * intrinsicEDist ⟨s, hs⟩ (γ t)
      = intrinsicEDist ⟨s, hs⟩ (γ t) + intrinsicEDist ⟨s, hs⟩ (γ t) := two_mul _
    _ ≤ eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) := add_le_add h1 h2
    _ = tourLength γ := hadd

/-- Any anchored tour of finite length `≤ ENNReal.ofReal L` lies in `geodesicDisk s hs (L / 2)`.
-/
theorem tourImage_subset_geodesicDisk_half {P : SimplePolygon ℝ ℂ} {s : ℂ}
    {hs : s ∈ polygonRegion P} {γ : AnchoredTour P s hs} {L : ℝ}
    (hlen : tourLength γ ≤ ENNReal.ofReal L) :
    tourImage γ ⊆ geodesicDisk s hs (L / 2) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨(γ t).2, ?_⟩
  have h2 := (intrinsicEDist_le_half_tourLength γ t).trans hlen
  have hof : ENNReal.ofReal L = 2 * ENNReal.ofReal (L / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hof] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

/-- A collection of `k` anchored tours is a valid **full-visibility $k$-watchman route** if their
collective visibility region covers all of `polygonRegion P`. -/
def IsWatchmanRoutes {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ}
    (Γ : Fin k → AnchoredTour P s hs) : Prop :=
  (⋃ i : Fin k, visibilityRegion (polygonRegion P) (tourImage (Γ i))) = polygonRegion P

/-- Characterization of `IsWatchmanRoutes`. -/
theorem isWatchmanRoutes_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ}
    {Γ : Fin k → AnchoredTour P s hs} :
    IsWatchmanRoutes Γ ↔
      (⋃ i : Fin k, visibilityRegion (polygonRegion P) (tourImage (Γ i))) = polygonRegion P :=
  Iff.rfl

/-- A collection of `k` anchored tours is a valid **quota $k$-watchman route** for area quota `A`
if their collective visibility region has Lebesgue measure at least `A`. -/
def IsQuotaWatchmanRoutes {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P} {k : ℕ}
    (A : ℝ≥0∞) (Γ : Fin k → AnchoredTour P s hs) : Prop :=
  A ≤ volume (⋃ i : Fin k, visibilityRegion (polygonRegion P) (tourImage (Γ i)))

/-- Characterization of `IsQuotaWatchmanRoutes`. -/
theorem isQuotaWatchmanRoutes_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {A : ℝ≥0∞} {Γ : Fin k → AnchoredTour P s hs} :
    IsQuotaWatchmanRoutes A Γ ↔
      A ≤ volume (⋃ i : Fin k, visibilityRegion (polygonRegion P) (tourImage (Γ i))) :=
  Iff.rfl

/-- The maximum length $\max_i |\gamma_i|$ of a collection of `k` anchored tours. -/
noncomputable def maxTourLength {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} (Γ : Fin k → AnchoredTour P s hs) : ℝ≥0∞ :=
  Finset.univ.sup fun i ↦ tourLength (Γ i)

/-- Every individual tour length is bounded by `maxTourLength`. -/
theorem tourLength_le_maxTourLength {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} (Γ : Fin k → AnchoredTour P s hs) (i : Fin k) :
    tourLength (Γ i) ≤ maxTourLength Γ :=
  Finset.le_sup (f := fun j ↦ tourLength (Γ j)) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxTourLength`. -/
theorem maxTourLength_le_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {Γ : Fin k → AnchoredTour P s hs} {L : ℝ≥0∞} :
    maxTourLength Γ ≤ L ↔ ∀ i : Fin k, tourLength (Γ i) ≤ L := by
  simp [maxTourLength]

/-- The optimal max-length `OPT` for the L2 Quota $k$-Watchmen Routes Problem (`Q k-WRP`). -/
noncomputable def quotaOptLength {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (k : ℕ) (A : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Γ : Fin k → AnchoredTour P s hs) (_ : IsQuotaWatchmanRoutes A Γ), maxTourLength Γ

/-- Any feasible quota `k`-watchman route upper-bounds `quotaOptLength`. -/
theorem quotaOptLength_le {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {A : ℝ≥0∞} {Γ : Fin k → AnchoredTour P s hs} (h : IsQuotaWatchmanRoutes A Γ) :
    quotaOptLength s hs k A ≤ maxTourLength Γ :=
  iInf₂_le Γ h

/-- Lower-bound characterization of `quotaOptLength`. -/
theorem le_quotaOptLength {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {A L : ℝ≥0∞}
    (h : ∀ Γ : Fin k → AnchoredTour P s hs, IsQuotaWatchmanRoutes A Γ → L ≤ maxTourLength Γ) :
    L ≤ quotaOptLength s hs k A :=
  le_iInf₂ h

/-- Strict upper-bound witness extraction for `quotaOptLength`. -/
theorem quotaOptLength_lt_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {A q : ℝ≥0∞} :
    quotaOptLength s hs k A < q ↔
      ∃ Γ : Fin k → AnchoredTour P s hs, IsQuotaWatchmanRoutes A Γ ∧ maxTourLength Γ < q := by
  simp [quotaOptLength, iInf_lt_iff]

/-- The optimal length of a single quota watchman route contained within `geodesicDisk s hs r`. -/
noncomputable def singleQuotaOptInDisk {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (r : ℝ) (A : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : AnchoredTour P s hs)
    (_ : tourImage γ ⊆ geodesicDisk s hs r ∧
      A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ))),
    tourLength γ

/-- Any feasible single quota tour in `geodesicDisk s hs r` upper-bounds `singleQuotaOptInDisk`.
-/
theorem singleQuotaOptInDisk_le {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {r : ℝ} {A : ℝ≥0∞} {γ : AnchoredTour P s hs}
    (hd : tourImage γ ⊆ geodesicDisk s hs r)
    (ha : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ))) :
    singleQuotaOptInDisk s hs r A ≤ tourLength γ :=
  iInf₂_le γ ⟨hd, ha⟩

/-- Lower-bound characterization of `singleQuotaOptInDisk`. -/
theorem le_singleQuotaOptInDisk {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {r : ℝ} {A L : ℝ≥0∞}
    (h : ∀ γ : AnchoredTour P s hs,
      tourImage γ ⊆ geodesicDisk s hs r →
      A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)) →
      L ≤ tourLength γ) :
    L ≤ singleQuotaOptInDisk s hs r A :=
  le_iInf₂ fun γ ⟨hd, ha⟩ ↦ h γ hd ha

/-- Strict upper-bound witness extraction for `singleQuotaOptInDisk`. -/
theorem singleQuotaOptInDisk_lt_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {r : ℝ} {A q : ℝ≥0∞} :
    singleQuotaOptInDisk s hs r A < q ↔
      ∃ γ : AnchoredTour P s hs,
        tourImage γ ⊆ geodesicDisk s hs r ∧
        A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)) ∧
        tourLength γ < q := by
  simp [singleQuotaOptInDisk, iInf_lt_iff, and_assoc]

/-- The optimal length of an unconstrained single quota watchman route anchored at `s`. -/
noncomputable def singleQuotaOpt {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (A : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : AnchoredTour P s hs)
    (_ : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ))),
    tourLength γ

/-- The minimum geodesic radius $r_{\min} = \inf \{r \ge 0 \mid |V(C_g(r))| \ge A\}$. -/
noncomputable def minQuotaRadius {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (A : ℝ≥0∞) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ A ≤ volume (visibilityRegion (polygonRegion P) (geodesicDisk s hs r))}

/-- Any nonnegative radius whose geodesic disk sees area at least `A` upper-bounds
`minQuotaRadius`. -/
theorem minQuotaRadius_le {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {A : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (harea : A ≤ volume (visibilityRegion (polygonRegion P) (geodesicDisk s hs r))) :
    minQuotaRadius s hs A ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, harea⟩

/-- `minQuotaRadius` is always nonnegative. -/
theorem minQuotaRadius_nonneg {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (A : ℝ≥0∞) : 0 ≤ minQuotaRadius s hs A :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Explicit `sInf` formula for `minQuotaRadius`. -/
theorem minQuotaRadius_eq_sInf {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (A : ℝ≥0∞) :
    minQuotaRadius s hs A =
      sInf {r : ℝ | 0 ≤ r ∧
        A ≤ volume (visibilityRegion (polygonRegion P) (geodesicDisk s hs r))} := by
  rfl

/-- The L2 optimal max-length for the full-visibility anchored $k$-WRP. -/
noncomputable def kWRPOptL2 {P : SimplePolygon ℝ ℂ} (s : ℂ) (hs : s ∈ polygonRegion P)
    (k : ℕ) : ℝ≥0∞ :=
  ⨅ (Γ : Fin k → AnchoredTour P s hs) (_ : IsWatchmanRoutes Γ), maxTourLength Γ

/-- Any feasible full-visibility `k`-watchman route upper-bounds `kWRPOptL2`. -/
theorem kWRPOptL2_le {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {Γ : Fin k → AnchoredTour P s hs} (h : IsWatchmanRoutes Γ) :
    kWRPOptL2 s hs k ≤ maxTourLength Γ :=
  iInf₂_le Γ h

/-- Lower-bound characterization of `kWRPOptL2`. -/
theorem le_kWRPOptL2 {P : SimplePolygon ℝ ℂ} {s : ℂ} {hs : s ∈ polygonRegion P}
    {k : ℕ} {L : ℝ≥0∞}
    (h : ∀ Γ : Fin k → AnchoredTour P s hs, IsWatchmanRoutes Γ → L ≤ maxTourLength Γ) :
    L ≤ kWRPOptL2 s hs k :=
  le_iInf₂ h

end ToursAndProblems

/-! ### Rectilinear (Axis-Parallel / L1) Paths and Watchman Tours -/

section RectilinearPaths

/-- The L1 (Manhattan) distance between two planar points in `ℂ`. -/
def l1Dist (x y : ℂ) : ℝ :=
  |x.re - y.re| + |x.im - y.im|

/-- Explicit coordinate formula for `l1Dist`. -/
theorem l1Dist_eq (x y : ℂ) : l1Dist x y = |x.re - y.re| + |x.im - y.im| := by
  rfl

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg (x y : ℂ) : 0 ≤ l1Dist x y :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `l1Dist x x = 0`. -/
@[simp]
theorem l1Dist_self (x : ℂ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- `l1Dist` is symmetric. -/
theorem l1Dist_comm (x y : ℂ) : l1Dist x y = l1Dist y x := by
  simp only [l1Dist, abs_sub_comm]

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle (x y z : ℂ) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  linarith [abs_sub_le x.re y.re z.re, abs_sub_le x.im y.im z.im]

/-- Euclidean distance is bounded above by L1 distance. -/
theorem dist_le_l1Dist (x y : ℂ) : dist x y ≤ l1Dist x y := by
  rw [Complex.dist_eq, l1Dist]
  have h1 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have h2 : ‖x - y‖ ^ 2 ≤ (|x.re - y.re| + |x.im - y.im|) ^ 2 := by
    rw [h1]
    nlinarith [sq_abs (x.re - y.re), sq_abs (x.im - y.im),
      abs_nonneg (x.re - y.re), abs_nonneg (x.im - y.im)]
  exact (sq_le_sq₀ (norm_nonneg (x - y))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp h2

/-- L1 distance is bounded above by $\sqrt{2}$ times Euclidean distance. -/
theorem l1Dist_le_sqrt_two_mul_dist (x y : ℂ) : l1Dist x y ≤ Real.sqrt 2 * dist x y := by
  rw [Complex.dist_eq, l1Dist]
  have h1 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hsq : (|x.re - y.re| + |x.im - y.im|) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h1]
    nlinarith [sq_abs (x.re - y.re), sq_abs (x.im - y.im),
      sq_nonneg (|x.re - y.re| - |x.im - y.im|)]
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (x - y)))).mp hsq

/-- On any axis-parallel pair of points, Euclidean distance equals L1 distance. -/
theorem dist_eq_l1Dist_of_axisAligned {x y : ℂ} (h : x.re = y.re ∨ x.im = y.im) :
    dist x y = l1Dist x y := by
  rw [Complex.dist_eq, l1Dist]
  have h1 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  rcases h with hre | him
  · have hsq : ‖x - y‖ ^ 2 = |x.im - y.im| ^ 2 := by
      rw [h1, hre, sub_self, zero_pow two_ne_zero, zero_add, sq_abs]
    have hnorm : ‖x - y‖ = |x.im - y.im| := by
      nlinarith [norm_nonneg (x - y), abs_nonneg (x.im - y.im)]
    simp [hre, hnorm]
  · have hsq : ‖x - y‖ ^ 2 = |x.re - y.re| ^ 2 := by
      rw [h1, him, sub_self, zero_pow two_ne_zero, add_zero, sq_abs]
    have hnorm : ‖x - y‖ = |x.re - y.re| := by
      nlinarith [norm_nonneg (x - y), abs_nonneg (x.re - y.re)]
    simp [him, hnorm]

/-- Two planar points are axis-aligned if they share either their real or imaginary coordinate. -/
def IsAxisAligned (x y : ℂ) : Prop :=
  x.re = y.re ∨ x.im = y.im

/-- Unfolding lemma for axis-aligned points. -/
theorem isAxisAligned_iff {x y : ℂ} :
    IsAxisAligned x y ↔ x.re = y.re ∨ x.im = y.im :=
  Iff.rfl

/-- A finite **rectilinear path** inside a planar region `R ⊆ ℂ` from `a` to `b`: a nonempty list
of waypoints whose consecutive segments are axis-parallel and lie inside `R`. -/
@[ext]
structure RectilinearPath (R : Set ℂ) (a b : ℂ) where
  /-- Ordered list of waypoints along the rectilinear path. -/
  pts : List ℂ
  /-- The list of waypoints is nonempty. -/
  nonempty : pts ≠ []
  /-- The path starts at `a`. -/
  head_eq : pts.head nonempty = a
  /-- The path ends at `b`. -/
  last_eq : pts.getLast nonempty = b
  /-- Every consecutive pair of waypoints is axis-aligned and its closed segment lies in `R`. -/
  chain_valid : pts.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R)

/-- The geometric image (union of segments) of a rectilinear path. -/
def RectilinearPath.image {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) : Set ℂ :=
  {z | z ∈ π.pts ∨ ∃ u v, (u, v) ∈ π.pts.zip π.pts.tail ∧ z ∈ segment ℝ u v}

/-- Membership characterization for `RectilinearPath.image`. -/
theorem RectilinearPath.mem_image_iff {R : Set ℂ} {a b : ℂ} {π : RectilinearPath R a b} {z : ℂ} :
    z ∈ π.image ↔ z ∈ π.pts ∨ ∃ u v, (u, v) ∈ π.pts.zip π.pts.tail ∧ z ∈ segment ℝ u v := by
  rfl

/-- Every point on a rectilinear path in `R` (with `a ∈ R`) lies in `R`. -/
theorem RectilinearPath.image_subset {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b)
    (ha : a ∈ R) : π.image ⊆ R := by
  have hchain : ∀ (l : List ℂ) (hne : l ≠ []), l.head hne ∈ R →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) →
      (∀ z ∈ l, z ∈ R) ∧
      (∀ u v, (u, v) ∈ l.zip l.tail → segment ℝ u v ⊆ R) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro _ hx hch
      cases xs with
      | nil =>
        refine ⟨fun z hz ↦ ?_, fun _ _ h ↦ by simp at h⟩
        simp only [List.mem_singleton] at hz; rwa [hz]
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hy : y ∈ R := hch.1.2 (right_mem_segment ℝ x y)
        obtain ⟨hpts, hsegs⟩ := ih (List.cons_ne_nil y ys) hy hch.2
        refine ⟨fun z hz ↦ ?_, fun u v huv ↦ ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · exact hpts z hz'
        · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩ | huv'
          · exact hch.1.2
          · exact hsegs u v huv'
  obtain ⟨hpts, hsegs⟩ := hchain π.pts π.nonempty (π.head_eq.symm ▸ ha) π.chain_valid
  rintro z (hz | ⟨u, v, huv, hz⟩)
  · exact hpts z hz
  · exact hsegs u v huv hz

/-- The total L1 (= Euclidean) length of a rectilinear path. -/
def RectilinearPath.length {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) : ℝ :=
  (π.pts.zip π.pts.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0

/-- Fold-sum formula for `RectilinearPath.length`. -/
theorem RectilinearPath.length_eq_foldl {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    π.length = (π.pts.zip π.pts.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
  rfl

/-- An anchored **rectilinear tour** in `polygonRegion P` starting and ending at `s`. -/
abbrev RectilinearTour (P : SimplePolygon ℝ ℂ) (s : ℂ) : Type :=
  RectilinearPath (polygonRegion P) s s

/-- The trivial stationary rectilinear path at a point `a ∈ R`. -/
def RectilinearPath.refl {R : Set ℂ} (a : ℂ) : RectilinearPath R a a where
  pts := [a]
  nonempty := List.cons_ne_nil a []
  head_eq := rfl
  last_eq := rfl
  chain_valid := List.isChain_singleton a

/-- The trivial stationary rectilinear path has length `0`. -/
@[simp]
theorem RectilinearPath.length_refl {R : Set ℂ} (a : ℂ) :
    (RectilinearPath.refl (R := R) a).length = 0 := by
  simp [RectilinearPath.length, RectilinearPath.refl]

/-- Concatenation of two rectilinear paths sharing an intermediate endpoint `b`. -/
def RectilinearPath.trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : RectilinearPath R a b) (π₂ : RectilinearPath R b c) :
    RectilinearPath R a c where
  pts := π₁.pts ++ π₂.pts.tail
  nonempty := List.append_ne_nil_of_left_ne_nil π₁.nonempty _
  head_eq := by
    rw [List.head_append_of_ne_nil π₁.nonempty]
    exact π₁.head_eq
  last_eq := by
    cases h2 : π₂.pts with
    | nil => exact absurd h2 π₂.nonempty
    | cons x xs =>
      cases xs with
      | nil =>
        have hxb : x = b := by simpa [h2] using π₂.head_eq
        have hxc : x = c := by simpa [h2] using π₂.last_eq
        simpa [hxb.symm.trans hxc] using π₁.last_eq
      | cons y ys =>
        rw [List.tail_cons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y ys)]
        have := π₂.last_eq
        simpa [h2] using this
  chain_valid := by
    cases h2 : π₂.pts with
    | nil => exact absurd h2 π₂.nonempty
    | cons x xs =>
      have hxb : x = b := by simpa [h2] using π₂.head_eq
      rw [List.tail_cons, List.isChain_append]
      refine ⟨π₁.chain_valid, ?_, ?_⟩
      · have hch := π₂.chain_valid
        rw [h2] at hch
        exact hch.tail
      · intro u hu v hv
        have hub : u = b := by
          rw [Option.mem_def, List.getLast?_eq_some_getLast π₁.nonempty] at hu
          exact (Option.some.inj hu).symm.trans π₁.last_eq
        have hch := π₂.chain_valid
        rw [h2] at hch
        cases xs with
        | nil => simp at hv
        | cons y ys =>
          have hvy : y = v := by simpa using hv
          subst hub; subst hvy
          rw [← hxb]
          exact (List.isChain_cons_cons.mp hch).1

private lemma foldl_add_shift {α : Type*} (f : α → ℝ) (l : List α) (init : ℝ) :
    l.foldl (fun acc e ↦ acc + f e) init = init + l.foldl (fun acc e ↦ acc + f e) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), add_assoc]

/-- The length of a rectilinear path is nonnegative. -/
theorem RectilinearPath.length_nonneg {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    0 ≤ π.length := by
  unfold RectilinearPath.length
  generalize π.pts.zip π.pts.tail = l
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift]
    exact add_nonneg (l1Dist_nonneg e.1 e.2) ih

private lemma zip_tail_append {α : Type*} :
    ∀ (l₁ : List α) (h₁ : l₁ ≠ []) (x : α) (xs : List α),
      l₁.getLast h₁ = x →
      (l₁ ++ xs).zip (l₁ ++ xs).tail =
        l₁.zip l₁.tail ++ (x :: xs).zip (x :: xs).tail
  | [], h₁, _, _, _ => absurd rfl h₁
  | [a], _, x, xs, hlast => by
    have hax : a = x := by simpa using hlast
    subst hax
    cases xs <;> simp
  | a :: b :: l₁, _, x, xs, hlast => by
    have hne : b :: l₁ ≠ [] := List.cons_ne_nil b l₁
    have hlast' : (b :: l₁).getLast hne = x := by simpa using hlast
    have ih := zip_tail_append (b :: l₁) hne x xs hlast'
    simpa [List.tail_cons, List.zip_cons_cons] using ih

/-- The vertex list of `RectilinearPath.refl`. -/
theorem RectilinearPath.pts_refl {R : Set ℂ} (a : ℂ) :
    (RectilinearPath.refl (R := R) a).pts = [a] := by
  rfl

/-- The geometric image of `RectilinearPath.refl a` is `{a}`. -/
theorem RectilinearPath.image_refl {R : Set ℂ} (a : ℂ) :
    (RectilinearPath.refl (R := R) a).image = {a} := by
  ext z
  simp [RectilinearPath.image, RectilinearPath.refl]

/-- The vertex list of `π₁.trans π₂`. -/
theorem RectilinearPath.pts_trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : RectilinearPath R a b) (π₂ : RectilinearPath R b c) :
    (π₁.trans π₂).pts = π₁.pts ++ π₂.pts.tail := by
  rfl

/-- The geometric image of `π₁.trans π₂` equals `π₁.image ∪ π₂.image`. -/
theorem RectilinearPath.image_trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : RectilinearPath R a b) (π₂ : RectilinearPath R b c) :
    (π₁.trans π₂).image = π₁.image ∪ π₂.image := by
  rcases π₂ with ⟨pts2, hne2, hhead2, hlast2, hch2⟩
  cases pts2 with
  | nil => exact absurd rfl hne2
  | cons x xs =>
    have hxb : x = b := hhead2
    have hlast : π₁.pts.getLast π₁.nonempty = x := π₁.last_eq.trans hxb.symm
    ext z
    simp only [RectilinearPath.image, RectilinearPath.trans, Set.mem_union, Set.mem_ofPred_eq,
      List.tail_cons, List.mem_append, List.mem_cons]
    rw [zip_tail_append π₁.pts π₁.nonempty x xs hlast]
    simp only [List.mem_append, List.tail_cons]
    constructor
    · rintro ((hz1 | hz2) | ⟨u, v, huv1 | huv2, hzseg⟩)
      · exact Or.inl (Or.inl hz1)
      · exact Or.inr (Or.inl (Or.inr hz2))
      · exact Or.inl (Or.inr ⟨u, v, huv1, hzseg⟩)
      · exact Or.inr (Or.inr ⟨u, v, huv2, hzseg⟩)
    · rintro ((hz1 | ⟨u, v, huv1, hzseg⟩) | ((rfl | hz2) | ⟨u, v, huv2, hzseg⟩))
      · exact Or.inl (Or.inl hz1)
      · exact Or.inr ⟨u, v, Or.inl huv1, hzseg⟩
      · exact Or.inl (Or.inl (hlast ▸ List.getLast_mem π₁.nonempty))
      · exact Or.inl (Or.inr hz2)
      · exact Or.inr ⟨u, v, Or.inr huv2, hzseg⟩

/-- Concatenating two rectilinear paths adds their lengths. -/
theorem RectilinearPath.length_trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : RectilinearPath R a b) (π₂ : RectilinearPath R b c) :
    (π₁.trans π₂).length = π₁.length + π₂.length := by
  rcases π₂ with ⟨pts2, hne2, hhead2, hlast2, hch2⟩
  cases pts2 with
  | nil => exact absurd rfl hne2
  | cons x xs =>
    have hxb : x = b := hhead2
    have hlast : π₁.pts.getLast π₁.nonempty = x := π₁.last_eq.trans hxb.symm
    dsimp only [RectilinearPath.length, RectilinearPath.trans]
    simp only [List.tail_cons]
    rw [zip_tail_append π₁.pts π₁.nonempty x xs hlast, List.foldl_append, foldl_add_shift]
    rfl

/-- Reversing a rectilinear path gives a rectilinear path in the opposite direction. -/
def RectilinearPath.symm {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    RectilinearPath R b a where
  pts := π.pts.reverse
  nonempty := List.reverse_ne_nil_iff.mpr π.nonempty
  head_eq := by rw [List.head_reverse]; exact π.last_eq
  last_eq := by rw [List.getLast_reverse]; exact π.head_eq
  chain_valid := by
    rw [List.isChain_reverse]
    exact π.chain_valid.imp fun _ _ ⟨hax, hseg⟩ ↦
      ⟨hax.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm), by rwa [segment_symm]⟩

/-- The vertex list of `π.symm` is `π.pts.reverse`. -/
theorem RectilinearPath.pts_symm {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    π.symm.pts = π.pts.reverse := by
  rfl

/-- Reversing a rectilinear path preserves its L1 length. -/
theorem RectilinearPath.length_symm {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    π.symm.length = π.length := by
  have hrev : ∀ l : List ℂ,
      (l.reverse.zip l.reverse.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 =
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hne : (y :: ys).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil y ys)
        have hlast : (y :: ys).reverse.getLast hne = y := by simp
        have hzip : ((x :: y :: ys).reverse.zip (x :: y :: ys).reverse.tail) =
            ((y :: ys).reverse.zip (y :: ys).reverse.tail) ++ [(y, x)] := by
          have h1 : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := List.reverse_cons
          rw [h1]
          simpa using zip_tail_append (y :: ys).reverse hne y [x] hlast
        rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
        rw [foldl_add_shift (fun e : ℂ × ℂ ↦ l1Dist e.1 e.2) ((y :: ys).zip ys) (l1Dist x y),
          add_comm, l1Dist_comm]
  exact hrev π.pts

/-- The L1 geodesic distance $d_{L1, P}(x, y)$ inside a simple polygon $P$: the infimum of lengths
of rectilinear paths in `polygonRegion P` joining `x` and `y`. -/
noncomputable def l1GeodesicEDist (P : SimplePolygon ℝ ℂ) (x y : ℂ) : ℝ≥0∞ :=
  ⨅ π : RectilinearPath (polygonRegion P) x y, ENNReal.ofReal π.length

/-- Any rectilinear path from `x` to `y` in `polygonRegion P` upper-bounds `l1GeodesicEDist`. -/
theorem l1GeodesicEDist_le {P : SimplePolygon ℝ ℂ} {x y : ℂ}
    (π : RectilinearPath (polygonRegion P) x y) :
    l1GeodesicEDist P x y ≤ ENNReal.ofReal π.length :=
  iInf_le _ π

/-- Lower-bound characterization of `l1GeodesicEDist`. -/
theorem le_l1GeodesicEDist {P : SimplePolygon ℝ ℂ} {x y : ℂ} {L : ℝ≥0∞}
    (h : ∀ π : RectilinearPath (polygonRegion P) x y, L ≤ ENNReal.ofReal π.length) :
    L ≤ l1GeodesicEDist P x y :=
  le_iInf h

/-- The L1 geodesic distance from a point to itself is `0`. -/
@[simp]
theorem l1GeodesicEDist_self (P : SimplePolygon ℝ ℂ) (x : ℂ) :
    l1GeodesicEDist P x x = 0 :=
  le_antisymm
    ((l1GeodesicEDist_le (RectilinearPath.refl (R := polygonRegion P) x)).trans (by simp))
    bot_le

/-- The L1 geodesic distance satisfies the triangle inequality. -/
theorem l1GeodesicEDist_triangle (P : SimplePolygon ℝ ℂ) (x y z : ℂ) :
    l1GeodesicEDist P x z ≤ l1GeodesicEDist P x y + l1GeodesicEDist P y z := by
  refine ENNReal.le_iInf_add_iInf fun π₁ π₂ ↦ ?_
  calc l1GeodesicEDist P x z ≤ ENNReal.ofReal (π₁.trans π₂).length := iInf_le _ (π₁.trans π₂)
    _ = ENNReal.ofReal π₁.length + ENNReal.ofReal π₂.length := by
        rw [RectilinearPath.length_trans,
          ENNReal.ofReal_add π₁.length_nonneg π₂.length_nonneg]

/-- The L1 geodesic distance is symmetric. -/
theorem l1GeodesicEDist_comm (P : SimplePolygon ℝ ℂ) (x y : ℂ) :
    l1GeodesicEDist P x y = l1GeodesicEDist P y x := by
  have hle : ∀ u v : ℂ, l1GeodesicEDist P u v ≤ l1GeodesicEDist P v u := by
    intro u v
    refine le_iInf fun π ↦ ?_
    refine (iInf_le _ π.symm).trans (le_of_eq ?_)
    congr 1
    -- Length of reversed rectilinear path equals length of original path.
    unfold RectilinearPath.length RectilinearPath.symm
    have hzip : ∀ l : List ℂ,
        (l.reverse.zip l.reverse.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 =
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        cases l with
        | nil => simp
        | cons b l =>
          have hne : (b :: l).reverse ≠ [] := by simp
          have hlast : (b :: l).reverse.getLast hne = b := by simp
          rw [List.reverse_cons]
          have hzt := zip_tail_append (b :: l).reverse hne b [a] hlast
          rw [hzt, List.foldl_append, foldl_add_shift, ih]
          simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
            List.foldl_nil, zero_add]
          rw [foldl_add_shift, l1Dist_comm, add_comm]
          rw [zero_add, ← foldl_add_shift]
    exact hzip π.pts
  exact le_antisymm (hle x y) (hle y x)

/-- A collection of `k` rectilinear tours anchored at `s` is a valid **L1 $k$-watchman route** if
their collective visibility region covers all of `polygonRegion P`. -/
def IsRectilinearWatchmanRoutes {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ}
    (Γ : Fin k → RectilinearTour P s) : Prop :=
  (⋃ i : Fin k, visibilityRegion (polygonRegion P) (Γ i).image) = polygonRegion P

/-- Characterization of `IsRectilinearWatchmanRoutes`. -/
theorem isRectilinearWatchmanRoutes_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ}
    {Γ : Fin k → RectilinearTour P s} :
    IsRectilinearWatchmanRoutes Γ ↔
      (⋃ i : Fin k, visibilityRegion (polygonRegion P) (Γ i).image) = polygonRegion P :=
  Iff.rfl

/-- The maximum length $\max_i |\gamma_i|$ of a collection of `k` rectilinear tours. -/
noncomputable def maxRectTourLength {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ}
    (Γ : Fin k → RectilinearTour P s) : ℝ≥0∞ :=
  Finset.univ.sup fun i ↦ ENNReal.ofReal (Γ i).length

/-- Upper-bound characterization of `maxRectTourLength`. -/
theorem maxRectTourLength_le_iff {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ}
    {Γ : Fin k → RectilinearTour P s} {L : ℝ≥0∞} :
    maxRectTourLength Γ ≤ L ↔ ∀ i : Fin k, ENNReal.ofReal (Γ i).length ≤ L := by
  simp [maxRectTourLength]

/-- The L1 optimal max-length for the anchored rectilinear $k$-WRP. -/
noncomputable def kWRPOptL1 (P : SimplePolygon ℝ ℂ) (s : ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (Γ : Fin k → RectilinearTour P s) (_ : IsRectilinearWatchmanRoutes Γ), maxRectTourLength Γ

/-- Any feasible rectilinear `k`-watchman route upper-bounds `kWRPOptL1`. -/
theorem kWRPOptL1_le {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ}
    {Γ : Fin k → RectilinearTour P s} (h : IsRectilinearWatchmanRoutes Γ) :
    kWRPOptL1 P s k ≤ maxRectTourLength Γ :=
  iInf₂_le Γ h

/-- Lower-bound characterization of `kWRPOptL1`. -/
theorem le_kWRPOptL1 {P : SimplePolygon ℝ ℂ} {s : ℂ} {k : ℕ} {L : ℝ≥0∞}
    (h : ∀ Γ : Fin k → RectilinearTour P s,
      IsRectilinearWatchmanRoutes Γ → L ≤ maxRectTourLength Γ) :
    L ≤ kWRPOptL1 P s k :=
  le_iInf₂ h

/-- The shortest single orthogonal watchman route length $L$ for a simple orthogonal polygon $P$
anchored at $s$. -/
noncomputable def singleOrthOptL1 (P : SimplePolygon ℝ ℂ) (s : ℂ) : ℝ≥0∞ :=
  kWRPOptL1 P s 1

/-- `singleOrthOptL1 P s` equals `kWRPOptL1 P s 1`. -/
theorem singleOrthOptL1_eq (P : SimplePolygon ℝ ℂ) (s : ℂ) :
    singleOrthOptL1 P s = kWRPOptL1 P s 1 := by
  rfl

end RectilinearPaths

end Papers.arxiv_2405_21034
