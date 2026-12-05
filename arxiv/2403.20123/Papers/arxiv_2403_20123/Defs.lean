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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Knapsack Polygonal Packing: Core Definitions and Foundational Bounds

This module formalizes the two-dimensional knapsack polygonal packing problem from
da Fonseca and Gerard (`arXiv:2403.20123`, Abstract and Section 1, `main.tex:57-88`):

- A **container** is a convex simple polygon in the Euclidean plane `ℂ ≃ ℝ²`.
- Each **item type** `i : ι` is a simple polygon (`TauCeti.SimplePolygon ℝ ℂ`) equipped with an
  integer value and a prescribed multiplicity `q_i`.
- A **feasible packing** places a finite set of integer-translated items inside the container so
  that their open Jordan interiors are pairwise disjoint (allowing boundary contact) and each item
  type is used at most `q_i` times.

## Main definitions

- `Papers.arxiv_2403_20123.gridVecToComplex`, `gridDot`, `gridPerp`: integer translation vectors
  and their planar geometry.
- `Papers.arxiv_2403_20123.polyBoundary`, `polyClosed`, `polyInterior`, `polyArea`: Jordan curve,
  closed polygonal region, open polygonal interior, and Lebesgue area of a simple polygon.
- `Papers.arxiv_2403_20123.PackingInstance`, `Placement`, `IsFeasiblePacking`, `totalValue`: the
  knapsack polygonal packing instance and feasible solutions.

## Main results

- `Papers.arxiv_2403_20123.polyBoundary_measure_zero`: a simple polygon boundary has planar
  Lebesgue measure zero.
- `Papers.arxiv_2403_20123.polyArea_pos`: every simple polygon has strictly positive area.
- `Papers.arxiv_2403_20123.injective_of_pairwise_nonoverlapping`: pairwise non-overlapping
  placements in any indexed family are automatically distinct.
- `Papers.arxiv_2403_20123.finite_fitsInContainer_shifts` and `finite_isFeasiblePacking`: only
  finitely many integer placements and feasible packings fit inside a bounded container.
- `Papers.arxiv_2403_20123.exists_optimal_packing`: every finite instance admits a maximum-value
  feasible packing.
- `Papers.arxiv_2403_20123.sum_polyArea_le_container_area`: total packed item area never exceeds
  the container area.
-/

public section

namespace Papers.arxiv_2403_20123

open MeasureTheory Set

/-! ### Integer Translation Vectors -/

/-- Embed an integer grid translation vector `(x, y) : ℤ × ℤ` into the Euclidean plane `ℂ`. -/
@[expose]
public def gridVecToComplex (t : ℤ × ℤ) : ℂ :=
  ⟨(t.1 : ℝ), (t.2 : ℝ)⟩

/-- Integer dot product `u · v` on `ℤ × ℤ` (`main.tex:125,381`). -/
@[expose]
public def gridDot (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

/-- Quarter-turn perpendicular integer vector `u' = (-u_y, u_x)` (`main.tex:383`). -/
@[expose]
public def gridPerp (u : ℤ × ℤ) : ℤ × ℤ :=
  (-u.2, u.1)

/-- Scaling an integer vector by an integer scalar. -/
@[expose]
public def gridSmul (c : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (c * v.1, c * v.2)

@[simp]
public theorem gridSmul_fst (c : ℤ) (v : ℤ × ℤ) : (gridSmul c v).1 = c * v.1 :=
  rfl

@[simp]
public theorem gridSmul_snd (c : ℤ) (v : ℤ × ℤ) : (gridSmul c v).2 = c * v.2 :=
  rfl

@[simp]
public theorem gridSmul_zero (v : ℤ × ℤ) : gridSmul 0 v = (0, 0) := by
  ext <;> simp

@[simp]
public theorem gridSmul_one (v : ℤ × ℤ) : gridSmul 1 v = v := by
  ext <;> simp

public theorem gridSmul_add (a b : ℤ) (v : ℤ × ℤ) :
    gridSmul (a + b) v = gridSmul a v + gridSmul b v := by
  ext <;> simp [add_mul]

@[simp]
public theorem gridVecToComplex_re (t : ℤ × ℤ) : (gridVecToComplex t).re = (t.1 : ℝ) :=
  rfl

@[simp]
public theorem gridVecToComplex_im (t : ℤ × ℤ) : (gridVecToComplex t).im = (t.2 : ℝ) :=
  rfl

@[simp]
public theorem gridVecToComplex_zero : gridVecToComplex (0, 0) = 0 := by
  apply Complex.ext <;> simp

@[simp]
public theorem gridVecToComplex_add (s t : ℤ × ℤ) :
    gridVecToComplex (s + t) = gridVecToComplex s + gridVecToComplex t := by
  apply Complex.ext <;> simp

@[simp]
public theorem gridVecToComplex_neg (t : ℤ × ℤ) :
    gridVecToComplex (-t) = -gridVecToComplex t := by
  apply Complex.ext <;> simp

@[simp]
public theorem gridVecToComplex_sub (s t : ℤ × ℤ) :
    gridVecToComplex (s - t) = gridVecToComplex s - gridVecToComplex t := by
  apply Complex.ext <;> simp

@[simp]
public theorem gridVecToComplex_gridSmul (c : ℤ) (v : ℤ × ℤ) :
    gridVecToComplex (gridSmul c v) = (c : ℝ) * gridVecToComplex v := by
  apply Complex.ext <;> simp [gridSmul]

/-- The embedding `ℤ × ℤ → ℂ` is injective. -/
public theorem gridVecToComplex_injective : Function.Injective gridVecToComplex := by
  intro s t h
  have hre : (s.1 : ℝ) = (t.1 : ℝ) := congrArg Complex.re h
  have him : (s.2 : ℝ) = (t.2 : ℝ) := congrArg Complex.im h
  exact Prod.ext (Int.cast_injective hre) (Int.cast_injective him)

public theorem gridDot_comm (u v : ℤ × ℤ) : gridDot u v = gridDot v u := by
  simp only [gridDot]
  ring

@[simp]
public theorem gridDot_zero_right (u : ℤ × ℤ) : gridDot u (0, 0) = 0 := by
  simp [gridDot]

@[simp]
public theorem gridDot_add_right (u v w : ℤ × ℤ) :
    gridDot u (v + w) = gridDot u v + gridDot u w := by
  simp only [gridDot, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
public theorem gridDot_sub_right (u v w : ℤ × ℤ) :
    gridDot u (v - w) = gridDot u v - gridDot u w := by
  simp only [gridDot, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
public theorem gridDot_smul_right (u : ℤ × ℤ) (c : ℤ) (v : ℤ × ℤ) :
    gridDot u (gridSmul c v) = c * gridDot u v := by
  simp only [gridDot, gridSmul]
  ring

/-- The quarter-turn vector `gridPerp u` is orthogonal to `u`. -/
@[simp]
public theorem gridDot_gridPerp (u : ℤ × ℤ) : gridDot u (gridPerp u) = 0 := by
  simp only [gridDot, gridPerp]
  ring

/-- The self dot product of a nonzero integer vector is strictly positive. -/
public theorem gridDot_self_pos {u : ℤ × ℤ} (hu : u ≠ (0, 0)) : 0 < gridDot u u := by
  rcases u with ⟨ux, uy⟩
  simp only [gridDot]
  have hne : ux ≠ 0 ∨ uy ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext h.1 h.2)
  rcases hne with hux | huy
  · have h1 : 0 < ux * ux := mul_self_pos.mpr hux
    have h2 : 0 ≤ uy * uy := mul_self_nonneg uy
    omega
  · have h1 : 0 ≤ ux * ux := mul_self_nonneg ux
    have h2 : 0 < uy * uy := mul_self_pos.mpr huy
    omega

/-! ### Simple Polygons, Jordan Regions, Translations, and Area -/

/-- The translation homeomorphism `z ↦ z + t` on `ℂ` induced by `t : ℤ × ℤ`. -/
public noncomputable def translateHomeomorph (t : ℤ × ℤ) : ℂ ≃ₜ ℂ :=
  Homeomorph.addRight (gridVecToComplex t)

@[simp]
public theorem translateHomeomorph_apply (t : ℤ × ℤ) (z : ℂ) :
    translateHomeomorph t z = z + gridVecToComplex t := by
  simp [translateHomeomorph]

@[simp]
public theorem translateHomeomorph_symm_apply (t : ℤ × ℤ) (z : ℂ) :
    (translateHomeomorph t).symm z = z - gridVecToComplex t := by
  simp [translateHomeomorph, Homeomorph.addRight, sub_eq_add_neg]

/-- Translate a planar set `S : Set ℂ` by an integer vector `t : ℤ × ℤ`. -/
public noncomputable def translateSet (t : ℤ × ℤ) (S : Set ℂ) : Set ℂ :=
  translateHomeomorph t '' S

/-- Membership characterization for `translateSet`. -/
public theorem mem_translateSet_iff {t : ℤ × ℤ} {S : Set ℂ} {z : ℂ} :
    z ∈ translateSet t S ↔ z - gridVecToComplex t ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [translateHomeomorph] using hw
  · intro hz
    exact ⟨z - gridVecToComplex t, hz, by simp [translateHomeomorph]⟩

@[simp]
public theorem translateSet_zero (S : Set ℂ) : translateSet (0, 0) S = S := by
  ext z
  simp [mem_translateSet_iff]

@[simp]
public theorem translateSet_add (s t : ℤ × ℤ) (S : Set ℂ) :
    translateSet s (translateSet t S) = translateSet (s + t) S := by
  ext z
  simp only [mem_translateSet_iff, gridVecToComplex_add]
  have heq : z - gridVecToComplex s - gridVecToComplex t =
      z - (gridVecToComplex s + gridVecToComplex t) := by ring
  rw [heq]

/-- Translation preserves subset inclusions. -/
public theorem translateSet_mono {t : ℤ × ℤ} {S T : Set ℂ} (h : S ⊆ T) :
    translateSet t S ⊆ translateSet t T :=
  Set.image_mono h

/-- Translation preserves disjointness of planar sets. -/
public theorem disjoint_translateSet_iff {t : ℤ × ℤ} {S T : Set ℂ} :
    Disjoint (translateSet t S) (translateSet t T) ↔ Disjoint S T :=
  Set.disjoint_image_iff (translateHomeomorph t).injective

/-- The boundary curve of a simple polygon in `ℂ`. -/
public noncomputable def polyBoundary (P : TauCeti.SimplePolygon ℝ ℂ) : Set ℂ :=
  P.toPolygon.boundary ℝ

/-- The closed polygonal region (boundary union interior) of a simple polygon in `ℂ`. -/
public noncomputable def polyClosed (P : TauCeti.SimplePolygon ℝ ℂ) : Set ℂ :=
  TauCeti.filledHull (polyBoundary P)

/-- The open Jordan interior of a simple polygon in `ℂ`. -/
public noncomputable def polyInterior (P : TauCeti.SimplePolygon ℝ ℂ) : Set ℂ :=
  TauCeti.filledHull (polyBoundary P) \ polyBoundary P

/-- The boundary of a simple polygon translated by `t : ℤ × ℤ`. -/
public noncomputable def translatedBoundary (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) : Set ℂ :=
  translateSet t (polyBoundary P)

/-- The closed region of a simple polygon translated by `t : ℤ × ℤ`. -/
public noncomputable def translatedClosed (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) : Set ℂ :=
  translateSet t (polyClosed P)

/-- The open interior of a simple polygon translated by `t : ℤ × ℤ`. -/
public noncomputable def translatedInterior (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) : Set ℂ :=
  translateSet t (polyInterior P)

/-- A simple polygon is convex when its closed polygonal region is a convex subset of `ℂ`. -/
public def IsConvexSimplePolygon (P : TauCeti.SimplePolygon ℝ ℂ) : Prop :=
  Convex ℝ (polyClosed P)

/-- The planar Lebesgue area of a simple polygon. -/
public noncomputable def polyArea (P : TauCeti.SimplePolygon ℝ ℂ) : ℝ :=
  volume.real (polyClosed P)

/-- Characterization of `polyArea` as the real Lebesgue measure of `polyClosed P`. -/
public theorem polyArea_eq_volume_real (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyArea P = volume.real (polyClosed P) := by
  rfl

/-- Characterization of `polyBoundary` as the Mathlib polygon boundary. -/
public theorem polyBoundary_eq (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyBoundary P = P.toPolygon.boundary ℝ := by
  rfl

/-- Characterization of `polyClosed` as the filled hull of the boundary. -/
public theorem polyClosed_eq (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyClosed P = TauCeti.filledHull (polyBoundary P) := by
  rfl

/-- Characterization of membership in `polyInterior`. -/
public theorem mem_polyInterior_iff {P : TauCeti.SimplePolygon ℝ ℂ} {z : ℂ} :
    z ∈ polyInterior P ↔ z ∈ polyClosed P ∧ z ∉ polyBoundary P := by
  rfl

/-- Characterization of `translatedBoundary`. -/
public theorem translatedBoundary_eq (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedBoundary P t = translateSet t (polyBoundary P) := by
  rfl

/-- Characterization of `translatedClosed`. -/
public theorem translatedClosed_eq (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedClosed P t = translateSet t (polyClosed P) := by
  rfl

/-- Characterization of `translatedInterior`. -/
public theorem translatedInterior_eq (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedInterior P t = translateSet t (polyInterior P) := by
  rfl

/-- Membership characterization for `translatedClosed`. -/
public theorem mem_translatedClosed_iff {P : TauCeti.SimplePolygon ℝ ℂ} {t : ℤ × ℤ} {z : ℂ} :
    z ∈ translatedClosed P t ↔ z - gridVecToComplex t ∈ polyClosed P :=
  mem_translateSet_iff

/-- Membership characterization for `translatedInterior`. -/
public theorem mem_translatedInterior_iff {P : TauCeti.SimplePolygon ℝ ℂ} {t : ℤ × ℤ} {z : ℂ} :
    z ∈ translatedInterior P t ↔ z - gridVecToComplex t ∈ polyInterior P :=
  mem_translateSet_iff

/-- Characterization of `IsConvexSimplePolygon`. -/
public theorem isConvexSimplePolygon_iff {P : TauCeti.SimplePolygon ℝ ℂ} :
    IsConvexSimplePolygon P ↔ Convex ℝ (polyClosed P) := by
  rfl

/-- The boundary of a simple polygon in `ℂ` is a Jordan curve. -/
public theorem polyBoundary_isJordanCurve (P : TauCeti.SimplePolygon ℝ ℂ) :
    TauCeti.IsJordanCurve (polyBoundary P) :=
  P.isSimple.isJordanCurve_boundary

/-- The boundary of a simple polygon is compact. -/
public theorem polyBoundary_isCompact (P : TauCeti.SimplePolygon ℝ ℂ) :
    IsCompact (polyBoundary P) :=
  (polyBoundary_isJordanCurve P).isCompact

/-- The boundary of a simple polygon is closed. -/
public theorem polyBoundary_isClosed (P : TauCeti.SimplePolygon ℝ ℂ) :
    IsClosed (polyBoundary P) :=
  (polyBoundary_isJordanCurve P).isClosed

/-- The open interior of every simple polygon is nonempty. -/
public theorem polyInterior_nonempty (P : TauCeti.SimplePolygon ℝ ℂ) :
    (polyInterior P).Nonempty :=
  (polyBoundary_isJordanCurve P).nonempty_filledHull_sdiff

/-- The open interior is a subset of the closed polygonal region. -/
public theorem polyInterior_subset_polyClosed (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyInterior P ⊆ polyClosed P :=
  Set.sdiff_subset

/-- The closed region of every simple polygon is nonempty. -/
public theorem polyClosed_nonempty (P : TauCeti.SimplePolygon ℝ ℂ) :
    (polyClosed P).Nonempty :=
  (polyInterior_nonempty P).mono (polyInterior_subset_polyClosed P)

/-- The open interior of a simple polygon is an open set in `ℂ`. -/
public theorem polyInterior_isOpen (P : TauCeti.SimplePolygon ℝ ℂ) :
    IsOpen (polyInterior P) :=
  (polyBoundary_isClosed P).isOpen_filledHull_sdiff

/-- The closed region of a simple polygon is closed in `ℂ`. -/
public theorem polyClosed_isClosed (P : TauCeti.SimplePolygon ℝ ℂ) :
    IsClosed (polyClosed P) :=
  (polyBoundary_isClosed P).isClosed_filledHull

/-- The closed region of a simple polygon is bounded in `ℂ`. -/
public theorem polyClosed_isBounded (P : TauCeti.SimplePolygon ℝ ℂ) :
    Bornology.IsBounded (polyClosed P) :=
  TauCeti.isBounded_filledHull.mpr (polyBoundary_isCompact P).isBounded

/-- The closed region of a simple polygon is compact in `ℂ`. -/
public theorem polyClosed_isCompact (P : TauCeti.SimplePolygon ℝ ℂ) :
    IsCompact (polyClosed P) :=
  Metric.isCompact_of_isClosed_isBounded (polyClosed_isClosed P) (polyClosed_isBounded P)

/-- The boundary is a subset of the closed polygonal region. -/
public theorem polyBoundary_subset_polyClosed (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyBoundary P ⊆ polyClosed P :=
  TauCeti.subset_filledHull

/-- The topological interior of `polyClosed P` is `polyInterior P`. -/
public theorem interior_polyClosed_eq (P : TauCeti.SimplePolygon ℝ ℂ) :
    interior (polyClosed P) = polyInterior P :=
  (polyBoundary_isJordanCurve P).interior_filledHull

/-- The topological closure of `polyInterior P` is `polyClosed P`. -/
public theorem closure_polyInterior_eq (P : TauCeti.SimplePolygon ℝ ℂ) :
    closure (polyInterior P) = polyClosed P :=
  (polyBoundary_isJordanCurve P).closure_filledHull_sdiff

/-- The topological frontier of `polyInterior P` is `polyBoundary P`. -/
public theorem frontier_polyInterior_eq (P : TauCeti.SimplePolygon ℝ ℂ) :
    frontier (polyInterior P) = polyBoundary P :=
  (polyBoundary_isJordanCurve P).frontier_filledHull_sdiff

/-- The union of interior and boundary equals the closed polygonal region. -/
public theorem polyInterior_union_polyBoundary (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyInterior P ∪ polyBoundary P = polyClosed P :=
  Set.sdiff_union_of_subset (polyBoundary_subset_polyClosed P)

private lemma isBounded_translateSet_iff (t : ℤ × ℤ) (S : Set ℂ) :
    Bornology.IsBounded (translateSet t S) ↔ Bornology.IsBounded S := by
  rw [translateSet, Metric.isBounded_image_iff, Metric.isBounded_iff]
  simp only [translateHomeomorph_apply, dist_add_right]

private lemma image_connectedComponentIn_homeomorph (e : ℂ ≃ₜ ℂ) (S : Set ℂ) (x : ℂ) :
    e '' connectedComponentIn S x = connectedComponentIn (e '' S) (e x) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hconn : IsPreconnected (e '' connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
    have hsub : e '' connectedComponentIn S x ⊆ e '' S :=
      Set.image_mono (connectedComponentIn_subset S x)
    have hxS : x ∈ S := connectedComponentIn_nonempty_iff.mp ⟨w, hw⟩
    have hxmem : e x ∈ e '' connectedComponentIn S x :=
      ⟨x, mem_connectedComponentIn hxS, rfl⟩
    exact hconn.subset_connectedComponentIn hxmem hsub ⟨w, hw, rfl⟩
  · intro hy
    have hconn : IsPreconnected (e.symm '' connectedComponentIn (e '' S) (e x)) :=
      isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
    have hsub : e.symm '' connectedComponentIn (e '' S) (e x) ⊆ S := by
      rintro z ⟨u, hu, rfl⟩
      rcases connectedComponentIn_subset (e '' S) (e x) hu with ⟨v, hv, hveq⟩
      rw [← hveq, e.symm_apply_apply]
      exact hv
    have hxS : e x ∈ e '' S := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    have hxmem : x ∈ e.symm '' connectedComponentIn (e '' S) (e x) :=
      ⟨e x, mem_connectedComponentIn hxS, e.symm_apply_apply x⟩
    refine ⟨e.symm y, hconn.subset_connectedComponentIn hxmem hsub ⟨y, hy, rfl⟩,
      e.apply_symm_apply y⟩

/-- Translation commutes with `TauCeti.filledHull`. -/
public theorem translateSet_filledHull (t : ℤ × ℤ) (K : Set ℂ) :
    translateSet t (TauCeti.filledHull K) = TauCeti.filledHull (translateSet t K) := by
  ext z
  have hcompl : (translateHomeomorph t '' K)ᶜ = translateHomeomorph t '' Kᶜ :=
    (Set.image_compl_eq (translateHomeomorph t).bijective).symm
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [TauCeti.mem_filledHull_iff] at hw ⊢
    rw [translateSet, hcompl, ← image_connectedComponentIn_homeomorph (translateHomeomorph t) Kᶜ w]
    exact (isBounded_translateSet_iff t _).mpr hw
  · intro hz
    rw [TauCeti.mem_filledHull_iff] at hz
    have hpre : (translateHomeomorph t).symm z ∈ TauCeti.filledHull K := by
      rw [TauCeti.mem_filledHull_iff, ← isBounded_translateSet_iff t, translateSet,
        image_connectedComponentIn_homeomorph (translateHomeomorph t) Kᶜ
          ((translateHomeomorph t).symm z),
        (translateHomeomorph t).apply_symm_apply z, ← hcompl]
      exact hz
    exact ⟨(translateHomeomorph t).symm z, hpre, (translateHomeomorph t).apply_symm_apply z⟩

/-- Translating a polygon's closed region commutes with `filledHull`. -/
public theorem translatedClosed_eq_filledHull (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedClosed P t = TauCeti.filledHull (translatedBoundary P t) :=
  translateSet_filledHull t (polyBoundary P)

/-- Translating a polygon's open interior equals `filledHull \ boundary` of the translated
boundary. -/
public theorem translatedInterior_eq_filledHull_sdiff (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedInterior P t =
      TauCeti.filledHull (translatedBoundary P t) \ translatedBoundary P t := by
  unfold translatedInterior translatedBoundary
  rw [← translateSet_filledHull t (polyBoundary P)]
  exact Set.image_sdiff (translateHomeomorph t).injective _ _

/-- A translated open interior is nonempty. -/
public theorem translatedInterior_nonempty (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    (translatedInterior P t).Nonempty :=
  (polyInterior_nonempty P).image _

/-- A translated open interior is open. -/
public theorem translatedInterior_isOpen (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    IsOpen (translatedInterior P t) :=
  (translateHomeomorph t).isOpenMap _ (polyInterior_isOpen P)

/-- A translated open interior is contained in the translated closed region. -/
public theorem translatedInterior_subset_translatedClosed
    (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    translatedInterior P t ⊆ translatedClosed P t :=
  translateSet_mono (polyInterior_subset_polyClosed P)

/-- The topological closure of a translated interior is the translated closed region. -/
public theorem closure_translatedInterior_eq (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    closure (translatedInterior P t) = translatedClosed P t := by
  have h := (translateHomeomorph t).image_closure (polyInterior P)
  rw [closure_polyInterior_eq] at h
  exact h.symm

/-- The topological interior of a translated closed region is the translated interior. -/
public theorem interior_translatedClosed_eq (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    interior (translatedClosed P t) = translatedInterior P t := by
  have h := (translateHomeomorph t).image_interior (polyClosed P)
  rw [interior_polyClosed_eq] at h
  exact h.symm

private lemma volume_image_add_right (c : ℂ) (S : Set ℂ) :
    volume ((fun z : ℂ ↦ z + c) '' S) = volume S := by
  have heq : (fun z : ℂ ↦ z + c) '' S = (fun z : ℂ ↦ z + (-c)) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨z + (-c), hz, by ring⟩
  rw [heq]
  exact measure_preimage_add_right volume (-c) S

/-- Each line segment in `ℂ` has planar Lebesgue measure zero. -/
private lemma volume_affineSegment_eq_zero (a b : ℂ) :
    volume (affineSegment ℝ a b) = 0 := by
  let L : Submodule ℝ ℂ := Submodule.span ℝ ({b - a} : Set ℂ)
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ L = 2 := by
      rw [htop, finrank_top, Complex.finrank_real_complex]
    have hle : Module.finrank ℝ L ≤ 1 := by
      have hcard := finrank_span_le_card (R := ℝ) ({b - a} : Set ℂ)
      simpa [L] using hcard
    omega
  have hsub : affineSegment ℝ a b ⊆ (fun z : ℂ ↦ z + a) '' (L : Set ℂ) := by
    intro x hx
    rw [affineSegment_eq_segment] at hx
    rcases hx with ⟨u, v, _, _, huv, rfl⟩
    refine ⟨v • (b - a), Submodule.smul_mem L v (Submodule.subset_span rfl), ?_⟩
    have hu : u = 1 - v := by linarith
    rw [hu]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hvol_L : volume (L : Set ℂ) = 0 :=
    Measure.addHaar_submodule volume L hne_top
  have hvol_shift : volume ((fun z : ℂ ↦ z + a) '' (L : Set ℂ)) = 0 := by
    rw [volume_image_add_right a (L : Set ℂ), hvol_L]
  exact measure_mono_null hsub hvol_shift

/-- The boundary of any simple polygon in `ℂ` has planar Lebesgue measure zero. -/
public theorem polyBoundary_measure_zero (P : TauCeti.SimplePolygon ℝ ℂ) :
    volume (polyBoundary P) = 0 := by
  unfold polyBoundary Polygon.boundary
  refine measure_iUnion_null fun i ↦ ?_
  exact volume_affineSegment_eq_zero _ _

/-- The Lebesgue measure of a simple polygon's closed region equals that of its open interior. -/
public theorem volume_polyClosed_eq_volume_polyInterior (P : TauCeti.SimplePolygon ℝ ℂ) :
    volume (polyClosed P) = volume (polyInterior P) := by
  rw [← polyInterior_union_polyBoundary P]
  have hle : volume (polyInterior P ∪ polyBoundary P) ≤
      volume (polyInterior P) + volume (polyBoundary P) := measure_union_le _ _
  rw [polyBoundary_measure_zero P, add_zero] at hle
  exact le_antisymm hle (measure_mono Set.subset_union_left)

/-- The Lebesgue measure of a simple polygon's closed region is finite. -/
public theorem volume_polyClosed_ne_top (P : TauCeti.SimplePolygon ℝ ℂ) :
    volume (polyClosed P) ≠ ⊤ :=
  (polyClosed_isCompact P).measure_lt_top.ne

/-- The Lebesgue measure of a simple polygon's open interior is finite. -/
public theorem volume_polyInterior_ne_top (P : TauCeti.SimplePolygon ℝ ℂ) :
    volume (polyInterior P) ≠ ⊤ := by
  rw [← volume_polyClosed_eq_volume_polyInterior]
  exact volume_polyClosed_ne_top P

/-- The real-valued Lebesgue area equals the area of the open interior. -/
public theorem polyArea_eq_volume_real_interior (P : TauCeti.SimplePolygon ℝ ℂ) :
    polyArea P = volume.real (polyInterior P) := by
  simp only [polyArea, Measure.real, volume_polyClosed_eq_volume_polyInterior]

/-- Every simple polygon has strictly positive planar Lebesgue area. -/
public theorem polyArea_pos (P : TauCeti.SimplePolygon ℝ ℂ) : 0 < polyArea P := by
  rw [polyArea_eq_volume_real_interior, polyInterior]
  exact (polyBoundary_isJordanCurve P).measureReal_filledHull_sdiff_pos

/-- Translating a simple polygon preserves its interior Lebesgue measure. -/
public theorem volume_translatedInterior (P : TauCeti.SimplePolygon ℝ ℂ) (t : ℤ × ℤ) :
    volume (translatedInterior P t) = volume (polyInterior P) := by
  unfold translatedInterior translateSet translateHomeomorph
  exact volume_image_add_right (gridVecToComplex t) (polyInterior P)

/-! ### Knapsack Polygonal Packing Instance and Feasibility -/

/-- A single candidate placement of item type `item : ι` at integer translation `shift : ℤ × ℤ`. -/
@[ext]
public structure Placement (ι : Type*) where
  /-- The item type being placed. -/
  item : ι
  /-- The integer translation vector applied to the item polygon. -/
  shift : ℤ × ℤ
  deriving DecidableEq

/-- An instance of the two-dimensional knapsack polygonal packing problem (`main.tex:58,80,100`).
Consists of a convex polygonal container and a family of simple polygonal item types, each with an
integer value and prescribed multiplicity `quantity i`. -/
public structure PackingInstance (ι : Type*) where
  /-- The convex simple polygon serving as the container. -/
  container : TauCeti.SimplePolygon ℝ ℂ
  /-- Convexity of the container's closed polygonal region. -/
  container_convex : IsConvexSimplePolygon container
  /-- Simple polygonal shape of each item type. -/
  shape : ι → TauCeti.SimplePolygon ℝ ℂ
  /-- Integer value associated with each item type. -/
  value : ι → ℤ
  /-- Prescribed maximum multiplicity `q_i` of each item type in the multiset. -/
  quantity : ι → ℕ

/-- A placement fits inside the container when its translated closed region lies in the container's
closed region (`main.tex:58,80,123`). -/
public def FitsInContainer {ι : Type*} (I : PackingInstance ι) (p : Placement ι) : Prop :=
  translatedClosed (I.shape p.item) p.shift ⊆ polyClosed I.container

/-- Characterization of `FitsInContainer`. -/
public theorem fitsInContainer_iff {ι : Type*} {I : PackingInstance ι} {p : Placement ι} :
    FitsInContainer I p ↔ translatedClosed (I.shape p.item) p.shift ⊆ polyClosed I.container := by
  rfl

/-- Fitting inside the closed container is equivalent to having the translated open interior inside
the closed container. -/
public theorem fitsInContainer_iff_interior_subset {ι : Type*} (I : PackingInstance ι)
    (p : Placement ι) :
    FitsInContainer I p ↔ translatedInterior (I.shape p.item) p.shift ⊆ polyClosed I.container := by
  constructor
  · intro h
    exact (translatedInterior_subset_translatedClosed _ _).trans h
  · intro h
    rw [FitsInContainer, ← closure_translatedInterior_eq]
    exact closure_minimal h (polyClosed_isClosed I.container)

/-- Two placements overlap when their translated open interiors intersect (boundary touching is
permitted; `main.tex:58,369`). -/
public def ItemsOverlap {ι : Type*} (I : PackingInstance ι) (p q : Placement ι) : Prop :=
  ¬ Disjoint (translatedInterior (I.shape p.item) p.shift)
    (translatedInterior (I.shape q.item) q.shift)

/-- Characterization of `ItemsOverlap`. -/
public theorem itemsOverlap_iff {ι : Type*} {I : PackingInstance ι} {p q : Placement ι} :
    ItemsOverlap I p q ↔ ¬ Disjoint (translatedInterior (I.shape p.item) p.shift)
      (translatedInterior (I.shape q.item) q.shift) := by
  rfl

/-- Overlap is symmetric. -/
public theorem itemsOverlap_symm {ι : Type*} {I : PackingInstance ι} {p q : Placement ι}
    (h : ItemsOverlap I p q) : ItemsOverlap I q p :=
  fun hd ↦ h hd.symm

/-- Every placement overlaps itself because simple polygons have nonempty open interiors. -/
public theorem itemsOverlap_self {ι : Type*} (I : PackingInstance ι) (p : Placement ι) :
    ItemsOverlap I p p := by
  intro hd
  rcases translatedInterior_nonempty (I.shape p.item) p.shift with ⟨z, hz⟩
  exact Set.disjoint_left.mp hd hz hz

/-- Number of occurrences of item type `i` in a finite packing `S`. -/
public def itemCount {ι : Type*} [DecidableEq ι] (S : Finset (Placement ι)) (i : ι) : ℕ :=
  (S.filter (fun p ↦ p.item = i)).card

/-- Explicit cardinality formula for `itemCount`. -/
public theorem itemCount_eq_card_filter {ι : Type*} [DecidableEq ι] (S : Finset (Placement ι))
    (i : ι) : itemCount S i = (S.filter (fun p ↦ p.item = i)).card := by
  rfl

/-- Erasing a placement of type `p.item` strictly decreases its `itemCount`. -/
public theorem itemCount_erase_lt_of_mem {ι : Type*} [DecidableEq ι] {S : Finset (Placement ι)}
    {p : Placement ι} (hp : p ∈ S) : itemCount (S.erase p) p.item < itemCount S p.item := by
  unfold itemCount
  have herase : (S.erase p).filter (fun q ↦ q.item = p.item) =
      (S.filter (fun q ↦ q.item = p.item)).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [herase]
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hp, rfl⟩)

/-- Additivity of `itemCount` over pairwise disjoint finsets. -/
public theorem itemCount_biUnion {ι α : Type*} [DecidableEq ι] {t : Finset α}
    {S : α → Finset (Placement ι)}
    (hdisj : (t : Set α).PairwiseDisjoint S) (i : ι) :
    itemCount (t.biUnion S) i = ∑ a ∈ t, itemCount (S a) i := by
  unfold itemCount
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro a ha b hb hab
  exact (hdisj ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

@[simp]
public theorem itemCount_empty {ι : Type*} [DecidableEq ι] (i : ι) :
    itemCount (∅ : Finset (Placement ι)) i = 0 := by
  simp [itemCount]

/-- Inserting a new placement increases the item count of its type by `1` and leaves other types
unchanged. -/
public theorem itemCount_insert_of_notMem {ι : Type*} [DecidableEq ι]
    {S : Finset (Placement ι)} {p : Placement ι} (hp : p ∉ S) (i : ι) :
    itemCount (insert p S) i = itemCount S i + if p.item = i then 1 else 0 := by
  unfold itemCount
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hp]
  · simp

/-- Monotonicity of `itemCount` under subset inclusion. -/
public theorem itemCount_mono {ι : Type*} [DecidableEq ι] {S T : Finset (Placement ι)}
    (hST : S ⊆ T) (i : ι) : itemCount S i ≤ itemCount T i :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- A finite set of placements is a feasible packing if every placement lies inside the container,
distinct placements do not overlap in their open interiors, and item multiplicities are respected
(`main.tex:58,80,100-101`). -/
public def IsFeasiblePacking {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) (S : Finset (Placement ι)) : Prop :=
  (∀ p ∈ S, FitsInContainer I p) ∧
    (S : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q) ∧
    (∀ i : ι, itemCount S i ≤ I.quantity i)

/-- Characterization of `IsFeasiblePacking`. -/
public theorem isFeasiblePacking_iff {ι : Type*} [DecidableEq ι]
    {I : PackingInstance ι} {S : Finset (Placement ι)} :
    IsFeasiblePacking I S ↔
      (∀ p ∈ S, FitsInContainer I p) ∧
      (S : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q) ∧
      (∀ i : ι, itemCount S i ≤ I.quantity i) := by
  rfl

/-- The empty packing is always feasible. -/
public theorem isFeasiblePacking_empty {ι : Type*} [DecidableEq ι] (I : PackingInstance ι) :
    IsFeasiblePacking I ∅ := by
  refine ⟨by simp, by simp, fun i ↦ by simp⟩

/-- Any subset of a feasible packing is feasible. -/
public theorem isFeasiblePacking_subset {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S T : Finset (Placement ι)} (hT : IsFeasiblePacking I T) (hST : S ⊆ T) :
    IsFeasiblePacking I S := by
  refine ⟨fun p hp ↦ hT.1 p (hST hp), hT.2.1.mono (Finset.coe_subset.mpr hST),
    fun i ↦ (itemCount_mono hST i).trans (hT.2.2 i)⟩

/-- Total value of a packing (`main.tex:58,80`). -/
public def totalValue {ι : Type*} (I : PackingInstance ι) (S : Finset (Placement ι)) : ℤ :=
  ∑ p ∈ S, I.value p.item

/-- Explicit sum formula for `totalValue`. -/
public theorem totalValue_eq_sum {ι : Type*} (I : PackingInstance ι) (S : Finset (Placement ι)) :
    totalValue I S = ∑ p ∈ S, I.value p.item := by
  rfl

/-- Additivity of `totalValue` over pairwise disjoint finsets. -/
public theorem totalValue_biUnion {ι α : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {t : Finset α} {S : α → Finset (Placement ι)}
    (hdisj : (t : Set α).PairwiseDisjoint S) :
    totalValue I (t.biUnion S) = ∑ a ∈ t, totalValue I (S a) := by
  unfold totalValue
  exact Finset.sum_biUnion fun a ha b hb hab ↦ hdisj ha hb hab

/-- Decomposition of `totalValue` upon erasing an element `p ∈ S`. -/
public theorem totalValue_add_erase {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S : Finset (Placement ι)} {p : Placement ι} (hp : p ∈ S) :
    I.value p.item + totalValue I (S.erase p) = totalValue I S := by
  unfold totalValue
  exact Finset.add_sum_erase S (fun q ↦ I.value q.item) hp

/-- Decomposition of `totalValue` into a subset `T ⊆ S` and its complement `S \ T`. -/
public theorem totalValue_sdiff_add {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S T : Finset (Placement ι)} (hTS : T ⊆ S) :
    totalValue I (S \ T) + totalValue I T = totalValue I S := by
  unfold totalValue
  exact Finset.sum_sdiff hTS

@[simp]
public theorem totalValue_empty {ι : Type*} (I : PackingInstance ι) :
    totalValue I ∅ = 0 := by
  simp [totalValue]

/-- Inserting a fresh placement increases `totalValue` by the item's value. -/
public theorem totalValue_insert_of_notMem {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S : Finset (Placement ι)} {p : Placement ι} (hp : p ∉ S) :
    totalValue I (insert p S) = I.value p.item + totalValue I S := by
  simp [totalValue, Finset.sum_insert hp]

/-! ### Foundational Packing Theorems -/

/-- Any indexed family of placements with pairwise non-overlapping open interiors is automatically
injective, so representing a feasible packing as a `Finset (Placement ι)` rather than a multiset
loses no generality. -/
public theorem injective_of_pairwise_nonoverlapping {ι κ : Type*} (I : PackingInstance ι)
    (f : κ → Placement ι)
    (hdisj : ∀ a b : κ, a ≠ b → ¬ ItemsOverlap I (f a) (f b)) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  have hno := hdisj a b hne
  rw [hab] at hno
  exact hno (itemsOverlap_self I (f b))

/-- Only finitely many integer translations place a given item inside a bounded container. -/
public theorem finite_fitsInContainer_shifts {ι : Type*} (I : PackingInstance ι) (i : ι) :
    { t : ℤ × ℤ | FitsInContainer I ⟨i, t⟩ }.Finite := by
  rcases polyClosed_nonempty (I.shape i) with ⟨z₀, hz₀⟩
  rcases (polyClosed_isBounded I.container).subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  have hbd : ∀ t : ℤ × ℤ, FitsInContainer I ⟨i, t⟩ →
      |((t.1 : ℤ) : ℝ)| ≤ R + ‖z₀‖ ∧ |((t.2 : ℤ) : ℝ)| ≤ R + ‖z₀‖ := by
    intro t ht
    have hmem : z₀ + gridVecToComplex t ∈ polyClosed I.container :=
      ht ⟨z₀, hz₀, rfl⟩
    have hnorm : ‖z₀ + gridVecToComplex t‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have ht_norm : ‖gridVecToComplex t‖ ≤ R + ‖z₀‖ := by
      have htri : ‖gridVecToComplex t‖ = ‖(z₀ + gridVecToComplex t) - z₀‖ := by ring_nf
      rw [htri]
      exact (norm_sub_le _ _).trans (by linarith)
    exact ⟨(Complex.abs_re_le_norm _).trans ht_norm, (Complex.abs_im_le_norm _).trans ht_norm⟩
  let M : ℤ := Int.ceil (R + ‖z₀‖)
  have hsub : { t : ℤ × ℤ | FitsInContainer I ⟨i, t⟩ } ⊆
      (Set.Icc (-M) M) ×ˢ (Set.Icc (-M) M) := by
    intro t ht
    obtain ⟨hx, hy⟩ := hbd t ht
    have hM : R + ‖z₀‖ ≤ (M : ℝ) := Int.le_ceil _
    have hx' : |((t.1 : ℤ) : ℝ)| ≤ (M : ℝ) := hx.trans hM
    have hy' : |((t.2 : ℤ) : ℝ)| ≤ (M : ℝ) := hy.trans hM
    rw [abs_le] at hx' hy'
    exact ⟨⟨by exact_mod_cast hx'.1, by exact_mod_cast hx'.2⟩,
      ⟨by exact_mod_cast hy'.1, by exact_mod_cast hy'.2⟩⟩
  exact ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset hsub

/-- When the set of item types is finite, only finitely many placements fit in the container. -/
public theorem finite_fitsInContainer {ι : Type*} [Finite ι] (I : PackingInstance ι) :
    { p : Placement ι | FitsInContainer I p }.Finite := by
  have heq : { p : Placement ι | FitsInContainer I p } =
      ⋃ i : ι, (fun t : ℤ × ℤ ↦ Placement.mk i t) '' { t : ℤ × ℤ | FitsInContainer I ⟨i, t⟩ } := by
    ext ⟨i, t⟩
    simp
  rw [heq]
  exact Set.finite_iUnion fun i ↦ (finite_fitsInContainer_shifts I i).image _

/-- Every finite packing instance has only finitely many feasible packings. -/
public theorem finite_isFeasiblePacking {ι : Type*} [Finite ι] [DecidableEq ι]
    (I : PackingInstance ι) :
    { S : Finset (Placement ι) | IsFeasiblePacking I S }.Finite := by
  have hfin := finite_fitsInContainer I
  let U : Finset (Placement ι) := hfin.toFinset
  have hsub : { S : Finset (Placement ι) | IsFeasiblePacking I S } ⊆ (U.powerset : Set _) := by
    intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    exact hfin.mem_toFinset.mpr (hS.1 p hp)
  exact U.powerset.finite_toSet.subset hsub

/-- Every finite knapsack polygonal packing instance admits an optimal feasible packing maximizing
`totalValue` (`main.tex:58,80`). -/
public theorem exists_optimal_packing {ι : Type*} [Finite ι] [DecidableEq ι]
    (I : PackingInstance ι) :
    ∃ S : Finset (Placement ι), IsFeasiblePacking I S ∧
      ∀ T : Finset (Placement ι), IsFeasiblePacking I T → totalValue I T ≤ totalValue I S := by
  have hfin := finite_isFeasiblePacking I
  let F : Finset (Finset (Placement ι)) := hfin.toFinset
  have hne : F.Nonempty := ⟨∅, hfin.mem_toFinset.mpr (isFeasiblePacking_empty I)⟩
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F (totalValue I) hne
  refine ⟨S, hfin.mem_toFinset.mp hSF, fun T hT ↦ hmax T (hfin.mem_toFinset.mpr hT)⟩

/-- Area conservation upper bound: for any feasible packing, the sum of areas of packed items is at
most the area of the container. -/
public theorem sum_polyArea_le_container_area {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {S : Finset (Placement ι)} (hS : IsFeasiblePacking I S) :
    ∑ p ∈ S, polyArea (I.shape p.item) ≤ polyArea I.container := by
  have hdisj : (S : Set (Placement ι)).PairwiseDisjoint
      (fun p ↦ translatedInterior (I.shape p.item) p.shift) := by
    intro p hp q hq hpq
    exact not_not.mp (hS.2.1 hp hq hpq)
  have hmeas : ∀ p ∈ S, MeasurableSet (translatedInterior (I.shape p.item) p.shift) :=
    fun p _ ↦ (translatedInterior_isOpen _ _).measurableSet
  have hsub : (⋃ p ∈ S, translatedInterior (I.shape p.item) p.shift) ⊆ polyClosed I.container := by
    refine Set.iUnion₂_subset fun p hp ↦ ?_
    exact (fitsInContainer_iff_interior_subset I p).mp (hS.1 p hp)
  have hvol_sum : ∑ p ∈ S, volume (translatedInterior (I.shape p.item) p.shift) ≤
      volume (polyClosed I.container) := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  have hvol_eq : ∑ p ∈ S, volume (polyClosed (I.shape p.item)) ≤
      volume (polyClosed I.container) := by
    refine le_trans (le_of_eq ?_) hvol_sum
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [volume_polyClosed_eq_volume_polyInterior, volume_translatedInterior]
  have hreal := ENNReal.toReal_mono (volume_polyClosed_ne_top I.container) hvol_eq
  rw [ENNReal.toReal_sum (fun p _ ↦ volume_polyClosed_ne_top (I.shape p.item))] at hreal
  simpa [polyArea, Measure.real] using hreal

end Papers.arxiv_2403_20123
