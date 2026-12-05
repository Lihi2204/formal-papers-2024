module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Side

import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Planar Barycentric Coordinates and Conformal Edge Incidence

This module formalizes planar triangle barycentric coordinates, edge segments, attached-triangle
sets $T_{ij}^e$, boundary vs. interior edges $E^b$ and $E \setminus E^b$, and combinatorial edge
double-counting identities for conformal planar triangulations under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Barycentric coordinates**: `triBary`, `triBaryMap`, `mem_closedSimplex_iff_triBary`,
  `mem_openSimplex_iff_triBary`, `exists_perm_of_triVertexSet_eq`,
  `exists_perm_of_mem_triEdgeSet`, `triBary_segment_eq_zero`, `triBary_edge_openSegment_pos`,
  `eq_triEdgeSet_of_openSegment_mem_segment`.
- **Edge incidence & double counting**: `edgeSegment`, `attachedTriangles` ($T_{ij}^e$),
  `boundaryEdges` ($E^b$), `interiorEdges` ($E \setminus E^b$), `triVertexSet_injective`,
  `eq_of_mem_triEdgeSet_twice`, `closedSimplex_inter_eq_segment_of_mem_triEdgeSet`,
  `openSimplex_disjoint_closedSimplex_of_ne`, `third_vertex_sOppSide_of_inter_eq_segment`,
  `affineMap_mul_neg_of_inter_eq_segment`, `affineMap_openSimplex_mul_neg_of_inter_eq_segment`,
  `openSegment_subset_interior_union_of_inter_eq_segment`, `card_attachedTriangles_le_two`,
  `mem_boundaryEdges_iff_card_attachedTriangles`, `mem_interiorEdges_iff_card_attachedTriangles`,
  `three_mul_card_eq_two_mul_interiorEdges_add_boundaryEdges`,
  `three_mul_card_add_boundaryEdges_eq_two_mul_triEdges`.

## Source correspondence

- `ps3_symmetries.tex` (arXiv:2411.05170v1):
  - Section 2.1 (`\label{sec:c1_space}`, lines 95--122): planar conformal triangulations,
    vertices, and boundary vs. interior edges.
  - Section 5.1 (lines 679--689): attached triangles $T_{ij}^e$ (`attachedTriangles`) and edge
    cardinality bounds (`card_attachedTriangles_le_two`,
    `mem_boundaryEdges_iff_card_attachedTriangles`, `mem_interiorEdges_iff_card_attachedTriangles`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

/-! ### 1. Planar Barycentric Coordinates and Conformal Edge Incidence -/

section PlanarBarycentric

/-- Barycentric coordinates of `x : EuclideanSpace ℝ (Fin 2)` in planar affine triangle `T`. -/
noncomputable def triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  Affine.Simplex.coordBarycentric (T.coordHomeomorph.symm x)

/-- Definitional unfolding of `triBary`. -/
theorem triBary_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    triBary T x = Affine.Simplex.coordBarycentric (T.coordHomeomorph.symm x) := rfl

/-- The barycentric coordinates `triBary T x` sum to `1`. -/
@[simp, grind =]
theorem sum_triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ∑ m : Fin 3, triBary T x m = 1 :=
  Affine.Simplex.sum_coordBarycentric _

/-- A point `x` equals the linear combination of `T.points` weighted by `triBary T x`. -/
@[simp]
theorem sum_triBary_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ∑ m : Fin 3, triBary T x m • T.points m = x := by
  rw [triBary_def, ← T.coordMap_eq_sum_coordBarycentric, ← Affine.Simplex.coordHomeomorph_apply]
  exact T.coordHomeomorph.apply_symm_apply x

/-- `triBary T` maps affine combinations of `T.points` with weight sum `1` back to weights. -/
theorem triBary_sum_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {w : Fin 3 → ℝ}
    (hw : ∑ m, w m = 1) : triBary T (∑ m, w m • T.points m) = w :=
  T.barycentric_coords_injective (sum_triBary T _) hw (sum_triBary_smul T _)

/-- Evaluating `triBary T` at vertex `T.points i` gives the Kronecker delta at `i`. -/
@[simp, grind =]
theorem triBary_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    triBary T (T.points i) j = if i = j then 1 else 0 := by
  have hw : ∑ m : Fin 3, (if i = m then (1 : ℝ) else 0) = 1 := by simp
  have hx : ∑ m : Fin 3, (if i = m then (1 : ℝ) else 0) • T.points m = T.points i := by simp
  have := congrFun (triBary_sum_smul T hw) j
  rwa [hx] at this

/-- Each coordinate `triBary T · m` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : Fin 3) :
    Continuous (fun x ↦ triBary T x m) := by
  simp only [triBary_def]
  cases m using Fin.cases with
  | zero =>
    simp only [Affine.Simplex.coordBarycentric_zero, Fin.sum_univ_two]
    exact continuous_const.sub
      (((PiLp.continuous_apply 2 _ 0).comp T.coordHomeomorph.symm.continuous).add
        ((PiLp.continuous_apply 2 _ 1).comp T.coordHomeomorph.symm.continuous))
  | succ i =>
    simp only [Affine.Simplex.coordBarycentric_succ]
    exact (PiLp.continuous_apply 2 _ i).comp T.coordHomeomorph.symm.continuous

private lemma coordHomeomorph_symm_vadd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    T.coordHomeomorph.symm (v + x) = T.coordHomeomorph.symm x + T.coordLinearEquiv.symm v := by
  apply T.coordHomeomorph.injective
  have h0 : T.points 0 + T.coordLinear (T.coordHomeomorph.symm x) = x := by
    rw [← T.coordMap_eq_add_coordLinear, ← Affine.Simplex.coordHomeomorph_apply]
    exact T.coordHomeomorph.apply_symm_apply x
  have hlin : T.coordLinear (T.coordLinearEquiv.symm v) = v :=
    T.coordLinearEquiv.apply_symm_apply v
  rw [T.coordHomeomorph.apply_symm_apply]
  simp only [Affine.Simplex.coordHomeomorph_apply, T.coordMap_eq_add_coordLinear, map_add, hlin]
  rw [← add_assoc, h0, add_comm]

/-- The `m`-th barycentric coordinate functional `triBary T · m` packaged as an affine map. -/
noncomputable def triBaryMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := triBary T x m
  linear :=
    { toFun v := m.cases (-∑ i : Fin 2, (T.coordLinearEquiv.symm v) i)
        (fun i ↦ (T.coordLinearEquiv.symm v) i)
      map_add' u v := by
        cases m using Fin.cases with
        | zero => simp [Finset.sum_add_distrib]; ring
        | succ i => simp
      map_smul' r u := by
        cases m using Fin.cases with
        | zero => simp [← Finset.mul_sum]; ring
        | succ i => simp }
  map_vadd' x v := by
    change triBary T (v + x) m = _
    rw [triBary_def, coordHomeomorph_symm_vadd]
    cases m using Fin.cases with
    | zero =>
      simp only [Affine.Simplex.coordBarycentric_zero, PiLp.add_apply, Finset.sum_add_distrib,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero, triBary_def, vadd_eq_add]; ring
    | succ i =>
      simp only [Affine.Simplex.coordBarycentric_succ, PiLp.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.cases_succ, triBary_def, vadd_eq_add]; ring

@[simp, grind =]
theorem triBaryMap_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : triBaryMap T m x = triBary T x m := rfl

/-- Evaluation of any affine map `ℓ` at `x` as a `triBary`-weighted sum of its vertex values. -/
theorem affineMap_eq_sum_triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℓ x = ∑ m : Fin 3, triBary T x m * ℓ (T.points m) := by
  have h1 : x = Finset.univ.affineCombination ℝ T.points (triBary T x) := by
    rw [T.affineCombination_univ_eq_sum_smul (sum_triBary T x), sum_triBary_smul]
  conv_lhs => rw [h1, Finset.map_affineCombination _ _ _ (sum_triBary T x)]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_triBary T x)]
  simp [smul_eq_mul]

/-- A point lies in `T.closedSimplex` iff all three `triBary T x m` are nonnegative. -/
theorem mem_closedSimplex_iff_triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ T.closedSimplex ↔ ∀ m : Fin 3, 0 ≤ triBary T x m := by
  rw [T.mem_closedSimplex_iff]
  refine ⟨fun ⟨α, hα0, hα1, hαx⟩ m ↦ ?_,
    fun h0 ↦ ⟨triBary T x, h0, sum_triBary T x, sum_triBary_smul T x⟩⟩
  exact T.barycentric_coords_injective (sum_triBary T x) hα1
    ((sum_triBary_smul T x).trans hαx.symm) ▸ hα0 m

/-- A point lies in `T.openSimplex` iff all three `triBary T x m` are strictly positive. -/
theorem mem_openSimplex_iff_triBary (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ T.openSimplex ↔ ∀ m : Fin 3, 0 < triBary T x m := by
  rw [T.mem_openSimplex_iff]
  refine ⟨fun ⟨α, hα0, hαsum, hαx⟩ m ↦ ?_,
    fun hpos ↦ ⟨T.coordHomeomorph.symm x, fun i ↦ ?_, ?_, ?_⟩⟩
  · have hsymm : T.coordHomeomorph.symm x = α :=
      T.coordHomeomorph.injective (by simpa using hαx.symm)
    rw [triBary_def, hsymm]
    cases m using Fin.cases with
    | zero => simpa [Affine.Simplex.coordBarycentric_zero] using sub_pos.mpr hαsum
    | succ i => simpa [Affine.Simplex.coordBarycentric_succ] using hα0 i
  · simpa [triBary_def] using hpos i.succ
  · have h0 : 0 < 1 - ∑ i : Fin 2, (T.coordHomeomorph.symm x) i := by
      simpa [triBary_def] using hpos 0
    linarith
  · rw [← Affine.Simplex.coordHomeomorph_apply]; exact T.coordHomeomorph.apply_symm_apply x

/-- Extracting three distinct vertex indices for `SimplexSpline.triVertexSet T = {u, v, w}`. -/
theorem exists_perm_of_triVertexSet_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u v w : EuclideanSpace ℝ (Fin 2)} (h : SimplexSpline.triVertexSet T = {u, v, w}) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      T.points i = u ∧ T.points j = v ∧ T.points k = w := by
  obtain ⟨i, hi⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp
    (by rw [h]; simp : u ∈ SimplexSpline.triVertexSet T)
  obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp
    (by rw [h]; simp : v ∈ SimplexSpline.triVertexSet T)
  obtain ⟨k, hk⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp
    (by rw [h]; simp : w ∈ SimplexSpline.triVertexSet T)
  have hcard : ({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 :=
    h ▸ SimplexSpline.card_triVertexSet_eq_three T
  have ne_of : ∀ {a b c : EuclideanSpace ℝ (Fin 2)},
      ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 → a ≠ b := by
    rintro a b c hc rfl
    have hle : ({a, a, c} : Finset _).card ≤ 2 :=
      (Finset.card_le_card (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)).trans
          Finset.card_le_two
    omega
  refine ⟨i, j, k, fun hij ↦ ne_of hcard (hi.symm.trans (hij ▸ hj)),
    fun hik ↦ ne_of (by rwa [Finset.pair_comm v w] at hcard) (hi.symm.trans (hik ▸ hk)),
    fun hjk ↦ ne_of (by rw [Finset.insert_comm u v, Finset.pair_comm u w] at hcard; exact hcard)
      (hj.symm.trans (hjk ▸ hk)), hi, hj, hk⟩

/-- Extracting three distinct vertex indices for an edge `s(u, v) ∈ SimplexSpline.triEdgeSet T`. -/
theorem exists_perm_of_mem_triEdgeSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u v : EuclideanSpace ℝ (Fin 2)} (h : s(u, v) ∈ SimplexSpline.triEdgeSet T) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T.points i = u ∧ T.points j = v := by
  obtain ⟨i, hi⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists T).mp h
  rw [Sym2.eq_iff] at hi
  have hne : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by fin_cases i <;> decide
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨i, i + 1, i + 2, hne.1, hne.2.1, hne.2.2, h1, h2⟩
  · exact ⟨i + 1, i, i + 2, hne.1.symm, hne.2.2, hne.2.1, h2, h1⟩

private lemma triBary_line_eval (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a b : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) (hsum : α + β = 1) (m : Fin 3) :
    triBary T (α • a + β • b) m = α * triBary T a m + β * triBary T b m := by
  have hcomb : α • a + β • b = Finset.univ.affineCombination ℝ ![a, b] ![α, β] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two, hsum])]
    simp [Fin.sum_univ_two]
  rw [← triBaryMap_apply, hcomb,
    Finset.map_affineCombination _ _ _ (by simp [Fin.sum_univ_two, hsum]),
    Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two, hsum])]
  simp [Fin.sum_univ_two, smul_eq_mul]

/-- If an affine barycentric coordinate vanishes at both endpoints of a segment, it vanishes
along the whole segment. -/
theorem triBary_segment_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b x : EuclideanSpace ℝ (Fin 2)} {m : Fin 3} (ha : triBary T a m = 0)
    (hb : triBary T b m = 0) (hx : x ∈ segment ℝ a b) : triBary T x m = 0 := by
  obtain ⟨α, β, _, _, hsum, rfl⟩ := hx
  rw [triBary_line_eval T a b α β hsum m, ha, hb]; ring

/-- Points in the open edge segment `(T.points i, T.points j)` have strictly positive `i`-th
and `j`-th barycentric coordinates. -/
theorem triBary_edge_openSegment_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ (T.points i) (T.points j)) :
    0 < triBary T x i ∧ 0 < triBary T x j := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := hx
  rw [triBary_line_eval T _ _ α β hsum i, triBary_line_eval T _ _ α β hsum j,
    triBary_points, triBary_points, triBary_points, triBary_points]
  simp [hij, hij.symm, hα, hβ]

/-- If a point on the open segment of edge `s(u, v)` of `T` lies in the closed segment of edge
`s(a, b)` of `T`, the two edges coincide. -/
theorem eq_triEdgeSet_of_openSegment_mem_segment
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {u v a b : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ SimplexSpline.triEdgeSet T) (hab : s(a, b) ∈ SimplexSpline.triEdgeSet T)
    {m : EuclideanSpace ℝ (Fin 2)} (hm_open : m ∈ openSegment ℝ u v)
    (hm_seg : m ∈ segment ℝ a b) : s(u, v) = s(a, b) := by
  by_contra hne
  obtain ⟨iu, ju, ku, hiuju, hiuku, hjuku, hu, hv⟩ := exists_perm_of_mem_triEdgeSet T huv
  obtain ⟨ia, ja, ka, hiaja, hiaka, hjaka, ha, hb⟩ := exists_perm_of_mem_triEdgeSet T hab
  have hpos := triBary_edge_openSegment_pos T hiuju (hu ▸ hv ▸ hm_open)
  have hka0 : triBary T m ka = 0 := by
    refine triBary_segment_eq_zero T ?_ ?_ hm_seg
    · rw [← ha, triBary_points]; simp [hiaka]
    · rw [← hb, triBary_points]; simp [hjaka]
  have hne_iu : ka ≠ iu := fun h ↦ by rw [h] at hka0; linarith [hpos.1]
  have hne_ju : ka ≠ ju := fun h ↦ by rw [h] at hka0; linarith [hpos.2]
  have hpair : ({iu, ju} : Finset (Fin 3)) = {ia, ja} := by
    revert hne_iu hne_ju hiuju hiuku hjuku hiaja hiaka hjaka
    fin_cases iu <;> fin_cases ju <;> fin_cases ku <;> fin_cases ia <;> fin_cases ja <;>
      fin_cases ka <;> decide
  apply hne
  rw [← hu, ← hv, ← ha, ← hb, Sym2.eq_iff]
  have h1 : iu = ia ∨ iu = ja := by
    have hm : iu ∈ ({ia, ja} : Finset (Fin 3)) := hpair ▸ Finset.mem_insert_self iu {ju}
    simpa using hm
  have h2 : ju = ia ∨ ju = ja := by
    have hm : ju ∈ ({ia, ja} : Finset (Fin 3)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self ju)
    simpa using hm
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2.symm hiuju
  · exact Or.inl ⟨rfl, congrArg T.points h2⟩
  · exact Or.inr ⟨rfl, congrArg T.points h2⟩
  · exact absurd h2.symm hiuju

private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [hk, Finset.sum_singleton, add_assoc]

private lemma fin3_mem_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

end PlanarBarycentric

section EdgeIncidence

variable {ι : Type*}

/-- The closed line segment in $\mathbb{R}^2$ associated with an unordered edge `e : Sym2`. -/
def edgeSegment (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {x | x ∈ e}

/-- Definitional unfolding of `edgeSegment`. -/
theorem edgeSegment_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeSegment e = convexHull ℝ {x | x ∈ e} := rfl

/-- The edge segment of `s(u, v)` is `segment ℝ u v`. -/
@[simp, grind =]
theorem edgeSegment_mk (u v : EuclideanSpace ℝ (Fin 2)) :
    edgeSegment s(u, v) = segment ℝ u v := by
  rw [edgeSegment_def, show {x : EuclideanSpace ℝ (Fin 2) | x ∈ s(u, v)} = {u, v} from
    Set.ext fun _ ↦ Sym2.mem_iff, convexHull_pair]

/-- Every edge segment is compact in $\mathbb{R}^2$. -/
theorem isCompact_edgeSegment (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    IsCompact (edgeSegment e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSegment_mk, ← convexHull_pair]; exact (Set.toFinite {u, v}).isCompact_convexHull ℝ

/-- Every edge segment is closed in $\mathbb{R}^2$. -/
theorem isClosed_edgeSegment (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : IsClosed (edgeSegment e) :=
  (isCompact_edgeSegment e).isClosed

/-- Every edge segment is nonempty. -/
theorem edgeSegment_nonempty (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    (edgeSegment e).Nonempty := by
  induction e using Sym2.ind with
  | _ u v => rw [edgeSegment_mk]; exact ⟨u, left_mem_segment ℝ u v⟩

/-- The finite set $T_{ij}^e$ of triangles in `F` attached to an unordered edge `e`. -/
noncomputable def attachedTriangles [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Finset ι := by
  classical exact Finset.univ.filter (fun t ↦ e ∈ SimplexSpline.triEdgeSet (F t))

@[simp, grind =]
theorem mem_attachedTriangles_iff [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} {t : ι} :
    t ∈ attachedTriangles F e ↔ e ∈ SimplexSpline.triEdgeSet (F t) := by
  classical simp [attachedTriangles]

/-- The finite set $E^b$ of boundary edges of `F`. -/
noncomputable def boundaryEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (SimplexSpline.triEdges F).filter
    fun e ↦ edgeSegment e ⊆ frontier (SimplexSpline.triDomain F)

@[simp, grind =]
theorem mem_boundaryEdges_iff [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ boundaryEdges F ↔
      e ∈ SimplexSpline.triEdges F ∧ edgeSegment e ⊆ frontier (SimplexSpline.triDomain F) := by
  classical simp [boundaryEdges]

/-- The finite set $E \setminus E^b$ of interior edges of `F`. -/
noncomputable def interiorEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical exact SimplexSpline.triEdges F \ boundaryEdges F

@[simp, grind =]
theorem mem_interiorEdges_iff [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ interiorEdges F ↔ e ∈ SimplexSpline.triEdges F ∧ e ∉ boundaryEdges F := by
  classical simp [interiorEdges]

/-- Every boundary edge belongs to `SimplexSpline.triEdges F`. -/
theorem boundaryEdges_subset_triEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    boundaryEdges F ⊆ SimplexSpline.triEdges F := fun _ he ↦ (mem_boundaryEdges_iff.mp he).1

/-- Every interior edge belongs to `SimplexSpline.triEdges F`. -/
theorem interiorEdges_subset_triEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    interiorEdges F ⊆ SimplexSpline.triEdges F := fun _ he ↦ (mem_interiorEdges_iff.mp he).1

/-- `interiorEdges F` and `boundaryEdges F` are disjoint. -/
theorem disjoint_interiorEdges_boundaryEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (interiorEdges F) (boundaryEdges F) :=
  Finset.disjoint_left.mpr fun _ hi hb ↦ (mem_interiorEdges_iff.mp hi).2 hb

/-- `interiorEdges F` and `boundaryEdges F` partition `SimplexSpline.triEdges F`. -/
theorem interiorEdges_union_boundaryEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    interiorEdges F ∪ boundaryEdges F = SimplexSpline.triEdges F := by
  ext e; simp only [Finset.mem_union, mem_interiorEdges_iff]
  refine ⟨fun h ↦ h.elim And.left (fun hb ↦ (mem_boundaryEdges_iff.mp hb).1), fun he ↦ ?_⟩
  by_cases hb : e ∈ boundaryEdges F
  · exact Or.inr hb
  · exact Or.inl ⟨he, hb⟩

/-- Cardinality partition `|E \ E^b| + |E^b| = |E|`. -/
theorem card_interiorEdges_add_card_boundaryEdges [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interiorEdges F).card + (boundaryEdges F).card = (SimplexSpline.triEdges F).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_interiorEdges_boundaryEdges F),
    interiorEdges_union_boundaryEdges]

private lemma not_closedSimplex_subset_of_ne
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    ¬((F t₁).closedSimplex ⊆ (F t₂).closedSimplex) := fun hsub ↦
  Set.disjoint_left.mp (SimplexSpline.openSimplex_disjoint_of_ne hF hne)
    (F t₁).centroid_mem_openSimplex
    ((F t₂).openSimplex_def ▸ interior_mono hsub ((F t₁).openSimplex_def ▸
      (F t₁).centroid_mem_openSimplex))

/-- In a conformal triangulation, distinct triangle indices have distinct vertex sets. -/
theorem triVertexSet_injective {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    SimplexSpline.triVertexSet (F t₁) ≠ SimplexSpline.triVertexSet (F t₂) := fun heq ↦
  not_closedSimplex_subset_of_ne hF hne <| by
    rw [(F t₁).closedSimplex_def]
    refine convexHull_min ?_ (F t₂).convex_closedSimplex
    rintro x ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t₂)).mp
      (heq ▸ SimplexSpline.point_mem_triVertexSet (F t₁) i)
    exact hj ▸ (F t₂).point_mem_closedSimplex j

/-- In a conformal triangulation, distinct triangle indices have distinct edge sets. -/
theorem triEdgeSet_injective {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    SimplexSpline.triEdgeSet (F t₁) ≠ SimplexSpline.triEdgeSet (F t₂) := fun heq ↦
  triVertexSet_injective hF hne <| by
    ext v; simp only [SimplexSpline.mem_triVertexSet_iff_exists]
    constructor <;> rintro ⟨i, rfl⟩
    · exact (SimplexSpline.mem_triVertexSet_iff_exists (F t₂)).mp
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₂)
          (heq ▸ SimplexSpline.edge_mem_triEdgeSet (F t₁) i)).1
    · exact (SimplexSpline.mem_triVertexSet_iff_exists (F t₁)).mp
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₁)
          (heq.symm ▸ SimplexSpline.edge_mem_triEdgeSet (F t₂) i)).1

/-- In a conformal triangulation, two distinct triangles share at most one edge. -/
theorem eq_of_mem_triEdgeSet_twice {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h11 : e₁ ∈ SimplexSpline.triEdgeSet (F t₁)) (h12 : e₁ ∈ SimplexSpline.triEdgeSet (F t₂))
    (h21 : e₂ ∈ SimplexSpline.triEdgeSet (F t₁)) (h22 : e₂ ∈ SimplexSpline.triEdgeSet (F t₂)) :
    e₁ = e₂ := by
  by_contra hne_e
  obtain ⟨i₁, hi₁⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists (F t₁)).mp h11
  obtain ⟨i₂, hi₂⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists (F t₁)).mp h21
  have hij : i₁ ≠ i₂ := fun h ↦ hne_e (hi₁.symm.trans (h ▸ hi₂))
  have hpt : ∀ e ∈ SimplexSpline.triEdgeSet (F t₂), ∀ p ∈ e, p ∈ (F t₂).closedSimplex := by
    intro e he p hp; induction e using Sym2.ind with
    | _ u v =>
      have huv := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₂) he).2.2.2
      rcases Sym2.mem_iff.mp hp with rfl | rfl
      exacts [huv (left_mem_segment ℝ _ _), huv (right_mem_segment ℝ _ _)]
  refine not_closedSimplex_subset_of_ne hF hne ?_
  rw [(F t₁).closedSimplex_def]
  refine convexHull_min ?_ (F t₂).convex_closedSimplex
  rintro _ ⟨m, rfl⟩
  have hm : m = i₁ ∨ m = i₁ + 1 ∨ m = i₂ ∨ m = i₂ + 1 := by
    revert hij; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases m <;> decide
  rcases hm with rfl | rfl | rfl | rfl
  · exact hpt e₁ h12 _ (hi₁ ▸ Sym2.mem_mk_left _ _)
  · exact hpt e₁ h12 _ (hi₁ ▸ Sym2.mem_mk_right _ _)
  · exact hpt e₂ h22 _ (hi₂ ▸ Sym2.mem_mk_left _ _)
  · exact hpt e₂ h22 _ (hi₂ ▸ Sym2.mem_mk_right _ _)

/-- If two distinct triangles share an edge `s(u, v)`, their closed simplices intersect
precisely in `segment ℝ u v`. -/
theorem closedSimplex_inter_eq_segment_of_mem_triEdgeSet
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁))
    (h₂ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂)) :
    (F t₁).closedSimplex ∩ (F t₂).closedSimplex = segment ℝ u v := by
  have huv := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₁) h₁
  have huv₂ := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₂) h₂
  have hmid : midpoint ℝ u v ∈ (F t₁).closedSimplex ∩ (F t₂).closedSimplex :=
    ⟨huv.2.2.2 (midpoint_mem_segment u v), huv₂.2.2.2 (midpoint_mem_segment u v)⟩
  rcases hF t₁ t₂ hne with hemp | ⟨w, -, -, hw⟩ | ⟨a, b, ha₁, ha₂, hab⟩
  · rw [hemp] at hmid; exact hmid.elim
  · exfalso
    have h1 : u ∈ ({w} : Set _) := hw ▸ ⟨huv.2.2.2 (left_mem_segment ℝ u v),
      huv₂.2.2.2 (left_mem_segment ℝ u v)⟩
    have h2 : v ∈ ({w} : Set _) := hw ▸ ⟨huv.2.2.2 (right_mem_segment ℝ u v),
      huv₂.2.2.2 (right_mem_segment ℝ u v)⟩
    exact huv.2.2.1 (Set.mem_singleton_iff.mp h1 |>.trans (Set.mem_singleton_iff.mp h2).symm)
  · rcases Sym2.eq_iff.mp (eq_of_mem_triEdgeSet_twice hF hne h₁ h₂ ha₁ ha₂) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · rwa [segment_symm]

/-- Edge-segment form of `closedSimplex_inter_eq_segment_of_mem_triEdgeSet`. -/
theorem closedSimplex_inter_eq_edgeSegment_of_mem_triEdgeSet
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h₁ : e ∈ SimplexSpline.triEdgeSet (F t₁)) (h₂ : e ∈ SimplexSpline.triEdgeSet (F t₂)) :
    (F t₁).closedSimplex ∩ (F t₂).closedSimplex = edgeSegment e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSegment_mk]; exact closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF hne h₁ h₂

/-- Distinct triangles in a conformal triangulation have disjoint `openSimplex` and
`closedSimplex`. -/
theorem openSimplex_disjoint_closedSimplex_of_ne
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    Disjoint (F t₁).openSimplex (F t₂).closedSimplex :=
  Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hx : x ∈ (F t₁).closedSimplex ∩ (F t₂).closedSimplex :=
      ⟨(F t₁).openSimplex_subset_closedSimplex hx1, hx2⟩
    rcases hF t₁ t₂ hne with hemp | ⟨v, hv1, -, hv⟩ | ⟨u, v, huv1, -, huv⟩
    · rw [hemp] at hx; exact hx
    · obtain ⟨i, hi⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t₁)).mp hv1
      exact SimplexSpline.point_notMem_openSimplex (F t₁) i
        ((hi.trans (Set.mem_singleton_iff.mp (hv ▸ hx)).symm) ▸ hx1)
    · exact Set.disjoint_left.mp
        (SimplexSpline.disjoint_openSimplex_segment_of_mem_triEdgeSet (F t₁) huv1) hx1 (huv ▸ hx)

private lemma third_bary_neg_of_inter_eq_segment
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin 3} (hi₁j₁ : i₁ ≠ j₁) (hi₁k₁ : i₁ ≠ k₁) (hj₁k₁ : j₁ ≠ k₁)
    (hi₂j₂ : i₂ ≠ j₂) (hi₂k₂ : i₂ ≠ k₂) (hj₂k₂ : j₂ ≠ k₂)
    (hu₁ : T₁.points i₁ = u) (hv₁ : T₁.points j₁ = v)
    (hu₂ : T₂.points i₂ = u) (hv₂ : T₂.points j₂ = v) :
    triBary T₁ (T₂.points k₂) k₁ < 0 := by
  by_contra hc; push Not at hc
  have hsum_eq : ∀ p, triBary T₁ p i₁ + triBary T₁ p j₁ + triBary T₁ p k₁ = 1 := fun p ↦ by
    rw [← sum_fin3_perm _ hi₁j₁ hi₁k₁ hj₁k₁]; exact sum_triBary T₁ p
  have hpt_eq : ∀ p, triBary T₁ p i₁ • u + triBary T₁ p j₁ • v +
      triBary T₁ p k₁ • T₁.points k₁ = p := fun p ↦ by
    rw [← hu₁, ← hv₁, ← sum_fin3_perm (fun m ↦ triBary T₁ p m • T₁.points m) hi₁j₁ hi₁k₁ hj₁k₁]
    exact sum_triBary_smul T₁ p
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · have hpt : T₂.points k₂ =
        triBary T₁ (T₂.points k₂) i₁ • u + triBary T₁ (T₂.points k₂) j₁ • v := by
      have := hpt_eq (T₂.points k₂); rw [← hc0, zero_smul, add_zero] at this; exact this.symm
    let β : Fin 3 → ℝ := fun m ↦
      if m = i₂ then triBary T₁ (T₂.points k₂) i₁
      else if m = j₂ then triBary T₁ (T₂.points k₂) j₁ else 0
    have hβ1 : ∑ m : Fin 3, β m = 1 := by
      rw [sum_fin3_perm _ hi₂j₂ hi₂k₂ hj₂k₂]
      simp only [β, ↓reduceIte, hi₂j₂.symm, hi₂k₂.symm, hj₂k₂.symm, add_zero]
      linarith [hsum_eq (T₂.points k₂)]
    have hβx : ∑ m : Fin 3, β m • T₂.points m = T₂.points k₂ := by
      rw [sum_fin3_perm _ hi₂j₂ hi₂k₂ hj₂k₂]
      simp only [β, ↓reduceIte, hi₂j₂.symm, hi₂k₂.symm, hj₂k₂.symm, zero_smul, add_zero, hu₂, hv₂]
      exact hpt.symm
    have hpi : ∑ m : Fin 3, (if m = k₂ then (1 : ℝ) else 0) = 1 := by simp
    have hpx : ∑ m : Fin 3, (if m = k₂ then (1 : ℝ) else 0) • T₂.points m = T₂.points k₂ := by simp
    have heq := congrFun (T₂.barycentric_coords_injective hβ1 hpi (hβx.trans hpx.symm)) k₂
    simp [β, hi₂k₂.symm, hj₂k₂.symm] at heq
  · let a := triBary T₁ (T₂.points k₂) i₁
    let b := triBary T₁ (T₂.points k₂) j₁
    let c := triBary T₁ (T₂.points k₂) k₁
    let M : ℝ := max (|a - 1 / 2| + 1) (|b - 1 / 2| + 1)
    let ε : ℝ := 1 / (4 * M)
    have hM : 1 ≤ M := le_trans (by linarith [abs_nonneg (a - 1 / 2)]) (le_max_left _ _)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hε_pos : ∀ z : ℝ, |z - 1 / 2| ≤ M → 0 < 1 / 2 + ε * (z - 1 / 2) := fun z hz ↦ by
      have habs : ε * |z - 1 / 2| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hz hε0.le).trans_eq
        (by dsimp [ε]; field_simp [show M ≠ 0 by linarith])
      nlinarith [neg_le_abs (z - 1 / 2), abs_nonneg (z - 1 / 2)]
    have hεa : 0 < 1 / 2 + ε * (a - 1 / 2) :=
      hε_pos a (by linarith [le_max_left (|a - 1 / 2| + 1) (|b - 1 / 2| + 1)])
    have hεb : 0 < 1 / 2 + ε * (b - 1 / 2) :=
      hε_pos b (by linarith [le_max_right (|a - 1 / 2| + 1) (|b - 1 / 2| + 1)])
    let q : EuclideanSpace ℝ (Fin 2) := ((1 - ε) / 2) • u + ((1 - ε) / 2) • v + ε • T₂.points k₂
    have hq2 : q ∈ T₂.openSimplex := by
      rw [mem_openSimplex_iff_triBary]
      let w : Fin 3 → ℝ := fun m ↦ if m = i₂ then (1 - ε) / 2 else if m = j₂ then (1 - ε) / 2 else ε
      have hw1 : ∑ m : Fin 3, w m = 1 := by
        rw [sum_fin3_perm _ hi₂j₂ hi₂k₂ hj₂k₂]
        simp only [w, ↓reduceIte, hi₂j₂.symm, hi₂k₂.symm, hj₂k₂.symm]; ring
      have hwx : ∑ m : Fin 3, w m • T₂.points m = q := by
        rw [sum_fin3_perm _ hi₂j₂ hi₂k₂ hj₂k₂]
        simp only [w, ↓reduceIte, hi₂j₂.symm, hi₂k₂.symm, hj₂k₂.symm, hu₂, hv₂, q]
      have htb := triBary_sum_smul T₂ hw1; rw [hwx] at htb
      intro m; rw [htb]; dsimp only [w]; split_ifs <;> linarith
    have hq1 : q ∈ T₁.openSimplex := by
      rw [mem_openSimplex_iff_triBary]
      have hbary : ∀ m : Fin 3, triBary T₁ q m =
          ((1 - ε) / 2) * triBary T₁ u m + ((1 - ε) / 2) * triBary T₁ v m +
            ε * triBary T₁ (T₂.points k₂) m := fun m ↦ by
        have hq' : q = Finset.univ.affineCombination ℝ ![u, v, T₂.points k₂]
            ![(1 - ε) / 2, (1 - ε) / 2, ε] := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three])]
          simp [Fin.sum_univ_three, q]
        have hℓ := congrArg (triBaryMap T₁ m) hq'
        rw [Finset.map_affineCombination _ _ _ (by simp [Fin.sum_univ_three]),
          Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three])] at hℓ
        simpa [Fin.sum_univ_three, smul_eq_mul] using hℓ
      intro m; rw [hbary m, ← hu₁, ← hv₁, triBary_points, triBary_points]
      rcases fin3_mem_perm hi₁j₁ hi₁k₁ hj₁k₁ m with rfl | rfl | rfl
      · simp only [↓reduceIte, hi₁j₁.symm, mul_one, mul_zero, add_zero]
        change 0 < (1 - ε) / 2 + ε * a; linarith
      · simp only [hi₁j₁, ↓reduceIte, mul_zero, mul_one, zero_add]
        change 0 < (1 - ε) / 2 + ε * b; linarith
      · simp only [hi₁k₁, hj₁k₁, ↓reduceIte, mul_zero, add_zero, zero_add]
        exact mul_pos hε0 hcpos
    exact Set.disjoint_left.mp (SimplexSpline.disjoint_openSimplex_segment_of_mem_triEdgeSet T₁ h₁)
      hq1 (hinter ▸ ⟨T₁.openSimplex_subset_closedSimplex hq1,
        T₂.openSimplex_subset_closedSimplex hq2⟩)

/-- If two triangles `T₁, T₂` intersect along a shared edge `s(u, v)`, their third vertices
lie on strictly opposite sides of `line[ℝ, u, v]`. -/
theorem third_vertex_sOppSide_of_inter_eq_segment
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (hV₁ : SimplexSpline.triVertexSet T₁ = {u, v, w₁})
    (hV₂ : SimplexSpline.triVertexSet T₂ = {u, v, w₂}) :
    line[ℝ, u, v].SOppSide w₁ w₂ := by
  obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁, hw₁⟩ := exists_perm_of_triVertexSet_eq T₁ hV₁
  obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂, hw₂⟩ := exists_perm_of_triVertexSet_eq T₂ hV₂
  have hc : triBary T₁ w₂ k₁ < 0 := hw₂ ▸ third_bary_neg_of_inter_eq_segment hinter h₁
    hij₁ hik₁ hjk₁ hij₂ hik₂ hjk₂ hu₁ hv₁ hu₂ hv₂
  let a := triBary T₁ w₂ i₁; let b := triBary T₁ w₂ j₁; let c := triBary T₁ w₂ k₁
  have habc : a + b + c = 1 := by rw [← sum_fin3_perm _ hij₁ hik₁ hjk₁]; exact sum_triBary T₁ w₂
  have hw₂_eq : w₂ = a • u + b • v + c • w₁ := by
    rw [← hu₁, ← hv₁, ← hw₁, ← sum_fin3_perm (fun m ↦ triBary T₁ w₂ m • T₁.points m)
      hij₁ hik₁ hjk₁]
    exact (sum_triBary_smul T₁ w₂).symm
  let p : EuclideanSpace ℝ (Fin 2) := (a / (1 - c)) • u + (b / (1 - c)) • v
  have h1c : 0 < 1 - c := by linarith
  have hp_eq : a • u + b • v = (1 - c) • p := by
    dsimp [p]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1c.ne',
      mul_div_cancel₀ _ h1c.ne']
  have hp_mem : p ∈ line[ℝ, u, v] := by
    have hsum : a / (1 - c) + b / (1 - c) = 1 := by
      have : a + b = 1 - c := by linarith
      field_simp [h1c.ne']; linarith
    have hp_aff : p = Finset.univ.affineCombination ℝ ![u, v] ![a / (1 - c), b / (1 - c)] := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two, hsum])]
      simp [Fin.sum_univ_two, p]
    rw [hp_aff]
    exact affineSpan_mono ℝ (by rintro _ ⟨r, rfl⟩; fin_cases r <;> simp)
      (affineCombination_mem_affineSpan (by simp [Fin.sum_univ_two, hsum]) _)
  have hvan : ∀ x ∈ line[ℝ, u, v], triBary T₁ x k₁ = 0 := fun x hx ↦ by
    have hpre : line[ℝ, u, v] ≤ (AffineSubspace.mk' (0 : ℝ) ⊥).comap (triBaryMap T₁ k₁) := by
      rw [affineSpan_le]; rintro y (rfl | rfl) <;> simp [← hu₁, ← hv₁, hik₁, hjk₁]
    simpa [AffineSubspace.mem_comap] using hpre hx
  refine AffineSubspace.sOppSide_of_vsub_eq_smul (m := w₁ - w₂) (c₁ := 1 / (1 - c))
    (c₂ := c / (1 - c)) hp_mem hp_mem ?_ ?_
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hc.le h1c.le))
    (fun hm ↦ by have h0 := hvan w₁ hm; rw [← hw₁, triBary_points] at h0; simp at h0)
    (fun hm ↦ hc.ne (hvan w₂ hm))
  · rw [vsub_eq_sub, ← show (1 - c) • (w₁ - p) = w₁ - w₂ by rw [smul_sub, ← hp_eq, hw₂_eq]; module,
      smul_smul, one_div, inv_mul_cancel₀ h1c.ne', one_smul]
  · exact smul_right_injective _ h1c.ne' <| by
      dsimp only
      rw [vsub_eq_sub, smul_smul, mul_div_cancel₀ _ h1c.ne', smul_sub, ← hp_eq, hw₂_eq]; module

/-- If two triangles `T₁, T₂` intersect along `s(u, v)`, any nonzero affine map vanishing on `u`
and `v` takes strictly opposite signs on their third vertices. -/
theorem affineMap_mul_neg_of_inter_eq_segment
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (hV₁ : SimplexSpline.triVertexSet T₁ = {u, v, w₁})
    (hV₂ : SimplexSpline.triVertexSet T₂ = {u, v, w₂})
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓne : ℓ ≠ 0) (hℓu : ℓ u = 0) (hℓv : ℓ v = 0) :
    ℓ w₁ * ℓ w₂ < 0 := by
  obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁, hw₁⟩ := exists_perm_of_triVertexSet_eq T₁ hV₁
  obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂, hw₂⟩ := exists_perm_of_triVertexSet_eq T₂ hV₂
  have hc : triBary T₁ w₂ k₁ < 0 := hw₂ ▸ third_bary_neg_of_inter_eq_segment hinter h₁
    hij₁ hik₁ hjk₁ hij₂ hik₂ hjk₂ hu₁ hv₁ hu₂ hv₂
  have hℓx : ∀ x : EuclideanSpace ℝ (Fin 2), ℓ x = triBary T₁ x k₁ * ℓ w₁ := fun x ↦ by
    rw [affineMap_eq_sum_triBary T₁ ℓ x, sum_fin3_perm _ hij₁ hik₁ hjk₁, hu₁, hv₁, hw₁, hℓu, hℓv]
    ring
  have hw₁_ne : ℓ w₁ ≠ 0 := fun h0 ↦ hℓne (by ext x; simp [hℓx x, h0])
  rw [hℓx w₂]; nlinarith [mul_self_pos.mpr hw₁_ne]

/-- If two triangles `T₁, T₂` intersect along `s(u, v)`, any nonzero affine map vanishing on `u`
and `v` takes strictly opposite signs on `T₁.openSimplex` and `T₂.openSimplex`. -/
theorem affineMap_openSimplex_mul_neg_of_inter_eq_segment
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁) (h₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓne : ℓ ≠ 0) (hℓu : ℓ u = 0) (hℓv : ℓ v = 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ T₁.openSimplex) (hp₂ : p₂ ∈ T₂.openSimplex) :
    ℓ p₁ * ℓ p₂ < 0 := by
  obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁⟩ := exists_perm_of_mem_triEdgeSet T₁ h₁
  obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂⟩ := exists_perm_of_mem_triEdgeSet T₂ h₂
  have mkV : ∀ {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {i j k : Fin 3},
      i ≠ j → i ≠ k → j ≠ k → T.points i = u → T.points j = v →
      SimplexSpline.triVertexSet T = {u, v, T.points k} := by
    intro T i j k hij hik hjk hu hv
    ext z; simp only [SimplexSpline.mem_triVertexSet_iff_exists, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, by rintro (rfl | rfl | rfl); exacts [⟨i, hu⟩, ⟨j, hv⟩, ⟨k, rfl⟩]⟩
    rcases fin3_mem_perm hij hik hjk m with rfl | rfl | rfl
    exacts [Or.inl (hm.symm.trans hu), Or.inr (Or.inl (hm.symm.trans hv)), Or.inr (Or.inr hm.symm)]
  have hw := affineMap_mul_neg_of_inter_eq_segment hinter h₁
    (mkV hij₁ hik₁ hjk₁ hu₁ hv₁) (mkV hij₂ hik₂ hjk₂ hu₂ hv₂) hℓne hℓu hℓv
  have hℓ1 : ℓ p₁ = triBary T₁ p₁ k₁ * ℓ (T₁.points k₁) := by
    rw [affineMap_eq_sum_triBary T₁ ℓ p₁, sum_fin3_perm _ hij₁ hik₁ hjk₁, hu₁, hv₁, hℓu, hℓv]; ring
  have hℓ2 : ℓ p₂ = triBary T₂ p₂ k₂ * ℓ (T₂.points k₂) := by
    rw [affineMap_eq_sum_triBary T₂ ℓ p₂, sum_fin3_perm _ hij₂ hik₂ hjk₂, hu₂, hv₂, hℓu, hℓv]; ring
  have hprod : ℓ p₁ * ℓ p₂ =
      (triBary T₁ p₁ k₁ * triBary T₂ p₂ k₂) * (ℓ (T₁.points k₁) * ℓ (T₂.points k₂)) := by
    rw [hℓ1, hℓ2]; ring
  rw [hprod]
  exact mul_neg_of_pos_of_neg (mul_pos ((mem_openSimplex_iff_triBary T₁).mp hp₁ k₁)
    ((mem_openSimplex_iff_triBary T₂).mp hp₂ k₂)) hw

/-- The open segment of an edge shared by two triangles `T₁, T₂` (with `T₁ ∩ T₂ = segment ℝ u v`)
lies in `interior (T₁.closedSimplex ∪ T₂.closedSimplex)`. -/
theorem openSegment_subset_interior_union_of_inter_eq_segment
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁) (h₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂) :
    openSegment ℝ u v ⊆ interior (T₁.closedSimplex ∪ T₂.closedSimplex) := by
  obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁⟩ := exists_perm_of_mem_triEdgeSet T₁ h₁
  obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂⟩ := exists_perm_of_mem_triEdgeSet T₂ h₂
  have hc : triBary T₁ (T₂.points k₂) k₁ < 0 := third_bary_neg_of_inter_eq_segment hinter h₁
    hij₁ hik₁ hjk₁ hij₂ hik₂ hjk₂ hu₁ hv₁ hu₂ hv₂
  let c := triBary T₁ (T₂.points k₂) k₁
  have hrel : ∀ y : EuclideanSpace ℝ (Fin 2), triBary T₁ y k₁ = c * triBary T₂ y k₂ := fun y ↦ by
    rw [← triBaryMap_apply T₁ k₁ y, affineMap_eq_sum_triBary T₂ (triBaryMap T₁ k₁) y,
      sum_fin3_perm _ hij₂ hik₂ hjk₂]
    simp only [triBaryMap_apply, hu₂, hv₂, ← hu₁, ← hv₁, triBary_points, hik₁, hjk₁, ↓reduceIte,
      mul_zero, zero_add, c]; ring
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < triBary T₁ y i₁ ∧ 0 < triBary T₁ y j₁ ∧
         0 < triBary T₂ y i₂ ∧ 0 < triBary T₂ y j₂}
  have hU_open : IsOpen U := (isOpen_lt continuous_const (continuous_triBary T₁ i₁)).inter <|
    (isOpen_lt continuous_const (continuous_triBary T₁ j₁)).inter <|
      (isOpen_lt continuous_const (continuous_triBary T₂ i₂)).inter
        (isOpen_lt continuous_const (continuous_triBary T₂ j₂))
  have hU_sub : U ⊆ T₁.closedSimplex ∪ T₂.closedSimplex := fun y ⟨hy1, hy2, hy3, hy4⟩ ↦ by
    rcases le_or_gt 0 (triBary T₁ y k₁) with hk₁ | hk₁
    · left; rw [mem_closedSimplex_iff_triBary]
      intro m; rcases fin3_mem_perm hij₁ hik₁ hjk₁ m with rfl | rfl | rfl
      exacts [hy1.le, hy2.le, hk₁]
    · right; rw [mem_closedSimplex_iff_triBary]
      have hk₂ : 0 ≤ triBary T₂ y k₂ := by rw [hrel y] at hk₁; nlinarith
      intro m; rcases fin3_mem_perm hij₂ hik₂ hjk₂ m with rfl | rfl | rfl
      exacts [hy3.le, hy4.le, hk₂]
  intro x hx
  have h1 := triBary_edge_openSegment_pos T₁ hij₁ (hu₁ ▸ hv₁ ▸ hx)
  have h2 := triBary_edge_openSegment_pos T₂ hij₂ (hu₂ ▸ hv₂ ▸ hx)
  exact (hU_open.subset_interior_iff.mpr hU_sub) ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- In a conformal triangulation, at most two triangles can be attached to any edge `e`. -/
theorem card_attachedTriangles_le_two [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : (attachedTriangles F e).card ≤ 2 := by
  by_contra hgt
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (attachedTriangles F e).card)
  rw [mem_attachedTriangles_iff] at ht₁ ht₂ ht₃
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁⟩ := exists_perm_of_mem_triEdgeSet (F t₁) ht₁
    let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := triBaryMap (F t₁) k₁
    have hℓne : ℓ ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ ↦ f ((F t₁).points k₁)) h
      simp [ℓ] at h1
    have hℓu : ℓ u = 0 := by simp [ℓ, ← hu₁, hik₁]
    have hℓv : ℓ v = 0 := by simp [ℓ, ← hv₁, hjk₁]
    have hp12 := affineMap_openSimplex_mul_neg_of_inter_eq_segment
      (closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF h12 ht₁ ht₂) ht₁ ht₂ hℓne hℓu hℓv
      (F t₁).centroid_mem_openSimplex (F t₂).centroid_mem_openSimplex
    have hp13 := affineMap_openSimplex_mul_neg_of_inter_eq_segment
      (closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF h13 ht₁ ht₃) ht₁ ht₃ hℓne hℓu hℓv
      (F t₁).centroid_mem_openSimplex (F t₃).centroid_mem_openSimplex
    have hp23 := affineMap_openSimplex_mul_neg_of_inter_eq_segment
      (closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF h23 ht₂ ht₃) ht₂ ht₃ hℓne hℓu hℓv
      (F t₂).centroid_mem_openSimplex (F t₃).centroid_mem_openSimplex
    have hsq : (ℓ (F t₁).centroid * ℓ (F t₂).centroid) *
        (ℓ (F t₁).centroid * ℓ (F t₃).centroid) =
        (ℓ (F t₁).centroid) ^ 2 * (ℓ (F t₂).centroid * ℓ (F t₃).centroid) := by ring
    nlinarith [sq_nonneg (ℓ (F t₁).centroid)]

/-- In a conformal triangulation, an edge `e ∈ triEdges F` is a boundary edge iff exactly one
triangle is attached to `e`. -/
theorem mem_boundaryEdges_iff_card_attachedTriangles [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F) :
    e ∈ boundaryEdges F ↔ (attachedTriangles F e).card = 1 := by
  classical
  have hle := card_attachedTriangles_le_two hF e
  obtain ⟨t₀, ht₀⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  have hpos : 1 ≤ (attachedTriangles F e).card :=
    Finset.card_pos.mpr ⟨t₀, mem_attachedTriangles_iff.mpr ht₀⟩
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro hb; by_contra hne1
      obtain ⟨t₁, t₂, hne, hset⟩ := Finset.card_eq_two.mp (by omega :
        (attachedTriangles F s(u, v)).card = 2)
      have ht₁ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁) :=
        mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_self _ _)
      have ht₂ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂) :=
        mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hopen : openSegment ℝ u v ⊆ interior (SimplexSpline.triDomain F) :=
        (openSegment_subset_interior_union_of_inter_eq_segment
          (closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF hne ht₁ ht₂) ht₁ ht₂).trans <|
          interior_mono <| Set.union_subset (Set.subset_iUnion (fun t ↦ (F t).closedSimplex) t₁)
            (Set.subset_iUnion (fun t ↦ (F t).closedSimplex) t₂)
      exact ((edgeSegment_mk u v ▸ (mem_boundaryEdges_iff.mp hb).2)
        (midpoint_mem_segment u v)).2 (hopen (midpoint_mem_openSegment u v))
    · intro hcard; rw [mem_boundaryEdges_iff]; refine ⟨he, ?_⟩
      rw [edgeSegment_mk, ← closure_openSegment u v]
      refine isClosed_frontier.closure_subset_iff.mpr fun x hx ↦ ?_
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
      have hte : s(u, v) ∈ SimplexSpline.triEdgeSet (F t) :=
        mem_attachedTriangles_iff.mp (ht ▸ Finset.mem_singleton_self _)
      obtain ⟨i, j, k, hij, hik, hjk, hu, hv⟩ := exists_perm_of_mem_triEdgeSet (F t) hte
      have huv_sub := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) hte
      have hx_seg : x ∈ segment ℝ u v := openSegment_subset_segment ℝ u v hx
      have hx_dom : x ∈ SimplexSpline.triDomain F :=
        (SimplexSpline.mem_triDomain_iff F).mpr ⟨t, huv_sub.2.2.2 hx_seg⟩
      have hpos_x := triBary_edge_openSegment_pos (F t) hij (hu ▸ hv ▸ hx)
      have hxk : triBary (F t) x k = 0 := by
        refine triBary_segment_eq_zero (F t) ?_ ?_ hx_seg
        · rw [← hu, triBary_points]; simp [hik]
        · rw [← hv, triBary_points]; simp [hjk]
      have hx_not_other : ∀ t' ≠ t, x ∉ (F t').closedSimplex := fun t' hne hxt' ↦ by
        have hx_inter : x ∈ (F t).closedSimplex ∩ (F t').closedSimplex :=
          ⟨huv_sub.2.2.2 hx_seg, hxt'⟩
        rcases hF t t' hne.symm with hemp | ⟨w, hw1, -, hw⟩ | ⟨a, b, hab1, hab2, hab⟩
        · rw [hemp] at hx_inter; exact hx_inter
        · obtain ⟨m, hm⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp hw1
          have hxpt : x = (F t).points m := (Set.mem_singleton_iff.mp (hw ▸ hx_inter)).trans hm.symm
          rw [hxpt] at hpos_x hxk
          rcases fin3_mem_perm hij hik hjk m with rfl | rfl | rfl
          · have h0 := hpos_x.2; rw [triBary_points] at h0; simp [hij] at h0
          · have h0 := hpos_x.1; rw [triBary_points] at h0; simp [hij.symm] at h0
          · rw [triBary_points] at hxk; simp at hxk
        · have heq := eq_triEdgeSet_of_openSegment_mem_segment (F t) hte hab1 hx (hab ▸ hx_inter)
          have ht'm : t' ∈ attachedTriangles F s(u, v) := mem_attachedTriangles_iff.mpr (heq ▸ hab2)
          rw [ht, Finset.mem_singleton] at ht'm; exact hne ht'm
      refine ⟨subset_closure hx_dom, fun hx_int ↦ ?_⟩
      let S : Set (EuclideanSpace ℝ (Fin 2)) :=
        ⋃ t' ∈ Finset.univ.erase t, (F t').closedSimplex
      have hS_closed : IsClosed S :=
        isClosed_biUnion_finset fun t' _ ↦ (F t').isClosed_closedSimplex
      have hxS : x ∉ S := fun hmem ↦ by
        simp only [S, Set.mem_iUnion, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hmem
        obtain ⟨t', hne, hmem'⟩ := hmem; exact hx_not_other t' hne hmem'
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_interior.inter hS_closed.isOpen_compl).mem_nhds ⟨hx_int, hxS⟩)
      let d : ℝ := dist ((F t).points k) x; let δ : ℝ := min (1 / 2) (r / (2 * (d + 1)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hr (by positivity))
      let y : EuclideanSpace ℝ (Fin 2) := (1 + δ) • x + (-δ) • (F t).points k
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show y - x = (-δ) • ((F t).points k - x) by dsimp [y]; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0, ← dist_eq_norm]
        calc δ * d ≤ (r / (2 * (d + 1))) * d := mul_le_mul_of_nonneg_right (min_le_right _ _)
              dist_nonneg
          _ < r := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                      have hd0 : 0 ≤ d := dist_nonneg; nlinarith [hr, hd0]
      obtain ⟨t', hyt'⟩ :=
        (SimplexSpline.mem_triDomain_iff F).mp (interior_subset (hball hy_ball).1)
      have ht'eq : t' = t := by_contra fun hne ↦ (hball hy_ball).2
        (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hyt')
      have hy_bary : 0 ≤ triBary (F t) y k :=
        (mem_closedSimplex_iff_triBary (F t)).mp (ht'eq ▸ hyt') k
      have hy_val : triBary (F t) y k = -δ := by
        rw [triBary_line_eval (F t) x ((F t).points k) (1 + δ) (-δ) (by ring) k,
          hxk, triBary_points]; simp
      linarith

/-- In a conformal triangulation, `e` is an interior edge iff exactly 2 triangles attach to `e`. -/
theorem mem_interiorEdges_iff_card_attachedTriangles [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ interiorEdges F ↔ (attachedTriangles F e).card = 2 := by
  rw [mem_interiorEdges_iff]
  constructor
  · rintro ⟨he, hnb⟩
    have hle := card_attachedTriangles_le_two hF e
    obtain ⟨t₀, ht₀⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
    have hpos : 1 ≤ (attachedTriangles F e).card :=
      Finset.card_pos.mpr ⟨t₀, mem_attachedTriangles_iff.mpr ht₀⟩
    have hne1 : (attachedTriangles F e).card ≠ 1 :=
      fun h1 ↦ hnb ((mem_boundaryEdges_iff_card_attachedTriangles hF he).mpr h1)
    omega
  · intro hcard
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < (attachedTriangles F e).card)
    have he : e ∈ SimplexSpline.triEdges F :=
      (SimplexSpline.mem_triEdges_iff F).mpr ⟨t₀, mem_attachedTriangles_iff.mp ht₀⟩
    exact ⟨he, fun hb ↦ by
      have h1 := (mem_boundaryEdges_iff_card_attachedTriangles hF he).mp hb; omega⟩

/-- A boundary edge `e ∈ boundaryEdges F` has a unique attached triangle. -/
theorem existsUnique_attachedTriangle_of_mem_boundaryEdges [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ boundaryEdges F) :
    ∃! t : ι, attachedTriangles F e = {t} := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp ((mem_boundaryEdges_iff_card_attachedTriangles hF
    (boundaryEdges_subset_triEdges F he)).mp he)
  exact ⟨t, ht, fun t' ht' ↦ Finset.singleton_injective (ht'.symm.trans ht)⟩

/-- Given `e ∈ interiorEdges F` and `t ∈ attachedTriangles F e`, there is a unique `t' ≠ t`
attached to `e`. -/
theorem existsUnique_other_attachedTriangle_of_mem_interiorEdges [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ interiorEdges F) {t : ι}
    (ht : t ∈ attachedTriangles F e) :
    ∃! t' : ι, t' ≠ t ∧ e ∈ SimplexSpline.triEdgeSet (F t') := by
  classical
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp
    ((mem_interiorEdges_iff_card_attachedTriangles hF).mp he)
  have ha : e ∈ SimplexSpline.triEdgeSet (F a) :=
    mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_self _ _)
  have hb : e ∈ SimplexSpline.triEdgeSet (F b) :=
    mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases (by simpa [hset] using ht : t = a ∨ t = b) with rfl | rfl
  · refine ⟨b, ⟨hab.symm, hb⟩, fun t' ⟨ht'ne, ht'e⟩ ↦ ?_⟩
    have hm : t' ∈ attachedTriangles F e := mem_attachedTriangles_iff.mpr ht'e
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_left ht'ne
  · refine ⟨a, ⟨hab, ha⟩, fun t' ⟨ht'ne, ht'e⟩ ↦ ?_⟩
    have hm : t' ∈ attachedTriangles F e := mem_attachedTriangles_iff.mpr ht'e
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_right ht'ne

/-- For `e ∈ interiorEdges F` with attached triangles `t ≠ t'`,
`attachedTriangles F e = {t, t'}`. -/
theorem attachedTriangles_eq_pair_of_mem_interiorEdges [Fintype ι] [DecidableEq ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ interiorEdges F) {t t' : ι} (hne : t ≠ t')
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t')) :
    attachedTriangles F e = {t, t'} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases (by simpa using hx : x = t ∨ x = t') with rfl | rfl
    exacts [mem_attachedTriangles_iff.mpr ht, mem_attachedTriangles_iff.mpr ht']
  · rw [Finset.card_pair hne, (mem_interiorEdges_iff_card_attachedTriangles hF).mp he]

/-- Combinatorial double-counting identity: $3|T| = 2|E \setminus E^b| + |E^b|$. -/
theorem three_mul_card_eq_two_mul_interiorEdges_add_boundaryEdges [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) :
    3 * Fintype.card ι = 2 * (interiorEdges F).card + (boundaryEdges F).card := by
  classical
  have hleft : ∑ t : ι, (SimplexSpline.triEdgeSet (F t)).card = 3 * Fintype.card ι := by
    simp_rw [SimplexSpline.card_triEdgeSet_eq_three]; simp [mul_comm]
  have hdouble : ∑ t : ι, (SimplexSpline.triEdgeSet (F t)).card =
      ∑ e ∈ SimplexSpline.triEdges F, (attachedTriangles F e).card :=
    calc ∑ t : ι, (SimplexSpline.triEdgeSet (F t)).card
      _ = ∑ t : ι, ∑ e ∈ SimplexSpline.triEdges F,
            if e ∈ SimplexSpline.triEdgeSet (F t) then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext e; simp only [Finset.mem_filter]
            exact ⟨fun he ↦ ⟨(SimplexSpline.mem_triEdges_iff F).mpr ⟨t, he⟩, he⟩, And.right⟩
      _ = ∑ e ∈ SimplexSpline.triEdges F, ∑ t : ι,
            if e ∈ SimplexSpline.triEdgeSet (F t) then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ e ∈ SimplexSpline.triEdges F, (attachedTriangles F e).card :=
          Finset.sum_congr rfl fun e _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  have hright : ∑ e ∈ SimplexSpline.triEdges F, (attachedTriangles F e).card =
      2 * (interiorEdges F).card + (boundaryEdges F).card := by
    rw [← interiorEdges_union_boundaryEdges F,
      Finset.sum_union (disjoint_interiorEdges_boundaryEdges F)]
    have h1 : ∑ e ∈ interiorEdges F, (attachedTriangles F e).card = 2 * (interiorEdges F).card := by
      rw [Finset.sum_congr rfl (fun e he ↦ (mem_interiorEdges_iff_card_attachedTriangles hF).mp he)]
      simp [mul_comm]
    have h2 : ∑ e ∈ boundaryEdges F, (attachedTriangles F e).card = (boundaryEdges F).card := by
      rw [Finset.sum_congr rfl (fun e he ↦
        (mem_boundaryEdges_iff_card_attachedTriangles hF
          (boundaryEdges_subset_triEdges F he)).mp he)]
      simp
    rw [h1, h2]
  omega

/-- Combinatorial double-counting identity: $3|T| + |E^b| = 2|E|$. -/
theorem three_mul_card_add_boundaryEdges_eq_two_mul_triEdges [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) :
    3 * Fintype.card ι + (boundaryEdges F).card = 2 * (SimplexSpline.triEdges F).card := by
  have h1 := three_mul_card_eq_two_mul_interiorEdges_add_boundaryEdges hF
  have h2 := card_interiorEdges_add_card_boundaryEdges F; omega

end EdgeIncidence

end Papers.arxiv_2411_05170
