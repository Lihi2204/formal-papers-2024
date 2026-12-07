module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.PackingColoring
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Definitions, Saturated Subcubic Classes, and Named Graphs for `arXiv:2407.07424`

This module formalizes the core definitions, graph classes, open problems, and concrete graph
constructions from Maidoun Mortada and Olivier Togni, *Further Results and Questions on
$S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`, *Discrete Mathematics*, 2025):

1. **Second neighbors, subcubic graphs, and `i`-saturation / `(3, i)`-saturation**:
   `IsSecondNeighbor`, `IsSubcubic`, `IsKVertex`, `IsHeavyVertex`, `IsSaturatedSubcubic`, and
   `IsHeavySaturatedSubcubic`, together with finite degree characterizations, isomorphism
   invariance, and the inclusion hierarchy ($0 \subseteq 1 \subseteq 2 \subseteq 3$,
   $(3, 0) \subseteq (3, 1) \subseteq (3, 2) \subseteq (3, 3) = \text{subcubic}$).
2. **Graph subdivision `subdivisionGraph`**:
   replacing every edge $e \in E(G)$ by a path of length two, together with vertex-degree formulas
   and the proof that `subdivisionGraph G` is a $0$-saturated subcubic graph whenever `G` is
   subcubic.
3. **Open problems (Section 1 Problem 1 and Section 4)**:
   `SubcubicPacking1122Problem`, `SubcubicPacking122222Problem`,
   `SubcubicSubdivisionPackingFiveProblem`, and `OneSaturatedPacking1134Problem`.
4. **Concrete graphs from the paper**:
   `subdividedPrismGraph` (Section 1, $\mathrm{mad}(G) > 30/11$), `fig2LeftGraph` and
   `fig2RightGraph` (Figure 1), `fig3Graph` (Figure 3), `fig4LeftGraph` and `fig4RightGraph`
   (Figure 4), `twoK3BridgeGraph` ($2K_3^*$, Table 1), and `errataClaim12Graph` (Section 2,
   Claim 2 counterexample).

## Main declarations

* **Predicates**: `IsSecondNeighbor`, `IsSubcubic`, `IsKVertex`, `IsHeavyVertex`,
  `IsSaturatedSubcubic`, `IsHeavySaturatedSubcubic`, `subdivisionGraph`.
* **Inclusion and invariance lemmas**: `isSaturatedSubcubic_mono`,
  `isHeavySaturatedSubcubic_mono`, `isSaturatedSubcubic_three_iff`,
  `isHeavySaturatedSubcubic_three_iff`, `isHeavySaturatedSubcubic_zero_iff`,
  `isSaturatedSubcubic_subdivisionGraph_zero`.
* **Open problems**: `SubcubicPacking1122Problem`, `SubcubicPacking122222Problem`,
  `SubcubicSubdivisionPackingFiveProblem`, `OneSaturatedPacking1134Problem`.
* **Named graphs**: `subdividedPrismGraph`, `fig2LeftGraph`, `fig2RightGraph`, `fig3Graph`,
  `fig4LeftGraph`, `fig4RightGraph`, `twoK3BridgeGraph`, `errataClaim12Graph`, `claim14CexGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.07424`):

* Section 1 (Introduction, lines 140–245): `IsSecondNeighbor`, `IsSubcubic`, `IsKVertex`,
  `IsHeavyVertex`, `IsSaturatedSubcubic`, `IsHeavySaturatedSubcubic`, `subdivisionGraph`,
  `SubcubicPacking1122Problem`, `SubcubicPacking122222Problem`,
  `SubcubicSubdivisionPackingFiveProblem`, `fig2LeftGraph`, `fig2RightGraph`,
  `subdividedPrismGraph`, `twoK3BridgeGraph`.
* Section 2 (lines 327 & 365, Claims 2 and 4(3)): `errataClaim12Graph`, `claim14CexGraph`.
* Section 3 (lines 427–525, Figures 3 and 4): `fig3Graph`, `fig4LeftGraph`,
  `fig4RightGraph`.
* Section 4 (line 544): `OneSaturatedPacking1134Problem`.

## Formalization notes

See `README.md#formalization-notes` for the Section 2 Claim 2 and Claim 4(3) statement
discrepancies witnessed by `errataClaim12Graph` and `claim14CexGraph`.
-/

public section

namespace Papers.arxiv_2407_07424

open SimpleGraph

/-! ### 1. Second Neighbors, Degrees, and Saturated Subcubic Graph Classes -/

section Predicates

variable {V W : Type*}

/-- A vertex `y` is a *second neighbor* of `x` in `G` if `y` is not adjacent to `x` (and `y ≠ x`),
yet `y` is adjacent to some neighbor `z` of `x`. -/
@[expose] def IsSecondNeighbor (G : SimpleGraph V) (x y : V) : Prop :=
  ¬ G.Adj x y ∧ x ≠ y ∧ ∃ z : V, G.Adj x z ∧ G.Adj z y

/-- Definitional unfolding of `IsSecondNeighbor`. -/
theorem isSecondNeighbor_def (G : SimpleGraph V) (x y : V) :
    IsSecondNeighbor G x y = (¬ G.Adj x y ∧ x ≠ y ∧ ∃ z : V, G.Adj x z ∧ G.Adj z y) := rfl

/-- Symmetry of `IsSecondNeighbor`. -/
theorem IsSecondNeighbor.symm {G : SimpleGraph V} {x y : V} (h : IsSecondNeighbor G x y) :
    IsSecondNeighbor G y x :=
  ⟨fun hadj ↦ h.1 hadj.symm, h.2.1.symm,
    let ⟨z, hxz, hzy⟩ := h.2.2; ⟨z, hzy.symm, hxz.symm⟩⟩

/-- Extended-distance characterization: `IsSecondNeighbor G x y ↔ G.edist x y = 2`. -/
theorem isSecondNeighbor_iff_edist_eq_two {G : SimpleGraph V} {x y : V} :
    IsSecondNeighbor G x y ↔ G.edist x y = 2 := by
  refine ⟨fun ⟨hnadj, hne, z, hxz, hzy⟩ ↦ ?_, fun hed ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · let hp : G.Walk x y := Walk.cons hxz (Walk.cons hzy Walk.nil)
      simpa [hp] using hp.edist_le
    · by_contra! hlt
      have hle1 : G.edist x y ≤ 1 := Order.le_of_lt_succ hlt
      rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · exact hnadj hadj
      · exact hne rfl
  · have hne : x ≠ y := by
      rintro rfl
      simp at hed
    have hnadj : ¬ G.Adj x y := fun hadj ↦ by
      rw [edist_eq_one_iff_adj.mpr hadj] at hed
      exact absurd hed (by decide)
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hed ▸ (by decide : (2 : ℕ∞) ≠ ⊤))
    rw [hed] at hp
    have hlen : p.length = 2 := Nat.cast_injective hp
    cases p with
    | nil => simp at hlen
    | @cons _ z _ hxz q =>
      cases q with
      | nil => simp at hlen
      | @cons _ w _ hzw r =>
        cases r with
        | nil => exact ⟨hnadj, hne, z, hxz, hzw⟩
        | cons _ _ => simp at hlen

/-- A simple graph `G` is *subcubic* if every vertex has finitely many neighbors and at most `3`
neighbors. -/
@[expose] def IsSubcubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3

/-- Definitional unfolding of `IsSubcubic`. -/
theorem isSubcubic_def (G : SimpleGraph V) :
    IsSubcubic G = ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3 := rfl

/-- Finite degree characterization of `IsSubcubic`. -/
theorem isSubcubic_iff_degree_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsSubcubic G ↔ ∀ v : V, G.degree v ≤ 3 := by
  simp only [isSubcubic_def, Set.toFinite, true_and, ncard_neighborSet]

/-- Spanning-subgraph monotonicity of `IsSubcubic`. -/
theorem IsSubcubic.mono {G H : SimpleGraph V} (hGH : G ≤ H) (hH : IsSubcubic H) :
    IsSubcubic G := fun v ↦
  ⟨(hH v).1.subset fun _ hw ↦ hGH hw,
    (Set.ncard_le_ncard (fun _ hw ↦ hGH hw) (hH v).1).trans (hH v).2⟩

/-- Graph isomorphisms preserve `IsSubcubic`. -/
theorem iso_isSubcubic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSubcubic G ↔ IsSubcubic H := by
  have himg : ∀ v : V, e '' G.neighborSet v = H.neighborSet (e v) := fun v ↦ by
    ext w
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨u, hvu, huw⟩ ↦ huw ▸ e.map_rel_iff.mpr hvu,
      fun hvw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hvw), e.apply_symm_apply w⟩⟩
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ ?_⟩
  · obtain ⟨hfin, hle⟩ := hG (e.symm w)
    have hfin' : (H.neighborSet w).Finite := by
      simpa [himg, e.apply_symm_apply] using hfin.image e
    refine ⟨hfin', ?_⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg, e.apply_symm_apply] at hle
    exact hle
  · obtain ⟨hfin, hle⟩ := hH (e v)
    rw [← himg] at hfin
    refine ⟨Set.Finite.of_finite_image hfin e.injective.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg]
    exact hle

/-- A vertex `v` in `G` is a *`k`-vertex* if it has finitely many neighbors and exact degree `k`. -/
@[expose] def IsKVertex (G : SimpleGraph V) (k : ℕ) (v : V) : Prop :=
  (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = k

/-- Definitional unfolding of `IsKVertex`. -/
theorem isKVertex_def (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsKVertex G k v = ((G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = k) := rfl

/-- Finite degree characterization of `IsKVertex`. -/
theorem isKVertex_iff_degree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {v : V} : IsKVertex G k v ↔ G.degree v = k := by
  simp only [isKVertex_def, Set.toFinite, true_and, ncard_neighborSet]

/-- Graph isomorphisms preserve `IsKVertex`. -/
theorem iso_isKVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (v : V) :
    IsKVertex G k v ↔ IsKVertex H k (e v) := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨u, hvu, huw⟩ ↦ huw ▸ e.map_rel_iff.mpr hvu,
      fun hvw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hvw), e.apply_symm_apply w⟩⟩
  refine ⟨fun ⟨hfin, heq⟩ ↦ ?_, fun ⟨hfin, heq⟩ ↦ ?_⟩
  · refine ⟨himg ▸ hfin.image e, ?_⟩
    rwa [← himg, Set.ncard_image_of_injective _ e.injective]
  · rw [← himg] at hfin heq
    exact ⟨Set.Finite.of_finite_image hfin e.injective.injOn,
      (Set.ncard_image_of_injective _ e.injective).symm.trans heq⟩

/-- A `3`-vertex `v` in a graph `G` is *heavy* if all of its neighbors are also `3`-vertices. -/
@[expose] def IsHeavyVertex (G : SimpleGraph V) (v : V) : Prop :=
  IsKVertex G 3 v ∧ ∀ w : V, G.Adj v w → IsKVertex G 3 w

/-- Definitional unfolding of `IsHeavyVertex`. -/
theorem isHeavyVertex_def (G : SimpleGraph V) (v : V) :
    IsHeavyVertex G v = (IsKVertex G 3 v ∧ ∀ w : V, G.Adj v w → IsKVertex G 3 w) := rfl

/-- Graph isomorphisms preserve `IsHeavyVertex`. -/
theorem iso_isHeavyVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsHeavyVertex G v ↔ IsHeavyVertex H (e v) := by
  rw [isHeavyVertex_def, isHeavyVertex_def, iso_isKVertex_iff e 3 v]
  refine and_congr_right fun _ ↦ ⟨fun h w hvw ↦ ?_, fun h w hvw ↦ ?_⟩
  · have h' := h (e.symm w) (e.map_rel_iff.mp (by simpa using hvw))
    rw [iso_isKVertex_iff e 3, e.apply_symm_apply] at h'
    exact h'
  · rw [iso_isKVertex_iff e 3]
    exact h (e w) (e.map_rel_iff.mpr hvw)

/-- For `i : ℕ`, a simple graph `G` is an *`i`-saturated subcubic graph* if `G` is subcubic and
every `3`-vertex in `G` is adjacent to at most `i` vertices of degree `3`. -/
@[expose] def IsSaturatedSubcubic (G : SimpleGraph V) (i : ℕ) : Prop :=
  IsSubcubic G ∧
    ∀ v : V, IsKVertex G 3 v → {w : V | G.Adj v w ∧ IsKVertex G 3 w}.ncard ≤ i

/-- Definitional unfolding of `IsSaturatedSubcubic`. -/
theorem isSaturatedSubcubic_def (G : SimpleGraph V) (i : ℕ) :
    IsSaturatedSubcubic G i =
      (IsSubcubic G ∧
        ∀ v : V, IsKVertex G 3 v → {w : V | G.Adj v w ∧ IsKVertex G 3 w}.ncard ≤ i) := rfl

/-- Extract `IsSubcubic` from `IsSaturatedSubcubic`. -/
theorem IsSaturatedSubcubic.isSubcubic {G : SimpleGraph V} {i : ℕ} (h : IsSaturatedSubcubic G i) :
    IsSubcubic G := h.1

/-- Monotonicity in the saturation index: `i ≤ j` implies
`IsSaturatedSubcubic G i → IsSaturatedSubcubic G j`. -/
theorem IsSaturatedSubcubic.mono {G : SimpleGraph V} {i j : ℕ} (hij : i ≤ j)
    (h : IsSaturatedSubcubic G i) : IsSaturatedSubcubic G j :=
  ⟨h.1, fun v hv ↦ (h.2 v hv).trans hij⟩

/-- Every subcubic graph is `3`-saturated. -/
@[simp]
theorem isSaturatedSubcubic_three_iff {G : SimpleGraph V} :
    IsSaturatedSubcubic G 3 ↔ IsSubcubic G := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v _ ↦ ?_⟩⟩
  have hsub : {w : V | G.Adj v w ∧ IsKVertex G 3 w} ⊆ G.neighborSet v := fun _ hw ↦ hw.1
  exact (Set.ncard_le_ncard hsub (h v).1).trans (h v).2

/-- `0`-saturation characterizes `3`-irregular subcubic graphs (no two `3`-vertices are
adjacent). -/
theorem isSaturatedSubcubic_zero_iff {G : SimpleGraph V} :
    IsSaturatedSubcubic G 0 ↔
      IsSubcubic G ∧ ∀ ⦃u v : V⦄, G.Adj u v → IsKVertex G 3 u → ¬ IsKVertex G 3 v := by
  refine ⟨fun ⟨hsub, h0⟩ ↦ ⟨hsub, fun u v huv hu hv ↦ ?_⟩, fun ⟨hsub, h⟩ ↦ ⟨hsub, fun v hv ↦ ?_⟩⟩
  · have hfin : {w : V | G.Adj u w ∧ IsKVertex G 3 w}.Finite :=
      (hsub u).1.subset fun _ hw ↦ hw.1
    have hle := h0 u hu
    rw [Nat.le_zero, Set.ncard_eq_zero hfin] at hle
    have hmem : v ∈ {w : V | G.Adj u w ∧ IsKVertex G 3 w} := ⟨huv, hv⟩
    rw [hle] at hmem
    exact hmem
  · have hemp : {w : V | G.Adj v w ∧ IsKVertex G 3 w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hvw hw ↦ h hvw hv hw
    rw [hemp, Set.ncard_empty]

/-- Graph isomorphisms preserve `IsSaturatedSubcubic`. -/
theorem iso_isSaturatedSubcubic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (i : ℕ) : IsSaturatedSubcubic G i ↔ IsSaturatedSubcubic H i := by
  have himg : ∀ v : V,
      e '' {w : V | G.Adj v w ∧ IsKVertex G 3 w} =
        {w : W | H.Adj (e v) w ∧ IsKVertex H 3 w} := by
    intro v
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, ⟨hvu, hu3⟩, huw⟩ ↦
        huw ▸ ⟨e.map_rel_iff.mpr hvu, (iso_isKVertex_iff e 3 u).mp hu3⟩,
      fun ⟨hvw, hw3⟩ ↦
        ⟨e.symm w, ⟨e.map_rel_iff.mp (by simpa using hvw), ?_⟩, e.apply_symm_apply w⟩⟩
    rwa [iso_isKVertex_iff e 3, e.apply_symm_apply]
  refine ⟨fun ⟨hsub, hsat⟩ ↦ ⟨(iso_isSubcubic_iff e).mp hsub, fun w hw ↦ ?_⟩,
    fun ⟨hsub, hsat⟩ ↦ ⟨(iso_isSubcubic_iff e).mpr hsub, fun v hv ↦ ?_⟩⟩
  · have hv : IsKVertex G 3 (e.symm w) := by rwa [iso_isKVertex_iff e 3, e.apply_symm_apply]
    have h := hsat (e.symm w) hv
    rw [← Set.ncard_image_of_injective _ e.injective, himg, e.apply_symm_apply] at h
    exact h
  · rw [← Set.ncard_image_of_injective _ e.injective, himg]
    exact hsat (e v) ((iso_isKVertex_iff e 3 v).mp hv)

/-- For `i : ℕ`, a subcubic graph `G` is *`(3, i)`-saturated* (`IsHeavySaturatedSubcubic G i`) if
every heavy vertex in `G` is adjacent to at most `i` heavy vertices. -/
@[expose] def IsHeavySaturatedSubcubic (G : SimpleGraph V) (i : ℕ) : Prop :=
  IsSubcubic G ∧
    ∀ v : V, IsHeavyVertex G v → {w : V | G.Adj v w ∧ IsHeavyVertex G w}.ncard ≤ i

/-- Definitional unfolding of `IsHeavySaturatedSubcubic`. -/
theorem isHeavySaturatedSubcubic_def (G : SimpleGraph V) (i : ℕ) :
    IsHeavySaturatedSubcubic G i =
      (IsSubcubic G ∧
        ∀ v : V, IsHeavyVertex G v → {w : V | G.Adj v w ∧ IsHeavyVertex G w}.ncard ≤ i) := rfl

/-- Extract `IsSubcubic` from `IsHeavySaturatedSubcubic`. -/
theorem IsHeavySaturatedSubcubic.isSubcubic {G : SimpleGraph V} {i : ℕ}
    (h : IsHeavySaturatedSubcubic G i) : IsSubcubic G := h.1

/-- Monotonicity in the heavy-saturation index: `i ≤ j` implies
`IsHeavySaturatedSubcubic G i → IsHeavySaturatedSubcubic G j`. -/
theorem IsHeavySaturatedSubcubic.mono {G : SimpleGraph V} {i j : ℕ} (hij : i ≤ j)
    (h : IsHeavySaturatedSubcubic G i) : IsHeavySaturatedSubcubic G j :=
  ⟨h.1, fun v hv ↦ (h.2 v hv).trans hij⟩

/-- Every subcubic graph is `(3, 3)`-saturated. -/
@[simp]
theorem isHeavySaturatedSubcubic_three_iff {G : SimpleGraph V} :
    IsHeavySaturatedSubcubic G 3 ↔ IsSubcubic G := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v _ ↦ ?_⟩⟩
  have hsub : {w : V | G.Adj v w ∧ IsHeavyVertex G w} ⊆ G.neighborSet v := fun _ hw ↦ hw.1
  exact (Set.ncard_le_ncard hsub (h v).1).trans (h v).2

/-- `(3, 0)`-saturation characterizes subcubic graphs with no two adjacent heavy vertices. -/
theorem isHeavySaturatedSubcubic_zero_iff {G : SimpleGraph V} :
    IsHeavySaturatedSubcubic G 0 ↔
      IsSubcubic G ∧ ∀ ⦃u v : V⦄, G.Adj u v → IsHeavyVertex G u → ¬ IsHeavyVertex G v := by
  refine ⟨fun ⟨hsub, h0⟩ ↦ ⟨hsub, fun u v huv hu hv ↦ ?_⟩, fun ⟨hsub, h⟩ ↦ ⟨hsub, fun v hv ↦ ?_⟩⟩
  · have hfin : {w : V | G.Adj u w ∧ IsHeavyVertex G w}.Finite :=
      (hsub u).1.subset fun _ hw ↦ hw.1
    have hle := h0 u hu
    rw [Nat.le_zero, Set.ncard_eq_zero hfin] at hle
    have hmem : v ∈ {w : V | G.Adj u w ∧ IsHeavyVertex G w} := ⟨huv, hv⟩
    rw [hle] at hmem
    exact hmem
  · have hemp : {w : V | G.Adj v w ∧ IsHeavyVertex G w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hvw hw ↦ h hvw hv hw
    rw [hemp, Set.ncard_empty]

/-- Graph isomorphisms preserve `IsHeavySaturatedSubcubic`. -/
theorem iso_isHeavySaturatedSubcubic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (i : ℕ) : IsHeavySaturatedSubcubic G i ↔ IsHeavySaturatedSubcubic H i := by
  have himg : ∀ v : V,
      e '' {w : V | G.Adj v w ∧ IsHeavyVertex G w} =
        {w : W | H.Adj (e v) w ∧ IsHeavyVertex H w} := by
    intro v
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, ⟨hvu, huh⟩, huw⟩ ↦
        huw ▸ ⟨e.map_rel_iff.mpr hvu, (iso_isHeavyVertex_iff e u).mp huh⟩,
      fun ⟨hvw, hwh⟩ ↦
        ⟨e.symm w, ⟨e.map_rel_iff.mp (by simpa using hvw), ?_⟩, e.apply_symm_apply w⟩⟩
    rwa [iso_isHeavyVertex_iff e, e.apply_symm_apply]
  refine ⟨fun ⟨hsub, hsat⟩ ↦ ⟨(iso_isSubcubic_iff e).mp hsub, fun w hw ↦ ?_⟩,
    fun ⟨hsub, hsat⟩ ↦ ⟨(iso_isSubcubic_iff e).mpr hsub, fun v hv ↦ ?_⟩⟩
  · have hv : IsHeavyVertex G (e.symm w) := by rwa [iso_isHeavyVertex_iff e, e.apply_symm_apply]
    have h := hsat (e.symm w) hv
    rw [← Set.ncard_image_of_injective _ e.injective, himg, e.apply_symm_apply] at h
    exact h
  · rw [← Set.ncard_image_of_injective _ e.injective, himg]
    exact hsat (e v) ((iso_isHeavyVertex_iff e v).mp hv)

end Predicates

/-! ### 2. Full Graph Subdivision `S(G)` -/

section Subdivision

variable {V : Type*}

/-- The *subdivision* `S(G)` of a simple graph `G`, obtained by replacing every edge
`e ∈ G.edgeSet` with a path of length two through a new vertex `Sum.inr e`. -/
@[expose] def subdivisionGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

/-- Adjacency in `subdivisionGraph G` between original vertices is always false. -/
@[simp]
theorem subdivisionGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (subdivisionGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ False := by
  simp [subdivisionGraph]

/-- Adjacency in `subdivisionGraph G` between subdivision vertices is always false. -/
@[simp]
theorem subdivisionGraph_adj_inr_inr (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (subdivisionGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := by
  simp [subdivisionGraph]

/-- Adjacency in `subdivisionGraph G` between an original vertex and a subdivision vertex. -/
@[simp]
theorem subdivisionGraph_adj_inl_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (subdivisionGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ e.1 := by
  simp [subdivisionGraph]

/-- Adjacency in `subdivisionGraph G` between a subdivision vertex and an original vertex. -/
@[simp]
theorem subdivisionGraph_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (subdivisionGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ e.1 := by
  simp [subdivisionGraph]

/-- Every subdivision vertex `Sum.inr e` has degree `2` in `subdivisionGraph G`. -/
theorem isKVertex_subdivisionGraph_inr (G : SimpleGraph V) (e : G.edgeSet) :
    IsKVertex (subdivisionGraph G) 2 (Sum.inr e) := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj hs
    have hset : (subdivisionGraph G).neighborSet (Sum.inr ⟨s(u, v), hs⟩) =
        {Sum.inl u, Sum.inl v} := by
      ext a
      cases a with
      | inl w =>
        simp only [mem_neighborSet, subdivisionGraph_adj_inr_inl, Sym2.mem_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
      | inr e' => simp
    refine ⟨?_, ?_⟩
    · rw [hset]; exact Set.toFinite _
    · rw [hset, Set.ncard_pair (Sum.inl_injective.ne huv)]

/-- Every original vertex `Sum.inl v` in `subdivisionGraph G` has the same neighborhood cardinality
and finiteness as `v` in `G`. -/
theorem neighborSet_subdivisionGraph_inl_image (G : SimpleGraph V) (v : V) :
    ∃ f : V → V ⊕ G.edgeSet,
      Set.InjOn f (G.neighborSet v) ∧
        f '' G.neighborSet v = (subdivisionGraph G).neighborSet (Sum.inl v) := by
  classical
  let f : V → V ⊕ G.edgeSet := fun w ↦
    if hw : G.Adj v w then Sum.inr ⟨s(v, w), hw⟩ else Sum.inl w
  refine ⟨f, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁' : G.Adj v w₁ := hw₁
    have hw₂' : G.Adj v w₂ := hw₂
    have hEq' : (Sum.inr ⟨s(v, w₁), hw₁'⟩ : V ⊕ G.edgeSet) = Sum.inr ⟨s(v, w₂), hw₂'⟩ := by
      simpa only [f, hw₁', hw₂', ↓reduceDIte] using hEq
    injection hEq' with hsub
    have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val hsub
    rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (G.irrefl hw₁')
  · ext a
    simp only [Set.mem_image, mem_neighborSet]
    cases a with
    | inl w =>
      simp only [subdivisionGraph_adj_inl_inl, iff_false, not_exists, not_and]
      intro x hx
      have hx' : G.Adj v x := hx
      simp [f, hx']
    | inr e =>
      simp only [subdivisionGraph_adj_inl_inr]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hvw, hfw⟩
        have hvw' : G.Adj v w := hvw
        have hfw' : (Sum.inr ⟨s(v, w), hvw'⟩ : V ⊕ G.edgeSet) = Sum.inr e := by
          simpa only [f, hvw', ↓reduceDIte] using hfw
        injection hfw' with hsub
        rw [← hsub]
        exact Sym2.mem_mk_left v w
      · intro hve
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · have hadj : G.Adj v y := hs
            refine ⟨y, hadj, ?_⟩
            simp [f, hadj]
          · have hadj : G.Adj v x := hs.symm
            refine ⟨x, hadj, ?_⟩
            simp [f, hadj, Sym2.eq_swap]

/-- Every original vertex `Sum.inl v` in `subdivisionGraph G` has the same degree as `v` in `G`. -/
theorem ncard_neighborSet_subdivisionGraph_inl (G : SimpleGraph V) (v : V) :
    ((subdivisionGraph G).neighborSet (Sum.inl v)).ncard = (G.neighborSet v).ncard := by
  obtain ⟨f, hinj, himg⟩ := neighborSet_subdivisionGraph_inl_image G v
  rw [← himg, hinj.ncard_image]

/-- If `G` is subcubic, its subdivision `subdivisionGraph G` is a `0`-saturated subcubic graph. -/
theorem isSaturatedSubcubic_subdivisionGraph_zero {G : SimpleGraph V} (hsub : IsSubcubic G) :
    IsSaturatedSubcubic (subdivisionGraph G) 0 := by
  rw [isSaturatedSubcubic_zero_iff]
  refine ⟨fun a ↦ ?_, fun a b hab ha hb ↦ ?_⟩
  · cases a with
    | inl v =>
      obtain ⟨f, _, himg⟩ := neighborSet_subdivisionGraph_inl_image G v
      refine ⟨himg ▸ (hsub v).1.image f, ?_⟩
      rw [ncard_neighborSet_subdivisionGraph_inl]
      exact (hsub v).2
    | inr e =>
      obtain ⟨hfin, hcard⟩ := isKVertex_subdivisionGraph_inr G e
      exact ⟨hfin, by omega⟩
  · cases a with
    | inl u =>
      cases b with
      | inl v => exact absurd hab (by simp)
      | inr e =>
        obtain ⟨_, h2⟩ := isKVertex_subdivisionGraph_inr G e
        rw [isKVertex_def] at hb
        omega
    | inr e =>
      obtain ⟨_, h2⟩ := isKVertex_subdivisionGraph_inr G e
      rw [isKVertex_def] at ha
      omega

end Subdivision

/-! ### 3. Open Problems (Section 1 Problem 1 and Section 4) -/

section OpenProblems

/-- **Problem 1.1** (`arXiv:2407.07424`, Section 1): Is every connected finite subcubic graph
not isomorphic to the Petersen graph `(1, 1, 2, 2)`-packing colorable? -/
@[expose] def SubcubicPacking1122Problem : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.Connected → IsSubcubic G → IsEmpty (G ≃g SimpleGraph.petersenGraph) →
      G.IsPackingColorable [1, 1, 2, 2]

/-- **Problem 1.2** (`arXiv:2407.07424`, Section 1): Is every connected finite subcubic graph
not isomorphic to the Petersen graph `(1, 2^5)`-packing colorable? -/
@[expose] def SubcubicPacking122222Problem : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.Connected → IsSubcubic G → IsEmpty (G ≃g SimpleGraph.petersenGraph) →
      G.IsPackingColorable [1, 2, 2, 2, 2, 2]

/-- **Problem 1.3** (`arXiv:2407.07424`, Section 1): Does every finite subcubic graph `G`
satisfy $\chi_\rho(S(G)) \le 5$? -/
@[expose] def SubcubicSubdivisionPackingFiveProblem : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    IsSubcubic G → (subdivisionGraph G).packingChromaticNumber ≤ 5

/-- **Section 4 Open Problem** (`arXiv:2407.07424`, line 544): Is every finite `1`-saturated
subcubic graph `(1, 1, 3, 4)`-packing colorable? -/
@[expose] def OneSaturatedPacking1134Problem : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    IsSaturatedSubcubic G 1 → G.IsPackingColorable [1, 1, 3, 4]

end OpenProblems

/-! ### 4. Named Graphs from `arXiv:2407.07424` -/

section NamedGraphs

/-- Helper constructor for finite simple graphs on `Fin n` specified by an undirected edge list. -/
@[expose] def graphOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `graphOfEdges`. -/
instance instDecidableRelGraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges edges).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- The `8`-vertex `(3, 0)`-saturated subcubic graph obtained from the triangular prism by
subdividing two edges in the two different triangles that do not lie on a common `4`-cycle
(`arXiv:2407.07424`, Section 1, line 213). It has average degree `22 / 8 > 30 / 11`. -/
@[expose] def subdividedPrismGraph : SimpleGraph (Fin 8) :=
  graphOfEdges [(0, 2), (0, 3), (0, 6), (1, 2), (1, 4), (1, 6),
    (2, 5), (3, 4), (3, 5), (4, 7), (5, 7)]

/-- The `12`-vertex `1`-saturated subcubic graph on the left of Figure 1 (`arXiv:2407.07424`),
which is not `(1, 1, 4, 4)`-packing colorable. -/
@[expose] def fig2LeftGraph : SimpleGraph (Fin 12) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6),
    (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 0),
    (2, 4), (6, 8), (10, 0)]

/-- The `12`-vertex `(3, 2)`-saturated subcubic graph on the right of Figure 1 (`arXiv:2407.07424`),
which is not `(1, 1, 3, 3)`-packing colorable. -/
@[expose] def fig2RightGraph : SimpleGraph (Fin 12) :=
  graphOfEdges [(0, 1), (1, 2), (2, 0),
    (3, 4), (4, 5), (5, 3),
    (6, 7), (7, 8), (8, 6),
    (0, 4), (1, 8), (7, 10), (10, 3), (2, 11), (11, 9), (9, 5), (6, 9)]

/-- The `8`-vertex `1`-saturated subcubic graph in Figure 3 (`arXiv:2407.07424`), which is not
`(1, 2, 2, 2)`-packing colorable. -/
@[expose] def fig3Graph : SimpleGraph (Fin 8) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0),
    (0, 4), (2, 6)]

/-- The `9`-vertex `(3, 0)`-saturated subcubic graph on the left of Figure 4 (`arXiv:2407.07424`),
which is `(1, 2^4)`-packing colorable and not `(1, 2^3)`-packing colorable. -/
@[expose] def fig4LeftGraph : SimpleGraph (Fin 9) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (0, 6), (6, 3), (1, 7), (7, 4), (2, 8), (8, 5)]

/-- Unfolding lemma for `fig4LeftGraph`. -/
lemma fig4LeftGraph_def :
    fig4LeftGraph =
      graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (0, 6), (6, 3), (1, 7), (7, 4), (2, 8), (8, 5)] := rfl

/-- The `13`-vertex `(3, 0)`-saturated subcubic graph on the right of Figure 4 (`arXiv:2407.07424`),
which is `(1, 2^4)`-packing colorable and not `(1, 2^3)`-packing colorable. -/
@[expose] def fig4RightGraph : SimpleGraph (Fin 13) :=
  graphOfEdges [(0, 6), (0, 7), (0, 8),
    (1, 6), (2, 7), (3, 7), (4, 8), (5, 8),
    (1, 9), (2, 9), (5, 9),
    (1, 10), (3, 10), (4, 10),
    (2, 11), (4, 11),
    (3, 12), (5, 12)]

/-- Unfolding lemma for `fig4RightGraph`. -/
lemma fig4RightGraph_def :
    fig4RightGraph =
      graphOfEdges [(0, 6), (0, 7), (0, 8),
        (1, 6), (2, 7), (3, 7), (4, 8), (5, 8),
        (1, 9), (2, 9), (5, 9),
        (1, 10), (3, 10), (4, 10),
        (2, 11), (4, 11),
        (3, 12), (5, 12)] := rfl

/-- The `7`-vertex `0`-saturated subcubic graph $2K_3^*$ obtained by joining two triangles by a
path of length two (`arXiv:2407.07424`, Table 1), which is not `(1, 1, 4)`-packing colorable. -/
@[expose] def twoK3BridgeGraph : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 6), (6, 4)]

/-- The `6`-vertex `1`-saturated subcubic graph (two triangles joined by an edge) witnessing that a
weak bad `3`-vertex (`0`) can have two adjacent bad siblings (`4` and `5`) under a maximum-`φ`,
minimum-`θ` independent set `{1, 2}` (`arXiv:2407.07424`, Section 2, Claim 2). -/
@[expose] def errataClaim12Graph : SimpleGraph (Fin 6) :=
  graphOfEdges [(0, 1), (0, 2), (0, 3), (2, 3), (1, 4), (1, 5), (4, 5)]

/-- Unfolding lemma for `errataClaim12Graph`. -/
lemma errataClaim12Graph_def :
    errataClaim12Graph =
      graphOfEdges [(0, 1), (0, 2), (0, 3), (2, 3), (1, 4), (1, 5), (4, 5)] := rfl

/-- The `12`-vertex `1`-saturated subcubic graph witnessing that a `3`-sib (`3`) of a
`γ`-maximizing bad set `B' = {3, 4}` can lie at distance `3` from a mid bad `3`-vertex (`0`), and
that the `IsP12Vertex` restriction in `badSibling_adj_of_ne` is sharp
(`arXiv:2407.07424`, Section 2, Claims 2 and 4(3)). -/
@[expose] def claim14CexGraph : SimpleGraph (Fin 12) :=
  graphOfEdges [
    (0, 1), (2, 3), (4, 5),
    (0, 6), (2, 6), (0, 7), (1, 7), (1, 8), (2, 8),
    (3, 9), (4, 9), (3, 10), (5, 10), (4, 11), (5, 11)
  ]

/-- Unfolding lemma for `claim14CexGraph`. -/
lemma claim14CexGraph_def :
    claim14CexGraph =
      graphOfEdges [
        (0, 1), (2, 3), (4, 5),
        (0, 6), (2, 6), (0, 7), (1, 7), (1, 8), (2, 8),
        (3, 9), (4, 9), (3, 10), (5, 10), (4, 11), (5, 11)
      ] := rfl

end NamedGraphs

end Papers.arxiv_2407_07424
