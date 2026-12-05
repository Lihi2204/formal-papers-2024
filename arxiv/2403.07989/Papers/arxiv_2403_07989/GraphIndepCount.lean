module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.Coxeter.Graph

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Independent Set Enumeration for Path, Cycle, and Type-`D_n` Coxeter Graphs

This module formalizes under standard Lean axioms the graph-theoretic independent-set
enumerations underlying the local and global counts of Boolean intervals in the weak Bruhat order
of classical and affine Coxeter groups from `arXiv:2403.07989`.

For a finite simple graph `G`, `indepTotalCard G` counts all independent vertex subsets of `G` and
`indepCardOfSize G k` counts independent subsets of fixed size `k`. We establish connected-component
multiplicativity and vertex-deletion recurrences, and evaluate these invariants on path graphs
`SimpleGraph.pathGraph n`, cycle graphs `SimpleGraph.cycleGraph m` (`2 ≤ m`), the faithful
type-`D_n` Coxeter graph `(typeDCoxeterMatrix n).graph`, and their induced subgraphs.

## Main declarations

* `Papers.arxiv_2403_07989.indepTotalCard`, `Papers.arxiv_2403_07989.indepCardOfSize`,
  `Papers.arxiv_2403_07989.indepTotalCard_eq_finprod_connectedComponent`,
  `Papers.arxiv_2403_07989.indepTotalCard_eq_prod_connectedComponent`.
* `Papers.arxiv_2403_07989.indepTotalCard_pathGraph`,
  `Papers.arxiv_2403_07989.card_indepSetFinset_pathGraph`,
  `Papers.arxiv_2403_07989.indepCardOfSize_pathGraph`,
  `Papers.arxiv_2403_07989.indepTotalCard_eq_finprod_fib_of_isAcyclic_of_degree_le_two`,
  `Papers.arxiv_2403_07989.indepTotalCard_induce_pathGraph`.
* `Papers.arxiv_2403_07989.indepTotalCard_cycleGraph`,
  `Papers.arxiv_2403_07989.isAcyclic_induce_cycleGraph_of_ne_univ`,
  `Papers.arxiv_2403_07989.indepTotalCard_induce_cycleGraph_of_ne_univ`.
* `Papers.arxiv_2403_07989.combChoose`, `Papers.arxiv_2403_07989.typeDSeq`,
  `Papers.arxiv_2403_07989.typeDNumGen`, `Papers.arxiv_2403_07989.typeDCoxeterMatrix`,
  `Papers.arxiv_2403_07989.indepTotalCard_typeDCoxeterGraph`,
  `Papers.arxiv_2403_07989.card_indepSetFinset_typeDCoxeterGraph`,
  `Papers.arxiv_2403_07989.indepCardOfSize_typeDCoxeterGraph`,
  `Papers.arxiv_2403_07989.HasDegThreeVertex`, `Papers.arxiv_2403_07989.degThreeCompCard`,
  `Papers.arxiv_2403_07989.indepTotalCard_induce_typeDCoxeterGraph`.

## Source correspondence

* Section 3.1, paragraph preceding Theorem 3.2 & Lemma 3.3 —
  `indepTotalCard_eq_prod_connectedComponent`, `indepTotalCard_pathGraph`,
  `indepTotalCard_induce_pathGraph`, `card_indepSetFinset_pathGraph`, `indepCardOfSize_pathGraph`.
* Section 3.3, Figure 5, Lemma 3.11, Theorem 3.12,
  and Lemma 3.13 — `typeDCoxeterMatrix`,
  `typeDSeq`, `indepTotalCard_typeDCoxeterGraph`, `indepTotalCard_induce_typeDCoxeterGraph`,
  `card_indepSetFinset_typeDCoxeterGraph`, `indepCardOfSize_typeDCoxeterGraph`.
* Section 4, Corollaries 4.1–4.3 (`\tilde{A}_n`, `\tilde{B}_n`, `\tilde{C}_n`) —
  `indepTotalCard_cycleGraph`, `indepTotalCard_induce_cycleGraph_of_ne_univ`,
  `indepTotalCard_induce_typeDCoxeterGraph`, `indepTotalCard_induce_pathGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07989

/-! ### Section 1: General Finite-Graph Independent-Set Counts and Component Products -/

/-- Total number of independent vertex subsets of a simple graph `G`. -/
noncomputable def indepTotalCard {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {I : Set V // G.IsIndepSet I}

/-- Explicit unfolding of `indepTotalCard`. -/
theorem indepTotalCard_def {V : Type*} (G : SimpleGraph V) :
    indepTotalCard G = Nat.card {I : Set V // G.IsIndepSet I} := by rfl

/-- Number of independent vertex subsets of fixed size `k` in a simple graph `G`. -/
noncomputable def indepCardOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {I : Finset V // G.IsNIndepSet k I}

/-- Explicit unfolding of `indepCardOfSize`. -/
theorem indepCardOfSize_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    indepCardOfSize G k = Nat.card {I : Finset V // G.IsNIndepSet k I} := by rfl

/-- On a finite decidable graph, `indepCardOfSize G k` agrees with `(G.indepSetFinset k).card`. -/
theorem indepCardOfSize_eq_card_indepSetFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    indepCardOfSize G k = (G.indepSetFinset k).card := by
  rw [indepCardOfSize_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ G.mem_indepSetFinset_iff.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- On a finite vertex type, `indepTotalCard G` counts `Finset V` independent sets. -/
theorem indepTotalCard_eq_natCard_finset {V : Type*} [Finite V] (G : SimpleGraph V) :
    indepTotalCard G = Nat.card {I : Finset V // G.IsIndepSet (I : Set V)} := by
  let _ := Fintype.ofFinite V
  classical
  exact Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.toFinset, by simpa using I.2⟩
      invFun := fun J ↦ ⟨(J.1 : Set V), J.2⟩
      left_inv := fun I ↦ Subtype.ext (Set.coe_toFinset I.1)
      right_inv := fun _ ↦ Subtype.ext (by simp) }

private theorem indepCardOfSize_eq_natCard_set {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) : indepCardOfSize G k = Nat.card {I : Set V // G.IsIndepSet I ∧ I.ncard = k} := by
  let _ := Fintype.ofFinite V
  classical
  exact Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨(I : Set V), hI.isIndepSet, by simp [hI.card_eq]⟩
      invFun := fun ⟨S, hS, hc⟩ ↦ ⟨S.toFinset, ⟨by simpa using hS, by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, hc]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Set.coe_toFinset S) }

/-- Every graph has exactly one independent subset of size `0`, namely `∅`. -/
@[simp]
theorem indepCardOfSize_zero {V : Type*} (G : SimpleGraph V) : indepCardOfSize G 0 = 1 := by
  rw [indepCardOfSize_def]
  have : Unique {I : Finset V // G.IsNIndepSet 0 I} :=
    ⟨⟨∅, ⟨by simp, rfl⟩⟩, fun ⟨_, hI⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hI.card_eq)⟩
  exact Nat.card_unique

/-- No independent subset of `G` has cardinality exceeding `Fintype.card V`. -/
theorem indepCardOfSize_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : indepCardOfSize G k = 0 := by
  classical
  rw [indepCardOfSize_eq_card_indepSetFinset, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro I hI
  have := Finset.card_le_univ I
  have := (G.mem_indepSetFinset_iff.mp hI).card_eq
  omega

/-- On an empty vertex type, the empty set is the unique independent subset. -/
@[simp]
theorem indepTotalCard_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    indepTotalCard G = 1 := by
  rw [indepTotalCard_def]
  have : Unique {I : Set V // G.IsIndepSet I} :=
    ⟨⟨∅, by simp⟩, fun ⟨I, _⟩ ↦ Subtype.ext (Set.eq_empty_of_isEmpty I)⟩
  exact Nat.card_unique

/-- Total independent sets decompose by cardinality from `0` through `Fintype.card V`. -/
theorem indepTotalCard_eq_sum_indepCardOfSize {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepTotalCard G = ∑ k ∈ Finset.range (Fintype.card V + 1), indepCardOfSize G k := by
  classical
  rw [indepTotalCard_eq_natCard_finset]
  let A : Finset (Finset V) := Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  have hcard : Nat.card {I : Finset V // G.IsIndepSet (I : Set V)} = A.card := by
    have e : {I : Finset V // G.IsIndepSet (I : Set V)} ≃ {I : Finset V // I ∈ A} :=
      Equiv.subtypeEquivRight fun I ↦ by simp [A]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpart : A.card = ∑ k ∈ Finset.range (Fintype.card V + 1), (A.filter (·.card = k)).card := by
    symm
    refine (Finset.sum_card_fiberwise_eq_card_filter A (Finset.range (Fintype.card V + 1))
      Finset.card).trans (congrArg Finset.card ?_)
    ext I
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_iff_left_iff_imp]
    exact fun _ ↦ Finset.card_le_univ I
  rw [hcard, hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [indepCardOfSize_eq_card_indepSetFinset]
  congr 1; ext I; simp [A, SimpleGraph.isNIndepSet_iff]

/-- Graph isomorphisms preserve the total number of independent vertex subsets. -/
theorem indepTotalCard_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    indepTotalCard G = indepTotalCard H := by
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨e '' I, ?_⟩
      invFun := fun ⟨J, hJ⟩ ↦ ⟨e.symm '' J, ?_⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hI hx hy (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hJ hx hy (fun h ↦ hne (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve the number of independent vertex subsets of each size `k`. -/
theorem indepCardOfSize_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : indepCardOfSize G k = indepCardOfSize H k := by
  let eqv : V ≃ W := e.toEquiv
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I.map eqv.toEmbedding, ⟨?_, by simp [hI.card_eq]⟩⟩
      invFun := fun ⟨J, hJ⟩ ↦ ⟨J.map eqv.symm.toEmbedding, ⟨?_, by simp [hJ.card_eq]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }
  · intro a ha b hb hne hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha, hb with ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact hI.isIndepSet hx hy (fun h ↦ hne (congrArg eqv h)) (e.map_adj_iff.mp hadj)
  · intro a ha b hb hne hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha, hb with ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact hJ.isIndepSet hx hy (fun h ↦ hne (congrArg eqv.symm h)) (e.symm.map_adj_iff.mp hadj)

private theorem vertexSplit_image_of_notMem {V : Type*} {v : V} {I : Set V} (h : v ∉ I) :
    Subtype.val '' (Subtype.val ⁻¹' I : Set ({v}ᶜ : Set V)) = I := by
  ext z; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hu, huz⟩ ↦ huz ▸ hu, fun hz ↦ ⟨⟨z, fun hv ↦ h (hv ▸ hz)⟩, hz, rfl⟩⟩

private theorem vertexSplit_insert_of_mem {V : Type*} {G : SimpleGraph V} {v : V} {I : Set V}
    (hI : G.IsIndepSet I) (hv : v ∈ I) :
    insert v (Subtype.val '' (Subtype.val ⁻¹' I : Set (({v} ∪ G.neighborSet v)ᶜ : Set V))) = I := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
  refine ⟨by rintro (rfl | ⟨_, hu, rfl⟩) <;> assumption, fun hz ↦ ?_⟩
  rcases eq_or_ne z v with rfl | hzv
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨z, fun h ↦ h.elim hzv (hI hv hz hzv.symm)⟩, hz, rfl⟩

private noncomputable def indepVertexSplitEquiv {V : Type*} (G : SimpleGraph V) (v : V) :
    {I : Set V // G.IsIndepSet I} ≃
      {J : Set ({v}ᶜ : Set V) // (G.induce {v}ᶜ).IsIndepSet J} ⊕
        {J : Set (({v} ∪ G.neighborSet v)ᶜ : Set V) //
          (G.induce ({v} ∪ G.neighborSet v)ᶜ).IsIndepSet J} := by
  classical
  exact
    { toFun := fun ⟨I, hI⟩ ↦
        if v ∈ I then
          Sum.inr ⟨Subtype.val ⁻¹' I, fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne)⟩
        else
          Sum.inl ⟨Subtype.val ⁻¹' I, fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne)⟩
      invFun
        | Sum.inl ⟨J, hJ⟩ => ⟨Subtype.val '' J, by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
            exact hJ hx hy (fun h ↦ hne (congrArg Subtype.val h))⟩
        | Sum.inr ⟨J, hJ⟩ => ⟨insert v (Subtype.val '' J), by
            rintro a (rfl | ⟨x, hx, rfl⟩) b (rfl | ⟨y, hy, rfl⟩) hab hadj
            · exact hab rfl
            · exact y.2 (Or.inr hadj)
            · exact x.2 (Or.inr hadj.symm)
            · exact hJ hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj⟩
      left_inv := fun ⟨I, hI⟩ ↦ by
        dsimp only; split_ifs with hv
        · exact Subtype.ext (vertexSplit_insert_of_mem hI hv)
        · exact Subtype.ext (vertexSplit_image_of_notMem hv)
      right_inv
        | Sum.inl ⟨J, _⟩ => by
          have hv : v ∉ Subtype.val '' J := by rintro ⟨u, _, h⟩; exact u.2 h
          simp only [hv, ↓reduceIte, Sum.inl.injEq]
          exact Subtype.ext (Set.preimage_image_eq J Subtype.val_injective)
        | Sum.inr ⟨J, _⟩ => by
          simp only [Set.mem_insert v _, ↓reduceIte, Sum.inr.injEq]
          apply Subtype.ext; ext u
          simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image, Subtype.coe_inj,
            exists_eq_right]
          exact ⟨fun h ↦ h.resolve_left fun huv ↦ u.2 (Or.inl huv), Or.inr⟩ }

private theorem indepTotalCard_eq_add_of_vertex {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) : indepTotalCard G = indepTotalCard (G.induce {v}ᶜ) +
      indepTotalCard (G.induce ({v} ∪ G.neighborSet v)ᶜ) := by
  rw [indepTotalCard_def, indepTotalCard_def, indepTotalCard_def,
    Nat.card_congr (indepVertexSplitEquiv G v), Nat.card_sum]

private theorem indepCardOfSize_succ_eq_add_of_vertex {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) (k : ℕ) : indepCardOfSize G (k + 1) =
      indepCardOfSize (G.induce {v}ᶜ) (k + 1) +
        indepCardOfSize (G.induce ({v} ∪ G.neighborSet v)ᶜ) k := by
  classical
  rw [indepCardOfSize_eq_natCard_set, indepCardOfSize_eq_natCard_set,
    indepCardOfSize_eq_natCard_set, ← Nat.card_sum]
  have hnv (J : Set (({v} ∪ G.neighborSet v)ᶜ : Set V)) : v ∉ Subtype.val '' J :=
    fun ⟨u, _, h⟩ ↦ u.2 (Or.inl h)
  refine Nat.card_congr
    { toFun := fun ⟨I, hI, hc⟩ ↦
        if hv : v ∈ I then
          Sum.inr ⟨Subtype.val ⁻¹' I, ⟨fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne), by
            have hq := congrArg Set.ncard (vertexSplit_insert_of_mem hI hv)
            rw [Set.ncard_insert_of_notMem (hnv _),
              Set.ncard_image_of_injective _ Subtype.val_injective, hc] at hq; omega⟩⟩
        else
          Sum.inl ⟨Subtype.val ⁻¹' I, ⟨fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne), by
            have hq := congrArg Set.ncard (vertexSplit_image_of_notMem hv)
            rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hc] at hq⟩⟩
      invFun
        | Sum.inl ⟨J, hJ, hc⟩ => ⟨Subtype.val '' J,
            ⟨((indepVertexSplitEquiv G v).symm (.inl ⟨J, hJ⟩)).2, by
              rw [Set.ncard_image_of_injective J Subtype.val_injective, hc]⟩⟩
        | Sum.inr ⟨J, hJ, hc⟩ => ⟨insert v (Subtype.val '' J),
            ⟨((indepVertexSplitEquiv G v).symm (.inr ⟨J, hJ⟩)).2, by
              rw [Set.ncard_insert_of_notMem (hnv J),
                Set.ncard_image_of_injective J Subtype.val_injective, hc]⟩⟩
      left_inv := fun ⟨I, hI, _⟩ ↦ by
        dsimp only; split_ifs with hv
        · exact Subtype.ext (vertexSplit_insert_of_mem hI hv)
        · exact Subtype.ext (vertexSplit_image_of_notMem hv)
      right_inv
        | Sum.inl ⟨J, _, _⟩ => by
          simp only [show v ∉ Subtype.val '' J from fun ⟨u, _, h⟩ ↦ u.2 h, ↓reduceDIte,
            Sum.inl.injEq]
          exact Subtype.ext (Set.preimage_image_eq J Subtype.val_injective)
        | Sum.inr ⟨J, _, _⟩ => by
          simp only [Set.mem_insert v _, ↓reduceDIte, Sum.inr.injEq]; apply Subtype.ext; ext u
          simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image, Subtype.coe_inj,
            exists_eq_right]
          exact ⟨fun h ↦ h.resolve_left fun huv ↦ u.2 (Or.inl huv), Or.inr⟩ }

/-- The neighbor-set cardinality of a vertex `x` inside its connected component `c` agrees with its
neighbor-set cardinality in the ambient graph `G`. -/
theorem ncard_neighborSet_toSimpleGraph {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (x : c) :
    (c.toSimpleGraph.neighborSet x).ncard = (G.neighborSet (x : V)).ncard := by
  have himg : Subtype.val '' (c.toSimpleGraph.neighborSet x) = G.neighborSet (x : V) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    refine ⟨?_, fun hadj ↦
      ⟨⟨w, c.mem_supp_of_adj_mem_supp x.2 hadj⟩, (c.toSimpleGraph_adj x.2 _).mpr hadj, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (c.toSimpleGraph_adj x.2 y.2).mp hy
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private def indepSetConnectedComponentEquiv {V : Type*} (G : SimpleGraph V) :
    {I : Set V // G.IsIndepSet I} ≃
      ∀ c : G.ConnectedComponent, {J : Set c // c.toSimpleGraph.IsIndepSet J} where
  toFun I c := ⟨{x : c | (x : V) ∈ I.1}, fun x hx y hy hne hadj ↦
    I.2 hx hy (Subtype.coe_ne_coe.mpr hne) ((c.toSimpleGraph_adj x.2 y.2).mp hadj)⟩
  invFun f :=
    ⟨{v : V | ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩ ∈
        (f (G.connectedComponentMk v)).1}, by
      have mem_iff {c : G.ConnectedComponent} {w : V} (hw : w ∈ c) :
          (⟨w, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩ ∈
            (f (G.connectedComponentMk w)).1) ↔ (⟨w, hw⟩ : c) ∈ (f c).1 := by
        change w ∈ c.supp at hw; rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
        subst hw; rfl
      intro u hu v hv huv hadj
      let c := G.connectedComponentMk u
      have hu_c : u ∈ c := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hv_c : v ∈ c := c.mem_supp_of_adj_mem_supp hu_c hadj
      exact (f c).2 ((mem_iff hu_c).mp hu) ((mem_iff hv_c).mp hv)
        (fun h ↦ huv (congrArg Subtype.val h)) ((c.toSimpleGraph_adj hu_c hv_c).mpr hadj)⟩
  left_inv _ := Subtype.ext rfl
  right_inv f := by
    ext c ⟨w, hw⟩; change w ∈ c.supp at hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw; subst hw; rfl

/-- Connected-component product formula (`Finset.prod` form): on a finite graph `G`, the number of
independent sets equals the product of the independent-set counts of its connected components. -/
theorem indepTotalCard_eq_prod_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    indepTotalCard G = ∏ c : G.ConnectedComponent, indepTotalCard c.toSimpleGraph := by
  classical
  let _ := Fintype.ofFinite {I : Set V // G.IsIndepSet I}
  let _ := fun c : G.ConnectedComponent ↦
    Fintype.ofFinite {J : Set c // c.toSimpleGraph.IsIndepSet J}
  simp only [indepTotalCard_def, Nat.card_eq_fintype_card, ← Fintype.card_pi]
  exact Fintype.card_congr (indepSetConnectedComponentEquiv G)

/-- Connected-component product formula (`finprod` form): on a finite graph `G`, the number of
independent sets equals `∏ᶠ c, indepTotalCard c.toSimpleGraph`. -/
theorem indepTotalCard_eq_finprod_connectedComponent {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    indepTotalCard G = ∏ᶠ c : G.ConnectedComponent, indepTotalCard c.toSimpleGraph := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [indepTotalCard_eq_prod_connectedComponent, finprod_eq_prod_of_fintype]

/-! ### Section 2: Path Graphs and Acyclic Maximum-Degree-Two Forests -/

private def induceIntervalIsoPathGraph {N : ℕ} (G : SimpleGraph (Fin N)) (U : Set (Fin N))
    (c m : ℕ) (hcm : c + m ≤ N)
    (hmem : ∀ x : Fin N, x ∈ U ↔ c ≤ (x : ℕ) ∧ (x : ℕ) < c + m)
    (hadj : ∀ x y : Fin N, x ∈ U → y ∈ U →
      (G.Adj x y ↔ (x : ℕ) + 1 = (y : ℕ) ∨ (y : ℕ) + 1 = (x : ℕ))) :
    G.induce U ≃g SimpleGraph.pathGraph m where
  toFun u := ⟨u.1.val - c, by have := (hmem u.1).mp u.2; omega⟩
  invFun i := ⟨⟨i.val + c, by omega⟩, (hmem _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  left_inv u := by ext; have := (hmem u.1).mp u.2; dsimp only; omega
  right_inv i := by ext; dsimp only; omega
  map_rel_iff' := fun {u v} ↦ by
    change (SimpleGraph.pathGraph m).Adj ⟨u.1.val - c, _⟩ ⟨v.1.val - c, _⟩ ↔ G.Adj u.1 v.1
    rw [SimpleGraph.pathGraph_adj, hadj u.1 v.1 u.2 v.2]
    dsimp only
    have := (hmem u.1).mp u.2; have := (hmem v.1).mp v.2; omega

private def pathGraphDropLastIso (n : ℕ) :
    (SimpleGraph.pathGraph (n + 2)).induce ({Fin.last (n + 1)}ᶜ : Set (Fin (n + 2))) ≃g
      SimpleGraph.pathGraph (n + 1) :=
  induceIntervalIsoPathGraph _ _ 0 (n + 1) (by omega)
    (fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last]; omega)
    (fun _ _ _ _ ↦ SimpleGraph.pathGraph_adj)

private def pathGraphDropLastTwoIso (n : ℕ) :
    (SimpleGraph.pathGraph (n + 2)).induce
        (({Fin.last (n + 1)} ∪
          (SimpleGraph.pathGraph (n + 2)).neighborSet (Fin.last (n + 1)))ᶜ :
          Set (Fin (n + 2))) ≃g SimpleGraph.pathGraph n :=
  induceIntervalIsoPathGraph _ _ 0 n (by omega)
    (fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
        SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.val_last]
      omega)
    (fun _ _ _ _ ↦ SimpleGraph.pathGraph_adj)

/-- The total number of independent vertex subsets of `SimpleGraph.pathGraph n` is
`Nat.fib (n + 2)`. -/
theorem indepTotalCard_pathGraph (n : ℕ) :
    indepTotalCard (SimpleGraph.pathGraph n) = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [indepTotalCard_of_isEmpty]; rfl
  | one =>
    rw [indepTotalCard_eq_natCard_finset]
    have hall : ∀ I : Finset (Fin 1), (SimpleGraph.pathGraph 1).IsIndepSet (I : Set (Fin 1)) :=
      fun _ x _ y _ hne _ ↦ hne (Subsingleton.elim x y)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]; rfl
  | more m ih0 ih1 =>
    rw [indepTotalCard_eq_add_of_vertex _ (Fin.last (m + 1)),
      indepTotalCard_congr (pathGraphDropLastIso m),
      indepTotalCard_congr (pathGraphDropLastTwoIso m), ih1, ih0, add_comm, ← Nat.fib_add_two]

private theorem indepCardOfSize_pathGraph_step (n k : ℕ) :
    indepCardOfSize (SimpleGraph.pathGraph (n + 2)) (k + 1) =
      indepCardOfSize (SimpleGraph.pathGraph (n + 1)) (k + 1) +
        indepCardOfSize (SimpleGraph.pathGraph n) k := by
  rw [indepCardOfSize_succ_eq_add_of_vertex _ (Fin.last (n + 1)) k,
    indepCardOfSize_congr (pathGraphDropLastIso n),
    indepCardOfSize_congr (pathGraphDropLastTwoIso n)]

/-- For `0 ≤ k ≤ n`, the path graph on `n` vertices has `(n + 1 - k).choose k` independent sets of
size `k`. -/
theorem card_indepSetFinset_pathGraph {n k : ℕ} (hk : k ≤ n) :
    ((SimpleGraph.pathGraph n).indepSetFinset k).card = (n + 1 - k).choose k := by
  rw [← indepCardOfSize_eq_card_indepSetFinset]
  induction n using Nat.twoStepInduction generalizing k with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | one =>
    rcases k with _ | _ | k
    · simp
    · rw [indepCardOfSize_eq_card_indepSetFinset]; decide
    · omega
  | more m ih0 ih1 =>
    rcases k with _ | k
    · simp
    · rw [indepCardOfSize_pathGraph_step, show m + 2 + 1 - (k + 1) = (m + 1 - k) + 1 by omega,
        Nat.choose_succ_succ']
      rcases eq_or_lt_of_le hk with hkeq | hklt
      · have hk_eq : k = m + 1 := by omega
        subst hk_eq
        rw [indepCardOfSize_of_card_lt _ (by simp), indepCardOfSize_of_card_lt _ (by simp),
          show m + 1 - (m + 1) = 0 by omega]; simp
      · rw [ih1 (by omega), ih0 (by omega),
          show m + 1 + 1 - (k + 1) = m + 1 - k by omega, add_comm]

/-- For all `n, k : ℕ`, the path graph on `n` vertices has `(n + 1 - k).choose k` independent sets
of size `k`. -/
theorem indepCardOfSize_pathGraph (n k : ℕ) :
    indepCardOfSize (SimpleGraph.pathGraph n) k = (n + 1 - k).choose k := by
  rcases le_or_gt k n with hk | hnk
  · rw [indepCardOfSize_eq_card_indepSetFinset, card_indepSetFinset_pathGraph hk]
  · rw [indepCardOfSize_of_card_lt _ (by simpa using hnk)]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Every connected component of a finite acyclic graph of maximum degree at most `2` is isomorphic
to `SimpleGraph.pathGraph` on as many vertices as the component contains. -/
theorem nonempty_iso_pathGraph_connectedComponent_of_isAcyclic_of_degree_le_two {V : Type*}
    [Finite V] {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 2) (c : G.ConnectedComponent) :
    Nonempty (c.toSimpleGraph ≃g SimpleGraph.pathGraph (Nat.card c)) := by
  let _ := Fintype.ofFinite c
  classical
  rw [Nat.card_eq_fintype_card]
  refine (hacyc.isTree_connectedComponent c).nonempty_iso_pathGraph_of_degree_le_two fun x ↦ ?_
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_toSimpleGraph]
  exact hdeg x.1

/-- On any finite acyclic graph of maximum degree at most `2`, each connected component `c` has
`Nat.fib (Nat.card c + 2)` independent sets. -/
theorem indepTotalCard_connectedComponent_of_isAcyclic_of_degree_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 2)
    (c : G.ConnectedComponent) :
    indepTotalCard c.toSimpleGraph = Nat.fib (Nat.card c + 2) := by
  obtain ⟨e⟩ := nonempty_iso_pathGraph_connectedComponent_of_isAcyclic_of_degree_le_two hacyc hdeg c
  rw [indepTotalCard_congr e, indepTotalCard_pathGraph]

/-- On any finite acyclic graph of maximum degree at most `2`, the total number of independent sets
is `∏ c, Nat.fib (Nat.card c + 2)` over its connected components (`Finset.prod` form). -/
theorem indepTotalCard_eq_prod_fib_of_isAcyclic_of_degree_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] (hacyc : G.IsAcyclic)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 2) :
    indepTotalCard G = ∏ c : G.ConnectedComponent, Nat.fib (Nat.card c + 2) := by
  rw [indepTotalCard_eq_prod_connectedComponent]
  exact Finset.prod_congr rfl fun c _ ↦
    indepTotalCard_connectedComponent_of_isAcyclic_of_degree_le_two hacyc hdeg c

/-- On any finite acyclic graph of maximum degree at most `2`, the total number of independent sets
is `∏ᶠ c, Nat.fib (Nat.card c + 2)` over its connected components (`finprod` form). -/
theorem indepTotalCard_eq_finprod_fib_of_isAcyclic_of_degree_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 2) :
    indepTotalCard G = ∏ᶠ c : G.ConnectedComponent, Nat.fib (Nat.card c + 2) := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [indepTotalCard_eq_prod_fib_of_isAcyclic_of_degree_le_two hacyc hdeg,
    finprod_eq_prod_of_fintype]

private theorem ncard_neighborSet_induce_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (U : Set V) (u : U) :
    ((G.induce U).neighborSet u).ncard ≤ (G.neighborSet (u : V)).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hv

private theorem ncard_neighborSet_cycleGraph_le_two (m : ℕ) (x : Fin m) :
    ((SimpleGraph.cycleGraph m).neighborSet x).ncard ≤ 2 := by
  rcases m with _ | _ | k
  · exact x.elim0
  · simp [SimpleGraph.cycleGraph_one_eq_bot]
  · rw [SimpleGraph.cycleGraph_neighborSet]; exact (Set.ncard_insert_le _ _).trans (by simp)

private theorem ncard_neighborSet_pathGraph_le_two (n : ℕ) (x : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet x).ncard ≤ 2 :=
  (Set.ncard_le_ncard fun _ hy ↦ SimpleGraph.pathGraph_le_cycleGraph hy).trans
    (ncard_neighborSet_cycleGraph_le_two n x)

/-- For any vertex subset `U : Set (Fin n)`, the number of independent sets of the induced subgraph
`(SimpleGraph.pathGraph n).induce U` is `∏ᶠ c, Nat.fib (Nat.card c + 2)` (`finprod` form). -/
theorem indepTotalCard_induce_pathGraph (n : ℕ) (U : Set (Fin n)) :
    indepTotalCard ((SimpleGraph.pathGraph n).induce U) =
      ∏ᶠ c : ((SimpleGraph.pathGraph n).induce U).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  indepTotalCard_eq_finprod_fib_of_isAcyclic_of_degree_le_two
    ((SimpleGraph.isAcyclic_pathGraph n).induce U) fun u ↦
      (ncard_neighborSet_induce_le _ U u).trans (ncard_neighborSet_pathGraph_le_two n u.1)

/-- For any vertex subset `U : Set (Fin n)`, the number of independent sets of the induced subgraph
`(SimpleGraph.pathGraph n).induce U` is `∏ c, Nat.fib (Nat.card c + 2)` (`Finset.prod` form). -/
theorem indepTotalCard_induce_pathGraph_prod (n : ℕ) (U : Set (Fin n))
    [Fintype ((SimpleGraph.pathGraph n).induce U).ConnectedComponent] :
    indepTotalCard ((SimpleGraph.pathGraph n).induce U) =
      ∏ c : ((SimpleGraph.pathGraph n).induce U).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [indepTotalCard_induce_pathGraph, finprod_eq_prod_of_fintype]

/-! ### Section 3: Cycle Graphs and Proper Induced Subgraphs -/

private theorem cycleGraph_adj_of_pos {n : ℕ} {x y : Fin (n + 3)} (hx : 1 ≤ (x : ℕ))
    (hy : 1 ≤ (y : ℕ)) :
    (SimpleGraph.cycleGraph (n + 3)).Adj x y ↔ (x : ℕ) + 1 = (y : ℕ) ∨ (y : ℕ) + 1 = (x : ℕ) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hxlt := x.isLt; have hylt := y.isLt
  have h1 : (x - y).val =
      if (y : ℕ) ≤ (x : ℕ) then (x : ℕ) - (y : ℕ) else n + 3 + (x : ℕ) - (y : ℕ) := by
    split_ifs with h
    · exact Fin.sub_val_of_le (Fin.le_def.mpr h)
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (not_le.mp h))]
  have h2 : (y - x).val =
      if (x : ℕ) ≤ (y : ℕ) then (y : ℕ) - (x : ℕ) else n + 3 + (y : ℕ) - (x : ℕ) := by
    split_ifs with h
    · exact Fin.sub_val_of_le (Fin.le_def.mpr h)
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (not_le.mp h))]
  rw [h1, h2]; split_ifs <;> omega

private theorem cycleGraph_adj_succ {n : ℕ} (x y : Fin (n + 2)) :
    (SimpleGraph.cycleGraph (n + 3)).Adj x.succ y.succ ↔
      (SimpleGraph.pathGraph (n + 2)).Adj x y := by
  rw [cycleGraph_adj_of_pos (by simp) (by simp), SimpleGraph.pathGraph_adj]
  simp only [Fin.val_succ]; omega

private def cycleGraphDropZeroIso (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).induce ({(0 : Fin (n + 3))}ᶜ : Set (Fin (n + 3))) ≃g
      SimpleGraph.pathGraph (n + 2) :=
  induceIntervalIsoPathGraph _ _ 1 (n + 2) (by omega)
    (fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]; omega)
    (fun x y hx hy ↦ cycleGraph_adj_of_pos
      (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero] at hx
          omega)
      (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero] at hy
          omega))

private def cycleGraphDropClosedZeroIso (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).induce
        (({(0 : Fin (n + 3))} ∪ (SimpleGraph.cycleGraph (n + 3)).neighborSet 0)ᶜ :
          Set (Fin (n + 3))) ≃g SimpleGraph.pathGraph n := by
  have hm1 : ((0 : Fin (n + 3)) - 1).val = n + 2 := by
    have hlt : (0 : Fin (n + 3)) < 1 := by simp
    rw [Fin.coe_sub_iff_lt.mpr hlt]; simp
  refine induceIntervalIsoPathGraph _ _ 2 n (by omega) (fun x ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [SimpleGraph.cycleGraph_neighborSet]
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff, Fin.val_zero, zero_add, hm1, Fin.val_one]
    omega
  · rw [SimpleGraph.cycleGraph_neighborSet] at hx hy
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff, Fin.val_zero] at hx hy
    exact cycleGraph_adj_of_pos (by omega) (by omega)

/-- For every `m ≥ 2`, the total number of independent sets of the cycle graph
`SimpleGraph.cycleGraph m` equals the companion Lucas number `Nat.lucas m`. -/
theorem indepTotalCard_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    indepTotalCard (SimpleGraph.cycleGraph m) = Nat.lucas m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rcases k with _ | n
  · rw [indepTotalCard_eq_sum_indepCardOfSize]
    have h1 : indepCardOfSize (SimpleGraph.cycleGraph 2) 1 = 2 := by
      rw [indepCardOfSize_eq_card_indepSetFinset]; decide
    have h2 : indepCardOfSize (SimpleGraph.cycleGraph 2) 2 = 0 := by
      rw [indepCardOfSize_eq_card_indepSetFinset]; decide
    simp [Finset.sum_range_succ, h1, h2]
  · rw [indepTotalCard_eq_add_of_vertex _ (0 : Fin (n + 3)),
      indepTotalCard_congr (cycleGraphDropZeroIso n),
      indepTotalCard_congr (cycleGraphDropClosedZeroIso n),
      indepTotalCard_pathGraph, indepTotalCard_pathGraph, add_comm]
    exact (Nat.lucas_succ_eq_fib_add_fib_add_two (n + 2)).symm

/-- Every proper induced subgraph of `SimpleGraph.cycleGraph m` (`2 ≤ m`, `U ≠ Set.univ`) is
acyclic. -/
theorem isAcyclic_induce_cycleGraph_of_ne_univ {m : ℕ} (hm : 2 ≤ m) {U : Set (Fin m)}
    (hU : U ≠ Set.univ) : ((SimpleGraph.cycleGraph m).induce U).IsAcyclic := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rcases k with _ | n
  · exact SimpleGraph.IsAcyclic.of_card_le_two ((Set.encard_le_card (s := U)).trans (by simp))
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (n + 3), x₀ ∉ U := by
      by_contra! hall; exact hU (Set.eq_univ_of_forall hall)
    have hne : ∀ u : U, u.1 - x₀ ≠ 0 := fun u h ↦ hx₀ ((sub_eq_zero.mp h) ▸ u.2)
    let emb : (SimpleGraph.cycleGraph (n + 3)).induce U ↪g SimpleGraph.pathGraph (n + 2) :=
      { toFun := fun u ↦ (u.1 - x₀).pred (hne u)
        inj' := fun ⦃_ _⦄ h ↦ Subtype.ext (by simpa [Fin.succ_pred] using congrArg Fin.succ h)
        map_rel_iff' := fun {u v} ↦ by
          change (SimpleGraph.pathGraph (n + 2)).Adj ((u.1 - x₀).pred (hne u))
              ((v.1 - x₀).pred (hne v)) ↔
            (SimpleGraph.cycleGraph (n + 3)).Adj u.1 v.1
          rw [← cycleGraph_adj_succ, Fin.succ_pred, Fin.succ_pred]
          simp [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right] }
    exact (SimpleGraph.isAcyclic_pathGraph (n + 2)).embedding emb

/-- Every proper induced subgraph of `SimpleGraph.cycleGraph m` (`2 ≤ m`, `U ≠ Set.univ`) has
total independent-set count equal to `∏ᶠ c, Nat.fib (Nat.card c + 2)` (`finprod` form). -/
theorem indepTotalCard_induce_cycleGraph_of_ne_univ {m : ℕ} (hm : 2 ≤ m) {U : Set (Fin m)}
    (hU : U ≠ Set.univ) :
    indepTotalCard ((SimpleGraph.cycleGraph m).induce U) =
      ∏ᶠ c : ((SimpleGraph.cycleGraph m).induce U).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  indepTotalCard_eq_finprod_fib_of_isAcyclic_of_degree_le_two
    (isAcyclic_induce_cycleGraph_of_ne_univ hm hU) fun u ↦
      (ncard_neighborSet_induce_le _ U u).trans (ncard_neighborSet_cycleGraph_le_two m u.1)

/-- Every proper induced subgraph of `SimpleGraph.cycleGraph m` (`2 ≤ m`, `U ≠ Set.univ`) has
total independent-set count equal to `∏ c, Nat.fib (Nat.card c + 2)` (`Finset.prod` form). -/
theorem indepTotalCard_induce_cycleGraph_prod_of_ne_univ {m : ℕ} (hm : 2 ≤ m) {U : Set (Fin m)}
    [Fintype ((SimpleGraph.cycleGraph m).induce U).ConnectedComponent] (hU : U ≠ Set.univ) :
    indepTotalCard ((SimpleGraph.cycleGraph m).induce U) =
      ∏ c : ((SimpleGraph.cycleGraph m).induce U).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [indepTotalCard_induce_cycleGraph_of_ne_univ hm hU, finprod_eq_prod_of_fintype]

/-! ### Section 4: Type-`D_n` Coxeter Matrix, Graph, `combChoose`, `typeDSeq`, and Counts -/

/-- Extended combinatorial binomial coefficient on integers: equals `m.toNat.choose r.toNat` when
`0 ≤ m` and `0 ≤ r`, and `0` otherwise. -/
def combChoose (m r : ℤ) : ℕ :=
  if 0 ≤ m ∧ 0 ≤ r then m.toNat.choose r.toNat else 0

/-- Explicit unfolding of `combChoose`. -/
theorem combChoose_def (m r : ℤ) :
    combChoose m r = if 0 ≤ m ∧ 0 ≤ r then m.toNat.choose r.toNat else 0 := by rfl

/-- `combChoose` agrees with `Nat.choose` on cast natural numbers. -/
@[simp, grind =]
theorem combChoose_natCast (m r : ℕ) : combChoose (m : ℤ) (r : ℤ) = m.choose r := by
  simp [combChoose]

/-- `combChoose m r` vanishes when `m < 0`. -/
theorem combChoose_of_neg_left {m : ℤ} (hm : m < 0) (r : ℤ) : combChoose m r = 0 := by
  rw [combChoose_def]; split_ifs <;> omega

/-- `combChoose m r` vanishes when `r < 0`. -/
theorem combChoose_of_neg_right (m : ℤ) {r : ℤ} (hr : r < 0) : combChoose m r = 0 := by
  rw [combChoose_def]; split_ifs <;> omega

/-- `combChoose m r` vanishes whenever `m < r`. -/
theorem combChoose_of_lt {m r : ℤ} (h : m < r) : combChoose m r = 0 := by
  rw [combChoose_def]; split_ifs with hn
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- `combChoose m 0 = 1` for every `0 ≤ m`. -/
@[simp]
theorem combChoose_zero_right {m : ℤ} (hm : 0 ≤ m) : combChoose m 0 = 1 := by
  simp [combChoose, hm]

/-- Pascal's recurrence for `combChoose`: for every `m : ℤ` and `1 ≤ r`,
`combChoose (m - 1) (r - 1) + combChoose (m - 1) r = combChoose m r`. -/
theorem combChoose_add_one_eq (m : ℤ) {r : ℤ} (hr : 1 ≤ r) :
    combChoose (m - 1) (r - 1) + combChoose (m - 1) r = combChoose m r := by
  rcases lt_or_ge m 1 with hm | hm
  · rw [combChoose_of_neg_left (by omega), combChoose_of_neg_left (by omega), add_zero]
    rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hm) with hneg | rfl
    · exact (combChoose_of_neg_left hneg r).symm
    · exact (combChoose_of_lt (by omega)).symm
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = (a : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, r = (b : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    rw [show ((a : ℤ) + 1 - 1) = (a : ℤ) by ring, show ((b : ℤ) + 1 - 1) = (b : ℤ) by ring,
      combChoose_natCast, ← Nat.cast_add_one, combChoose_natCast, ← Nat.cast_add_one,
      combChoose_natCast, Nat.choose_succ_succ']

/-- Recursive sequence `(d_n)_{n ≥ 0}` counting total independent sets of the type-`D_n` Coxeter
graph (`1, 1, 4, 5, 9, 14, ...`), with convention `typeDSeq 0 = 1`. -/
def typeDSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | n + 3 => typeDSeq (n + 2) + typeDSeq (n + 1)

/-- Explicit recursive unfolding of `typeDSeq`. -/
theorem typeDSeq_def (n : ℕ) :
    typeDSeq n = match n with
      | 0 => 1 | 1 => 1 | 2 => 4 | m + 3 => typeDSeq (m + 2) + typeDSeq (m + 1) := by
  rcases n with _ | _ | _ | _ <;> rfl

/-- Base value `typeDSeq 0 = 1`. -/
@[simp, grind =] theorem typeDSeq_zero : typeDSeq 0 = 1 := by rfl
/-- Base value `typeDSeq 1 = 1`. -/
@[simp, grind =] theorem typeDSeq_one : typeDSeq 1 = 1 := by rfl
/-- Base value `typeDSeq 2 = 4`. -/
@[simp, grind =] theorem typeDSeq_two : typeDSeq 2 = 4 := by rfl
/-- Value `typeDSeq 3 = 5`. -/
@[grind =] theorem typeDSeq_three : typeDSeq 3 = 5 := by rfl
/-- Value `typeDSeq 4 = 9`. -/
@[grind =] theorem typeDSeq_four : typeDSeq 4 = 9 := by rfl

/-- Two-step recurrence `typeDSeq (n + 3) = typeDSeq (n + 2) + typeDSeq (n + 1)`. -/
@[simp, grind =]
theorem typeDSeq_add_three (n : ℕ) :
    typeDSeq (n + 3) = typeDSeq (n + 2) + typeDSeq (n + 1) := by rfl

/-- Subtraction-indexed recurrence `typeDSeq n = typeDSeq (n - 1) + typeDSeq (n - 2)` for
`3 ≤ n`. -/
theorem typeDSeq_rec {n : ℕ} (hn : 3 ≤ n) : typeDSeq n = typeDSeq (n - 1) + typeDSeq (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rfl

private theorem fib_add_four_add_two_mul_fib_eq_typeDSeq (m : ℕ) :
    Nat.fib (m + 4) + (Nat.fib (m + 2) + Nat.fib (m + 2)) = typeDSeq (m + 3) := by
  induction m using Nat.twoStepInduction with
  | zero | one => decide
  | more k ih0 ih1 =>
    have : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
    have : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
    change Nat.fib (k + 6) + (Nat.fib (k + 4) + Nat.fib (k + 4)) =
      typeDSeq (k + 4) + typeDSeq (k + 3)
    change Nat.fib (k + 5) + (Nat.fib (k + 3) + Nat.fib (k + 3)) = typeDSeq (k + 4) at ih1
    omega

/-- Number of simple reflections of the Coxeter group of type `D_n`: `0` for `n ≤ 1` and `n` for
`n ≥ 2`. -/
@[expose] def typeDNumGen : ℕ → ℕ
  | 0 | 1 => 0
  | m + 2 => m + 2

/-- Base value `typeDNumGen 0 = 0`. -/
@[simp, grind =] theorem typeDNumGen_zero : typeDNumGen 0 = 0 := rfl
/-- Base value `typeDNumGen 1 = 0`. -/
@[simp, grind =] theorem typeDNumGen_one : typeDNumGen 1 = 0 := rfl
/-- Definitional identity `typeDNumGen (m + 2) = m + 2`. -/
@[simp, grind =] theorem typeDNumGen_add_two (m : ℕ) : typeDNumGen (m + 2) = m + 2 := rfl

/-- For `2 ≤ n`, `typeDNumGen n = n`. -/
theorem typeDNumGen_eq_self {n : ℕ} (hn : 2 ≤ n) : typeDNumGen n = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rfl

/-- Faithful Coxeter matrix of type `D_n` on `Fin (typeDNumGen n)`, indexed left-to-right with fork
leaves `0` and `1` commuting (`M 0 1 = 2`), branch vertex `2` adjacent to `0`, `1`, and `3`
(`M 0 2 = M 1 2 = M 2 3 = 3`), and consecutive tail vertices `i, i + 1 ≥ 2` having order `3`. -/
def typeDCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin (typeDNumGen n)) where
  M := Matrix.of fun i j : Fin (typeDNumGen n) ↦
    if i = j then 1
    else if ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
        (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
      then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> omega
  diagonal _ := by simp
  off_diagonal _ _ hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Explicit entry formula for `typeDCoxeterMatrix n`. -/
theorem typeDCoxeterMatrix_apply {n : ℕ} (i j : Fin (typeDNumGen n)) :
    typeDCoxeterMatrix n i j =
      if i = j then 1
      else if ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
          (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
        then 3 else 2 := by rfl

/-- Adjacency characterization of the Coxeter graph `(typeDCoxeterMatrix n).graph`. -/
theorem typeDCoxeterGraph_adj {n : ℕ} {i j : Fin (typeDNumGen n)} :
    (typeDCoxeterMatrix n).graph.Adj i j ↔
      ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
        (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
  rw [CoxeterMatrix.graph_adj, typeDCoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp; omega
  · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]; split_ifs with h <;> simp [h]

/-- Equivalent fork-and-tail adjacency characterization of `(typeDCoxeterMatrix n).graph`. -/
theorem typeDCoxeterGraph_adj_iff_fork_or_tail {n : ℕ} {i j : Fin (typeDNumGen n)} :
    (typeDCoxeterMatrix n).graph.Adj i j ↔
      (((i : ℕ) = 0 ∨ (i : ℕ) = 1) ∧ (j : ℕ) = 2) ∨
      (((j : ℕ) = 0 ∨ (j : ℕ) = 1) ∧ (i : ℕ) = 2) ∨
      (2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
  rw [typeDCoxeterGraph_adj]; omega

instance instDecidableRelTypeDCoxeterGraphAdj (n : ℕ) :
    DecidableRel (typeDCoxeterMatrix n).graph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ typeDCoxeterGraph_adj

private def typeDForkZero (m : ℕ) : Fin (typeDNumGen (m + 3)) := ⟨0, by simp⟩

private def typeDDropZeroIso (m : ℕ) :
    ((typeDCoxeterMatrix (m + 3)).graph.induce
      ({typeDForkZero m}ᶜ : Set (Fin (typeDNumGen (m + 3))))) ≃g SimpleGraph.pathGraph (m + 2) :=
  induceIntervalIsoPathGraph _ _ 1 (m + 2) (by change 1 + (m + 2) ≤ m + 3; omega)
    (fun x ↦ by
      have hxlt : (x : ℕ) < m + 3 := x.isLt
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, typeDForkZero]
      omega)
    (fun x y hx hy ↦ by
      rw [typeDCoxeterGraph_adj]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, typeDForkZero] at hx hy
      omega)

private abbrev typeDRemSet (m : ℕ) : Set (Fin (typeDNumGen (m + 3))) :=
  ({typeDForkZero m} ∪ (typeDCoxeterMatrix (m + 3)).graph.neighborSet (typeDForkZero m))ᶜ

private def typeDRemOne (m : ℕ) : typeDRemSet m :=
  ⟨⟨1, by simp⟩, by
    rintro (h0 | hadj)
    · rw [Set.mem_singleton_iff] at h0
      exact absurd (congrArg Fin.val h0) (by simp [typeDForkZero])
    · rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hadj; simp [typeDForkZero] at hadj⟩

private theorem typeDRemOne_neighborSet_eq_empty (m : ℕ) :
    (((typeDCoxeterMatrix (m + 3)).graph.induce (typeDRemSet m)).neighborSet
      (typeDRemOne m)) = ∅ := by
  ext u; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]; intro hadj
  have hadj' : (typeDCoxeterMatrix (m + 3)).graph.Adj (typeDRemOne m).1 u.1 := hadj
  rw [typeDCoxeterGraph_adj] at hadj'; dsimp only [typeDRemOne] at hadj'
  apply u.2; right; rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj]
  simp [typeDForkZero, show (u.1 : ℕ) = 2 by omega]

private def typeDRemDropOneIso (m : ℕ) :
    (((typeDCoxeterMatrix (m + 3)).graph.induce (typeDRemSet m)).induce
      ({typeDRemOne m}ᶜ : Set (typeDRemSet m))) ≃g SimpleGraph.pathGraph m := by
  let S3 : Set (Fin (typeDNumGen (m + 3))) := {x | 3 ≤ (x : ℕ)}
  have hmemS3 : ∀ x : Fin (typeDNumGen (m + 3)),
      x ∈ S3 ↔ ∃ hx : x ∈ typeDRemSet m, (⟨x, hx⟩ : typeDRemSet m) ≠ typeDRemOne m := by
    intro x; constructor
    · intro hx3; rw [Set.mem_ofPred_eq] at hx3
      refine ⟨?_, fun h ↦ by
        have := congrArg (fun z : typeDRemSet m ↦ (z.1 : ℕ)) h
        dsimp only [typeDRemOne] at this; omega⟩
      rintro (h0 | hadj)
      · rw [Set.mem_singleton_iff] at h0
        have := congrArg Fin.val h0; dsimp only [typeDForkZero] at this; omega
      · rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hadj
        dsimp only [typeDForkZero] at hadj; omega
    · rintro ⟨hxR, hne⟩
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hxR (Or.inl (Fin.ext h))
      have hne1 : (x : ℕ) ≠ 1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
      have hx2 : (x : ℕ) ≠ 2 := fun h ↦ hxR (Or.inr (by
        rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj]
        dsimp only [typeDForkZero]; omega))
      change 3 ≤ (x : ℕ); omega
  have e1 : (((typeDCoxeterMatrix (m + 3)).graph.induce (typeDRemSet m)).induce
      ({typeDRemOne m}ᶜ : Set (typeDRemSet m))) ≃g
      (typeDCoxeterMatrix (m + 3)).graph.induce S3 :=
    { toFun := fun w ↦ ⟨w.1.1, (hmemS3 w.1.1).mpr ⟨w.1.2, w.2⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, ((hmemS3 z.1).mp z.2).1⟩, ((hmemS3 z.1).mp z.2).2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := Iff.rfl }
  refine e1.trans (induceIntervalIsoPathGraph _ S3 3 m (by change 3 + m ≤ m + 3; omega)
    (fun x ↦ ?_) (fun x y hx hy ↦ ?_))
  · have hxlt : (x : ℕ) < m + 3 := x.isLt
    simp only [S3, Set.mem_ofPred_eq]; omega
  · rw [typeDCoxeterGraph_adj]; rw [Set.mem_ofPred_eq] at hx hy; omega

/-- For every `n ≥ 1`, the total number of independent vertex subsets of the type-`D_n` Coxeter
graph `(typeDCoxeterMatrix n).graph` equals `typeDSeq n`. -/
theorem indepTotalCard_typeDCoxeterGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    indepTotalCard (typeDCoxeterMatrix n).graph = typeDSeq n := by
  rcases n with _ | _ | _ | m
  · omega
  · have : IsEmpty (Fin (typeDNumGen 1)) := Fin.isEmpty
    exact indepTotalCard_of_isEmpty _
  · rw [indepTotalCard_eq_natCard_finset]
    have hall : ∀ I : Finset (Fin (typeDNumGen 2)),
        (typeDCoxeterMatrix 2).graph.IsIndepSet (I : Set (Fin (typeDNumGen 2))) := by
      intro _ x _ y _ _ hadj; rw [typeDCoxeterGraph_adj] at hadj
      have : (x : ℕ) < 2 := x.isLt; have : (y : ℕ) < 2 := y.isLt; omega
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]; rfl
  · rw [indepTotalCard_eq_add_of_vertex _ (typeDForkZero m),
      indepTotalCard_congr (typeDDropZeroIso m),
      indepTotalCard_eq_add_of_vertex _ (typeDRemOne m),
      typeDRemOne_neighborSet_eq_empty m, Set.union_empty,
      indepTotalCard_congr (typeDRemDropOneIso m),
      indepTotalCard_pathGraph, indepTotalCard_pathGraph]
    exact fib_add_four_add_two_mul_fib_eq_typeDSeq m

/-- For every `n : ℕ` (with `typeDSeq 0 = 1`), the total number of independent vertex subsets of
`(typeDCoxeterMatrix n).graph` equals `typeDSeq n`. -/
theorem indepTotalCard_typeDCoxeterGraph (n : ℕ) :
    indepTotalCard (typeDCoxeterMatrix n).graph = typeDSeq n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (typeDNumGen 0)) := Fin.isEmpty
    exact indepTotalCard_of_isEmpty _
  · exact indepTotalCard_typeDCoxeterGraph_of_one_le hn

private theorem natChoose_eq_combChoose (a b : ℕ) (m r : ℤ)
    (h_in : b ≤ a → m = (a : ℤ) ∧ r = (b : ℤ)) (h_out : a < b → m < r) :
    a.choose b = combChoose m r := by
  rcases le_or_gt b a with h | h
  · obtain ⟨rfl, rfl⟩ := h_in h; exact (combChoose_natCast a b).symm
  · rw [Nat.choose_eq_zero_of_lt h, combChoose_of_lt (h_out h)]

private theorem indepCardOfSize_typeD_add_three (m k : ℕ) :
    indepCardOfSize (typeDCoxeterMatrix (m + 3)).graph k =
      combChoose (((m + 3 : ℕ) : ℤ) - k) ((k : ℤ) - 2) +
        combChoose (((m + 3 : ℕ) : ℤ) - k - 1) ((k : ℤ) - 1) +
        combChoose (((m + 3 : ℕ) : ℤ) - k) k := by
  rcases k with _ | _ | k
  · rw [indepCardOfSize_zero]
    simp only [Nat.cast_zero, sub_zero, zero_sub]
    rw [combChoose_of_neg_right _ (by omega), combChoose_of_neg_right _ (by omega),
      combChoose_zero_right (by omega)]
  · change indepCardOfSize (typeDCoxeterMatrix (m + 3)).graph 1 =
      combChoose (((m + 3 : ℕ) : ℤ) - (1 : ℕ)) (((1 : ℕ) : ℤ) - 2) +
        combChoose (((m + 3 : ℕ) : ℤ) - (1 : ℕ) - 1) (((1 : ℕ) : ℤ) - 1) +
        combChoose (((m + 3 : ℕ) : ℤ) - (1 : ℕ)) (1 : ℕ)
    rw [indepCardOfSize_succ_eq_add_of_vertex _ (typeDForkZero m) 0,
      indepCardOfSize_congr (typeDDropZeroIso m), indepCardOfSize_zero, indepCardOfSize_pathGraph]
    rw [Nat.cast_one, combChoose_of_neg_right _ (by omega),
      show (((m + 3 : ℕ) : ℤ) - 1 - 1) = ((m + 1 : ℕ) : ℤ) by omega,
      show (1 : ℤ) - 1 = 0 by ring, combChoose_zero_right (by omega),
      show (((m + 3 : ℕ) : ℤ) - 1) = ((m + 2 : ℕ) : ℤ) by omega,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, combChoose_natCast,
      show m + 2 + 1 - (0 + 1) = m + 2 by omega, show 0 + 1 = 1 from rfl]; omega
  · change indepCardOfSize (typeDCoxeterMatrix (m + 3)).graph (k + 2) =
      combChoose (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ)) (((k + 2 : ℕ) : ℤ) - 2) +
        combChoose (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ) - 1) (((k + 2 : ℕ) : ℤ) - 1) +
        combChoose (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ)) (k + 2 : ℕ)
    rw [indepCardOfSize_succ_eq_add_of_vertex _ (typeDForkZero m) (k + 1),
      indepCardOfSize_congr (typeDDropZeroIso m),
      indepCardOfSize_succ_eq_add_of_vertex _ (typeDRemOne m) k,
      typeDRemOne_neighborSet_eq_empty m, Set.union_empty,
      indepCardOfSize_congr (typeDRemDropOneIso m) (k + 1),
      indepCardOfSize_congr (typeDRemDropOneIso m) k,
      indepCardOfSize_pathGraph, indepCardOfSize_pathGraph, indepCardOfSize_pathGraph]
    have hA := natChoose_eq_combChoose (m + 2 + 1 - (k + 2)) (k + 2)
      (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ)) (k + 2 : ℕ) (fun h ↦ ⟨by omega, rfl⟩) (fun h ↦ by omega)
    have hB := natChoose_eq_combChoose (m + 1 - (k + 1)) (k + 1)
      (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ) - 1) (((k + 2 : ℕ) : ℤ) - 1)
      (fun h ↦ ⟨by omega, by omega⟩) (fun h ↦ by omega)
    have hC := natChoose_eq_combChoose (m + 1 - k) k
      (((m + 3 : ℕ) : ℤ) - (k + 2 : ℕ)) (((k + 2 : ℕ) : ℤ) - 2)
      (fun h ↦ ⟨by omega, by omega⟩) (fun h ↦ by omega)
    rw [hA, hB, hC]; omega

/-- For every `n ≥ 1` and `k : ℕ`, the number of independent sets of size `k` in
`(typeDCoxeterMatrix n).graph` is given by the three-`combChoose` formula. -/
theorem indepCardOfSize_typeDCoxeterGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    indepCardOfSize (typeDCoxeterMatrix n).graph k =
      combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
        combChoose ((n : ℤ) - k) k := by
  rcases n with _ | _ | _ | m
  · omega
  · rcases k with _ | _ | k
    · rw [indepCardOfSize_zero]; decide
    · rw [indepCardOfSize_of_card_lt _ (by change Fintype.card (Fin 0) < 1; simp)]; decide
    · rw [indepCardOfSize_of_card_lt _ (by change Fintype.card (Fin 0) < k + 2; simp),
        combChoose_of_neg_left (by omega), combChoose_of_neg_left (by omega),
        combChoose_of_neg_left (by omega)]
  · rcases k with _ | _ | _ | k
    · rw [indepCardOfSize_zero]; decide
    · rw [indepCardOfSize_eq_card_indepSetFinset]; decide
    · rw [indepCardOfSize_eq_card_indepSetFinset]; decide
    · rw [indepCardOfSize_of_card_lt _ (by change Fintype.card (Fin 2) < k + 3; simp),
        combChoose_of_neg_left (by omega), combChoose_of_neg_left (by omega),
        combChoose_of_neg_left (by omega)]
  · exact indepCardOfSize_typeD_add_three m k

/-- `Finset.card` version of the fixed-size independent-set formula for
`(typeDCoxeterMatrix n).graph` when `1 ≤ n`. -/
theorem card_indepSetFinset_typeDCoxeterGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((typeDCoxeterMatrix n).graph.indepSetFinset k).card =
      combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
        combChoose ((n : ℤ) - k) k := by
  rw [← indepCardOfSize_eq_card_indepSetFinset]
  exact indepCardOfSize_typeDCoxeterGraph_of_one_le hn k

/-- Fixed-size independent-set count (`indepSetFinset` form) for the type-`D_n` Coxeter graph when
`4 ≤ n`. -/
theorem card_indepSetFinset_typeDCoxeterGraph {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    ((typeDCoxeterMatrix n).graph.indepSetFinset k).card =
      combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
        combChoose ((n : ℤ) - k) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [← indepCardOfSize_eq_card_indepSetFinset]
  exact indepCardOfSize_typeD_add_three (m + 1) k

/-- Fixed-size independent-set count (`indepCardOfSize` form) for the type-`D_n` Coxeter graph when
`4 ≤ n`. -/
theorem indepCardOfSize_typeDCoxeterGraph {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    indepCardOfSize (typeDCoxeterMatrix n).graph k =
      combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
        combChoose ((n : ℤ) - k) k := by
  rw [indepCardOfSize_eq_card_indepSetFinset]
  exact card_indepSetFinset_typeDCoxeterGraph hn k

/-- Pure `Nat.choose` form of the fixed-size independent-set count on
`(typeDCoxeterMatrix n).graph` in the interior regime `4 ≤ n`, `2 ≤ k`, and `k + 1 ≤ n`. -/
theorem indepCardOfSize_typeDCoxeterGraph_natChoose {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hkn : k + 1 ≤ n) :
    indepCardOfSize (typeDCoxeterMatrix n).graph k =
      (n - k).choose (k - 2) + (n - k - 1).choose (k - 1) + (n - k).choose k := by
  rw [indepCardOfSize_typeDCoxeterGraph hn k,
    show ((n : ℤ) - k - 1) = ((n - k - 1 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega,
    show ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) by omega,
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
    combChoose_natCast, combChoose_natCast, combChoose_natCast]

/-! ### Section 5: Induced-Subgraph Component Decomposition of Type-`D_n` Coxeter Graphs -/

/-- Predicate that a connected component `c` of a simple graph `H` contains a vertex of degree `3`
in `H`. -/
def HasDegThreeVertex {W : Type*} (H : SimpleGraph W) (c : H.ConnectedComponent) : Prop :=
  ∃ x : c, (H.neighborSet (x : W)).ncard = 3

/-- Explicit unfolding of `HasDegThreeVertex`. -/
theorem hasDegThreeVertex_def {W : Type*} (H : SimpleGraph W) (c : H.ConnectedComponent) :
    HasDegThreeVertex H c ↔ ∃ x : c, (H.neighborSet (x : W)).ncard = 3 := by rfl

/-- `HasDegThreeVertex H c` is equivalent to `c.toSimpleGraph` containing a vertex of degree `3`. -/
theorem hasDegThreeVertex_iff_toSimpleGraph {W : Type*} (H : SimpleGraph W)
    (c : H.ConnectedComponent) :
    HasDegThreeVertex H c ↔ ∃ x : c, (c.toSimpleGraph.neighborSet x).ncard = 3 := by
  simp_rw [HasDegThreeVertex, ncard_neighborSet_toSimpleGraph]

/-- Cardinality of the degree-`3`-bearing connected component of `H` (`0` when no such component
exists). -/
noncomputable def degThreeCompCard {W : Type*} (H : SimpleGraph W) : ℕ :=
  ∑ᶠ (c : H.ConnectedComponent) (_ : HasDegThreeVertex H c), Nat.card c

/-- Explicit unfolding of `degThreeCompCard`. -/
theorem degThreeCompCard_def {W : Type*} (H : SimpleGraph W) :
    degThreeCompCard H = ∑ᶠ (c : H.ConnectedComponent) (_ : HasDegThreeVertex H c), Nat.card c := by
  rfl

/-- When no connected component of `H` contains a degree-`3` vertex, `degThreeCompCard H = 0`. -/
theorem degThreeCompCard_eq_zero_of_forall_not {W : Type*} {H : SimpleGraph W}
    (h : ∀ c : H.ConnectedComponent, ¬ HasDegThreeVertex H c) : degThreeCompCard H = 0 := by
  rw [degThreeCompCard_def]
  have h0 : ∀ c : H.ConnectedComponent, (∑ᶠ (_ : HasDegThreeVertex H c), Nat.card c) = 0 :=
    fun c ↦ @finsum_of_isEmpty _ _ _ ⟨h c⟩ _
  simp [h0]

/-- When at most one connected component of `H` contains a degree-`3` vertex, `degThreeCompCard H`
equals `Nat.card c` for that unique component `c`. -/
theorem degThreeCompCard_eq_card_of_subsingleton {W : Type*} {H : SimpleGraph W}
    [Subsingleton {c : H.ConnectedComponent // HasDegThreeVertex H c}]
    {c : H.ConnectedComponent} (hc : HasDegThreeVertex H c) :
    degThreeCompCard H = Nat.card c := by
  classical
  rw [degThreeCompCard_def, finsum_eq_single _ c]
  · rw [finsum_eq_dif, dite_eq_left_of_eq_true (eq_true hc)]
  · intro c' hc'
    have hnot : ¬ HasDegThreeVertex H c' := fun hc'' ↦ hc' (congrArg Subtype.val
      (Subsingleton.elim (⟨c', hc''⟩ : {d // HasDegThreeVertex H d}) ⟨c, hc⟩))
    rw [finsum_eq_dif, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Agreement of `degThreeCompCard H` with `dite` selection when at most one connected component
has a degree-`3` vertex. -/
theorem degThreeCompCard_eq_dite_of_subsingleton {W : Type*} (H : SimpleGraph W)
    [Subsingleton {c : H.ConnectedComponent // HasDegThreeVertex H c}]
    [Decidable (∃ c, HasDegThreeVertex H c)] :
    degThreeCompCard H = if h : ∃ c, HasDegThreeVertex H c then Nat.card h.choose else 0 := by
  split_ifs with h
  · exact degThreeCompCard_eq_card_of_subsingleton h.choose_spec
  · push Not at h; exact degThreeCompCard_eq_zero_of_forall_not h

/-- Graph isomorphisms preserve `HasDegThreeVertex` across `Iso.connectedComponentEquiv`. -/
theorem hasDegThreeVertex_connectedComponentEquiv_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (c : H₁.ConnectedComponent) :
    HasDegThreeVertex H₂ (e.connectedComponentEquiv c) ↔ HasDegThreeVertex H₁ c := by
  have himg (w : W₁) : H₂.neighborSet (e w) = e '' H₁.neighborSet w := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    refine ⟨fun h ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using h), by simp⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact e.map_adj_iff.mpr hu
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(c.isoEquivSupp e).symm y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨c.isoEquivSupp e x, ?_⟩⟩
  · have hy_eq : e (((c.isoEquivSupp e).symm y : c) : W₁) = (y : W₂) := e.apply_symm_apply y.1
    rwa [← Set.ncard_image_of_injective _ e.injective, ← himg, hy_eq]
  · change (H₂.neighborSet (e x.1)).ncard = 3
    rwa [himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `degThreeCompCard`. -/
theorem degThreeCompCard_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : degThreeCompCard H₁ = degThreeCompCard H₂ := by
  classical
  rw [degThreeCompCard_def, degThreeCompCard_def, ← finsum_comp_equiv e.connectedComponentEquiv]
  refine finsum_congr fun c ↦ ?_
  rw [finsum_eq_dif, finsum_eq_dif]
  have hiff := hasDegThreeVertex_connectedComponentEquiv_iff e c
  split_ifs with hc hc' hc'
  · exact Nat.card_congr (c.isoEquivSupp e)
  · exact (hc' (hiff.mpr hc)).elim
  · exact (hc (hiff.mp hc')).elim
  · rfl

/-- The Coxeter graph `(typeDCoxeterMatrix n).graph` is acyclic for every `n : ℕ`. -/
theorem isAcyclic_typeDCoxeterGraph (n : ℕ) : (typeDCoxeterMatrix n).graph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_
  wlog hlt : u < v generalizing u v
  · rw [Sym2.eq_swap]; exact this v u huv.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.ne.symm)
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have huv' := typeDCoxeterGraph_adj.mp huv
  have hlt' : (u : ℕ) < (v : ℕ) := hlt
  rcases le_or_gt (u : ℕ) 1 with hu1 | hu1
  · obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart {u} (Set.mem_singleton u) huv.ne.symm
    obtain ⟨hadjG, hne_edge⟩ := SimpleGraph.deleteEdges_adj.mp d.adj
    rw [Set.mem_singleton_iff] at hd1
    rw [hd1] at hadjG hne_edge
    rw [typeDCoxeterGraph_adj] at hadjG
    have hd_eq : d.snd = v := Fin.ext (by omega)
    exact hne_edge (by simp [hd_eq])
  · obtain ⟨d, _, hd1, hd2⟩ :=
      w.exists_boundary_dart (Set.Iic u) (Set.mem_Iic.mpr le_rfl) (not_le.mpr hlt)
    obtain ⟨hadjG, hne_edge⟩ := SimpleGraph.deleteEdges_adj.mp d.adj
    simp only [Set.mem_Iic, Fin.le_def, not_le] at hd1 hd2
    rw [typeDCoxeterGraph_adj] at hadjG
    have ha_eq : d.fst = u := Fin.ext (by omega)
    have hb_eq : d.snd = v := Fin.ext (by omega)
    exact hne_edge (by simp [ha_eq, hb_eq])

private theorem ncard_fin_eq_val_le_one (m k : ℕ) : ({y : Fin m | (y : ℕ) = k}).ncard ≤ 1 := by
  rcases lt_or_ge k m with hk | hk
  · have heq : {y : Fin m | (y : ℕ) = k} = {⟨k, hk⟩} := by ext y; simp [Fin.ext_iff]
    rw [heq, Set.ncard_singleton]
  · have heq : {y : Fin m | (y : ℕ) = k} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := y.isLt; omega
    rw [heq, Set.ncard_empty]; omega

private theorem neighborSet_typeDCoxeterGraph_le_two_of_ne (n : ℕ) (x : Fin (typeDNumGen n))
    (hx2 : (x : ℕ) ≠ 2 ∨ n < 4) : ((typeDCoxeterMatrix n).graph.neighborSet x).ncard ≤ 2 := by
  have hx2_case (hx_ne2 : (x : ℕ) ≠ 2) :
      ((typeDCoxeterMatrix n).graph.neighborSet x).ncard ≤ 2 := by
    rcases eq_or_ne (x : ℕ) 0 with hx0 | hx0
    · refine (Set.ncard_le_ncard (t := {y : Fin (typeDNumGen n) | (y : ℕ) = 2}) fun y hy ↦ ?_).trans
        ((ncard_fin_eq_val_le_one _ 2).trans (by omega))
      rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hy; rw [Set.mem_ofPred_eq]; omega
    · refine (Set.ncard_le_ncard (t := {y : Fin (typeDNumGen n) | (y : ℕ) = (x : ℕ) - 1} ∪
          {y : Fin (typeDNumGen n) | (y : ℕ) = (x : ℕ) + 1}) fun y hy ↦ ?_).trans ?_
      · rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hy
        simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
      · have := ncard_fin_eq_val_le_one (typeDNumGen n) ((x : ℕ) - 1)
        have := ncard_fin_eq_val_le_one (typeDNumGen n) ((x : ℕ) + 1)
        exact (Set.ncard_union_le _ _).trans (by omega)
  rcases hx2 with hx_ne2 | hn4
  · exact hx2_case hx_ne2
  · by_cases hx_eq2 : (x : ℕ) = 2
    · have hgen : typeDNumGen n ≤ 3 := by
        rcases n with _ | _ | _ | _ | _ <;> simp at hn4 ⊢; omega
      refine (Set.ncard_le_ncard (t := {y : Fin (typeDNumGen n) | (y : ℕ) = 0} ∪
          {y : Fin (typeDNumGen n) | (y : ℕ) = 1}) fun y hy ↦ ?_).trans ?_
      · rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hy
        have := y.isLt; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
      · have := ncard_fin_eq_val_le_one (typeDNumGen n) 0
        have := ncard_fin_eq_val_le_one (typeDNumGen n) 1
        exact (Set.ncard_union_le _ _).trans (by omega)
    · exact hx2_case hx_eq2

private theorem ncard_neighborSet_typeDCoxeterGraph_le_three (n : ℕ) (x : Fin (typeDNumGen n)) :
    ((typeDCoxeterMatrix n).graph.neighborSet x).ncard ≤ 3 := by
  by_cases hx2 : (x : ℕ) = 2
  · refine (Set.ncard_le_ncard (t := {y : Fin (typeDNumGen n) | (y : ℕ) = 0} ∪
        ({y : Fin (typeDNumGen n) | (y : ℕ) = 1} ∪
          {y : Fin (typeDNumGen n) | (y : ℕ) = 3})) fun y hy ↦ ?_).trans ?_
    · rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj] at hy
      simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    · have := ncard_fin_eq_val_le_one (typeDNumGen n) 0
      have := ncard_fin_eq_val_le_one (typeDNumGen n) 1
      have := ncard_fin_eq_val_le_one (typeDNumGen n) 3
      have hu1 := Set.ncard_union_le {y : Fin (typeDNumGen n) | (y : ℕ) = 1}
        {y : Fin (typeDNumGen n) | (y : ℕ) = 3}
      have hu0 := Set.ncard_union_le {y : Fin (typeDNumGen n) | (y : ℕ) = 0}
        ({y : Fin (typeDNumGen n) | (y : ℕ) = 1} ∪ {y : Fin (typeDNumGen n) | (y : ℕ) = 3})
      omega
  · exact (neighborSet_typeDCoxeterGraph_le_two_of_ne n x (Or.inl hx2)).trans (by omega)

private theorem degThree_induce_typeDCoxeterGraph_info {n : ℕ} {U : Set (Fin (typeDNumGen n))}
    {u : U} (hdeg : (((typeDCoxeterMatrix n).graph.induce U).neighborSet u).ncard = 3) :
    4 ≤ n ∧ (u.1 : ℕ) = 2 ∧
      ∀ k (hk : k < typeDNumGen n), k ≤ 3 → (⟨k, hk⟩ : Fin (typeDNumGen n)) ∈ U := by
  have hle_amb : 3 ≤ ((typeDCoxeterMatrix n).graph.neighborSet u.1).ncard :=
    hdeg ▸ ncard_neighborSet_induce_le _ U u
  have hu2 : (u.1 : ℕ) = 2 := by
    by_contra hne; have := neighborSet_typeDCoxeterGraph_le_two_of_ne n u.1 (Or.inl hne); omega
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have := neighborSet_typeDCoxeterGraph_le_two_of_ne n u.1 (Or.inr (not_le.mp hlt)); omega
  have himg_sub : Subtype.val '' (((typeDCoxeterMatrix n).graph.induce U).neighborSet u) ⊆
      (typeDCoxeterMatrix n).graph.neighborSet u.1 := by rintro _ ⟨v, hv, rfl⟩; exact hv
  have himg_nc : (Subtype.val '' (((typeDCoxeterMatrix n).graph.induce U).neighborSet u)).ncard =
      3 := by rw [Set.ncard_image_of_injective _ Subtype.val_injective, hdeg]
  have hamb := ncard_neighborSet_typeDCoxeterGraph_le_three n u.1
  have heq := Set.eq_of_subset_of_ncard_le himg_sub (by omega)
  refine ⟨hn4, hu2, fun k hk hk3 ↦ ?_⟩
  rcases eq_or_ne k 2 with rfl | hk2
  · exact (Fin.ext hu2.symm : (⟨2, hk⟩ : Fin (typeDNumGen n)) = u.1) ▸ u.2
  · have hadj : ⟨k, hk⟩ ∈ (typeDCoxeterMatrix n).graph.neighborSet u.1 := by
      rw [SimpleGraph.mem_neighborSet, typeDCoxeterGraph_adj]; dsimp only; omega
    rw [← heq] at hadj; obtain ⟨v, _, hv_eq⟩ := hadj; exact hv_eq ▸ v.2

/-- At most one connected component of any induced subgraph of `(typeDCoxeterMatrix n).graph`
contains a vertex of degree `3`. -/
theorem subsingleton_hasDegThreeVertex_induce_typeDCoxeterGraph (n : ℕ)
    (U : Set (Fin (typeDNumGen n))) :
    Subsingleton
      {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent //
        HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c} := by
  refine ⟨fun ⟨c₁, x₁, hx₁⟩ ⟨c₂, x₂, hx₂⟩ ↦ Subtype.ext ?_⟩
  have h1 := (degThree_induce_typeDCoxeterGraph_info hx₁).2.1
  have h2 := (degThree_induce_typeDCoxeterGraph_info hx₂).2.1
  exact SimpleGraph.ConnectedComponent.eq_of_common_vertex x₁.2
    ((Subtype.ext (Fin.ext (h1.trans h2.symm)) : (x₁ : U) = x₂) ▸ x₂.2)

instance instSubsingletonHasDegThreeVertexInduceTypeDCoxeterGraph (n : ℕ)
    (U : Set (Fin (typeDNumGen n))) :
    Subsingleton
      {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent //
        HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c} :=
  subsingleton_hasDegThreeVertex_induce_typeDCoxeterGraph n U

private theorem walk_induce_typeDCoxeterGraph_lt_of_notMem {n : ℕ} {U : Set (Fin (typeDNumGen n))}
    {t : ℕ} (ht2 : 2 < t) (htn : t < typeDNumGen n) (htU : (⟨t, htn⟩ : Fin (typeDNumGen n)) ∉ U)
    {u w : U} (hu : (u.1 : ℕ) < t)
    (p : ((typeDCoxeterMatrix n).graph.induce U).Walk u w) : (w.1 : ℕ) < t := by
  induction p with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    have hadj' := typeDCoxeterGraph_adj.mp (show (typeDCoxeterMatrix n).graph.Adj a.1 b.1 from hadj)
    have hb_ne : (b.1 : ℕ) ≠ t := fun hbt ↦ htU ((Fin.ext hbt : b.1 = ⟨t, htn⟩) ▸ b.2)
    exact ih (by omega)

/-- Any connected component `c` of `(typeDCoxeterMatrix n).graph.induce U` containing a degree-`3`
vertex has at least `4` vertices and is isomorphic to `(typeDCoxeterMatrix (Nat.card c)).graph`. -/
theorem four_le_and_nonempty_iso_of_hasDegThreeVertex_induce_typeDCoxeterGraph {n : ℕ}
    {U : Set (Fin (typeDNumGen n))}
    {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c) :
    4 ≤ Nat.card c ∧ Nonempty (c.toSimpleGraph ≃g (typeDCoxeterMatrix (Nat.card c)).graph) := by
  let G := (typeDCoxeterMatrix n).graph
  let H := G.induce U
  obtain ⟨x₀, hx₀⟩ := hc
  obtain ⟨hn4, hu2, hmem03⟩ := degThree_induce_typeDCoxeterGraph_info hx₀
  have hgen_n : typeDNumGen n = n := typeDNumGen_eq_self (by omega)
  let S : Set (Fin (typeDNumGen n)) := Subtype.val '' (c.supp : Set U)
  have hS_ncard : S.ncard = Nat.card c := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      SimpleGraph.ConnectedComponent.ncard_supp]
  have h03_S : ∀ k (hk : k < typeDNumGen n), k ≤ 3 → (⟨k, hk⟩ : Fin (typeDNumGen n)) ∈ S := by
    intro k hk hk3
    rcases eq_or_ne k 2 with rfl | hk2
    · exact (Fin.ext hu2.symm : (⟨2, hk⟩ : Fin (typeDNumGen n)) = x₀.1.1) ▸ ⟨x₀.1, x₀.2, rfl⟩
    · have hadj : H.Adj x₀.1 ⟨⟨k, hk⟩, hmem03 k hk hk3⟩ := by
        change G.Adj x₀.1.1 ⟨k, hk⟩; rw [typeDCoxeterGraph_adj]; dsimp only; omega
      exact ⟨_, c.mem_supp_of_adj_mem_supp x₀.2 hadj, rfl⟩
  have h4_le : 4 ≤ Nat.card c := by
    rw [← hS_ncard]
    let f4 : Fin 4 ↪ Fin (typeDNumGen n) := Fin.castLEEmb (by omega)
    have h4 : (Set.range f4).ncard = 4 := by
      rw [Set.ncard_range_of_injective f4.injective, Nat.card_fin]
    rw [← h4]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨i, rfl⟩
    exact h03_S i.val (by have := i.isLt; omega) (by omega)
  have hreach : ∀ k (hk : k < typeDNumGen n),
      (∀ s (hs : s < typeDNumGen n), 2 ≤ s → s ≤ k → (⟨s, hs⟩ : Fin (typeDNumGen n)) ∈ U) →
        (⟨k, hk⟩ : Fin (typeDNumGen n)) ∈ S := by
    intro k; induction k with
    | zero => exact fun hk _ ↦ h03_S 0 hk (by omega)
    | succ k ih =>
      intro hk hall
      rcases le_or_gt (k + 1) 3 with hk3 | hk3
      · exact h03_S (k + 1) hk hk3
      · obtain ⟨uk, huk_c, huk_val⟩ :=
          ih (by omega) fun s hs hs2 hsk ↦ hall s hs hs2 (by omega)
        have hadj : H.Adj uk ⟨⟨k + 1, hk⟩, hall (k + 1) hk (by omega) le_rfl⟩ := by
          change G.Adj uk.1 ⟨k + 1, hk⟩; rw [huk_val, typeDCoxeterGraph_adj]; dsimp only; omega
        exact ⟨_, c.mem_supp_of_adj_mem_supp huk_c hadj, rfl⟩
  have hdown : ∀ v ∈ S, ∀ w : Fin (typeDNumGen n), (w : ℕ) ≤ (v : ℕ) → w ∈ S := by
    rintro v ⟨uv, huv_c, rfl⟩ w hwv
    rcases le_or_gt (w : ℕ) 3 with hw3 | hw3
    · exact h03_S w.val w.isLt hw3
    · refine hreach w.val w.isLt fun s hs hs2 hsw ↦ ?_
      rcases eq_or_lt_of_le hs2 with rfl | hs2'
      · exact hmem03 2 hs (by omega)
      · by_contra hs_not
        obtain ⟨p⟩ := c.reachable_of_mem_supp x₀.2 huv_c
        have := walk_induce_typeDCoxeterGraph_lt_of_notMem hs2' hs hs_not (by omega) p; omega
  have hS_eq : S = {v : Fin (typeDNumGen n) | (v : ℕ) < Nat.card c} := by
    classical
    by_cases hall : ∀ v : Fin (typeDNumGen n), v ∈ S
    · have hcard_eq : Nat.card c = typeDNumGen n := by
        rw [← hS_ncard, Set.eq_univ_of_forall hall, Set.ncard_univ, Nat.card_fin]
      ext v; rw [Set.mem_ofPred_eq, hcard_eq]; exact ⟨fun _ ↦ v.isLt, fun _ ↦ hall v⟩
    · push Not at hall
      have hex : ∃ k, ∃ hk : k < typeDNumGen n, (⟨k, hk⟩ : Fin (typeDNumGen n)) ∉ S :=
        let ⟨v, hv⟩ := hall; ⟨v.val, v.isLt, hv⟩
      let m := Nat.find hex
      obtain ⟨hm_lt, hm_not⟩ := Nat.find_spec hex
      have hS_m : S = {v : Fin (typeDNumGen n) | (v : ℕ) < m} := by
        ext v; rw [Set.mem_ofPred_eq]
        constructor
        · intro hv
          by_contra hge
          exact hm_not (hdown v hv ⟨m, hm_lt⟩ (not_lt.mp hge))
        · intro hlt
          have hmin := Nat.find_min hex hlt; push Not at hmin; exact hmin v.isLt
      have hm_eq : m = Nat.card c := by
        rw [← hS_ncard, hS_m]
        let fm : Fin m ↪ Fin (typeDNumGen n) := Fin.castLEEmb (by omega)
        have hr : {v : Fin (typeDNumGen n) | (v : ℕ) < m} = Set.range fm := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, fm, Fin.castLEEmb_apply]
          exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, by ext; rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
        rw [hr, Set.ncard_range_of_injective fm.injective, Nat.card_fin]
      rw [hS_m, hm_eq]
  have hcard_le : Nat.card c ≤ typeDNumGen n :=
    hS_ncard ▸ (Set.ncard_le_card S).trans (by rw [Nat.card_fin])
  have hgen_c : typeDNumGen (Nat.card c) = Nat.card c := typeDNumGen_eq_self (by omega)
  have hmem_fin (i : Fin (typeDNumGen (Nat.card c))) :
      (⟨i.val, by have := i.isLt; omega⟩ : Fin (typeDNumGen n)) ∈ S := by
    rw [hS_eq, Set.mem_ofPred_eq]; have := i.isLt; dsimp only; omega
  have hU_fin (i : Fin (typeDNumGen (Nat.card c))) :
      (⟨i.val, by have := i.isLt; omega⟩ : Fin (typeDNumGen n)) ∈ U :=
    let ⟨u, _, heq⟩ := hmem_fin i; heq ▸ u.2
  have hc_fin (i : Fin (typeDNumGen (Nat.card c))) :
      (⟨⟨i.val, by have := i.isLt; omega⟩, hU_fin i⟩ : U) ∈ c := by
    obtain ⟨u, hu_c, heq⟩ := hmem_fin i
    exact (Subtype.ext heq.symm : (⟨⟨i.val, _⟩, hU_fin i⟩ : U) = u) ▸ hu_c
  refine ⟨h4_le, ⟨{
    toFun := fun y ↦ ⟨(y.1.1 : ℕ), by
      have hy : y.1.1 ∈ S := ⟨y.1, y.2, rfl⟩; rw [hS_eq, Set.mem_ofPred_eq] at hy; omega⟩
    invFun := fun i ↦ ⟨⟨⟨i.val, by have := i.isLt; omega⟩, hU_fin i⟩, hc_fin i⟩
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun _ ↦ by ext; rfl
    map_rel_iff' := fun {y₁ y₂} ↦ by
      rw [typeDCoxeterGraph_adj, c.toSimpleGraph_adj y₁.2 y₂.2]
      change _ ↔ G.Adj y₁.1.1 y₂.1.1; rw [typeDCoxeterGraph_adj]; rfl }⟩⟩

/-- Any connected component `c` of `(typeDCoxeterMatrix n).graph.induce U` containing a degree-`3`
vertex satisfies `4 ≤ Nat.card c`. -/
theorem four_le_card_of_hasDegThreeVertex_induce_typeDCoxeterGraph {n : ℕ}
    {U : Set (Fin (typeDNumGen n))}
    {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c) : 4 ≤ Nat.card c :=
  (four_le_and_nonempty_iso_of_hasDegThreeVertex_induce_typeDCoxeterGraph hc).1

/-- Any connected component `c` of `(typeDCoxeterMatrix n).graph.induce U` containing a degree-`3`
vertex is isomorphic to `(typeDCoxeterMatrix (Nat.card c)).graph`. -/
theorem nonempty_iso_typeDCoxeterGraph_of_hasDegThreeVertex_induce {n : ℕ}
    {U : Set (Fin (typeDNumGen n))}
    {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c) :
    Nonempty (c.toSimpleGraph ≃g (typeDCoxeterMatrix (Nat.card c)).graph) :=
  (four_le_and_nonempty_iso_of_hasDegThreeVertex_induce_typeDCoxeterGraph hc).2

/-- On a degree-`3`-bearing connected component `c` of `(typeDCoxeterMatrix n).graph.induce U`,
`indepTotalCard c.toSimpleGraph = typeDSeq (Nat.card c)`. -/
theorem indepTotalCard_of_hasDegThreeVertex_induce_typeDCoxeterGraph {n : ℕ}
    {U : Set (Fin (typeDNumGen n))}
    {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c) :
    indepTotalCard c.toSimpleGraph = typeDSeq (Nat.card c) := by
  obtain ⟨e⟩ := nonempty_iso_typeDCoxeterGraph_of_hasDegThreeVertex_induce hc
  rw [indepTotalCard_congr e, indepTotalCard_typeDCoxeterGraph]

/-- On any connected component `c` of `(typeDCoxeterMatrix n).graph.induce U` without a degree-`3`
vertex, `c.toSimpleGraph` is a path graph and `indepTotalCard c.toSimpleGraph` equals
`Nat.fib (Nat.card c + 2)`. -/
theorem indepTotalCard_of_not_hasDegThreeVertex_induce_typeDCoxeterGraph {n : ℕ}
    {U : Set (Fin (typeDNumGen n))}
    {c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : ¬ HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c) :
    indepTotalCard c.toSimpleGraph = Nat.fib (Nat.card c + 2) := by
  let _ := Fintype.ofFinite c
  classical
  have htree := ((isAcyclic_typeDCoxeterGraph n).induce U).isTree_connectedComponent c
  have hdeg : ∀ x : c, c.toSimpleGraph.degree x ≤ 2 := fun x ↦ by
    rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_toSimpleGraph]
    have hle := (ncard_neighborSet_induce_le _ U (x : U)).trans
      (ncard_neighborSet_typeDCoxeterGraph_le_three n (x : U).1)
    have hne : (((typeDCoxeterMatrix n).graph.induce U).neighborSet (x : U)).ncard ≠ 3 :=
      fun h3 ↦ hc ⟨x, h3⟩
    omega
  obtain ⟨e⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rw [indepTotalCard_congr e, indepTotalCard_pathGraph, Nat.card_eq_fintype_card]

/-- Total independent-set count of an arbitrary induced subgraph
`H := (typeDCoxeterMatrix n).graph.induce U` (`Finset.prod` form): equals
`typeDSeq (degThreeCompCard H)` times the product of `Nat.fib (Nat.card c + 2)` over all connected
components `c` without a degree-`3` vertex. -/
theorem indepTotalCard_induce_typeDCoxeterGraph (n : ℕ) (U : Set (Fin (typeDNumGen n)))
    [Fintype ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U))] :
    indepTotalCard ((typeDCoxeterMatrix n).graph.induce U) =
      typeDSeq (degThreeCompCard ((typeDCoxeterMatrix n).graph.induce U)) *
        ∏ c ∈ Finset.univ.filter (fun c :
            ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c),
          Nat.fib (Nat.card c + 2) := by
  let H := (typeDCoxeterMatrix n).graph.induce U
  change indepTotalCard H = typeDSeq (degThreeCompCard H) *
    ∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
      Nat.fib (Nat.card c + 2)
  rw [indepTotalCard_eq_prod_connectedComponent,
    (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset H.ConnectedComponent)
      (HasDegThreeVertex H) (fun c ↦ indepTotalCard c.toSimpleGraph)).symm]
  congr 1
  · by_cases hex : ∃ c : H.ConnectedComponent, HasDegThreeVertex H c
    · obtain ⟨c₀, hc₀⟩ := hex
      have hfilt : Finset.univ.filter (HasDegThreeVertex H) = {c₀} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hc ↦ congrArg Subtype.val
          (Subsingleton.elim (⟨c, hc⟩ : {d // HasDegThreeVertex H d}) ⟨c₀, hc₀⟩), fun h ↦ h ▸ hc₀⟩
      rw [hfilt, Finset.prod_singleton,
        indepTotalCard_of_hasDegThreeVertex_induce_typeDCoxeterGraph hc₀,
        degThreeCompCard_eq_card_of_subsingleton hc₀]
    · push Not at hex
      have hfilt : Finset.univ.filter (HasDegThreeVertex H) = ∅ := by ext c; simp [hex c]
      rw [hfilt, Finset.prod_empty, degThreeCompCard_eq_zero_of_forall_not hex, typeDSeq_zero]
  · refine Finset.prod_congr rfl fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact indepTotalCard_of_not_hasDegThreeVertex_induce_typeDCoxeterGraph hc

/-- `finprod` version of `indepTotalCard_induce_typeDCoxeterGraph` requiring no `Fintype` or
`DecidablePred` instances on connected components. -/
theorem indepTotalCard_induce_typeDCoxeterGraph_finprod (n : ℕ) (U : Set (Fin (typeDNumGen n))) :
    indepTotalCard ((typeDCoxeterMatrix n).graph.induce U) =
      typeDSeq (degThreeCompCard ((typeDCoxeterMatrix n).graph.induce U)) *
        ∏ᶠ (c : ((typeDCoxeterMatrix n).graph.induce U).ConnectedComponent)
          (_ : ¬ HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce U) c),
          Nat.fib (Nat.card c + 2) := by
  classical
  let H := (typeDCoxeterMatrix n).graph.induce U
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [indepTotalCard_induce_typeDCoxeterGraph n U]
  congr 1
  change (∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
      Nat.fib (Nat.card c + 2)) =
    ∏ᶠ (c : H.ConnectedComponent) (_ : ¬ HasDegThreeVertex H c), Nat.fib (Nat.card c + 2)
  rw [Finset.prod_filter, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [finprod_eq_dif]
  split_ifs <;> rfl

end Papers.arxiv_2403_07989
