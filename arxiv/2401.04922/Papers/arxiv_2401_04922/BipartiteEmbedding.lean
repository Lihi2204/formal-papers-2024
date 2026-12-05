module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Gasarch, Gary Peng, "The Induced
   Bipartite Ramsey Theorem: An Exposition", arXiv:2401.04922, https://arxiv.org/abs/2401.04922.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04922.Defs

/-!
# Induced Embeddings of Arbitrary Finite Bipartite Graphs into $B_{a, b}$

This module formalizes the bipartite embedding construction of Section 6 of William Gasarch and
Gary Peng, *The Induced Bipartite Ramsey Theorem: An Exposition* (`arXiv:2401.04922`), under
standard Lean axioms. It constructs the five-edge non-complete bipartite benchmark graph $G$ on
`Fin 3 ⊕ Fin 2`, proves that $G$ is not isomorphic (or even induced-embeddable) into any complete
bipartite graph $K_{A, B}$, builds explicit induced embeddings of $G$ into both $B_{7, 4}$ and
$B_{8, 4}$, proves the universal induced embedding theorem mapping any finite bipartite graph
`fromBipartiteSet E` on `Fin c ⊕ Fin d` into $B_{2c + d, c + 1}$ (together with the size-ordered
variant `b ≤ a` for every finite `SimpleGraph.IsBipartite` graph), and establishes the sharp
converse characterization: a finite simple graph admits an induced embedding into some $B_{a, b}$
if and only if it is bipartite (with $K_3$ as a concrete non-embeddability witness).

## Main declarations

- `Papers.arxiv_2401_04922.smallBipartiteEdges`,
  `Papers.arxiv_2401_04922.smallBipartiteGraph`: the five-edge bipartite benchmark graph on
  `Fin 3 ⊕ Fin 2`, which is not induced-embeddable into any complete bipartite graph.
- `Papers.arxiv_2401_04922.smallBipartiteEmbeddingSevenFour`,
  `Papers.arxiv_2401_04922.smallBipartiteEmbeddingEightFour`: explicit induced embeddings of
  `smallBipartiteGraph` into `subsetIncidenceGraph 7 4` and `subsetIncidenceGraph 8 4`.
- `Papers.arxiv_2401_04922.bipartiteLeftNeighbors`,
  `Papers.arxiv_2401_04922.subsetIncidenceRightSubset`,
  `Papers.arxiv_2401_04922.embeddingSubsetIncidenceOfFinBipartite`: explicit induced embedding
  of `fromBipartiteSet E` on `Fin c ⊕ Fin d` into `subsetIncidenceGraph (2 * c + d) (c + 1)`.
- `Papers.arxiv_2401_04922.exists_embedding_subsetIncidence_fromBipartiteSet`,
  `Papers.arxiv_2401_04922.exists_embedding_subsetIncidence_of_isBipartite`: universal induced
  embedding of any finite bipartite graph into `subsetIncidenceGraph a b` with `b ≤ a`.
- `Papers.arxiv_2401_04922.isBipartite_of_embedding_subsetIncidenceGraph`,
  `Papers.arxiv_2401_04922.isBipartite_iff_exists_embedding_subsetIncidenceGraph`,
  `Papers.arxiv_2401_04922.isEmpty_embedding_top_fin_three_subsetIncidenceGraph`: converse
  bipartite characterization and $K_3$ sharpness witness.

## Source correspondence

Corresponds to Section 6 up through Lemma 6.2 (`main.tex`, lines 655–747) of `arXiv:2401.04922`:
- Section 6, Figure 6.1: `smallBipartiteEdges`, `smallBipartiteGraph`,
  `isBipartiteWith_smallBipartiteGraph`, `isBipartite_smallBipartiteGraph`,
  `card_edgeFinset_smallBipartiteGraph`, `smallBipartiteGraph_ne_completeBipartiteGraph`,
  `isEmpty_embedding_smallBipartiteGraph_completeBipartiteGraph`,
  `isEmpty_iso_smallBipartiteGraph_completeBipartiteGraph`.
- Section 6, Proposition 6.1 proof construction and Figure 6.2:
  `smallBipartiteEmbeddingSevenFour` (realizing the two $4$-subsets `{0, 1, 2, 3}` and
  `{0, 2, 4, 5}` inside `Fin 7`; note that line 689 of the source text lists an unused extra
  label `3'` among eight symbols while `B_{7, 4}` uses seven left vertices `Fin 7`), and
  `smallBipartiteEmbeddingEightFour` (the `a = 2 * 3 + 2 = 8`, `b = 3 + 1 = 4` specialization).
- Section 6, Lemma 6.2: `bipartiteLeftNeighbors`,
  `subsetIncidenceRightSubset`, `embeddingSubsetIncidenceOfFinBipartite`,
  `embeddingSubsetIncidenceOfLeLeft`, `exists_embedding_subsetIncidence_fromBipartiteSet`,
  `exists_embedding_subsetIncidence_of_isBipartite`,
  `exists_embedding_subsetIncidence_of_isBipartite'`.
- Sharpness and converse characterization: `isBipartite_of_hom_subsetIncidenceGraph`,
  `isBipartite_of_embedding_subsetIncidenceGraph`,
  `isBipartite_iff_exists_embedding_subsetIncidenceGraph`, `not_isBipartite_top_fin_three`,
  `isEmpty_hom_top_fin_three_subsetIncidenceGraph`,
  `isEmpty_embedding_top_fin_three_subsetIncidenceGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2401_04922

/-! ### 1. Five-Edge Benchmark Graph and Induced Embeddings into $B_{7, 4}$ and $B_{8, 4}$ -/

section SmallBipartite

/-- The five cross-edges `(0, 0)`, `(0, 1)`, `(1, 0)`, `(2, 0)`, `(2, 1)` on `Fin 3 × Fin 2`
representing the small bipartite benchmark graph. -/
def smallBipartiteEdges : Finset (Fin 3 × Fin 2) :=
  {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)}

/-- The five-edge bipartite benchmark graph on `Fin 3 ⊕ Fin 2`. -/
def smallBipartiteGraph : SimpleGraph (Fin 3 ⊕ Fin 2) :=
  fromBipartiteSet {p | p ∈ smallBipartiteEdges}

/-- Definitional equality for `smallBipartiteGraph`. -/
lemma smallBipartiteGraph_def :
    smallBipartiteGraph = fromBipartiteSet {p | p ∈ smallBipartiteEdges} := by rfl

@[simp, grind =]
theorem smallBipartiteGraph_adj_inl_inr {a : Fin 3} {b : Fin 2} :
    smallBipartiteGraph.Adj (.inl a) (.inr b) ↔ (a, b) ∈ smallBipartiteEdges := by rfl

@[simp, grind =]
theorem smallBipartiteGraph_adj_inr_inl {a : Fin 3} {b : Fin 2} :
    smallBipartiteGraph.Adj (.inr b) (.inl a) ↔ (a, b) ∈ smallBipartiteEdges := by rfl

@[simp]
theorem not_smallBipartiteGraph_adj_inl_inl {a₁ a₂ : Fin 3} :
    ¬ smallBipartiteGraph.Adj (.inl a₁) (.inl a₂) := by exact id

@[simp]
theorem not_smallBipartiteGraph_adj_inr_inr {b₁ b₂ : Fin 2} :
    ¬ smallBipartiteGraph.Adj (.inr b₁) (.inr b₂) := by exact id

/-- Full vertex-pair adjacency characterization for `smallBipartiteGraph`. -/
theorem smallBipartiteGraph_adj {u v : Fin 3 ⊕ Fin 2} :
    smallBipartiteGraph.Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b ∧ (a, b) ∈ smallBipartiteEdges) ∨
        (∃ a b, u = .inr b ∧ v = .inl a ∧ (a, b) ∈ smallBipartiteEdges) :=
  fromBipartiteSet_adj

/-- Decidability of adjacency in `smallBipartiteGraph`. -/
instance instDecidableRelSmallBipartiteGraphAdj : DecidableRel smallBipartiteGraph.Adj
  | .inl a, .inr b => inferInstanceAs (Decidable ((a, b) ∈ smallBipartiteEdges))
  | .inr b, .inl a => inferInstanceAs (Decidable ((a, b) ∈ smallBipartiteEdges))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- Canonical bipartition of `smallBipartiteGraph` into `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_smallBipartiteGraph :
    smallBipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_fromBipartiteSet _

/-- `smallBipartiteGraph` is bipartite. -/
theorem isBipartite_smallBipartiteGraph : smallBipartiteGraph.IsBipartite :=
  isBipartite_fromBipartiteSet _

/-- `smallBipartiteGraph` has exactly `5` edges. -/
theorem card_edgeFinset_smallBipartiteGraph : #smallBipartiteGraph.edgeFinset = 5 := by
  decide

/-- The vertices `Sum.inl 1` and `Sum.inr 1` are non-adjacent in `smallBipartiteGraph`. -/
theorem not_smallBipartiteGraph_adj_one_one :
    ¬ smallBipartiteGraph.Adj (.inl 1) (.inr 1) := by
  decide

/-- `smallBipartiteGraph` is strictly non-complete on `Fin 3 ⊕ Fin 2`. -/
theorem smallBipartiteGraph_ne_completeBipartiteGraph :
    smallBipartiteGraph ≠ completeBipartiteGraph (Fin 3) (Fin 2) := by
  intro heq
  have hadj : smallBipartiteGraph.Adj (.inl 1) (.inr 1) := by
    rw [heq]
    simp
  exact not_smallBipartiteGraph_adj_one_one hadj

/-- `smallBipartiteGraph` admits no induced embedding into any complete bipartite graph
`completeBipartiteGraph A B`, because its induced four-vertex path `(inl 1, inr 0, inl 0, inr 1)`
forces `f (.inl 1)` and `f (.inr 1)` into opposite parts. -/
theorem isEmpty_embedding_smallBipartiteGraph_completeBipartiteGraph (A B : Type*) :
    IsEmpty (smallBipartiteGraph ↪g completeBipartiteGraph A B) := by
  refine ⟨fun f ↦ ?_⟩
  have h00 : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inr 0)) :=
    f.map_adj_iff.mpr (by decide : smallBipartiteGraph.Adj (.inl 0) (.inr 0))
  have h01 : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inr 1)) :=
    f.map_adj_iff.mpr (by decide : smallBipartiteGraph.Adj (.inl 0) (.inr 1))
  have h10 : (completeBipartiteGraph A B).Adj (f (.inl 1)) (f (.inr 0)) :=
    f.map_adj_iff.mpr (by decide : smallBipartiteGraph.Adj (.inl 1) (.inr 0))
  have h11 : (completeBipartiteGraph A B).Adj (f (.inl 1)) (f (.inr 1)) := by
    cases hfx0 : f (.inl 0) <;> cases hfy0 : f (.inr 0) <;>
      cases hfy1 : f (.inr 1) <;> cases hfx1 : f (.inl 1) <;>
      simp_all
  exact not_smallBipartiteGraph_adj_one_one (f.map_adj_iff.mp h11)

/-- `smallBipartiteGraph` is not isomorphic to any complete bipartite graph
`completeBipartiteGraph A B`. -/
theorem isEmpty_iso_smallBipartiteGraph_completeBipartiteGraph (A B : Type*) :
    IsEmpty (smallBipartiteGraph ≃g completeBipartiteGraph A B) :=
  ⟨fun e ↦ (isEmpty_embedding_smallBipartiteGraph_completeBipartiteGraph A B).false e.toEmbedding⟩

/-- Explicit induced graph embedding of `smallBipartiteGraph` into `subsetIncidenceGraph 7 4`,
sending left vertices `0, 1, 2` to `0, 1, 2 : Fin 7` and right vertices `0, 1` to the
`4`-subsets `{0, 1, 2, 3}` and `{0, 2, 4, 5}`. -/
def smallBipartiteEmbeddingSevenFour : smallBipartiteGraph ↪g subsetIncidenceGraph 7 4 :=
  embeddingSubsetIncidenceOfParts
    (Fin.castLEEmb (by omega))
    ⟨fun j ↦ ⟨if j = 0 then {0, 1, 2, 3} else {0, 2, 4, 5}, by revert j; decide⟩,
     by
      intro j₁ j₂ hj
      exact (by decide : ∀ x y : Fin 2,
        (if x = 0 then ({0, 1, 2, 3} : Finset (Fin 7)) else {0, 2, 4, 5}) =
          (if y = 0 then ({0, 1, 2, 3} : Finset (Fin 7)) else {0, 2, 4, 5}) → x = y) j₁ j₂
        (congrArg Subtype.val hj)⟩
    (by
      intro a b
      simp only [Fin.castLEEmb_apply, Function.Embedding.coeFn_mk, Set.mem_ofPred_eq]
      revert a b
      decide)

@[simp]
theorem smallBipartiteEmbeddingSevenFour_apply_inl (a : Fin 3) :
    smallBipartiteEmbeddingSevenFour (.inl a) = .inl (a.castLE (by omega)) := by
  rfl

@[simp]
theorem smallBipartiteEmbeddingSevenFour_apply_inr_zero :
    smallBipartiteEmbeddingSevenFour (.inr 0) = .inr ⟨{0, 1, 2, 3}, by decide⟩ := by
  change (Sum.inr ⟨if (0 : Fin 2) = 0 then {0, 1, 2, 3} else {0, 2, 4, 5}, by decide⟩ :
      Fin 7 ⊕ SubsetVertex 7 4) = _
  simp

@[simp]
theorem smallBipartiteEmbeddingSevenFour_apply_inr_one :
    smallBipartiteEmbeddingSevenFour (.inr 1) = .inr ⟨{0, 2, 4, 5}, by decide⟩ := by
  change (Sum.inr ⟨if (1 : Fin 2) = 0 then {0, 1, 2, 3} else {0, 2, 4, 5}, by decide⟩ :
      Fin 7 ⊕ SubsetVertex 7 4) = _
  simp

/-- `smallBipartiteGraph` admits an induced embedding into `subsetIncidenceGraph 7 4`. -/
theorem nonempty_embedding_smallBipartiteGraph_seven_four :
    Nonempty (smallBipartiteGraph ↪g subsetIncidenceGraph 7 4) :=
  ⟨smallBipartiteEmbeddingSevenFour⟩

end SmallBipartite

/-! ### 2. Universal Induced Embedding of Finite Bipartite Graphs into $B_{a, b}$ -/

section BipartiteEmbedding

/-- Finite set of left neighbors `i : Fin c` adjacent to `j : Fin d` under `E`. -/
noncomputable def bipartiteLeftNeighbors {c d : ℕ} (E : Set (Fin c × Fin d)) (j : Fin d) :
    Finset (Fin c) :=
  @Finset.filter (Fin c) (fun i ↦ (i, j) ∈ E) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_bipartiteLeftNeighbors {c d : ℕ} (E : Set (Fin c × Fin d)) (j : Fin d)
    (i : Fin c) :
    i ∈ bipartiteLeftNeighbors E j ↔ (i, j) ∈ E := by
  simp [bipartiteLeftNeighbors]

/-- Every right vertex has at most `c` left neighbors in `Fin c`. -/
theorem card_bipartiteLeftNeighbors_le {c d : ℕ} (E : Set (Fin c × Fin d)) (j : Fin d) :
    #(bipartiteLeftNeighbors E j) ≤ c := by
  simpa using Finset.card_le_univ (bipartiteLeftNeighbors E j)

/-- The `(c + 1)`-element subset of `Fin (2 * c + d)` assigned to right vertex `j : Fin d` in
the universal bipartite-to-subset-incidence embedding: the union of the neighbors of `j` mapped
into `{0, ..., c - 1}`, padding vertices `{c, ..., c + (c - L) - 1}`, and the distinguishing
vertex `2 * c + j`. -/
noncomputable def subsetIncidenceRightSubset {c d : ℕ} (E : Set (Fin c × Fin d))
    (j : Fin d) : Finset (Fin (2 * c + d)) :=
  let nbrs := bipartiteLeftNeighbors E j
  let origEmb : Fin c ↪ Fin (2 * c + d) := Fin.castLEEmb (by omega)
  let padEmb : Fin c ↪ Fin (2 * c + d) :=
    ⟨fun t ↦ ⟨c + t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simp_all)⟩
  let distV : Fin (2 * c + d) := ⟨2 * c + j.1, by omega⟩
  let leftPart : Finset (Fin (2 * c + d)) := nbrs.map origEmb
  let padPart : Finset (Fin (2 * c + d)) :=
    ((Finset.univ : Finset (Fin (c - #nbrs))).map (Fin.castLEEmb (Nat.sub_le c #nbrs))).map padEmb
  insert distV (leftPart ∪ padPart)

/-- Definitional equality for `subsetIncidenceRightSubset`. -/
lemma subsetIncidenceRightSubset_def {c d : ℕ} (E : Set (Fin c × Fin d)) (j : Fin d) :
    subsetIncidenceRightSubset E j =
      let nbrs := bipartiteLeftNeighbors E j
      let origEmb : Fin c ↪ Fin (2 * c + d) := Fin.castLEEmb (by omega)
      let padEmb : Fin c ↪ Fin (2 * c + d) :=
        ⟨fun t ↦ ⟨c + t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simp_all)⟩
      let distV : Fin (2 * c + d) := ⟨2 * c + j.1, by omega⟩
      let leftPart : Finset (Fin (2 * c + d)) := nbrs.map origEmb
      let padPart : Finset (Fin (2 * c + d)) :=
        ((Finset.univ : Finset (Fin (c - #nbrs))).map
          (Fin.castLEEmb (Nat.sub_le c #nbrs))).map padEmb
      insert distV (leftPart ∪ padPart) := by
  rfl

private lemma mem_subsetIncidenceRightSubset_bounds {c d : ℕ} {E : Set (Fin c × Fin d)}
    {j : Fin d} {x : Fin (2 * c + d)} (hx : x ∈ subsetIncidenceRightSubset E j) :
    x = ⟨2 * c + j.1, by omega⟩ ∨
      (x.1 < c ∧ ∃ i : Fin c, x = i.castLE (by omega) ∧ (i, j) ∈ E) ∨
      (c ≤ x.1 ∧ x.1 < 2 * c) := by
  rw [subsetIncidenceRightSubset_def] at hx
  dsimp only at hx
  rw [Finset.mem_insert, Finset.mem_union] at hx
  rcases hx with heq | hL | hP
  · exact Or.inl heq
  · right; left
    rcases Finset.mem_map.mp hL with ⟨i, hi, rfl⟩
    rw [mem_bipartiteLeftNeighbors] at hi
    exact ⟨i.isLt, i, rfl, hi⟩
  · right; right
    rcases Finset.mem_map.mp hP with ⟨t, _, rfl⟩
    exact ⟨Nat.le_add_right c t.1, Nat.add_lt_add_left t.isLt c |>.trans_eq (Nat.two_mul c).symm⟩

/-- Every right-part subset `subsetIncidenceRightSubset E j` has exact cardinality `c + 1`. -/
theorem card_subsetIncidenceRightSubset {c d : ℕ} (E : Set (Fin c × Fin d)) (j : Fin d) :
    #(subsetIncidenceRightSubset E j) = c + 1 := by
  rw [subsetIncidenceRightSubset_def]
  dsimp only
  let nbrs := bipartiteLeftNeighbors E j
  let origEmb : Fin c ↪ Fin (2 * c + d) := Fin.castLEEmb (by omega)
  let padEmb : Fin c ↪ Fin (2 * c + d) :=
    ⟨fun t ↦ ⟨c + t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simp_all)⟩
  let distV : Fin (2 * c + d) := ⟨2 * c + j.1, by omega⟩
  have hdisj : Disjoint (nbrs.map origEmb)
      (((Finset.univ : Finset (Fin (c - #nbrs))).map
        (Fin.castLEEmb (Nat.sub_le c #nbrs))).map padEmb) := by
    rw [Finset.disjoint_left]
    intro x hL hP
    have h1 : x.1 < c := by
      rcases Finset.mem_map.mp hL with ⟨i, _, rfl⟩
      exact i.isLt
    have h2 : c ≤ x.1 := by
      rcases Finset.mem_map.mp hP with ⟨t, _, rfl⟩
      exact Nat.le_add_right c t.1
    omega
  have hnot : distV ∉ nbrs.map origEmb ∪
      ((Finset.univ : Finset (Fin (c - #nbrs))).map
        (Fin.castLEEmb (Nat.sub_le c #nbrs))).map padEmb := by
    rw [Finset.mem_union]
    rintro (hL | hP)
    · rcases Finset.mem_map.mp hL with ⟨i, _, hi⟩
      have h1 : distV.1 < c := by
        rw [← hi]
        exact i.isLt
      have h2 : distV.1 = 2 * c + j.1 := rfl
      omega
    · rcases Finset.mem_map.mp hP with ⟨t, _, ht⟩
      have h1 : distV.1 < 2 * c := by
        rw [← ht]
        exact Nat.add_lt_add_left t.isLt c |>.trans_eq (Nat.two_mul c).symm
      have h2 : distV.1 = 2 * c + j.1 := rfl
      omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_fin]
  have hle : #nbrs ≤ c := card_bipartiteLeftNeighbors_le E j
  omega

/-- Membership of an original left vertex `i.castLE _` in `subsetIncidenceRightSubset E j` holds
if and only if `(i, j) ∈ E`. -/
@[simp]
theorem castLE_mem_subsetIncidenceRightSubset_iff {c d : ℕ} (E : Set (Fin c × Fin d))
    (i : Fin c) (j : Fin d) :
    i.castLE (by omega) ∈ subsetIncidenceRightSubset E j ↔ (i, j) ∈ E := by
  constructor
  · intro hmem
    rcases mem_subsetIncidenceRightSubset_bounds hmem with heq | ⟨_, i', hi', hE⟩ | ⟨hle, _⟩
    · have hval : i.1 = 2 * c + j.1 := congrArg Fin.val heq
      have hi := i.isLt
      omega
    · have hi_eq : i = i' := Fin.ext (by simpa using congrArg Fin.val hi')
      exact hi_eq ▸ hE
    · change c ≤ i.1 at hle
      have hi := i.isLt
      omega
  · intro hE
    rw [subsetIncidenceRightSubset_def]
    dsimp only
    rw [Finset.mem_insert, Finset.mem_union]
    right; left
    rw [Finset.mem_map]
    exact ⟨i, (mem_bipartiteLeftNeighbors E j i).mpr hE, rfl⟩

/-- The distinguishing vertex `2 * c + j'` belongs to `subsetIncidenceRightSubset E j` if and
only if `j' = j`. -/
@[simp]
theorem distinguisher_mem_subsetIncidenceRightSubset_iff {c d : ℕ} (E : Set (Fin c × Fin d))
    (j j' : Fin d) :
    (⟨2 * c + j'.1, by omega⟩ : Fin (2 * c + d)) ∈ subsetIncidenceRightSubset E j ↔ j' = j := by
  constructor
  · intro hmem
    rcases mem_subsetIncidenceRightSubset_bounds hmem with heq | ⟨hlt, _⟩ | ⟨_, hlt⟩
    · exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
    · change 2 * c + j'.1 < c at hlt
      omega
    · change 2 * c + j'.1 < 2 * c at hlt
      omega
  · rintro rfl
    rw [subsetIncidenceRightSubset_def]
    exact Finset.mem_insert_self _ _

/-- The right-part vertex embedding `Fin d ↪ SubsetVertex (2 * c + d) (c + 1)` induced by
`subsetIncidenceRightSubset`. -/
noncomputable def subsetIncidenceRightEmbedding {c d : ℕ} (E : Set (Fin c × Fin d)) :
    Fin d ↪ SubsetVertex (2 * c + d) (c + 1) where
  toFun j := ⟨subsetIncidenceRightSubset E j, card_subsetIncidenceRightSubset E j⟩
  inj' j₁ j₂ h := by
    have hset : subsetIncidenceRightSubset E j₁ = subsetIncidenceRightSubset E j₂ :=
      congrArg Subtype.val h
    have hmem : (⟨2 * c + j₁.1, by omega⟩ : Fin (2 * c + d)) ∈
        subsetIncidenceRightSubset E j₂ := by
      rw [← hset]
      exact (distinguisher_mem_subsetIncidenceRightSubset_iff E j₁ j₁).mpr rfl
    exact (distinguisher_mem_subsetIncidenceRightSubset_iff E j₂ j₁).mp hmem

/-- Universal induced graph embedding of any finite explicit bipartite graph
`fromBipartiteSet E` on `Fin c ⊕ Fin d` into `subsetIncidenceGraph (2 * c + d) (c + 1)`. -/
noncomputable def embeddingSubsetIncidenceOfFinBipartite {c d : ℕ} (E : Set (Fin c × Fin d)) :
    fromBipartiteSet E ↪g subsetIncidenceGraph (2 * c + d) (c + 1) :=
  embeddingSubsetIncidenceOfParts
    (Fin.castLEEmb (by omega))
    (subsetIncidenceRightEmbedding E)
    (fun i j ↦ castLE_mem_subsetIncidenceRightSubset_iff E i j)

@[simp]
theorem embeddingSubsetIncidenceOfFinBipartite_apply_inl {c d : ℕ} (E : Set (Fin c × Fin d))
    (i : Fin c) :
    embeddingSubsetIncidenceOfFinBipartite E (.inl i) = .inl (i.castLE (by omega)) := by
  rfl

@[simp]
theorem embeddingSubsetIncidenceOfFinBipartite_apply_inr {c d : ℕ} (E : Set (Fin c × Fin d))
    (j : Fin d) :
    embeddingSubsetIncidenceOfFinBipartite E (.inr j) =
      .inr ⟨subsetIncidenceRightSubset E j, card_subsetIncidenceRightSubset E j⟩ := by
  rfl

/-- Specialization of the universal embedding to `smallBipartiteGraph` (`c = 3`, `d = 2`), yielding
an explicit induced embedding into `subsetIncidenceGraph 8 4`. -/
noncomputable def smallBipartiteEmbeddingEightFour :
    smallBipartiteGraph ↪g subsetIncidenceGraph 8 4 :=
  embeddingSubsetIncidenceOfFinBipartite {p | p ∈ smallBipartiteEdges}

@[simp]
theorem smallBipartiteEmbeddingEightFour_apply_inl (a : Fin 3) :
    smallBipartiteEmbeddingEightFour (.inl a) = .inl (a.castLE (by omega)) := by
  rfl

@[simp]
theorem smallBipartiteEmbeddingEightFour_apply_inr (b : Fin 2) :
    smallBipartiteEmbeddingEightFour (.inr b) =
      .inr ⟨subsetIncidenceRightSubset {p | p ∈ smallBipartiteEdges} b,
        card_subsetIncidenceRightSubset {p | p ∈ smallBipartiteEdges} b⟩ := by
  rfl

/-- Increasing the left ground-set size `a ≤ a'` induces a canonical graph embedding
`subsetIncidenceGraph a b ↪g subsetIncidenceGraph a' b`. -/
def embeddingSubsetIncidenceOfLeLeft {a a' : ℕ} (b : ℕ) (h : a ≤ a') :
    subsetIncidenceGraph a b ↪g subsetIncidenceGraph a' b :=
  let fL : Fin a ↪ Fin a' := Fin.castLEEmb h
  let fR : SubsetVertex a b ↪ SubsetVertex a' b :=
    { toFun := fun X ↦ ⟨X.1.map fL, (Finset.card_map fL).trans X.2⟩
      inj' := fun _ _ hXY ↦
        Subtype.ext (Finset.map_injective fL (congrArg Subtype.val hXY)) }
  embeddingSubsetIncidenceGraph fL fR (fun _ _ ↦ Finset.mem_map' fL)

@[simp]
theorem embeddingSubsetIncidenceOfLeLeft_apply_inl {a a' : ℕ} (b : ℕ) (h : a ≤ a') (x : Fin a) :
    embeddingSubsetIncidenceOfLeLeft b h (.inl x) = .inl (x.castLE h) := by
  rfl

@[simp]
theorem embeddingSubsetIncidenceOfLeLeft_apply_inr {a a' : ℕ} (b : ℕ) (h : a ≤ a')
    (X : SubsetVertex a b) :
    embeddingSubsetIncidenceOfLeLeft b h (.inr X) =
      .inr ⟨X.1.map (Fin.castLEEmb h), (Finset.card_map (Fin.castLEEmb h)).trans X.2⟩ := by
  rfl

/-- Every finite explicit bipartite graph `fromBipartiteSet E` admits an induced embedding into
some `subsetIncidenceGraph a b` with `0 < b` and `b ≤ a`. -/
theorem exists_pos_embedding_subsetIncidence_fromBipartiteSet {A B : Type*} [Finite A] [Finite B]
    (E : Set (A × B)) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ Nonempty (fromBipartiteSet E ↪g subsetIncidenceGraph a b) := by
  cases nonempty_fintype A
  cases nonempty_fintype B
  let c : ℕ := Fintype.card A
  let d : ℕ := Fintype.card B
  let eA : A ≃ Fin c := Fintype.equivFin A
  let eB : B ≃ Fin d := Fintype.equivFin B
  let E' : Set (Fin c × Fin d) := {p | (eA.symm p.1, eB.symm p.2) ∈ E}
  let iso : fromBipartiteSet E ≃g fromBipartiteSet E' := by
    refine isoFromBipartiteParts eA eB (fun a b ↦ ?_)
    simp [E']
  let a : ℕ := max (2 * c + d) (c + 1)
  let embFin : fromBipartiteSet E' ↪g subsetIncidenceGraph (2 * c + d) (c + 1) :=
    embeddingSubsetIncidenceOfFinBipartite E'
  let embPad : subsetIncidenceGraph (2 * c + d) (c + 1) ↪g subsetIncidenceGraph a (c + 1) :=
    embeddingSubsetIncidenceOfLeLeft (c + 1) (le_max_left _ _)
  exact ⟨a, c + 1, Nat.succ_pos c, le_max_right _ _, ⟨(embPad.comp embFin).comp iso.toEmbedding⟩⟩

/-- Every finite explicit bipartite graph `fromBipartiteSet E` admits an induced embedding into
some `subsetIncidenceGraph a b` with `b ≤ a`. -/
theorem exists_embedding_subsetIncidence_fromBipartiteSet {A B : Type*} [Finite A] [Finite B]
    (E : Set (A × B)) :
    ∃ a b : ℕ, b ≤ a ∧ Nonempty (fromBipartiteSet E ↪g subsetIncidenceGraph a b) := by
  obtain ⟨a, b, _, hba, h⟩ := exists_pos_embedding_subsetIncidence_fromBipartiteSet E
  exact ⟨a, b, hba, h⟩

/-- Every finite bipartite simple graph admits an induced embedding into some
`subsetIncidenceGraph a b` with `0 < b` and `b ≤ a`. -/
theorem exists_pos_embedding_subsetIncidence_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ Nonempty (G ↪g subsetIncidenceGraph a b) := by
  obtain ⟨c, d, E, ⟨iso⟩⟩ := exists_fin_iso_fromBipartiteSet_of_isBipartite hG
  obtain ⟨a, b, hbpos, hba, ⟨emb⟩⟩ := exists_pos_embedding_subsetIncidence_fromBipartiteSet E
  exact ⟨a, b, hbpos, hba, ⟨emb.comp iso.toEmbedding⟩⟩

/-- Every finite bipartite simple graph admits an induced embedding into some
`subsetIncidenceGraph a b` with `b ≤ a`. -/
theorem exists_embedding_subsetIncidence_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ a b : ℕ, b ≤ a ∧ Nonempty (G ↪g subsetIncidenceGraph a b) := by
  obtain ⟨a, b, _, hba, h⟩ := exists_pos_embedding_subsetIncidence_of_isBipartite hG
  exact ⟨a, b, hba, h⟩

/-- Existential form of the universal bipartite embedding into `subsetIncidenceGraph a b`. -/
theorem exists_embedding_subsetIncidence_of_isBipartite' {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ a b : ℕ, Nonempty (G ↪g subsetIncidenceGraph a b) := by
  obtain ⟨a, b, _, h⟩ := exists_embedding_subsetIncidence_of_isBipartite hG
  exact ⟨a, b, h⟩

end BipartiteEmbedding

/-! ### 3. Converse Characterization and Non-Bipartite Sharpness -/

section Converse

/-- Any graph admitting a homomorphism into `subsetIncidenceGraph a b` is bipartite. -/
theorem isBipartite_of_hom_subsetIncidenceGraph {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (h : Nonempty (G →g subsetIncidenceGraph a b)) : G.IsBipartite := by
  obtain ⟨f⟩ := h
  exact (isBipartite_subsetIncidenceGraph a b).of_hom f

/-- Any graph admitting an induced embedding into `subsetIncidenceGraph a b` is bipartite. -/
theorem isBipartite_of_embedding_subsetIncidenceGraph {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (h : Nonempty (G ↪g subsetIncidenceGraph a b)) : G.IsBipartite := by
  obtain ⟨f⟩ := h
  exact isBipartite_of_hom_subsetIncidenceGraph ⟨f.toHom⟩

/-- A finite simple graph is bipartite if and only if it admits an induced embedding into
`subsetIncidenceGraph a b` for some `a, b : ℕ`. -/
theorem isBipartite_iff_exists_embedding_subsetIncidenceGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsBipartite ↔ ∃ a b : ℕ, Nonempty (G ↪g subsetIncidenceGraph a b) :=
  ⟨exists_embedding_subsetIncidence_of_isBipartite',
    fun ⟨_, _, h⟩ ↦ isBipartite_of_embedding_subsetIncidenceGraph h⟩

/-- A finite simple graph is bipartite if and only if it admits an induced embedding into
`subsetIncidenceGraph a b` for some `a, b : ℕ` with `b ≤ a`. -/
theorem isBipartite_iff_exists_embedding_subsetIncidenceGraph_le {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsBipartite ↔ ∃ a b : ℕ, b ≤ a ∧ Nonempty (G ↪g subsetIncidenceGraph a b) :=
  ⟨exists_embedding_subsetIncidence_of_isBipartite,
    fun ⟨_, _, _, h⟩ ↦ isBipartite_of_embedding_subsetIncidenceGraph h⟩

/-- The triangle `⊤ : SimpleGraph (Fin 3)` ($K_3$) is not bipartite. -/
theorem not_isBipartite_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rintro ⟨C⟩
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_injective C (SimpleGraph.Hom.injective_of_top_hom C)
  simp at hle

/-- There is no graph homomorphism from the triangle `⊤ : SimpleGraph (Fin 3)` into
`subsetIncidenceGraph a b` for any `a, b : ℕ`. -/
theorem isEmpty_hom_top_fin_three_subsetIncidenceGraph (a b : ℕ) :
    IsEmpty ((⊤ : SimpleGraph (Fin 3)) →g subsetIncidenceGraph a b) :=
  ⟨fun f ↦ not_isBipartite_top_fin_three (isBipartite_of_hom_subsetIncidenceGraph ⟨f⟩)⟩

/-- There is no induced graph embedding from the triangle `⊤ : SimpleGraph (Fin 3)` into
`subsetIncidenceGraph a b` for any `a, b : ℕ`. -/
theorem isEmpty_embedding_top_fin_three_subsetIncidenceGraph (a b : ℕ) :
    IsEmpty ((⊤ : SimpleGraph (Fin 3)) ↪g subsetIncidenceGraph a b) :=
  ⟨fun f ↦ (isEmpty_hom_top_fin_three_subsetIncidenceGraph a b).false f.toHom⟩

end Converse

end Papers.arxiv_2401_04922
