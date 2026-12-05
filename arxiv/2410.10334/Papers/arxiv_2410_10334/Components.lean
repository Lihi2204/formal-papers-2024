module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Papers.arxiv_2410_10334.MagicSquare
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Bipartite Multigraph Correspondence and Irreducible Components of Magical Squares

This module formalizes the bipartite regular multigraph identification and irreducible component
theory from Section 1 of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical
Squares* (`arXiv:2410.10334v1`):

1. **Bipartite regular multigraph correspondence**: `MagicSquare.toGraph` (`Graph.ofBiadjMatrix A.1`
   on `Fin n ⊕ Fin n`), its canonical bipartition, and `r`-regularity.
2. **$k$-components and irreducible components**: `MagicSquare.IsComponent`, off-block zero
   entries, complementary magical-square submatrices, `MagicSquare.IsIrreducibleComponent`, and
   `MagicSquare.IsIrreducible`.
3. **Connected-component bijection for `1 ≤ r`**:
   `MagicSquare.irreducibleComponentEquivConnectedComponent` identifying irreducible components
   of `A` with connected components of `A.toGraph`, `isIrreducible_iff_connected_toGraph`,
   pairwise disjointness, and full index partitions.

## Main declarations

* `Papers.arxiv_2410_10334.MagicSquare.toGraph`, `MagicSquare.isBipartition_toGraph`,
  `MagicSquare.isRegularOfDegree_toGraph`.
* `Papers.arxiv_2410_10334.MagicSquare.IsComponent`, `MagicSquare.IsIrreducibleComponent`,
  `MagicSquare.IsIrreducible`, `MagicSquare.isComponent_univ`.
* `Papers.arxiv_2410_10334.MagicSquare.irreducibleComponentEquivConnectedComponent`,
  `MagicSquare.isIrreducible_iff_connected_toGraph`, `MagicSquare.irreducibleComponentFinset`,
  `MagicSquare.pairwiseDisjoint_irreducibleComponentFinset_fst`,
  `MagicSquare.pairwiseDisjoint_irreducibleComponentFinset_snd`,
  `MagicSquare.biUnion_irreducibleComponent_fst_eq_univ`,
  `MagicSquare.biUnion_irreducibleComponent_snd_eq_univ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Bipartite regular multigraph correspondence: `MagicSquare.toGraph`,
  `MagicSquare.isBipartition_toGraph`, `MagicSquare.isRegularOfDegree_toGraph`.
* Component structure & connected components: `MagicSquare.IsComponent`,
  `MagicSquare.IsIrreducibleComponent`, `MagicSquare.IsIrreducible`,
  `MagicSquare.irreducibleComponentEquivConnectedComponent`,
  `MagicSquare.isIrreducible_iff_connected_toGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Graph Matrix

namespace Papers.arxiv_2410_10334

namespace MagicSquare

/-! ### 1. Bipartite Regular Multigraph Correspondence -/

section BipartiteGraph

/-- The canonical balanced bipartite multigraph on `Fin n ⊕ Fin n` associated to a magical square
`A : MagicSquare n r`, with `A.1 i j` parallel edges connecting `Sum.inl i` and `Sum.inr j`. -/
def toGraph {n r : ℕ} (A : MagicSquare n r) : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ) :=
  Graph.ofBiadjMatrix A.1

theorem toGraph_def {n r : ℕ} (A : MagicSquare n r) :
    A.toGraph = Graph.ofBiadjMatrix A.1 :=
  rfl

@[simp, grind =]
theorem vertexSet_toGraph {n r : ℕ} (A : MagicSquare n r) : V(A.toGraph) = Set.univ :=
  Graph.vertexSet_ofBiadjMatrix A.1

@[simp, grind =]
theorem isLink_toGraph_iff {n r : ℕ} (A : MagicSquare n r) (e : Fin n × Fin n × ℕ)
    (u v : Fin n ⊕ Fin n) :
    A.toGraph.IsLink e u v ↔
      e.2.2 < A.1 e.1 e.2.1 ∧
        ((u = .inl e.1 ∧ v = .inr e.2.1) ∨ (u = .inr e.2.1 ∧ v = .inl e.1)) :=
  Graph.isLink_ofBiadjMatrix_iff A.1 e u v

/-- The left and right classes form a displayed bipartition of `A.toGraph`. -/
theorem isBipartition_toGraph {n r : ℕ} (A : MagicSquare n r) :
    A.toGraph.IsBipartition (Graph.ofBiadjMatrixLeftFinset A.1)
      (Graph.ofBiadjMatrixRightFinset A.1) :=
  Graph.isBipartition_ofBiadjMatrix A.1

/-- For `A : MagicSquare n r`, the bipartite multigraph `A.toGraph` is `r`-regular. -/
theorem isRegularOfDegree_toGraph {n r : ℕ} (A : MagicSquare n r) :
    A.toGraph.IsRegularOfDegree r :=
  (Graph.isRegularOfDegree_ofBiadjMatrix_iff A.1 r).mpr A.2

end BipartiteGraph

/-! ### 2. Components and Irreducible Components -/

section Components

/-- A pair `(S, T)` of subsets of `Fin n` is a component of `A : MagicSquare n r` if `S` is
nonempty, `S.card = T.card`, and the `S × T` submatrix of `A.1` satisfies `IsMagicSquare r`. -/
def IsComponent {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S.card = T.card ∧
    IsMagicSquare r (A.1.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n))

theorem isComponent_def {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) :
    IsComponent A S T ↔
      S.Nonempty ∧ S.card = T.card ∧
        IsMagicSquare r (A.1.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n)) :=
  Iff.rfl

@[simp, grind =]
theorem isComponent_iff {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) :
    IsComponent A S T ↔
      S.Nonempty ∧ S.card = T.card ∧
        IsMagicSquare r (A.1.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n)) :=
  Iff.rfl

/-- Decidability of `MagicSquare.IsComponent`. -/
instance instDecidableIsComponent {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) :
    Decidable (IsComponent A S T) :=
  inferInstanceAs (Decidable (S.Nonempty ∧ S.card = T.card ∧
    IsMagicSquare r (A.1.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n))))

/-- If `(S, T)` is a component of `A`, then `T` is nonempty. -/
theorem IsComponent.nonempty_right {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) : T.Nonempty :=
  Finset.card_pos.mp (h.2.1 ▸ h.1.card_pos)

/-- If `(S, T)` is a component of `A`, then `1 ≤ S.card`. -/
theorem IsComponent.one_le_card {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) : 1 ≤ S.card :=
  h.1.card_pos

/-- If `(S, T)` is a component of `A`, then `S.card ≤ n`. -/
theorem IsComponent.card_le {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (_ : IsComponent A S T) : S.card ≤ n := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ S

/-- If `(S, T)` is a component of `A`, then `A.1 i j = 0` whenever `i ∈ S` and `j ∉ T`. -/
theorem IsComponent.eq_zero_of_mem_of_notMem {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) {i : Fin n} (hi : i ∈ S) {j : Fin n} (hj : j ∉ T) :
    A.1 i j = 0 :=
  A.2.eq_zero_of_mem_of_notMem_submatrix h.2.2 hi hj

/-- If `(S, T)` is a component of `A`, then `A.1 i j = 0` whenever `i ∉ S` and `j ∈ T`. -/
theorem IsComponent.eq_zero_of_notMem_of_mem {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) {i : Fin n} (hi : i ∉ S) {j : Fin n} (hj : j ∈ T) :
    A.1 i j = 0 :=
  A.2.eq_zero_of_notMem_of_mem_submatrix h.2.2 hi hj

/-- If `(S, T)` is a component of `A`, the complementary submatrix on `(Sᶜ, Tᶜ)` satisfies
`IsMagicSquare r`. -/
theorem IsComponent.submatrix_compl {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) :
    IsMagicSquare r
      (A.1.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n)
        (Subtype.val : (Tᶜ : Finset (Fin n)) → Fin n)) :=
  A.2.submatrix_compl h.2.2

/-- When `(S, T)` is a proper component (`S ≠ Finset.univ`), `(Sᶜ, Tᶜ)` is also a component. -/
theorem IsComponent.compl {n r : ℕ} {A : MagicSquare n r} {S T : Finset (Fin n)}
    (h : IsComponent A S T) (hne : S ≠ Finset.univ) : IsComponent A Sᶜ Tᶜ :=
  ⟨Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.compl_eq_empty_iff] using hne),
    by simp only [Finset.card_compl, h.2.1], h.submatrix_compl⟩

/-- A component `(S, T)` of `A` is irreducible if it contains no strictly smaller component
`(S', T')` with `S' ⊆ S` and `T' ⊆ T`. -/
def IsIrreducibleComponent {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) : Prop :=
  IsComponent A S T ∧
    ∀ S' T', IsComponent A S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T

theorem isIrreducibleComponent_def {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) :
    IsIrreducibleComponent A S T ↔
      IsComponent A S T ∧
        ∀ S' T', IsComponent A S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T :=
  Iff.rfl

@[simp, grind =]
theorem isIrreducibleComponent_iff {n r : ℕ} (A : MagicSquare n r) (S T : Finset (Fin n)) :
    IsIrreducibleComponent A S T ↔
      IsComponent A S T ∧
        ∀ S' T', IsComponent A S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T :=
  Iff.rfl

/-- Decidability of `MagicSquare.IsIrreducibleComponent`. -/
instance instDecidableIsIrreducibleComponent {n r : ℕ} (A : MagicSquare n r)
    (S T : Finset (Fin n)) : Decidable (IsIrreducibleComponent A S T) :=
  inferInstanceAs (Decidable (IsComponent A S T ∧
    ∀ S' T', IsComponent A S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T))

/-- A magical square `A : MagicSquare n r` is irreducible if `0 < n` and `(univ, univ)` is an
irreducible component of `A`. -/
def IsIrreducible {n r : ℕ} (A : MagicSquare n r) : Prop :=
  0 < n ∧ IsIrreducibleComponent A Finset.univ Finset.univ

theorem isIrreducible_def {n r : ℕ} (A : MagicSquare n r) :
    IsIrreducible A ↔ 0 < n ∧ IsIrreducibleComponent A Finset.univ Finset.univ :=
  Iff.rfl

@[simp, grind =]
theorem isIrreducible_iff {n r : ℕ} (A : MagicSquare n r) :
    IsIrreducible A ↔ 0 < n ∧ IsIrreducibleComponent A Finset.univ Finset.univ :=
  Iff.rfl

/-- Decidability of `MagicSquare.IsIrreducible`. -/
instance instDecidableIsIrreducible {n r : ℕ} (A : MagicSquare n r) :
    Decidable (IsIrreducible A) :=
  inferInstanceAs (Decidable (0 < n ∧ IsIrreducibleComponent A Finset.univ Finset.univ))

/-- Every `n × n` magical square with `0 < n` has `(univ, univ)` as a component. -/
theorem isComponent_univ {n r : ℕ} (hn : 0 < n) (A : MagicSquare n r) :
    IsComponent A Finset.univ Finset.univ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨Finset.univ_nonempty, rfl, A.2.reindex e e⟩

end Components

/-! ### 3. Connected-Component Correspondence for `1 ≤ r` -/

section ConnectedComponents

private theorem isClosedSubgraph_induce_of_isComponent {n r : ℕ} {A : MagicSquare n r}
    {S T : Finset (Fin n)} (hST : IsComponent A S T) :
    A.toGraph.induce (Sum.inl '' (S : Set (Fin n)) ∪ Sum.inr '' (T : Set (Fin n))) ≤c
      A.toGraph := by
  let V₀ : Set (Fin n ⊕ Fin n) :=
    Sum.inl '' (S : Set (Fin n)) ∪ Sum.inr '' (T : Set (Fin n))
  refine Graph.IsClosedSubgraph.mk' (Graph.induce_le (vertexSet_toGraph A ▸ Set.subset_univ _)) ?_
  intro e u ⟨v, heuv⟩ hu
  rw [Graph.vertexSet_induce] at hu
  change e ∈ E(A.toGraph.induce V₀)
  rw [Graph.edgeSet_induce]
  refine ⟨u, v, heuv, hu, ?_⟩
  rw [isLink_toGraph_iff] at heuv
  have hnz : A.1 e.1 e.2.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt heuv.1)
  rcases heuv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hu with ⟨i, hiS, hiEq⟩ | ⟨j, _, hjEq⟩
    · refine Or.inr ⟨e.2.1, ?_, rfl⟩
      by_contra hjnot
      exact hnz (hST.eq_zero_of_mem_of_notMem (Sum.inl_injective hiEq ▸ hiS) hjnot)
    · exact absurd hjEq Sum.inr_ne_inl
  · rcases hu with ⟨i, _, hiEq⟩ | ⟨j, hjT, hjEq⟩
    · exact absurd hiEq Sum.inl_ne_inr
    · refine Or.inl ⟨e.1, ?_, rfl⟩
      by_contra hinot
      exact hnz (hST.eq_zero_of_notMem_of_mem hinot (Sum.inr_injective hjEq ▸ hjT))

/-- Left-side `Finset (Fin n)` projection of the vertex set of a subgraph `H` of
`Fin n ⊕ Fin n`. -/
noncomputable def leftVertexFinset {n : ℕ} (H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ Sum.inl i ∈ V(H)

/-- Right-side `Finset (Fin n)` projection of the vertex set of a subgraph `H` of
`Fin n ⊕ Fin n`. -/
noncomputable def rightVertexFinset {n : ℕ} (H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ Sum.inr j ∈ V(H)

@[simp, grind =]
theorem mem_leftVertexFinset_iff {n : ℕ} (H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ))
    (i : Fin n) : i ∈ leftVertexFinset H ↔ Sum.inl i ∈ V(H) := by
  classical
  simp [leftVertexFinset]

@[simp, grind =]
theorem mem_rightVertexFinset_iff {n : ℕ} (H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ))
    (j : Fin n) : j ∈ rightVertexFinset H ↔ Sum.inr j ∈ V(H) := by
  classical
  simp [rightVertexFinset]

/-- The vertex set of any subgraph `H` on `Fin n ⊕ Fin n` decomposes as
`Sum.inl '' leftVertexFinset H ∪ Sum.inr '' rightVertexFinset H`. -/
theorem vertexSet_eq_inl_image_union_inr_image {n : ℕ}
    (H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ)) :
    V(H) = Sum.inl '' (leftVertexFinset H : Set (Fin n)) ∪
      Sum.inr '' (rightVertexFinset H : Set (Fin n)) := by
  ext v; cases v <;> simp

private theorem isComponent_of_isClosedSubgraph_nonempty {n r : ℕ} (hr : 1 ≤ r)
    {A : MagicSquare n r} {H : Graph (Fin n ⊕ Fin n) (Fin n × Fin n × ℕ)}
    (hHclosed : H ≤c A.toGraph) (hHne : V(H).Nonempty) :
    IsComponent A (leftVertexFinset H) (rightVertexFinset H) := by
  set S := leftVertexFinset H
  set T := rightVertexFinset H
  have hzero_row : ∀ i ∈ S, ∀ j ∉ T, A.1 i j = 0 := by
    intro i hiS j hjT; by_contra hpos
    have hlink : A.toGraph.IsLink (i, j, 0) (.inl i) (.inr j) := by
      simp [Nat.pos_of_ne_zero hpos]
    exact hjT ((mem_rightVertexFinset_iff H j).mpr
      ((hHclosed.mem_iff_of_isLink hlink).mp ((mem_leftVertexFinset_iff H i).mp hiS)))
  have hzero_col : ∀ i ∉ S, ∀ j ∈ T, A.1 i j = 0 := by
    intro i hiS j hjT; by_contra hpos
    have hlink : A.toGraph.IsLink (i, j, 0) (.inl i) (.inr j) := by
      simp [Nat.pos_of_ne_zero hpos]
    exact hiS ((mem_leftVertexFinset_iff H i).mpr
      ((hHclosed.mem_iff_of_isLink hlink).mpr ((mem_rightVertexFinset_iff H j).mp hjT)))
  have hsub : IsMagicSquare r
      (A.1.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n)) := by
    refine ⟨fun ⟨i, hiS⟩ ↦ ?_, fun ⟨j, hjT⟩ ↦ ?_⟩
    · have hzero : ∑ j ∈ Tᶜ, A.1 i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hzero_row i hiS j (Finset.mem_compl.mp hj)
      have htot := A.2.rowSum i
      rw [← Finset.sum_add_sum_compl T (fun j ↦ A.1 i j), hzero, add_zero] at htot
      simp_rw [Matrix.submatrix_apply]
      rwa [Finset.sum_coe_sort T (fun j ↦ A.1 i j)]
    · have hzero : ∑ i ∈ Sᶜ, A.1 i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero_col i (Finset.mem_compl.mp hi) j hjT
      have htot := A.2.colSum j
      rw [← Finset.sum_add_sum_compl S (fun i ↦ A.1 i j), hzero, add_zero] at htot
      simp_rw [Matrix.submatrix_apply]
      rwa [Finset.sum_coe_sort S (fun i ↦ A.1 i j)]
  have hsum1 : ∑ i ∈ S, ∑ j ∈ T, A.1 i j = S.card * r := by
    have hrow : ∀ i ∈ S, ∑ j ∈ T, A.1 i j = r := fun i hi ↦ by
      have hr_i := hsub.rowSum ⟨i, hi⟩
      simp_rw [Matrix.submatrix_apply] at hr_i
      rwa [Finset.sum_coe_sort T (fun j ↦ A.1 i j)] at hr_i
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ j ∈ T, ∑ i ∈ S, A.1 i j = T.card * r := by
    have hcol : ∀ j ∈ T, ∑ i ∈ S, A.1 i j = r := fun j hj ↦ by
      have hc_j := hsub.colSum ⟨j, hj⟩
      simp_rw [Matrix.submatrix_apply] at hc_j
      rwa [Finset.sum_coe_sort S (fun i ↦ A.1 i j)] at hc_j
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, smul_eq_mul]
  have hcomm : ∑ i ∈ S, ∑ j ∈ T, A.1 i j = ∑ j ∈ T, ∑ i ∈ S, A.1 i j := Finset.sum_comm
  have hcard : S.card = T.card :=
    Nat.eq_of_mul_eq_mul_right hr (by rw [← hsum1, hcomm, hsum2])
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hHne
    cases v with
    | inl i => exact ⟨i, (mem_leftVertexFinset_iff H i).mpr hv⟩
    | inr j =>
      have hTne : T.Nonempty := ⟨j, (mem_rightVertexFinset_iff H j).mpr hv⟩
      exact Finset.card_pos.mp (hcard ▸ hTne.card_pos)
  exact ⟨hSne, hcard, hsub⟩

/-- For `1 ≤ r`, the vertex projections `(leftVertexFinset C.1, rightVertexFinset C.1)` of any
connected component `C` of `A.toGraph` form an irreducible component of `A`. -/
theorem isIrreducibleComponent_of_connectedComponent {n r : ℕ} (hr : 1 ≤ r)
    {A : MagicSquare n r} (C : A.toGraph.ConnectedComponent) :
    IsIrreducibleComponent A (leftVertexFinset C.1) (rightVertexFinset C.1) := by
  refine ⟨isComponent_of_isClosedSubgraph_nonempty hr C.property.isClosedSubgraph
    C.property.nonempty, ?_⟩
  intro S' T' hS'T' hSsub hTsub
  let H' := A.toGraph.induce
    (Sum.inl '' (S' : Set (Fin n)) ∪ Sum.inr '' (T' : Set (Fin n)))
  have hH'ne : V(H').Nonempty := by
    obtain ⟨i, hi⟩ := hS'T'.1
    exact ⟨.inl i, Or.inl ⟨i, hi, rfl⟩⟩
  have hVsub : V(H') ⊆ V(C.1) := by
    intro v hv
    rw [Graph.vertexSet_induce] at hv
    rcases hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (mem_leftVertexFinset_iff C.1 i).mp (hSsub hi)
    · exact (mem_rightVertexFinset_iff C.1 j).mp (hTsub hj)
  have hH'leC : H' ≤ C.1 := C.property.isInducedSubgraph.le_of_le_subset
    (Graph.induce_le (vertexSet_toGraph A ▸ Set.subset_univ _)) hVsub
  have hVeq : V(H') = V(C.1) := congrArg Graph.vertexSet
    ((Graph.isConnectedComponentOf_iff.mp C.property).2.2
      (isClosedSubgraph_induce_of_isComponent hS'T') hH'ne hH'leC)
  refine ⟨Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · rw [mem_leftVertexFinset_iff, ← hVeq, Graph.vertexSet_induce]; simp
  · rw [mem_rightVertexFinset_iff, ← hVeq, Graph.vertexSet_induce]; simp

/-- For `1 ≤ r`, every connected component `C` of `A.toGraph` has vertex set of cardinality
`2 * (leftVertexFinset C.1).card`. -/
theorem ncard_vertexSet_connectedComponent_eq {n r : ℕ} (hr : 1 ≤ r)
    {A : MagicSquare n r} (C : A.toGraph.ConnectedComponent) :
    V(C.1).ncard = 2 * (leftVertexFinset C.1).card := by
  have hcomp := (isIrreducibleComponent_of_connectedComponent hr C).1
  rw [vertexSet_eq_inl_image_union_inr_image C.1, Set.ncard_union_eq]
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      Set.ncard_coe_finset, ← hcomp.2.1, two_mul]
  · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inr_ne_inl h

/-- Summary characterization of a connected component `C` of `A.toGraph` for `1 ≤ r`: there is an
irreducible component `(S, T)` of `A` with `V(C.1) = Sum.inl '' S ∪ Sum.inr '' T` and
`V(C.1).ncard = 2 * S.card`. -/
theorem exists_isIrreducibleComponent_connectedComponent {n r : ℕ} (hr : 1 ≤ r)
    {A : MagicSquare n r} (C : A.toGraph.ConnectedComponent) :
    ∃ S T : Finset (Fin n), IsIrreducibleComponent A S T ∧
      V(C.1) = Sum.inl '' (S : Set (Fin n)) ∪ Sum.inr '' (T : Set (Fin n)) ∧
      V(C.1).ncard = 2 * S.card :=
  ⟨leftVertexFinset C.1, rightVertexFinset C.1,
    isIrreducibleComponent_of_connectedComponent hr C,
    vertexSet_eq_inl_image_union_inr_image C.1,
    ncard_vertexSet_connectedComponent_eq hr C⟩

/-- For `1 ≤ r`, any irreducible component `(S, T)` of `A` induces a connected component subgraph
of `A.toGraph`. -/
theorem isConnectedComponentOf_of_isIrreducibleComponent {n r : ℕ} (hr : 1 ≤ r)
    {A : MagicSquare n r} {S T : Finset (Fin n)} (hST : IsIrreducibleComponent A S T) :
    (A.toGraph.induce
      (Sum.inl '' (S : Set (Fin n)) ∪ Sum.inr '' (T : Set (Fin n)))).IsConnectedComponentOf
        A.toGraph := by
  let H := A.toGraph.induce (Sum.inl '' (S : Set (Fin n)) ∪ Sum.inr '' (T : Set (Fin n)))
  have hHne : V(H).Nonempty := by
    obtain ⟨i, hi⟩ := hST.1.1
    exact ⟨.inl i, Or.inl ⟨i, hi, rfl⟩⟩
  rw [Graph.isConnectedComponentOf_iff]
  refine ⟨isClosedSubgraph_induce_of_isComponent hST.1, hHne, fun K hKclosed hKne hKH ↦ ?_⟩
  have hKcomp := isComponent_of_isClosedSubgraph_nonempty hr hKclosed hKne
  have hSsub : leftVertexFinset K ⊆ S := fun i hi ↦ by
    have hiV := hKH.vertexSet_mono ((mem_leftVertexFinset_iff K i).mp hi)
    rw [Graph.vertexSet_induce] at hiV; simpa using hiV
  have hTsub : rightVertexFinset K ⊆ T := fun j hj ↦ by
    have hjV := hKH.vertexSet_mono ((mem_rightVertexFinset_iff K j).mp hj)
    rw [Graph.vertexSet_induce] at hjV; simpa using hjV
  obtain ⟨hSeq, hTeq⟩ := hST.2 (leftVertexFinset K) (rightVertexFinset K) hKcomp hSsub hTsub
  have hVeq : V(K) = V(H) := by
    rw [vertexSet_eq_inl_image_union_inr_image K, hSeq, hTeq]; rfl
  exact (hKclosed.isInducedSubgraph.anti_right hKH
    (Graph.induce_le (vertexSet_toGraph A ▸ Set.subset_univ _))).ext_of_vertexSet hVeq

/-- For `1 ≤ r`, irreducible components of `A : MagicSquare n r` are in canonical bijection with
the connected components of the bipartite regular multigraph `A.toGraph`. -/
noncomputable def irreducibleComponentEquivConnectedComponent {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    { p : Finset (Fin n) × Finset (Fin n) // IsIrreducibleComponent A p.1 p.2 } ≃
      A.toGraph.ConnectedComponent where
  toFun p :=
    ⟨A.toGraph.induce
      (Sum.inl '' (p.1.1 : Set (Fin n)) ∪ Sum.inr '' (p.1.2 : Set (Fin n))),
      isConnectedComponentOf_of_isIrreducibleComponent hr p.2⟩
  invFun C :=
    ⟨(leftVertexFinset C.1, rightVertexFinset C.1),
      isIrreducibleComponent_of_connectedComponent hr C⟩
  left_inv p := by ext i <;> simp [Graph.vertexSet_induce]
  right_inv C := by
    apply Subtype.ext
    have hV : V((A.toGraph.induce (Sum.inl '' (leftVertexFinset C.1 : Set (Fin n)) ∪
        Sum.inr '' (rightVertexFinset C.1 : Set (Fin n))))) = V(C.1) := by
      rw [Graph.vertexSet_induce, ← vertexSet_eq_inl_image_union_inr_image C.1]
    exact (Graph.isConnectedComponentOf_iff.mp C.property).2.2
      (isClosedSubgraph_induce_of_isComponent
        (isIrreducibleComponent_of_connectedComponent hr C).1)
      (by rw [hV]; exact C.property.nonempty)
      (C.property.isInducedSubgraph.le_of_le_subset
        (Graph.induce_le (vertexSet_toGraph A ▸ Set.subset_univ _)) hV.le)

@[simp, grind =]
theorem vertexSet_irreducibleComponentEquivConnectedComponent {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r)
    (p : { p : Finset (Fin n) × Finset (Fin n) // IsIrreducibleComponent A p.1 p.2 }) :
    V((irreducibleComponentEquivConnectedComponent hr A p).1) =
      Sum.inl '' (p.1.1 : Set (Fin n)) ∪ Sum.inr '' (p.1.2 : Set (Fin n)) :=
  rfl

@[simp, grind =]
theorem irreducibleComponentEquivConnectedComponent_symm_apply {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) (C : A.toGraph.ConnectedComponent) :
    ((irreducibleComponentEquivConnectedComponent hr A).symm C).1 =
      (leftVertexFinset C.1, rightVertexFinset C.1) :=
  rfl

/-- For `1 ≤ r`, `A : MagicSquare n r` is irreducible if and only if its bipartite multigraph
`A.toGraph` is connected. -/
theorem isIrreducible_iff_connected_toGraph {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r) :
    IsIrreducible A ↔ A.toGraph.Connected := by
  rw [Graph.connected_iff_isConnectedComponentOf_self]
  constructor
  · rintro ⟨_, hirred⟩
    have hC := isConnectedComponentOf_of_isIrreducibleComponent hr hirred
    have huniv : Sum.inl '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ∪
        Sum.inr '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = V(A.toGraph) := by
      ext v; cases v <;> simp
    rwa [huniv, Graph.induce_vertexSet] at hC
  · intro hconn
    have hcomp := isIrreducibleComponent_of_connectedComponent hr ⟨A.toGraph, hconn⟩
    have hn : 0 < n := by obtain ⟨i, _⟩ := hcomp.1.1; exact i.pos
    have hS : leftVertexFinset A.toGraph = Finset.univ := by ext i; simp
    have hT : rightVertexFinset A.toGraph = Finset.univ := by ext j; simp
    rw [hS, hT] at hcomp
    exact ⟨hn, hcomp⟩

private theorem eq_of_common_vertex {n r : ℕ} (hr : 1 ≤ r) {A : MagicSquare n r}
    {S₁ T₁ S₂ T₂ : Finset (Fin n)} (h₁ : IsIrreducibleComponent A S₁ T₁)
    (h₂ : IsIrreducibleComponent A S₂ T₂) {v : Fin n ⊕ Fin n}
    (hv₁ : v ∈ Sum.inl '' (S₁ : Set (Fin n)) ∪ Sum.inr '' (T₁ : Set (Fin n)))
    (hv₂ : v ∈ Sum.inl '' (S₂ : Set (Fin n)) ∪ Sum.inr '' (T₂ : Set (Fin n))) :
    S₁ = S₂ ∧ T₁ = T₂ := by
  have heq : irreducibleComponentEquivConnectedComponent hr A ⟨(S₁, T₁), h₁⟩ =
      irreducibleComponentEquivConnectedComponent hr A ⟨(S₂, T₂), h₂⟩ :=
    Graph.ConnectedComponent.eq_of_mem_of_mem hv₁ hv₂
  have hp := congrArg Subtype.val ((irreducibleComponentEquivConnectedComponent hr A).injective heq)
  simpa using hp

/-- For `1 ≤ r`, distinct irreducible components of `A` have disjoint left index sets. -/
theorem eq_of_not_disjoint_left {n r : ℕ} (hr : 1 ≤ r) {A : MagicSquare n r}
    {S₁ T₁ S₂ T₂ : Finset (Fin n)} (h₁ : IsIrreducibleComponent A S₁ T₁)
    (h₂ : IsIrreducibleComponent A S₂ T₂) (hnd : ¬ Disjoint S₁ S₂) :
    S₁ = S₂ ∧ T₁ = T₂ := by
  obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp hnd
  exact eq_of_common_vertex hr h₁ h₂ (Or.inl ⟨i, hi₁, rfl⟩) (Or.inl ⟨i, hi₂, rfl⟩)

/-- For `1 ≤ r`, distinct irreducible components of `A` have disjoint right index sets. -/
theorem eq_of_not_disjoint_right {n r : ℕ} (hr : 1 ≤ r) {A : MagicSquare n r}
    {S₁ T₁ S₂ T₂ : Finset (Fin n)} (h₁ : IsIrreducibleComponent A S₁ T₁)
    (h₂ : IsIrreducibleComponent A S₂ T₂) (hnd : ¬ Disjoint T₁ T₂) :
    S₁ = S₂ ∧ T₁ = T₂ := by
  obtain ⟨j, hj₁, hj₂⟩ := Finset.not_disjoint_iff.mp hnd
  exact eq_of_common_vertex hr h₁ h₂ (Or.inr ⟨j, hj₁, rfl⟩) (Or.inr ⟨j, hj₂, rfl⟩)

/-- For `1 ≤ r`, every row index `i : Fin n` lies in the left index set `S` of some irreducible
component `(S, T)` of `A`. -/
theorem exists_isIrreducibleComponent_mem_left {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r)
    (i : Fin n) : ∃ S T : Finset (Fin n), IsIrreducibleComponent A S T ∧ i ∈ S := by
  have hmem : (.inl i : Fin n ⊕ Fin n) ∈ V(A.toGraph) := by simp
  let C := A.toGraph.connectedComponentOf (.inl i) hmem
  exact ⟨leftVertexFinset C.1, rightVertexFinset C.1,
    isIrreducibleComponent_of_connectedComponent hr C,
    (mem_leftVertexFinset_iff C.1 i).mpr (A.toGraph.mem_vertexSet_connectedComponentOf_self hmem)⟩

/-- For `1 ≤ r`, every column index `j : Fin n` lies in the right index set `T` of some
irreducible component `(S, T)` of `A`. -/
theorem exists_isIrreducibleComponent_mem_right {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r)
    (j : Fin n) : ∃ S T : Finset (Fin n), IsIrreducibleComponent A S T ∧ j ∈ T := by
  have hmem : (.inr j : Fin n ⊕ Fin n) ∈ V(A.toGraph) := by simp
  let C := A.toGraph.connectedComponentOf (.inr j) hmem
  exact ⟨leftVertexFinset C.1, rightVertexFinset C.1,
    isIrreducibleComponent_of_connectedComponent hr C,
    (mem_rightVertexFinset_iff C.1 j).mpr (A.toGraph.mem_vertexSet_connectedComponentOf_self hmem)⟩

/-- The finite set of all irreducible components `(S, T)` of `A`. -/
def irreducibleComponentFinset {n r : ℕ} (A : MagicSquare n r) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p ↦ IsIrreducibleComponent A p.1 p.2

@[simp, grind =]
theorem mem_irreducibleComponentFinset_iff {n r : ℕ} (A : MagicSquare n r)
    (p : Finset (Fin n) × Finset (Fin n)) :
    p ∈ irreducibleComponentFinset A ↔ IsIrreducibleComponent A p.1 p.2 := by
  simp [irreducibleComponentFinset]

/-- For `1 ≤ r`, distinct elements of `irreducibleComponentFinset A` have pairwise disjoint first
projections. -/
theorem pairwiseDisjoint_irreducibleComponentFinset_fst {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    (irreducibleComponentFinset A : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint
      Prod.fst := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_irreducibleComponentFinset_iff] at hp hq
  by_contra hnd
  have heq := eq_of_not_disjoint_left hr hp hq hnd
  exact hpq (Prod.ext heq.1 heq.2)

/-- For `1 ≤ r`, distinct elements of `irreducibleComponentFinset A` have pairwise disjoint second
projections. -/
theorem pairwiseDisjoint_irreducibleComponentFinset_snd {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    (irreducibleComponentFinset A : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint
      Prod.snd := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_irreducibleComponentFinset_iff] at hp hq
  by_contra hnd
  have heq := eq_of_not_disjoint_right hr hp hq hnd
  exact hpq (Prod.ext heq.1 heq.2)

/-- For `1 ≤ r`, the first projections `S` of irreducible components of `A` partition
`Finset.univ : Finset (Fin n)`. -/
theorem biUnion_irreducibleComponent_fst_eq_univ {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r) :
    (irreducibleComponentFinset A).biUnion Prod.fst = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, mem_irreducibleComponentFinset_iff, Finset.mem_univ, iff_true]
  obtain ⟨S, T, hST, hiS⟩ := exists_isIrreducibleComponent_mem_left hr A i
  exact ⟨(S, T), hST, hiS⟩

/-- For `1 ≤ r`, the second projections `T` of irreducible components of `A` partition
`Finset.univ : Finset (Fin n)`. -/
theorem biUnion_irreducibleComponent_snd_eq_univ {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r) :
    (irreducibleComponentFinset A).biUnion Prod.snd = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, mem_irreducibleComponentFinset_iff, Finset.mem_univ, iff_true]
  obtain ⟨S, T, hST, hjT⟩ := exists_isIrreducibleComponent_mem_right hr A j
  exact ⟨(S, T), hST, hjT⟩

end ConnectedComponents

end MagicSquare

end Papers.arxiv_2410_10334
