

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Beyond directed hypergraphs: heterogeneous hypergraphs and spectral
   centralities", arXiv:2403.11825, https://arxiv.org/abs/2403.11825, DOI:
   https://doi.org/10.1093/comnet/cnae037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Directed
public import Papers.arxiv_2403_11825.Preliminaries

/-!
# Heterogeneous Hypergraphs, Mode Transposition, and Multi-Stage Interactions

This module formalizes Section 3 (`Sections/heterogeneous.tex`) of
Contreras-Aso, Criado, and Romance (*Beyond directed hypergraphs: heterogeneous hypergraphs and
spectral centralities*, `arXiv:2403.11825`). It develops the mode-transposition theory of ordered
uniform hypergraphs directly on top of `Hypermatrix.transposeTensor`, characterizes undirected
(permutation-invariant) ordered uniform hypergraphs and their transposition-invariant H-eigenvector
centrality, formalizes multi-stage set-theoretic heterogeneous hyperedges and their relationship to
Gallo–Longo–Pallottino–Nguyen directed hyperedges, and provides concrete witnesses separating
undirectedness and distinct tensorial transpositions.

## Main declarations

- `Papers.arxiv_2403_11825.card_perm_fin_two`,
  `Papers.arxiv_2403_11825.swap_zero_one_eq_revPerm`,
  `Papers.arxiv_2403_11825.eq_revPerm_of_ne_one_fin_two`,
  `Papers.arxiv_2403_11825.existsUnique_ne_one_perm_fin_two`,
  `Papers.arxiv_2403_11825.transposeTensor_fin_two_of_ne_one`,
  `Papers.arxiv_2403_11825.card_ne_one_perm_fin`,
  `Papers.arxiv_2403_11825.five_le_card_ne_one_perm_fin_of_three_le`,
  `Papers.arxiv_2403_11825.two_le_card_ne_one_perm_fin_of_three_le`,
  `Papers.arxiv_2403_11825.exists_two_ne_one_perm_fin_of_three_le`:
  uniqueness of the non-identity index transposition in the matrix case (`m = 2`, recovering
  `(A_{ij})^t = A_{ji}`) and non-uniqueness (`5 ≤ m! - 1`) in the higher-order tensorial case
  (`3 ≤ m`).
- `Papers.arxiv_2403_11825.OrderedUniformHypergraph.transpose`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.transposeEquiv`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.adjTensor_transpose`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.eq_transpose_of_adjTensor_eq`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.isStronglyConnected_transpose_iff`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.isHEigenvectorCentrality_transpose_one_iff`:
  transposed ordered `m`-uniform hypergraphs, their permutation action and equivalence API, and the
  exact algebraic–combinatorial bridge showing that `transpose σ H` is the unique ordered
  `m`-uniform hypergraph induced by `H.adjTensor.transposeTensor σ`.
- `Papers.arxiv_2403_11825.OrderedUniformHypergraph.IsUndirected`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.isUndirected_iff_isSymmetric_adjTensor`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.isUndirected_iff_forall_transpose_eq`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.IsUndirected.transpose_eq`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.IsUndirected.adjTensor_transpose`,
  `Papers.arxiv_2403_11825.OrderedUniformHypergraph.IsUndirected.isHEigenvectorCentrality_iff`:
  permutation-invariant (undirected) ordered `m`-uniform hypergraphs, equivalence with adjacency
  tensor symmetry and transposition invariance, and transposition invariance of H-eigenvector
  centrality in the undirected case.
- `Papers.arxiv_2403_11825.MultistageHyperedge`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.numStages`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.totalCard`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.reverse`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.reverseEquiv`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.ofDirectedHyperedge`,
  `Papers.arxiv_2403_11825.MultistageHyperedge.equivTwoStage`,
  `Papers.arxiv_2403_11825.figureTwoEdgeOne`,
  `Papers.arxiv_2403_11825.figureTwoEdgeFour`,
  `Papers.arxiv_2403_11825.figureTwoEdgeFour_properties`:
  multi-stage set-theoretic heterogeneous hyperedges, stage reversal, canonical equivalence between
  2-stage interactions and `DirectedHyperedge`, and explicit 2-stage and 3-stage witnesses.
- `Papers.arxiv_2403_11825.asymmetricTripleHypergraph`,
  `Papers.arxiv_2403_11825.asymmetricTripleHypergraph_properties`,
  `Papers.arxiv_2403_11825.finThreeCycleHypergraph_transpose_nonunique`,
  `Papers.arxiv_2403_11825.undirectedTripleHypergraph`,
  `Papers.arxiv_2403_11825.undirectedTripleHypergraph_properties`:
  concrete order-3 witnesses on `Fin 3` separating distinct non-identity transpositions on directed
  hypergraphs and verifying joint satisfiability of undirectedness, strong connectivity, and
  transposition-invariant HEC on a non-degenerate undirected 3-uniform hypergraph.

## Source correspondence

- `Sections/heterogeneous.tex`:
  - Subsection 3.1 and Figure 2 (`\label{subsec:directed-algebra-sets}`,
    `\label{fig:set-directed-hypergraph}`, lines 27–42):
    `MultistageHyperedge`, `MultistageHyperedge.numStages`, `MultistageHyperedge.reverse`,
    `MultistageHyperedge.ofDirectedHyperedge`, `MultistageHyperedge.equivTwoStage`,
    `figureTwoEdgeOne`, `figureTwoEdgeFour`, `figureTwoEdgeFour_properties`.
  - Subsection 3.2 and Definition 3.1 (`\label{subsec:prelim-transposition}`, lines 118–124):
    mode transposition built directly on `Hypermatrix.transposeTensor`, together with
    `card_perm_fin_two`, `existsUnique_ne_one_perm_fin_two`, `transposeTensor_fin_two_of_ne_one`,
    `card_ne_one_perm_fin`, `five_le_card_ne_one_perm_fin_of_three_le`,
    `two_le_card_ne_one_perm_fin_of_three_le`, `exists_two_ne_one_perm_fin_of_three_le`.
  - Definition 3.2 (`\label{def:transposed-hypergraph}`, lines 128–130):
    `OrderedUniformHypergraph.transpose`, `OrderedUniformHypergraph.transposeEquiv`,
    `OrderedUniformHypergraph.adjTensor_transpose`,
    `OrderedUniformHypergraph.eq_transpose_of_adjTensor_eq`,
    `OrderedUniformHypergraph.isStronglyConnected_transpose_iff`,
    `OrderedUniformHypergraph.isHEigenvectorCentrality_transpose_one_iff`.
  - Undirected invariance remark (line 135):
    `OrderedUniformHypergraph.IsUndirected`,
    `OrderedUniformHypergraph.isUndirected_iff_isSymmetric_adjTensor`,
    `OrderedUniformHypergraph.isUndirected_iff_forall_transpose_eq`,
    `OrderedUniformHypergraph.IsUndirected.transpose_eq`,
    `OrderedUniformHypergraph.IsUndirected.adjTensor_transpose`,
    `OrderedUniformHypergraph.IsUndirected.isHEigenvectorCentrality_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11825

/-! ### Section 1: Uniqueness of matrix transposition vs. non-uniqueness for tensors -/

section TranspositionPermutations

/-- The symmetric group on `Fin 2` has cardinality `2`. -/
theorem card_perm_fin_two : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- On `Fin 2`, swapping `0` and `1` coincides with index reversal `Fin.revPerm`. -/
theorem swap_zero_one_eq_revPerm : Equiv.swap (0 : Fin 2) 1 = Fin.revPerm := by
  ext i
  fin_cases i <;> rfl

/-- Every non-identity permutation of `Fin 2` equals `Fin.revPerm`. -/
theorem eq_revPerm_of_ne_one_fin_two {σ : Equiv.Perm (Fin 2)} (hσ : σ ≠ 1) :
    σ = Fin.revPerm := by
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  by_cases h0 : σ 0 = 0
  · exfalso
    apply hσ
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · have h10 : σ 1 ≠ 0 := fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide)
      exact (hfin (σ 1)).resolve_left h10
  · have h01 : σ 0 = 1 := (hfin (σ 0)).resolve_left h0
    have h10 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := fun h1 ↦ absurd (σ.injective (h1.trans h01.symm)) (by decide)
      exact (hfin (σ 1)).resolve_right hne
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h01
    · exact h10

/-- There is a unique non-identity permutation of `Fin 2` (namely `Fin.revPerm = Equiv.swap 0 1`),
explaining why matrix transposition is unique. -/
theorem existsUnique_ne_one_perm_fin_two : ∃! σ : Equiv.Perm (Fin 2), σ ≠ 1 := by
  refine ⟨Fin.revPerm, ?_, fun σ hσ ↦ eq_revPerm_of_ne_one_fin_two hσ⟩
  intro h
  have h0 : Fin.revPerm (0 : Fin 2) = (0 : Fin 2) := congrArg (fun f ↦ f 0) h
  exact absurd h0 (by decide)

/-- For any order-`2` hypermatrix (matrix) `A` and any non-identity mode permutation
`σ : Equiv.Perm (Fin 2)`, mode transposition `A.transposeTensor σ` uniquely swaps the two indices:
`(A.transposeTensor σ) ![i, j] = A ![j, i]`. -/
theorem transposeTensor_fin_two_of_ne_one {V R : Type*} {σ : Equiv.Perm (Fin 2)} (hσ : σ ≠ 1)
    (A : Hypermatrix 2 V R) (i j : V) :
    A.transposeTensor σ ![i, j] = A ![j, i] := by
  rw [eq_revPerm_of_ne_one_fin_two hσ, Hypermatrix.transposeTensor_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The number of non-identity permutations of `Fin m` equals `m! - 1`. -/
theorem card_ne_one_perm_fin (m : ℕ) :
    (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card = m.factorial - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- For every tensor order `3 ≤ m`, there are at least `5` non-identity mode permutations in
`Equiv.Perm (Fin m)`. -/
theorem five_le_card_ne_one_perm_fin_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    5 ≤ (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card := by
  rw [card_ne_one_perm_fin]
  have hfac : 6 ≤ m.factorial := by
    simpa [Nat.factorial] using Nat.factorial_le hm
  omega

/-- For every tensor order `3 ≤ m`, there are at least `2` distinct non-identity mode permutations
in `Equiv.Perm (Fin m)`, showing that index transposition is non-unique in the tensorial case. -/
theorem two_le_card_ne_one_perm_fin_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card :=
  le_trans (by omega) (five_le_card_ne_one_perm_fin_of_three_le hm)

/-- For every tensor order `3 ≤ m`, there exist two distinct non-identity permutations of `Fin m`.
-/
theorem exists_two_ne_one_perm_fin_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin m), σ₁ ≠ 1 ∧ σ₂ ≠ 1 ∧ σ₁ ≠ σ₂ := by
  have hcard : 1 < (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card :=
    lt_of_lt_of_le (by omega) (two_le_card_ne_one_perm_fin_of_three_le hm)
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨σ₁, σ₂, (Finset.mem_erase.mp hσ₁).1, (Finset.mem_erase.mp hσ₂).1, hne⟩

end TranspositionPermutations

/-! ### Section 2: Transposed ordered uniform hypergraphs and tensor duality -/

section TransposedHypergraph

namespace OrderedUniformHypergraph

variable {m : ℕ} {V : Type*}

/-- The transposed ordered `m`-uniform hypergraph of `H` along mode permutation
`σ : Equiv.Perm (Fin m)`, whose hyperedges are the tuples `t : Fin m → V` such that
`t ∘ σ ∈ H.edges`. -/
def transpose (σ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    OrderedUniformHypergraph m V where
  edges := { t : Fin m → V | t ∘ σ ∈ H.edges }

theorem transpose_def (σ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    transpose σ H = ⟨{ t : Fin m → V | t ∘ σ ∈ H.edges }⟩ := rfl

@[simp, grind =] theorem mem_transpose_edges (σ : Equiv.Perm (Fin m))
    (H : OrderedUniformHypergraph m V) (t : Fin m → V) :
    t ∈ (transpose σ H).edges ↔ t ∘ σ ∈ H.edges := .rfl

@[simp] theorem transpose_one (H : OrderedUniformHypergraph m V) :
    transpose 1 H = H := rfl

/-- Composition law for transposing an ordered `m`-uniform hypergraph along mode permutations. -/
theorem transpose_trans (σ₁ σ₂ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    transpose σ₂ (transpose σ₁ H) = transpose (σ₁.trans σ₂) H := rfl

@[simp] theorem transpose_symm (σ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    transpose σ.symm (transpose σ H) = H := by
  rw [transpose_trans, Equiv.self_trans_symm]; rfl

@[simp] theorem transpose_symm_self (σ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    transpose σ (transpose σ.symm H) = H := by
  rw [transpose_trans, Equiv.symm_trans_self]; rfl

/-- Whenever `σ * σ = 1` (for instance `Fin.revPerm` or a transposition `Equiv.swap i j`),
hypergraph transposition along `σ` is involutive. -/
theorem transpose_involutive {σ : Equiv.Perm (Fin m)} (hσ : σ * σ = 1)
    (H : OrderedUniformHypergraph m V) :
    transpose σ (transpose σ H) = H := by
  rw [transpose_trans]
  have htrans : σ.trans σ = 1 := hσ
  rw [htrans, transpose_one]

/-- Mode-permutation transposition as a bundled self-equivalence on
`OrderedUniformHypergraph m V`. -/
def transposeEquiv (σ : Equiv.Perm (Fin m)) :
    OrderedUniformHypergraph m V ≃ OrderedUniformHypergraph m V where
  toFun := transpose σ
  invFun := transpose σ.symm
  left_inv := transpose_symm σ
  right_inv := transpose_symm_self σ

theorem transposeEquiv_def (σ : Equiv.Perm (Fin m)) :
    (transposeEquiv σ : OrderedUniformHypergraph m V → OrderedUniformHypergraph m V) =
      transpose σ := rfl

@[simp, grind =] theorem transposeEquiv_apply (σ : Equiv.Perm (Fin m))
    (H : OrderedUniformHypergraph m V) :
    transposeEquiv σ H = transpose σ H := rfl

@[simp, grind =] theorem transposeEquiv_symm_apply (σ : Equiv.Perm (Fin m))
    (H : OrderedUniformHypergraph m V) :
    (transposeEquiv σ).symm H = transpose σ.symm H := rfl

@[simp] theorem transposeEquiv_one :
    transposeEquiv (1 : Equiv.Perm (Fin m)) = Equiv.refl (OrderedUniformHypergraph m V) := rfl

theorem transposeEquiv_trans (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    (transposeEquiv (V := V) σ₁).trans (transposeEquiv σ₂) = transposeEquiv (σ₁.trans σ₂) := rfl

/-- **Exact algebraic–combinatorial bridge**: the adjacency tensor of the transposed hypergraph
`transpose σ H` is identically equal to the mode-transposed adjacency tensor
`H.adjTensor.transposeTensor σ`. -/
theorem adjTensor_transpose (σ : Equiv.Perm (Fin m)) (H : OrderedUniformHypergraph m V) :
    (transpose σ H).adjTensor = H.adjTensor.transposeTensor σ := by
  funext t
  rw [Hypermatrix.transposeTensor_apply]
  by_cases ht : t ∘ σ ∈ H.edges
  · have ht' : t ∈ (transpose σ H).edges := (mem_transpose_edges σ H t).mpr ht
    rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_mem ht',
      _root_.OrderedUniformHypergraph.adjTensor_apply_of_mem ht]
  · have ht' : t ∉ (transpose σ H).edges := fun h ↦ ht ((mem_transpose_edges σ H t).mp h)
    rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_notMem ht',
      _root_.OrderedUniformHypergraph.adjTensor_apply_of_notMem ht]

/-- **Uniqueness of the transposed hypergraph**: `transpose σ H` is the unique ordered `m`-uniform
hypergraph whose adjacency tensor equals `H.adjTensor.transposeTensor σ`. -/
theorem eq_transpose_of_adjTensor_eq {σ : Equiv.Perm (Fin m)}
    {H H' : OrderedUniformHypergraph m V}
    (h : H'.adjTensor = H.adjTensor.transposeTensor σ) :
    H' = transpose σ H :=
  _root_.OrderedUniformHypergraph.adjTensor_injective.mp (h.trans (adjTensor_transpose σ H).symm)

/-- An ordered `m`-uniform hypergraph `H'` has adjacency tensor `H.adjTensor.transposeTensor σ`
if and only if `H' = transpose σ H`. -/
theorem adjTensor_eq_transposeTensor_iff (σ : Equiv.Perm (Fin m))
    (H H' : OrderedUniformHypergraph m V) :
    H'.adjTensor = H.adjTensor.transposeTensor σ ↔ H' = transpose σ H :=
  ⟨eq_transpose_of_adjTensor_eq, fun h ↦ h ▸ adjTensor_transpose σ H⟩

/-- Strong connectivity of the transposed hypergraph `transpose σ H` is equivalent to strong
connectivity of the Benson digraph of the transposed adjacency tensor
`H.adjTensor.transposeTensor σ`. -/
theorem isStronglyConnected_transpose_iff (σ : Equiv.Perm (Fin m))
    (H : OrderedUniformHypergraph m V) :
    (transpose σ H).IsStronglyConnected ↔
      (H.adjTensor.transposeTensor σ).bensonDigraph.IsStronglyConnected := by
  rw [_root_.OrderedUniformHypergraph.isStronglyConnected_iff, adjTensor_transpose]

/-- H-eigenvector centrality of `H` with respect to transposition `σ` coincides with untransposed
(`1`) H-eigenvector centrality of the transposed hypergraph `transpose σ H`. -/
theorem isHEigenvectorCentrality_transpose_one_iff [Fintype V] (σ : Equiv.Perm (Fin m))
    (H : OrderedUniformHypergraph m V) (c : V → ℝ) :
    (transpose σ H).IsHEigenvectorCentrality 1 c ↔ H.IsHEigenvectorCentrality σ c := by
  rw [_root_.OrderedUniformHypergraph.isHEigenvectorCentrality_iff,
    _root_.OrderedUniformHypergraph.isHEigenvectorCentrality_iff,
    Hypermatrix.isHEigenvectorCentrality_iff, Hypermatrix.isHEigenvectorCentrality_iff,
    adjTensor_transpose, Hypermatrix.transposeTensor_one]

end OrderedUniformHypergraph

end TransposedHypergraph

/-! ### Section 3: Undirected (permutation-invariant) ordered uniform hypergraphs -/

section UndirectedHypergraphs

namespace OrderedUniformHypergraph

variable {m : ℕ} {V : Type*}

/-- An ordered `m`-uniform hypergraph `H` is *undirected* (permutation-invariant) if its edge set
is invariant under all mode permutations `σ : Equiv.Perm (Fin m)`. -/
def IsUndirected (H : OrderedUniformHypergraph m V) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∀ t : Fin m → V, t ∘ σ ∈ H.edges ↔ t ∈ H.edges

theorem isUndirected_def (H : OrderedUniformHypergraph m V) :
    IsUndirected H =
      ∀ σ : Equiv.Perm (Fin m), ∀ t : Fin m → V, t ∘ σ ∈ H.edges ↔ t ∈ H.edges := rfl

@[simp, grind =] theorem isUndirected_iff (H : OrderedUniformHypergraph m V) :
    IsUndirected H ↔
      ∀ σ : Equiv.Perm (Fin m), ∀ t : Fin m → V, t ∘ σ ∈ H.edges ↔ t ∈ H.edges := .rfl

/-- An ordered `m`-uniform hypergraph is undirected if and only if its adjacency tensor is
symmetric. -/
theorem isUndirected_iff_isSymmetric_adjTensor (H : OrderedUniformHypergraph m V) :
    IsUndirected H ↔ H.adjTensor.IsSymmetric := by
  rw [isUndirected_iff, Hypermatrix.isSymmetric_iff]
  constructor
  · intro h σ t
    by_cases ht : t ∈ H.edges
    · rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_mem ((h σ t).mpr ht),
        _root_.OrderedUniformHypergraph.adjTensor_apply_of_mem ht]
    · have ht' : t ∘ σ ∉ H.edges := fun h1 ↦ ht ((h σ t).mp h1)
      rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_notMem ht',
        _root_.OrderedUniformHypergraph.adjTensor_apply_of_notMem ht]
  · intro h σ t
    rw [← _root_.OrderedUniformHypergraph.adjTensor_eq_one_iff H (t ∘ σ),
      ← _root_.OrderedUniformHypergraph.adjTensor_eq_one_iff H t, h σ t]

/-- An ordered `m`-uniform hypergraph is undirected if and only if it is fixed by every
mode-permutation transposition. -/
theorem isUndirected_iff_forall_transpose_eq (H : OrderedUniformHypergraph m V) :
    IsUndirected H ↔ ∀ σ : Equiv.Perm (Fin m), transpose σ H = H := by
  constructor
  · intro h σ
    ext t
    exact (isUndirected_iff H).mp h σ t
  · intro h σ t
    have hmem : t ∈ (transpose σ H).edges ↔ t ∈ H.edges := by rw [h σ]
    exact (mem_transpose_edges σ H t).symm.trans hmem

/-- Every mode-permutation transposition fixes an undirected ordered `m`-uniform hypergraph. -/
theorem IsUndirected.transpose_eq {H : OrderedUniformHypergraph m V} (hH : IsUndirected H)
    (σ : Equiv.Perm (Fin m)) :
    transpose σ H = H :=
  (isUndirected_iff_forall_transpose_eq H).mp hH σ

/-- The adjacency tensor of an undirected ordered `m`-uniform hypergraph is invariant under every
mode-permutation transposition `σ`. -/
theorem IsUndirected.adjTensor_transpose {H : OrderedUniformHypergraph m V} (hH : IsUndirected H)
    (σ : Equiv.Perm (Fin m)) :
    H.adjTensor.transposeTensor σ = H.adjTensor :=
  ((isUndirected_iff_isSymmetric_adjTensor H).mp hH).transposeTensor_eq σ

/-- Strong connectivity of an undirected ordered `m`-uniform hypergraph is invariant under every
mode-permutation transposition. -/
theorem IsUndirected.isStronglyConnected_transpose_iff {H : OrderedUniformHypergraph m V}
    (hH : IsUndirected H) (σ : Equiv.Perm (Fin m)) :
    (transpose σ H).IsStronglyConnected ↔ H.IsStronglyConnected := by
  rw [hH.transpose_eq σ]

/-- **Transposition invariance of HEC in the undirected case**: for an undirected ordered
`m`-uniform hypergraph `H` on a finite vertex set `V`, the H-eigenvector centrality condition is
independent of the chosen transposition permutation `σ` and coincides with the untransposed (`1`)
eigenproblem. -/
theorem IsUndirected.isHEigenvectorCentrality_iff [Fintype V] {H : OrderedUniformHypergraph m V}
    (hH : IsUndirected H) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    H.IsHEigenvectorCentrality σ c ↔ H.IsHEigenvectorCentrality 1 c := by
  rw [_root_.OrderedUniformHypergraph.isHEigenvectorCentrality_iff,
    _root_.OrderedUniformHypergraph.isHEigenvectorCentrality_iff,
    Hypermatrix.isHEigenvectorCentrality_iff, Hypermatrix.isHEigenvectorCentrality_iff,
    hH.adjTensor_transpose σ, Hypermatrix.transposeTensor_one]

/-- For an undirected ordered `m`-uniform hypergraph, any two transposition permutations yield the
exact same H-eigenvector centrality vectors. -/
theorem IsUndirected.isHEigenvectorCentrality_iff_of_perm [Fintype V]
    {H : OrderedUniformHypergraph m V} (hH : IsUndirected H) (σ₁ σ₂ : Equiv.Perm (Fin m))
    (c : V → ℝ) :
    H.IsHEigenvectorCentrality σ₁ c ↔ H.IsHEigenvectorCentrality σ₂ c :=
  (hH.isHEigenvectorCentrality_iff σ₁ c).trans (hH.isHEigenvectorCentrality_iff σ₂ c).symm

end OrderedUniformHypergraph

end UndirectedHypergraphs

/-! ### Section 4: Multi-stage set-theoretic heterogeneous hyperedges -/

section MultistageHyperedges

/-- A multi-stage set-theoretic heterogeneous hyperedge on vertex type `V`, given by a nonempty
ordered list of nonempty, pairwise-disjoint finite vertex stages. -/
@[ext]
structure MultistageHyperedge (V : Type*) where
  /-- The ordered list of vertex stages participating in the interaction. -/
  stages : List (Finset V)
  /-- There is at least one stage. -/
  stages_nonempty : stages ≠ []
  /-- Every stage is a nonempty finite vertex set. -/
  mem_nonempty : ∀ s ∈ stages, s.Nonempty
  /-- Distinct stages in the interaction are pairwise disjoint. -/
  pairwise_disjoint : stages.Pairwise Disjoint

namespace MultistageHyperedge

variable {V : Type*}

/-- The number of stages in a multi-stage hyperedge. -/
def numStages (e : MultistageHyperedge V) : ℕ := e.stages.length

theorem numStages_def (e : MultistageHyperedge V) : e.numStages = e.stages.length := rfl

/-- Every multi-stage hyperedge has strictly positive stage count. -/
theorem numStages_pos (e : MultistageHyperedge V) : 0 < e.numStages :=
  List.length_pos_iff.mpr e.stages_nonempty

/-- The total number of vertices across all stages of a multi-stage hyperedge. -/
def totalCard (e : MultistageHyperedge V) : ℕ := (e.stages.map Finset.card).sum

theorem totalCard_def (e : MultistageHyperedge V) :
    e.totalCard = (e.stages.map Finset.card).sum := rfl

/-- Stage reversal of a multi-stage hyperedge, inverting the order of its stages. -/
def reverse (e : MultistageHyperedge V) : MultistageHyperedge V where
  stages := e.stages.reverse
  stages_nonempty := mt List.reverse_eq_nil_iff.mp e.stages_nonempty
  mem_nonempty := fun s hs ↦ e.mem_nonempty s (List.mem_reverse.mp hs)
  pairwise_disjoint := List.pairwise_reverse.mpr (e.pairwise_disjoint.imp fun h ↦ h.symm)

theorem reverse_def (e : MultistageHyperedge V) :
    e.reverse =
      ⟨e.stages.reverse, mt List.reverse_eq_nil_iff.mp e.stages_nonempty,
        fun s hs ↦ e.mem_nonempty s (List.mem_reverse.mp hs),
        List.pairwise_reverse.mpr (e.pairwise_disjoint.imp fun h ↦ h.symm)⟩ := rfl

@[simp, grind =] theorem reverse_stages (e : MultistageHyperedge V) :
    e.reverse.stages = e.stages.reverse := rfl

@[simp, grind =] theorem numStages_reverse (e : MultistageHyperedge V) :
    e.reverse.numStages = e.numStages := List.length_reverse

@[simp, grind =] theorem totalCard_reverse (e : MultistageHyperedge V) :
    e.reverse.totalCard = e.totalCard := by
  rw [totalCard_def, totalCard_def, reverse_stages, List.map_reverse, List.sum_reverse]

/-- Reversing the stage order of a multi-stage hyperedge is involutive. -/
theorem reverse_reverse (e : MultistageHyperedge V) :
    e.reverse.reverse = e := by
  ext
  simp [reverse_stages]

/-- Stage reversal as a bundled involutive self-equivalence on `MultistageHyperedge V`. -/
def reverseEquiv : MultistageHyperedge V ≃ MultistageHyperedge V where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

theorem reverseEquiv_def :
    (reverseEquiv : MultistageHyperedge V → MultistageHyperedge V) = reverse := rfl

@[simp, grind =] theorem reverseEquiv_apply (e : MultistageHyperedge V) :
    reverseEquiv e = e.reverse := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply (e : MultistageHyperedge V) :
    reverseEquiv.symm e = e.reverse := rfl

theorem reverseEquiv_symm : (reverseEquiv (V := V)).symm = reverseEquiv := rfl

/-- Embed a binary input–output `DirectedHyperedge` (tail followed by head) as a 2-stage
`MultistageHyperedge`. -/
def ofDirectedHyperedge (e : DirectedHyperedge V) : MultistageHyperedge V where
  stages := [e.tail, e.head]
  stages_nonempty := by simp
  mem_nonempty := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact e.tail_nonempty
    · rw [List.mem_singleton.mp hs]
      exact e.head_nonempty
  pairwise_disjoint := by
    simp [e.disjoint]

theorem ofDirectedHyperedge_def (e : DirectedHyperedge V) :
    ofDirectedHyperedge e =
      ⟨[e.tail, e.head], by simp,
        fun s hs ↦ by
          rcases List.mem_cons.mp hs with rfl | hs
          · exact e.tail_nonempty
          · rw [List.mem_singleton.mp hs]; exact e.head_nonempty,
        by simp [e.disjoint]⟩ := rfl

@[simp, grind =] theorem ofDirectedHyperedge_stages (e : DirectedHyperedge V) :
    (ofDirectedHyperedge e).stages = [e.tail, e.head] := rfl

@[simp, grind =] theorem numStages_ofDirectedHyperedge (e : DirectedHyperedge V) :
    (ofDirectedHyperedge e).numStages = 2 := rfl

@[simp, grind =] theorem totalCard_ofDirectedHyperedge (e : DirectedHyperedge V) :
    (ofDirectedHyperedge e).totalCard = e.size := by
  rw [totalCard_def, ofDirectedHyperedge_stages, DirectedHyperedge.size_def]
  simp

/-- Embedding binary input–output directed hyperedges into multi-stage hyperedges intertwines
reversal. -/
theorem ofDirectedHyperedge_reverse (e : DirectedHyperedge V) :
    ofDirectedHyperedge e.reverse = (ofDirectedHyperedge e).reverse := by
  ext
  simp [DirectedHyperedge.reverse_tail, DirectedHyperedge.reverse_head]

/-- The embedding of binary input–output directed hyperedges into multi-stage hyperedges is
injective. -/
theorem ofDirectedHyperedge_injective : Function.Injective (ofDirectedHyperedge (V := V)) := by
  intro e₁ e₂ h
  have hst : [e₁.tail, e₁.head] = [e₂.tail, e₂.head] := congrArg MultistageHyperedge.stages h
  have ht : e₁.tail = e₂.tail := (List.cons.inj hst).1
  have hh : e₁.head = e₂.head := (List.cons.inj (List.cons.inj hst).2).1
  exact DirectedHyperedge.ext ht hh

/-- Canonical bundled equivalence identifying binary input–output directed hyperedges
`DirectedHyperedge V` with 2-stage multi-stage hyperedges
`{ e : MultistageHyperedge V // e.numStages = 2 }`. -/
def equivTwoStage : DirectedHyperedge V ≃ { e : MultistageHyperedge V // e.numStages = 2 } where
  toFun e := ⟨ofDirectedHyperedge e, numStages_ofDirectedHyperedge e⟩
  invFun e :=
    { tail := e.1.stages[0]'(by rw [← numStages_def, e.2]; omega)
      head := e.1.stages[1]'(by rw [← numStages_def, e.2]; omega)
      tail_nonempty := e.1.mem_nonempty _ (List.getElem_mem _)
      head_nonempty := e.1.mem_nonempty _ (List.getElem_mem _)
      disjoint := List.pairwise_iff_getElem.mp e.1.pairwise_disjoint 0 1
        (by rw [← numStages_def, e.2]; omega) (by rw [← numStages_def, e.2]; omega) (by omega) }
  left_inv e := by
    ext <;> rfl
  right_inv e := by
    apply Subtype.ext
    ext1
    have hlen : e.1.stages.length = 2 := e.2
    refine List.ext_getElem (by simpa using hlen.symm) fun i hi _ ↦ ?_
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => omega

theorem equivTwoStage_def :
    (equivTwoStage (V := V) :
        DirectedHyperedge V → { e : MultistageHyperedge V // e.numStages = 2 }) =
      fun e ↦ ⟨ofDirectedHyperedge e, numStages_ofDirectedHyperedge e⟩ := rfl

@[simp, grind =] theorem equivTwoStage_apply (e : DirectedHyperedge V) :
    (equivTwoStage e).1 = ofDirectedHyperedge e := rfl

@[simp, grind =] theorem equivTwoStage_symm_tail
    (e : { e : MultistageHyperedge V // e.numStages = 2 }) :
    (equivTwoStage.symm e).tail = e.1.stages[0]'(by rw [← numStages_def, e.2]; omega) := rfl

@[simp, grind =] theorem equivTwoStage_symm_head
    (e : { e : MultistageHyperedge V // e.numStages = 2 }) :
    (equivTwoStage.symm e).head = e.1.stages[1]'(by rw [← numStages_def, e.2]; omega) := rfl

end MultistageHyperedge

/-- Concrete 2-stage binary input–output hyperedge `({1}, {2, 3})` on `ℕ`. -/
def figureTwoEdgeOne : DirectedHyperedge ℕ where
  tail := {1}
  head := {2, 3}
  tail_nonempty := ⟨1, by simp⟩
  head_nonempty := ⟨2, by simp⟩
  disjoint := by decide

@[simp, grind =] theorem figureTwoEdgeOne_tail : figureTwoEdgeOne.tail = {1} := rfl

@[simp, grind =] theorem figureTwoEdgeOne_head : figureTwoEdgeOne.head = {2, 3} := rfl

/-- Concrete 3-stage heterogeneous hyperedge `({10, 11, 12}, {13}, {14, 15})` on `ℕ`, exhibiting an
input–intermediate–output interaction outside the binary input–output scheme. -/
def figureTwoEdgeFour : MultistageHyperedge ℕ where
  stages := [{10, 11, 12}, {13}, {14, 15}]
  stages_nonempty := by simp
  mem_nonempty := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨10, by simp⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨13, by simp⟩
      · rw [List.mem_singleton.mp hs]
        exact ⟨14, by simp⟩
  pairwise_disjoint := by decide

@[simp, grind =] theorem figureTwoEdgeFour_stages :
    figureTwoEdgeFour.stages = [{10, 11, 12}, {13}, {14, 15}] := rfl

/-- Verification that `figureTwoEdgeFour` has `3` stages (hence `≠ 2`), total cardinality `6`,
lies outside the image of `MultistageHyperedge.ofDirectedHyperedge`, and reverses to
`[{14, 15}, {13}, {10, 11, 12}]`, while `figureTwoEdgeOne` embeds as a 2-stage hyperedge. -/
theorem figureTwoEdgeFour_properties :
    figureTwoEdgeFour.numStages = 3 ∧
      figureTwoEdgeFour.numStages ≠ 2 ∧
      figureTwoEdgeFour.totalCard = 6 ∧
      figureTwoEdgeFour ∉ Set.range (MultistageHyperedge.ofDirectedHyperedge (V := ℕ)) ∧
      figureTwoEdgeFour.reverse.stages = [{14, 15}, {13}, {10, 11, 12}] ∧
      (MultistageHyperedge.ofDirectedHyperedge figureTwoEdgeOne).numStages = 2 := by
  refine ⟨rfl, by decide, by decide, ?_, rfl, rfl⟩
  rintro ⟨e, he⟩
  have hlen : (MultistageHyperedge.ofDirectedHyperedge e).numStages = figureTwoEdgeFour.numStages :=
    congrArg MultistageHyperedge.numStages he
  rw [MultistageHyperedge.numStages_ofDirectedHyperedge] at hlen
  exact absurd hlen (by decide)

end MultistageHyperedges

/-! ### Section 5: Concrete witnesses separating directedness and distinct transpositions -/

section ConcreteWitnesses

/-- The directed 3-uniform ordered hypergraph on `Fin 3` with the single ordered triple
`![0, 1, 2]`. -/
def asymmetricTripleHypergraph : OrderedUniformHypergraph 3 (Fin 3) where
  edges := {![0, 1, 2]}

theorem asymmetricTripleHypergraph_def :
    asymmetricTripleHypergraph = ⟨{![0, 1, 2]}⟩ := rfl

@[simp, grind =] theorem mem_asymmetricTripleHypergraph_edges (t : Fin 3 → Fin 3) :
    t ∈ asymmetricTripleHypergraph.edges ↔ t = ![0, 1, 2] := .rfl

/-- Concrete separation witness on `Fin 3`: `asymmetricTripleHypergraph` is neither undirected nor
symmetric in its adjacency tensor, and the two distinct non-identity involutions
`Equiv.swap 0 1` and `Fin.revPerm` yield different transposed hypergraphs and different transposed
adjacency tensors. -/
theorem asymmetricTripleHypergraph_properties :
    ¬ OrderedUniformHypergraph.IsUndirected asymmetricTripleHypergraph ∧
      ¬ asymmetricTripleHypergraph.adjTensor.IsSymmetric ∧
      Equiv.swap (0 : Fin 3) 1 ≠ 1 ∧
      (Fin.revPerm : Equiv.Perm (Fin 3)) ≠ 1 ∧
      OrderedUniformHypergraph.transpose (Equiv.swap 0 1) asymmetricTripleHypergraph ≠
        OrderedUniformHypergraph.transpose Fin.revPerm asymmetricTripleHypergraph ∧
      asymmetricTripleHypergraph.adjTensor.transposeTensor (Equiv.swap 0 1) ≠
        asymmetricTripleHypergraph.adjTensor.transposeTensor Fin.revPerm := by
  have hNotUndir : ¬ OrderedUniformHypergraph.IsUndirected asymmetricTripleHypergraph := by
    intro h
    have hmem : (![0, 1, 2] : Fin 3 → Fin 3) ∘ Equiv.swap 0 1 ∈ asymmetricTripleHypergraph.edges :=
      (h (Equiv.swap 0 1) ![0, 1, 2]).mpr rfl
    have heq : (![0, 1, 2] : Fin 3 → Fin 3) ∘ Equiv.swap 0 1 = ![0, 1, 2] := hmem
    have h0 := congrFun heq 0
    exact absurd h0 (by decide)
  have hNotSym : ¬ asymmetricTripleHypergraph.adjTensor.IsSymmetric := fun h ↦
    hNotUndir ((OrderedUniformHypergraph.isUndirected_iff_isSymmetric_adjTensor _).mpr h)
  have hSwapNe : Equiv.swap (0 : Fin 3) 1 ≠ 1 := fun h ↦ by
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = 0 := congrArg (fun f ↦ f 0) h
    exact absurd h0 (by decide)
  have hRevNe : (Fin.revPerm : Equiv.Perm (Fin 3)) ≠ 1 := fun h ↦ by
    have h0 : Fin.revPerm (0 : Fin 3) = 0 := congrArg (fun f ↦ f 0) h
    exact absurd h0 (by decide)
  have hTransNe :
      OrderedUniformHypergraph.transpose (Equiv.swap 0 1) asymmetricTripleHypergraph ≠
        OrderedUniformHypergraph.transpose Fin.revPerm asymmetricTripleHypergraph := by
    intro heq
    have hin : (![1, 0, 2] : Fin 3 → Fin 3) ∈
        (OrderedUniformHypergraph.transpose (Equiv.swap 0 1) asymmetricTripleHypergraph).edges := by
      rw [OrderedUniformHypergraph.mem_transpose_edges, mem_asymmetricTripleHypergraph_edges]
      funext k
      fin_cases k <;> rfl
    rw [heq, OrderedUniformHypergraph.mem_transpose_edges, mem_asymmetricTripleHypergraph_edges]
      at hin
    have h0 := congrFun hin 0
    exact absurd h0 (by decide)
  have hTensorNe :
      asymmetricTripleHypergraph.adjTensor.transposeTensor (Equiv.swap 0 1) ≠
        asymmetricTripleHypergraph.adjTensor.transposeTensor Fin.revPerm := fun h ↦
    hTransNe (_root_.OrderedUniformHypergraph.adjTensor_injective.mp (by
      rw [OrderedUniformHypergraph.adjTensor_transpose,
        OrderedUniformHypergraph.adjTensor_transpose, h]))
  exact ⟨hNotUndir, hNotSym, hSwapNe, hRevNe, hTransNe, hTensorNe⟩

/-- Even for the strongly connected cyclic 3-uniform hypergraph `finThreeCycleHypergraph`,
undirectedness fails and two distinct non-identity transpositions (`Equiv.swap 0 1` and the
3-cycle `(Equiv.swap 0 1).trans (Equiv.swap 1 2)`) produce distinct transposed hypergraphs. -/
theorem finThreeCycleHypergraph_transpose_nonunique :
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₂ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
    ¬ OrderedUniformHypergraph.IsUndirected finThreeCycleHypergraph ∧
      σ₁ ≠ 1 ∧ σ₂ ≠ 1 ∧
      OrderedUniformHypergraph.transpose σ₁ finThreeCycleHypergraph ≠
        OrderedUniformHypergraph.transpose σ₂ finThreeCycleHypergraph := by
  intro σ₁ σ₂
  have hσ₁ : σ₁ ≠ 1 := fun h ↦ absurd (congrArg (fun f ↦ f 0) h) (by decide)
  have hσ₂ : σ₂ ≠ 1 := fun h ↦ absurd (congrArg (fun f ↦ f 0) h) (by decide)
  have hnotmem : (![0, 1, 2] : Fin 3 → Fin 3) ∘ σ₁ ∉ finThreeCycleHypergraph.edges := by
    rw [mem_finThreeCycleHypergraph_edges]
    rintro (h | h | h)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
  have hNotUndir : ¬ OrderedUniformHypergraph.IsUndirected finThreeCycleHypergraph := fun h ↦
    hnotmem ((h σ₁ ![0, 1, 2]).mpr (by simp))
  have hmem₂ : (![0, 1, 2] : Fin 3 → Fin 3) ∘ σ₂ ∈ finThreeCycleHypergraph.edges := by
    rw [mem_finThreeCycleHypergraph_edges]
    right; right
    funext k
    fin_cases k <;> rfl
  have hTransNe :
      OrderedUniformHypergraph.transpose σ₁ finThreeCycleHypergraph ≠
        OrderedUniformHypergraph.transpose σ₂ finThreeCycleHypergraph := by
    intro heq
    have hmem₁ : (![0, 1, 2] : Fin 3 → Fin 3) ∈
        (OrderedUniformHypergraph.transpose σ₁ finThreeCycleHypergraph).edges := by
      rw [heq, OrderedUniformHypergraph.mem_transpose_edges]
      exact hmem₂
    exact hnotmem hmem₁
  exact ⟨hNotUndir, hσ₁, hσ₂, hTransNe⟩

/-- The non-degenerate undirected 3-uniform ordered hypergraph on `Fin 3` consisting of all
injective triples (all 6 permutations of `(0, 1, 2)`). -/
def undirectedTripleHypergraph : OrderedUniformHypergraph 3 (Fin 3) where
  edges := { t : Fin 3 → Fin 3 | Function.Injective t }

theorem undirectedTripleHypergraph_def :
    undirectedTripleHypergraph = ⟨{ t : Fin 3 → Fin 3 | Function.Injective t }⟩ := rfl

@[simp, grind =] theorem mem_undirectedTripleHypergraph_edges (t : Fin 3 → Fin 3) :
    t ∈ undirectedTripleHypergraph.edges ↔ Function.Injective t := .rfl

private lemma undirectedTripleHypergraph_contract_ones (i : Fin 3) :
    Hypermatrix.contract undirectedTripleHypergraph.adjTensor (![1, 1, 1] : Fin 3 → ℝ) i = 2 := by
  let e : (Fin 2 → Fin 3) ≃ (Fin 3 × Fin 3) :=
    { toFun := fun t ↦ (t 0, t 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun t ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin 3,
      (∏ j : Fin 2, (![1, 1, 1] : Fin 3 → ℝ) (e.symm (a, b) j)) = 1 := fun a b ↦ by
    rw [Fin.prod_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [e]
  simp_rw [h1, mul_one]
  have hterm : ∀ u v w : Fin 3,
      undirectedTripleHypergraph.adjTensor (Fin.cons u (e.symm (v, w))) =
        if u ≠ v ∧ u ≠ w ∧ v ≠ w then 1 else 0 := fun u v w ↦ by
    have hcomp : Fin.cons u (e.symm (v, w)) = ![u, v, w] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp]
    split_ifs with h
    · rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_mem]
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · rw [_root_.OrderedUniformHypergraph.adjTensor_apply_of_notMem]
      intro hinj
      apply h
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
      · exact absurd (@hinj 0 1 h1) (by decide)
      · exact absurd (@hinj 0 2 h2) (by decide)
      · exact absurd (@hinj 1 2 h3) (by decide)
  simp_rw [hterm]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> norm_num

/-- Intended-domain positive witness for undirectedness and transposition invariance:
`undirectedTripleHypergraph` is non-empty, non-complete, undirected, has symmetric adjacency
tensor, is fixed by every transposition `σ`, is strongly connected, and has `![1, 1, 1]` as an
H-eigenvector centrality vector (with spectral radius `2`) for every transposition
`σ : Equiv.Perm (Fin 3)`. -/
theorem undirectedTripleHypergraph_properties :
    (![0, 1, 2] : Fin 3 → Fin 3) ∈ undirectedTripleHypergraph.edges ∧
      (![0, 0, 0] : Fin 3 → Fin 3) ∉ undirectedTripleHypergraph.edges ∧
      OrderedUniformHypergraph.IsUndirected undirectedTripleHypergraph ∧
      undirectedTripleHypergraph.adjTensor.IsSymmetric ∧
      (∀ σ : Equiv.Perm (Fin 3),
        OrderedUniformHypergraph.transpose σ undirectedTripleHypergraph =
          undirectedTripleHypergraph) ∧
      undirectedTripleHypergraph.IsStronglyConnected ∧
      (∀ σ : Equiv.Perm (Fin 3),
        undirectedTripleHypergraph.IsHEigenvectorCentrality σ ![1, 1, 1]) := by
  have hmem : (![0, 1, 2] : Fin 3 → Fin 3) ∈ undirectedTripleHypergraph.edges := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hnotmem : (![0, 0, 0] : Fin 3 → Fin 3) ∉ undirectedTripleHypergraph.edges := fun hinj ↦
    absurd (@hinj 0 1 rfl) (by decide)
  have hUndir : OrderedUniformHypergraph.IsUndirected undirectedTripleHypergraph := fun σ t ↦
    ⟨fun h ↦ by
      have hcomp : t = (t ∘ σ) ∘ σ.symm := funext fun k ↦ by simp
      rw [hcomp]
      exact h.comp σ.symm.injective,
    fun h ↦ h.comp σ.injective⟩
  have hSym : undirectedTripleHypergraph.adjTensor.IsSymmetric :=
    (OrderedUniformHypergraph.isUndirected_iff_isSymmetric_adjTensor _).mp hUndir
  have hFix : ∀ σ : Equiv.Perm (Fin 3),
      OrderedUniformHypergraph.transpose σ undirectedTripleHypergraph =
        undirectedTripleHypergraph :=
    fun σ ↦ hUndir.transpose_eq σ
  have hConn : undirectedTripleHypergraph.IsStronglyConnected := by
    have h01 : undirectedTripleHypergraph.adjTensor.bensonDigraph.Adj 0 1 :=
      ⟨![0, 1, 2], (_root_.OrderedUniformHypergraph.adjTensor_pos_iff _ _).mpr hmem,
        by omega, rfl, rfl⟩
    have h12 : undirectedTripleHypergraph.adjTensor.bensonDigraph.Adj 1 2 := by
      refine ⟨![1, 2, 0], (_root_.OrderedUniformHypergraph.adjTensor_pos_iff _ _).mpr ?_,
        by omega, rfl, rfl⟩
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have h20 : undirectedTripleHypergraph.adjTensor.bensonDigraph.Adj 2 0 := by
      refine ⟨![2, 0, 1], (_root_.OrderedUniformHypergraph.adjTensor_pos_iff _ _).mpr ?_,
        by omega, rfl, rfl⟩
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    rw [_root_.OrderedUniformHypergraph.isStronglyConnected_iff]
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single h01
    · exact .tail (.single h01) h12
    · exact .tail (.single h12) h20
    · exact .refl
    · exact .single h12
    · exact .single h20
    · exact .tail (.single h20) h01
    · exact .refl
  have hpos1 : (![1, 1, 1] : Fin 3 → ℝ) ∈ Hypermatrix.posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  have heig1 :
      undirectedTripleHypergraph.adjTensor.IsEigenvector 2 (![1, 1, 1] : Fin 3 → ℝ) := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
    rw [undirectedTripleHypergraph_contract_ones i]
    fin_cases i <;> simp [Hypermatrix.powVec_apply]
  have hρ : undirectedTripleHypergraph.adjTensor.spectralRadius = 2 :=
    (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
      undirectedTripleHypergraph.adjTensor_isNonneg hpos1 heig1).symm
  have hhec1 : undirectedTripleHypergraph.IsHEigenvectorCentrality 1 ![1, 1, 1] := by
    rw [_root_.OrderedUniformHypergraph.isHEigenvectorCentrality_iff,
      Hypermatrix.isHEigenvectorCentrality_iff, Hypermatrix.transposeTensor_one]
    exact ⟨hpos1, hρ.symm ▸ heig1⟩
  have hhecAll : ∀ σ : Equiv.Perm (Fin 3),
      undirectedTripleHypergraph.IsHEigenvectorCentrality σ ![1, 1, 1] :=
    fun σ ↦ (hUndir.isHEigenvectorCentrality_iff σ ![1, 1, 1]).mpr hhec1
  exact ⟨hmem, hnotmem, hUndir, hSym, hFix, hConn, hhecAll⟩

end ConcreteWitnesses

end Papers.arxiv_2403_11825
