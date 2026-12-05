module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Daniele Bertaccini,
   Alessandro Filippo, "Updating Katz Centrality by Counting Walks", arXiv:2411.19560,
   https://arxiv.org/abs/2411.19560, DOI: https://doi.org/10.1137/24m1713995. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Walk Counting Under Edge and Node Removals

Formalization of Sections 1.1, 1.2, 2, and 3 (including Figures 1 and 2) of *Updating Katz
Centrality by Counting Walks* by Francesca Arrigo, Daniele Bertaccini, and Alessandro Filippo
(`arXiv:2411.19560`), under standard Lean axioms.

## Main declarations

- **Vectors and graph removals**: `onesVec`, `stdBasisVec`, `adjCol`, `edgeMatrix`, `deleteNodes`,
  `inGraph`, `outGraph`, `adjMatrix_deleteEdges_singleton`, `adjMatrix_deleteNodes_singleton`,
  `adjMatrix_eq_deleteNodes_add_inGraph_add_outGraph`, `adjSpectralRadius_deleteEdges_le`,
  `adjSpectralRadius_deleteNodes_le`.
- **Walk predicates, FPWs, and loss vectors**: `VisitsNode`, `VisitsEdge`, `IsFirstPassageWalk`,
  `IsAvoidingFPW`, `adjMatrix_pow_apply_eq_card_walks`, `isLeast_dist_adjMatrix_pow_pos`,
  `cVecEdges`, `cVecNodes`, `cVecEdges_eq_sub_pow_ones`, `cVecNodes_eq_sub_pow_ones`.
- **Edge-set and node-set walk counting**: `adjMatrix_deleteEdges_eq_sub_sum_edgeMatrix`,
  `cVecEdges_singleton`, `cVecEdges_singleton_apply_dist`, `cVecEdges_eq_sum_edgeMatrix`,
  `cVecEdges_le_sum_singleton`, `cVecEdges_one_eq_sum_singleton`, `cVecEdges_eq_sum_sub_sum`,
  `cVecNodes_singleton_eq`, `fpwVec`, `cVecNodes_singleton_eq_sum_fpwVec`,
  `cVecNodes_eq_inGraph_add_sum_outGraph`, `outGraph_adjMatrix_of_inGraph_eq_bot`,
  `cVecNodes_eq_sum_of_inGraph_eq_bot`, `avoidingFpwVec`, `cVecNodes_apply_eq_sum_avoidingFpwVec`,
  `avoidingFpwVec_succ`, `fpwVec_succ`, and `toyGraph` (Figures 1 and 2 + counterexamples).

## Source correspondence

Corresponds to `main_arXiv.tex` (Sections 1.1–3):
`\label{def:EEW}`, `\label{lemma:count_walks}`, `\label{lemma:trivial}`,
`\label{eq:trivial_walk_counting}`, Remarks 2–5, `\label{sec:edges}`, `\label{prop:C_k_arcs}`,
`\label{eq:c_1edge}`, `\label{eq:c_1edge_entry}`, `\label{prop:C_k_arcs_generalized}`,
`\label{eq:cvecE_simplest}`, `\label{sec:nodes}`, `\label{eq:cN_idxtofix}`,
`\label{eq:count_FPWs1}`, `\label{prop:C_k}`, `\label{eq:C_k}`, `\label{fig:toy_ex}`,
`\label{fig:toy_ex2}`, `\label{eq:cNset}`, `\label{def:GEEW}`,
`\label{eq:count_FavoidingFPWs1}`, `\label{prop:C_k_generalized}`, `\label{eq:C_k_generalized}`,
`\label{prop:count_FavoidingFPWs2}`, and `\label{corol:count_FPWs2}`.

## Formalization notes

1. **Proposition 2.2 (Section 2)**: `\cvec_r^\cE = \sum_{e \in \cE} \cvec_r^{\{e\}}` fails for
   `r \ge 2`, `|\cE| \ge 2` (`cVecEdges_toyGraph_pair_ne_sum`: `3 \neq 4`); outer `(A_{\cE})^k` sum
   (`cVecEdges_eq_sum_edgeMatrix`) and `r = 1` (`cVecEdges_one_eq_sum_singleton`) hold.
2. **Entrywise Proposition 3 (Section 3.1)**: `\ell_w = 0`, so adding `\delta_{iw}` outside
   `\sum_{k=\ell_i}^r` double-counts `k = 0` (`cVecNodes_singleton_apply_dist`).
3. **Section 3.2 `A^{\mathrm{in}}` sum & Remark 5**: Ordered sum over `v, w \in \cN` gives
   `2 A^{\mathrm{in}}`; in Remark 5, even for `G^{\mathrm{in}} = \bot`, `\cvec_r^\cN = \sum
   \cvec_r^{\{w\}}` fails at `r = 2` (`cVecNodes_toyGraph_indep_pair_ne_sum`: `10 \neq 13`), while
   `A^{\mathrm{out}} = A - A_{\cN}`, `r = 1`, and `cVecNodes_eq_sum_of_inGraph_eq_bot` hold.
-/

@[expose] public section

namespace Papers.arxiv_2411_19560

open Matrix SimpleGraph

/-! ### 1. Vectors, Rank-2 Edge Matrices, and Graph Removals -/

section Vectors

/-- The all-ones vector on a vertex type `V`. -/
def onesVec (V : Type*) : V → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (V : Type*) : onesVec V = fun _ ↦ 1 := rfl

/-- Entrywise value of `onesVec`. -/
@[simp, grind =] theorem onesVec_apply (V : Type*) (i : V) : onesVec V i = 1 := rfl

/-- The `k`-th standard basis vector `e_k` in `V → ℝ`. -/
def stdBasisVec {V : Type*} [DecidableEq V] (k : V) : V → ℝ := Pi.single k 1

/-- Definitional unfolding of `stdBasisVec`. -/
theorem stdBasisVec_def {V : Type*} [DecidableEq V] (k : V) :
    stdBasisVec k = Pi.single k (1 : ℝ) := rfl

/-- Entrywise evaluation of `stdBasisVec`. -/
@[simp, grind =] theorem stdBasisVec_apply {V : Type*} [DecidableEq V] (k i : V) :
    stdBasisVec k i = if i = k then 1 else 0 := by simp [stdBasisVec, Pi.single_apply]

/-- Dot product on the right with `stdBasisVec k` extracts the `k`-th coordinate. -/
@[simp] theorem dotProduct_stdBasisVec {V : Type*} [Fintype V] [DecidableEq V] (v : V → ℝ) (k : V) :
    v ⬝ᵥ stdBasisVec k = v k := dotProduct_single_one v k

/-- Dot product on the left with `stdBasisVec k` extracts the `k`-th coordinate. -/
@[simp] theorem stdBasisVec_dotProduct {V : Type*} [Fintype V] [DecidableEq V] (k : V) (v : V → ℝ) :
    stdBasisVec k ⬝ᵥ v = v k := single_one_dotProduct k v

/-- Multiplying a matrix on the right by `stdBasisVec k` extracts its `k`-th column. -/
@[simp] theorem mulVec_stdBasisVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (k i : V) : (M *ᵥ stdBasisVec k) i = M i k := by simp [Matrix.mulVec]

/-- Left-right contraction `stdBasisVec i ⬝ᵥ (M *ᵥ stdBasisVec j)` extracts entry `(i, j)`. -/
theorem dotProduct_stdBasisVec_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (i j : V) : stdBasisVec i ⬝ᵥ (M *ᵥ stdBasisVec j) = M i j := by simp

/-- The `i`-th column `a_i = A * e_i` of the real adjacency matrix of `G`. -/
def adjCol {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) : V → ℝ := (G.adjMatrix ℝ) *ᵥ stdBasisVec i

/-- Definitional unfolding of `adjCol`. -/
theorem adjCol_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) : adjCol G i = (G.adjMatrix ℝ) *ᵥ stdBasisVec i := rfl

/-- Entrywise value of `adjCol`. -/
@[simp, grind =] theorem adjCol_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) : adjCol G i j = if G.Adj j i then 1 else 0 := by simp [adjCol]

/-- Rank-2 symmetric matrix `e_u e_v^T + e_v e_u^T` associated with an unordered pair `e`. -/
def edgeMatrix {V : Type*} [DecidableEq V] (e : Sym2 V) : Matrix V V ℝ :=
  Sym2.lift ⟨fun u v ↦ Matrix.vecMulVec (stdBasisVec u) (stdBasisVec v) +
    Matrix.vecMulVec (stdBasisVec v) (stdBasisVec u), fun _ _ ↦ add_comm _ _⟩ e

/-- Evaluation of `edgeMatrix` on a constructor `s(u, v)`. -/
@[simp, grind =] theorem edgeMatrix_mk {V : Type*} [DecidableEq V] (u v : V) :
    edgeMatrix s(u, v) = Matrix.vecMulVec (stdBasisVec u) (stdBasisVec v) +
      Matrix.vecMulVec (stdBasisVec v) (stdBasisVec u) := rfl

/-- Entrywise evaluation of `edgeMatrix e` when `e` is non-diagonal. -/
theorem edgeMatrix_apply_of_not_isDiag {V : Type*} [DecidableEq V] {e : Sym2 V}
    (he : ¬ e.IsDiag) (i j : V) : edgeMatrix e i j = if s(i, j) = e then 1 else 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp only [edgeMatrix_mk, Matrix.add_apply, Matrix.vecMulVec_apply, stdBasisVec_apply,
      Sym2.eq, Sym2.rel_iff']
    split_ifs <;> grind

/-- `edgeMatrix e` is symmetric for every `e : Sym2 V`. -/
theorem isSymm_edgeMatrix {V : Type*} [DecidableEq V] (e : Sym2 V) : (edgeMatrix e).IsSymm := by
  induction e using Sym2.ind with
  | _ u v =>
    ext i j; simp [edgeMatrix_mk, Matrix.vecMulVec_apply, stdBasisVec_apply, add_comm, mul_comm]

end Vectors

section GraphRemovals

variable {V : Type*}

/-- Remove all edges incident to any vertex in `N` from `G` while keeping the vertex type `V`. -/
def deleteNodes (G : SimpleGraph V) (N : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ N ∧ v ∉ N
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `deleteNodes G N`. -/
@[simp] theorem deleteNodes_adj (G : SimpleGraph V) (N : Finset V) (u v : V) :
    (deleteNodes G N).Adj u v ↔ G.Adj u v ∧ u ∉ N ∧ v ∉ N := Iff.rfl

/-- Decidable adjacency instance for `deleteNodes G N`. -/
instance instDecidableRelDeleteNodes [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) : DecidableRel (deleteNodes G N).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Removing the empty vertex set leaves `G` unchanged. -/
@[simp] theorem deleteNodes_empty (G : SimpleGraph V) : deleteNodes G ∅ = G := by ext u v; simp

/-- Removing a singleton `{w}` agrees with `SimpleGraph.deleteIncidenceSet`. -/
@[simp] theorem deleteNodes_singleton (G : SimpleGraph V) (w : V) :
    deleteNodes G {w} = G.deleteIncidenceSet w := by
  ext u v; simp [SimpleGraph.deleteIncidenceSet_adj]

/-- `deleteNodes G N` deletes all edges incident to vertices in `N`. -/
theorem deleteNodes_eq_deleteEdges (G : SimpleGraph V) (N : Finset V) :
    deleteNodes G N = G.deleteEdges {e : Sym2 V | ∃ w ∈ N, w ∈ e} := by
  ext u v
  simp only [deleteNodes_adj, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, Sym2.mem_iff,
    not_exists, not_and]
  grind

/-- `deleteNodes G N` is a spanning subgraph of `G`. -/
theorem deleteNodes_le (G : SimpleGraph V) (N : Finset V) : deleteNodes G N ≤ G := fun _ _ h ↦ h.1

/-- Removing `insert w F` equals removing `w` after removing `F`. -/
theorem deleteNodes_insert [DecidableEq V] (G : SimpleGraph V) (w : V) (F : Finset V) :
    deleteNodes G (insert w F) = deleteNodes (deleteNodes G F) {w} := by
  ext u v; simp only [deleteNodes_adj, Finset.mem_insert, not_or, Finset.mem_singleton]; tauto

/-- Subgraph `G^{in}` keeping only edges with both endpoints in `N`. -/
def inGraph (G : SimpleGraph V) (N : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ N ∧ v ∈ N
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `inGraph G N`. -/
@[simp] theorem inGraph_adj (G : SimpleGraph V) (N : Finset V) (u v : V) :
    (inGraph G N).Adj u v ↔ G.Adj u v ∧ u ∈ N ∧ v ∈ N := Iff.rfl

/-- Decidable adjacency instance for `inGraph G N`. -/
instance instDecidableRelInGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) : DecidableRel (inGraph G N).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- For a singleton vertex set, `inGraph` is edgeless. -/
@[simp] theorem inGraph_singleton (G : SimpleGraph V) (w : V) : inGraph G {w} = ⊥ := by
  ext u v; simp only [inGraph_adj, Finset.mem_singleton, SimpleGraph.bot_adj, iff_false, not_and]
  rintro h rfl rfl; exact G.loopless.irrefl _ h

/-- Subgraph `G^{out}` keeping only edges with one endpoint in `N` and the other outside `N`. -/
def outGraph (G : SimpleGraph V) (N : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ N ∧ v ∉ N) ∨ (u ∉ N ∧ v ∈ N))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `outGraph G N`. -/
@[simp] theorem outGraph_adj (G : SimpleGraph V) (N : Finset V) (u v : V) :
    (outGraph G N).Adj u v ↔ G.Adj u v ∧ ((u ∈ N ∧ v ∉ N) ∨ (u ∉ N ∧ v ∈ N)) := Iff.rfl

/-- Decidable adjacency instance for `outGraph G N`. -/
instance instDecidableRelOutGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) : DecidableRel (outGraph G N).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

/-- Partition of `G`'s adjacency matrix into `deleteNodes`, `inGraph`, and `outGraph`. -/
theorem adjMatrix_eq_deleteNodes_add_inGraph_add_outGraph [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    G.adjMatrix ℝ =
      (deleteNodes G N).adjMatrix ℝ + (inGraph G N).adjMatrix ℝ + (outGraph G N).adjMatrix ℝ := by
  ext i j
  simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, deleteNodes_adj, inGraph_adj,
    outGraph_adj]
  by_cases hij : G.Adj i j <;> by_cases hi : i ∈ N <;> by_cases hj : j ∈ N <;> simp [hij, hi, hj]

/-- Sum expansion of `(inGraph G N).adjMatrix ℝ` over ordered pairs in `N`. -/
theorem adjMatrix_inGraph_eq_sum_vecMulVec [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    (inGraph G N).adjMatrix ℝ = ∑ v ∈ N, ∑ w ∈ N,
      G.adjMatrix ℝ v w • Matrix.vecMulVec (stdBasisVec v) (stdBasisVec w) := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, inGraph_adj, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, stdBasisVec_apply, smul_eq_mul]
  by_cases hi : i ∈ N <;> by_cases hj : j ∈ N
  · rw [Finset.sum_eq_single i (fun v _ hvi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hvi.symm])
        (fun h ↦ (h hi).elim),
      Finset.sum_eq_single j (fun w _ hwj ↦ by simp [hwj.symm]) (fun h ↦ (h hj).elim)]
    simp [hi, hj]
  · simp only [hi, hj, and_false, ↓reduceIte]
    exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun w hw ↦ by
      simp [show j ≠ w from fun h ↦ hj (h ▸ hw)]).symm
  · simp only [hi, false_and, and_false, ↓reduceIte]
    exact (Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show i ≠ v from fun h ↦ hi (h ▸ hv)]).symm
  · simp only [hi, false_and, and_false, ↓reduceIte]
    exact (Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show i ≠ v from fun h ↦ hi (h ▸ hv)]).symm

/-- Sum expansion of `(outGraph G N).adjMatrix ℝ` over `w ∈ N` and `j ∈ V \ N`. -/
theorem adjMatrix_outGraph_eq_sum_vecMulVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    (outGraph G N).adjMatrix ℝ = ∑ w ∈ N, ∑ j ∈ Finset.univ \ N, G.adjMatrix ℝ w j •
      (Matrix.vecMulVec (stdBasisVec w) (stdBasisVec j) +
        Matrix.vecMulVec (stdBasisVec j) (stdBasisVec w)) := by
  ext x y
  simp only [SimpleGraph.adjMatrix_apply, outGraph_adj, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, stdBasisVec_apply, smul_eq_mul]
  by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
  · simp only [hx, hy, not_true_eq_false, and_false, and_true, or_self, ↓reduceIte]
    exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hjN := (Finset.mem_sdiff.mp hj).2
      simp [show x ≠ j from fun h ↦ hjN (h ▸ hx), show y ≠ j from fun h ↦ hjN (h ▸ hy)]).symm
  · have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
    rw [Finset.sum_eq_single x (fun w hw hwx ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hwx.symm, show y ≠ w from fun h ↦ hy (h ▸ hw)]) (fun h ↦ (h hx).elim),
      Finset.sum_eq_single y (fun j hj hjy ↦ by
          simp [hjy.symm, show x ≠ j from fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hx)])
        (fun h ↦ (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)).elim)]
    simp [hx, hy, hxy]
  · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
    rw [Finset.sum_eq_single y (fun w hw hwy ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hwy.symm, show x ≠ w from fun h ↦ hx (h ▸ hw)]) (fun h ↦ (h hy).elim),
      Finset.sum_eq_single x (fun j hj hjx ↦ by
          simp [hjx.symm, show y ≠ j from fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hy)])
        (fun h ↦ (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)).elim)]
    simp [hx, hy, hxy, G.adj_comm]
  · simp only [hx, hy, not_false_eq_true, and_false, false_and, or_self, ↓reduceIte]
    exact (Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show x ≠ w from fun h ↦ hx (h ▸ hw), show y ≠ w from fun h ↦ hy (h ▸ hw)]).symm

/-- Rank-2 update formula for deleting a single edge `s(i, j)` of `G`. -/
theorem adjMatrix_deleteEdges_singleton [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hij : G.Adj i j)
    [DecidableRel (G.deleteEdges ({s(i, j)} : Set (Sym2 V))).Adj] :
    (G.deleteEdges ({s(i, j)} : Set (Sym2 V))).adjMatrix ℝ =
      G.adjMatrix ℝ - edgeMatrix s(i, j) := by
  ext u v
  have hnd : ¬ (s(i, j) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij.ne
  simp only [Matrix.sub_apply, SimpleGraph.adjMatrix_apply, edgeMatrix_apply_of_not_isDiag hnd u v,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  by_cases h1 : G.Adj u v <;> by_cases h2 : s(u, v) = s(i, j)
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 hij
    · exact h1 hij.symm
  · simp [h1, h2]

/-- Rank-2 update formula for deleting a single vertex `i` of `G`. -/
theorem adjMatrix_deleteNodes_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) : (deleteNodes G {i}).adjMatrix ℝ = G.adjMatrix ℝ -
      (Matrix.vecMulVec (stdBasisVec i) (adjCol G i) +
        Matrix.vecMulVec (adjCol G i) (stdBasisVec i)) := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, deleteNodes_adj,
    Finset.mem_singleton, Matrix.vecMulVec_apply, stdBasisVec_apply, adjCol_apply]
  by_cases hui : u = i <;> by_cases hvi : v = i <;> simp [hui, hvi, G.adj_comm]

/-- Spectral radius monotonicity under edge deletion. -/
theorem adjSpectralRadius_deleteEdges_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (E : Set (Sym2 V)) [DecidableRel (G.deleteEdges E).Adj] :
    (G.deleteEdges E).adjSpectralRadius ≤ G.adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_mono (G.deleteEdges_le E)

/-- Spectral radius monotonicity under node deletion. -/
theorem adjSpectralRadius_deleteNodes_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) :
    (deleteNodes G N).adjSpectralRadius ≤ G.adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_mono (deleteNodes_le G N)

end GraphRemovals

/-! ### 2. Walk Predicates, FPWs, Walk Counting, and Geodesic Distance -/

section WalkPredicates

variable {V : Type*} {G : SimpleGraph V}

/-- `VisitsNode p w` holds when walk `p` passes through vertex `w`. -/
def VisitsNode {i j : V} (p : G.Walk i j) (w : V) : Prop := w ∈ p.support

/-- Definitional characterization of `VisitsNode`. -/
theorem visitsNode_def {i j : V} (p : G.Walk i j) (w : V) :
    VisitsNode p w ↔ w ∈ p.support := Iff.rfl

/-- Simp/grind characterization of `VisitsNode`. -/
@[simp, grind =] theorem visitsNode_iff {i j : V} (p : G.Walk i j) (w : V) :
    VisitsNode p w ↔ w ∈ p.support := Iff.rfl

/-- Decidability of `VisitsNode`. -/
instance instDecidableVisitsNode [DecidableEq V] {i j : V} (p : G.Walk i j) (w : V) :
    Decidable (VisitsNode p w) := inferInstanceAs (Decidable (w ∈ p.support))

/-- `VisitsEdge p e` holds when walk `p` traverses edge `e`. -/
def VisitsEdge {i j : V} (p : G.Walk i j) (e : Sym2 V) : Prop := e ∈ p.edges

/-- Definitional characterization of `VisitsEdge`. -/
theorem visitsEdge_def {i j : V} (p : G.Walk i j) (e : Sym2 V) :
    VisitsEdge p e ↔ e ∈ p.edges := Iff.rfl

/-- Simp/grind characterization of `VisitsEdge`. -/
@[simp, grind =] theorem visitsEdge_iff {i j : V} (p : G.Walk i j) (e : Sym2 V) :
    VisitsEdge p e ↔ e ∈ p.edges := Iff.rfl

/-- Decidability of `VisitsEdge`. -/
instance instDecidableVisitsEdge [DecidableEq V] {i j : V} (p : G.Walk i j) (e : Sym2 V) :
    Decidable (VisitsEdge p e) := inferInstanceAs (Decidable (e ∈ p.edges))

/-- A first-passage walk (FPW) from `i` to `w` does not visit `w` prior to its final step. -/
def IsFirstPassageWalk {i w : V} (p : G.Walk i w) : Prop := w ∉ p.support.dropLast

/-- Definitional characterization of `IsFirstPassageWalk`. -/
theorem isFirstPassageWalk_def {i w : V} (p : G.Walk i w) :
    IsFirstPassageWalk p ↔ w ∉ p.support.dropLast := Iff.rfl

/-- Simp/grind characterization of `IsFirstPassageWalk`. -/
@[simp, grind =] theorem isFirstPassageWalk_iff {i w : V} (p : G.Walk i w) :
    IsFirstPassageWalk p ↔ w ∉ p.support.dropLast := Iff.rfl

/-- Decidability of `IsFirstPassageWalk`. -/
instance instDecidableIsFirstPassageWalk [DecidableEq V] {i w : V} (p : G.Walk i w) :
    Decidable (IsFirstPassageWalk p) := inferInstanceAs (Decidable (w ∉ p.support.dropLast))

/-- The only closed first-passage walks are trivial walks of length zero. -/
theorem isFirstPassageWalk_closed_iff_length_eq_zero {w : V} (p : G.Walk w w) :
    IsFirstPassageWalk p ↔ p.length = 0 := by
  cases p with
  | nil => simp [IsFirstPassageWalk]
  | cons _ q =>
    simp only [IsFirstPassageWalk, Walk.support_cons, Walk.length_cons, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, iff_false, not_not]
    rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]; exact List.mem_cons_self

/-- `F`-avoiding FPW predicate: visits neither `w` nor `F` prior to its final step. -/
def IsAvoidingFPW (F : Finset V) {i w : V} (p : G.Walk i w) : Prop :=
  IsFirstPassageWalk p ∧ ∀ u ∈ p.support.dropLast, u ∉ F

/-- Definitional characterization of `IsAvoidingFPW`. -/
theorem isAvoidingFPW_def (F : Finset V) {i w : V} (p : G.Walk i w) :
    IsAvoidingFPW F p ↔ IsFirstPassageWalk p ∧ ∀ u ∈ p.support.dropLast, u ∉ F := Iff.rfl

/-- Simp/grind characterization of `IsAvoidingFPW`. -/
@[simp, grind =] theorem isAvoidingFPW_iff (F : Finset V) {i w : V} (p : G.Walk i w) :
    IsAvoidingFPW F p ↔ IsFirstPassageWalk p ∧ ∀ u ∈ p.support.dropLast, u ∉ F := Iff.rfl

/-- Decidability of `IsAvoidingFPW`. -/
instance instDecidableIsAvoidingFPW [DecidableEq V] (F : Finset V) {i w : V} (p : G.Walk i w) :
    Decidable (IsAvoidingFPW F p) :=
  inferInstanceAs (Decidable (_ ∧ ∀ u ∈ p.support.dropLast, u ∉ F))

end WalkPredicates

section WalkCountingAndDistance

/-- Fintype instance for length-`r` walks satisfying a decidable predicate `P`. -/
instance instFintypeWalkLengthAnd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (r : ℕ)
    (P : G.Walk i j → Prop) [DecidablePred P] :
    Fintype {p : G.Walk i j // p.length = r ∧ P p} :=
  Fintype.ofEquiv {q : {p : G.Walk i j // p.length = r} // P q.1}
    { toFun := fun ⟨⟨p, hp⟩, hP⟩ ↦ ⟨p, hp, hP⟩, invFun := fun ⟨p, hp, hP⟩ ↦ ⟨⟨p, hp⟩, hP⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Entry `(i, j)` of `(G.adjMatrix ℝ) ^ r` equals the count of length-`r` walks `i → j`. -/
theorem adjMatrix_pow_apply_eq_card_walks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (i j : V) :
    ((G.adjMatrix ℝ) ^ r) i j = (Fintype.card {p : G.Walk i j // p.length = r} : ℝ) := by
  rw [G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) r i j]; rfl

/-- Entries of `(G.adjMatrix ℝ) ^ r` vanish below the geodesic distance `G.dist i j`. -/
theorem adjMatrix_pow_eq_zero_of_lt_dist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {i j : V} {r : ℕ}
    (hr : r < G.dist i j) : ((G.adjMatrix ℝ) ^ r) i j = 0 := by
  rw [adjMatrix_pow_apply_eq_card_walks, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
  refine ⟨fun p ↦ ?_⟩
  have hed : (G.dist i j : ℕ∞) = G.edist i j := (hG i j).coe_dist_eq_edist
  have hle : G.edist i j ≤ p.1.length := p.1.edist_le
  rw [← hed, p.2] at hle; exact absurd (Nat.cast_lt.mpr hr) hle.not_gt

/-- At `r = G.dist i j`, the `(i, j)`-entry of `(G.adjMatrix ℝ) ^ r` is strictly positive. -/
theorem adjMatrix_pow_dist_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    0 < ((G.adjMatrix ℝ) ^ (G.dist i j)) i j := by
  rw [adjMatrix_pow_apply_eq_card_walks, Nat.cast_pos]
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i j; exact Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩

/-- Geodesic distance `G.dist i j` is the least `r` for which `((G.adjMatrix ℝ) ^ r) i j > 0`. -/
theorem isLeast_dist_adjMatrix_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    IsLeast {r : ℕ | 0 < ((G.adjMatrix ℝ) ^ r) i j} (G.dist i j) := by
  refine ⟨adjMatrix_pow_dist_pos hG i j, fun r hr ↦ ?_⟩
  by_contra! hlt; have hz := adjMatrix_pow_eq_zero_of_lt_dist hG hlt
  change 0 < ((G.adjMatrix ℝ) ^ r) i j at hr; linarith

end WalkCountingAndDistance

section LossVectors

private lemma mem_edges_of_mem_support_of_not_nil {V : Type*} {G : SimpleGraph V} {i j z : V}
    (p : G.Walk i j) (hp : ¬ p.Nil) (hz : z ∈ p.support) : ∃ e ∈ p.edges, z ∈ e := by
  induction p with
  | nil => exact (hp .nil).elim
  | @cons a b _ _ q ih =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hz
      exact ⟨s(a, b), by simp, by rcases hz with rfl | rfl <;> simp⟩
    | cons _ _ =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hza | hz
      · subst hza; exact ⟨s(z, b), by simp, by simp⟩
      · obtain ⟨e, he, hze⟩ := ih Walk.not_nil_cons (by simpa using hz)
        exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of length-`r` walks from each vertex `i` that visit at least one edge in `E`. -/
def cVecEdges (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) (r : ℕ) : V → ℝ :=
  if r = 0 then 0 else fun i ↦
    ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ)

/-- Definitional unfolding of `cVecEdges`. -/
theorem cVecEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) (r : ℕ) :
    cVecEdges G E r = if r = 0 then 0 else fun i ↦
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ) := rfl

/-- At `r = 0`, `cVecEdges` is identically zero. -/
@[simp] theorem cVecEdges_zero (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) :
    cVecEdges G E 0 = 0 := by simp [cVecEdges]

/-- Entrywise formula for `cVecEdges` when `r > 0`. -/
theorem cVecEdges_apply_of_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) {r : ℕ} (hr : 0 < r) (i : V) : cVecEdges G E r i =
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ) := by
  simp [cVecEdges, hr.ne']

/-- Nonnegativity of `cVecEdges`. -/
theorem cVecEdges_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (r : ℕ) (i : V) : 0 ≤ cVecEdges G E r i := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [cVecEdges_apply_of_pos G E (Nat.pos_of_ne_zero hr)]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Number of length-`r` walks from each vertex `i` that visit at least one vertex in `N`. -/
def cVecNodes (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) (r : ℕ) : V → ℝ :=
  if r = 0 then 0 else fun i ↦
    ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ)

/-- Definitional unfolding of `cVecNodes`. -/
theorem cVecNodes_def (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) (r : ℕ) :
    cVecNodes G N r = if r = 0 then 0 else fun i ↦
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ) := rfl

/-- At `r = 0`, `cVecNodes` is identically zero. -/
@[simp] theorem cVecNodes_zero (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    cVecNodes G N 0 = 0 := by simp [cVecNodes]

/-- Entrywise formula for `cVecNodes` when `r > 0`. -/
theorem cVecNodes_apply_of_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) {r : ℕ} (hr : 0 < r) (i : V) : cVecNodes G N r i =
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ) := by
  simp [cVecNodes, hr.ne']

/-- Nonnegativity of `cVecNodes`. -/
theorem cVecNodes_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (r : ℕ) (i : V) : 0 ≤ cVecNodes G N r i := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [cVecNodes_apply_of_pos G N (Nat.pos_of_ne_zero hr)]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private def walkTransferEquiv {G H : SimpleGraph V} (hHG : H ≤ G) (i j : V) (r : ℕ) :
    {p : G.Walk i j // p.length = r ∧ ∀ e ∈ p.edges, e ∈ H.edgeSet} ≃
      {q : H.Walk i j // q.length = r} where
  toFun p := ⟨p.1.transfer H p.2.2, by simpa using p.2.1⟩
  invFun q := ⟨q.1.mapLe hHG, by simpa using q.2, fun e he ↦ by
    simp only [Walk.edges_mapLe_eq_edges] at he; exact q.1.edges_subset_edgeSet he⟩
  left_inv _ := Subtype.ext (Walk.edges_injective (by simp))
  right_inv _ := Subtype.ext (Walk.edges_injective (by simp))

private lemma card_walkLength_and_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) (r : ℕ) (P : G.Walk i j → Prop) [DecidablePred P] :
    Fintype.card {p : G.Walk i j // p.length = r ∧ P p} =
      ((G.finsetWalkLength r i j).filter P).card :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
    simp [SimpleGraph.mem_finsetWalkLength_iff])).trans (Fintype.card_coe _)

private lemma card_walkLength_sub_of_equiv {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (i j : V) (r : ℕ) (P : G.Walk i j → Prop) [DecidablePred P]
    (heq : {p : G.Walk i j // p.length = r ∧ ¬ P p} ≃ {q : H.Walk i j // q.length = r}) :
    (Fintype.card {p : G.Walk i j // p.length = r ∧ P p} : ℝ) =
      ((G.adjMatrix ℝ ^ r) i j - (H.adjMatrix ℝ ^ r) i j) := by
  have hall : Fintype.card {p : G.Walk i j // p.length = r} = (G.finsetWalkLength r i j).card :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
      (G.mem_finsetWalkLength_iff).symm)).trans (Fintype.card_coe _)
  have hnat : Fintype.card {p : G.Walk i j // p.length = r ∧ P p} +
      Fintype.card {q : H.Walk i j // q.length = r} =
      Fintype.card {p : G.Walk i j // p.length = r} := by
    rw [← Fintype.card_congr heq, card_walkLength_and_eq_filter, card_walkLength_and_eq_filter,
      hall]
    exact Finset.card_filter_add_card_filter_not P
  have hreal : (Fintype.card {p : G.Walk i j // p.length = r ∧ P p} : ℝ) +
      (Fintype.card {q : H.Walk i j // q.length = r} : ℝ) =
      (Fintype.card {p : G.Walk i j // p.length = r} : ℝ) := by exact_mod_cast hnat
  rw [adjMatrix_pow_apply_eq_card_walks, adjMatrix_pow_apply_eq_card_walks]; linarith

private lemma card_walkLength_edges_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    (i j : V) (r : ℕ) :
    (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ) =
      ((G.adjMatrix ℝ ^ r) i j - ((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ r) i j) := by
  refine card_walkLength_sub_of_equiv i j r _ <| Equiv.trans (Equiv.subtypeEquivRight fun p ↦
    and_congr_right fun _ ↦ ?_) (walkTransferEquiv (G.deleteEdges_le _) i j r)
  simp only [not_exists, not_and, visitsEdge_iff, SimpleGraph.edgeSet_deleteEdges,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h e he ↦ ⟨p.edges_subset_edgeSet he, fun heE ↦ h e heE he⟩,
    fun h e heE hep ↦ (h e hep).2 heE⟩

/-- Targeted walk-loss formula for edge removals with an arbitrary target weight vector `v`. -/
theorem cVecEdges_mulVec_eq_sub_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    (r : ℕ) (v : V → ℝ) (i : V) :
    (if r = 0 then (0 : ℝ) else
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ) *
        v j) =
      ((G.adjMatrix ℝ ^ r - (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ r) *ᵥ v) i := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    simp_rw [card_walkLength_edges_sub G E _ _ r]

/-- Walk-loss count vector `cVecEdges G E r` equals `(A^r - A_E^r) *ᵥ onesVec V`. -/
theorem cVecEdges_eq_sub_pow_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj] (r : ℕ) :
    cVecEdges G E r =
      (G.adjMatrix ℝ ^ r - (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ r) *ᵥ onesVec V := by
  ext i; have h := cVecEdges_mulVec_eq_sub_pow G E r (onesVec V) i
  by_cases hr : r = 0 <;> [ (subst hr; simp [cVecEdges_def]); simpa [cVecEdges_def, hr] using h ]

/-- Entrywise upper bound `cVecEdges G E r i ≤ ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i`. -/
theorem cVecEdges_le_pow_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (r : ℕ) (i : V) :
    cVecEdges G E r i ≤ ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
  classical
  rw [cVecEdges_eq_sub_pow_ones G E r, Matrix.sub_mulVec, Pi.sub_apply]
  have hnn : 0 ≤ (((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
  linarith

private lemma card_walkLength_nodes_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (i j : V) {r : ℕ} (hr : 0 < r) :
    (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ) =
      ((G.adjMatrix ℝ ^ r) i j - ((deleteNodes G N).adjMatrix ℝ ^ r) i j) := by
  refine card_walkLength_sub_of_equiv i j r _ <| Equiv.trans (Equiv.subtypeEquivRight fun p ↦ ?_)
    (walkTransferEquiv (deleteNodes_le G N) i j r)
  refine ⟨fun ⟨hlen, hno⟩ ↦ ⟨hlen, fun e he ↦ ?_⟩, fun ⟨hlen, hedge⟩ ↦ ⟨hlen, ?_⟩⟩
  · induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, deleteNodes_adj]
      exact ⟨p.adj_of_mem_edges he,
        fun huN ↦ hno ⟨u, huN, p.fst_mem_support_of_mem_edges he⟩,
        fun hvN ↦ hno ⟨v, hvN, p.snd_mem_support_of_mem_edges he⟩⟩
  · intro ⟨w, hwN, hw⟩
    obtain ⟨e, he, hwe⟩ :=
      mem_edges_of_mem_support_of_not_nil p (Walk.not_nil_iff_lt_length.mpr (hlen ▸ hr)) hw
    have heH := hedge e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, deleteNodes_adj] at heH
      rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> [exact heH.2.1 hwN; exact heH.2.2 hwN]

/-- Targeted walk-loss formula for node removals with an arbitrary target weight vector `v`. -/
theorem cVecNodes_mulVec_eq_sub_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (r : ℕ) (v : V → ℝ) (i : V) :
    (if r = 0 then (0 : ℝ) else
      ∑ j : V, (Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ) *
        v j) =
      ((G.adjMatrix ℝ ^ r - (deleteNodes G N).adjMatrix ℝ ^ r) *ᵥ v) i := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    simp_rw [card_walkLength_nodes_sub G N _ _ (Nat.pos_of_ne_zero hr)]

/-- Walk-loss count vector `cVecNodes G N r` equals `(A^r - A_N^r) *ᵥ onesVec V`. -/
theorem cVecNodes_eq_sub_pow_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (r : ℕ) : cVecNodes G N r =
      (G.adjMatrix ℝ ^ r - (deleteNodes G N).adjMatrix ℝ ^ r) *ᵥ onesVec V := by
  ext i; have h := cVecNodes_mulVec_eq_sub_pow G N r (onesVec V) i
  by_cases hr : r = 0 <;> [ (subst hr; simp [cVecNodes_def]); simpa [cVecNodes_def, hr] using h ]

/-- Entrywise upper bound `cVecNodes G N r i ≤ ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i`. -/
theorem cVecNodes_le_pow_ones (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (r : ℕ) (i : V) : cVecNodes G N r i ≤ ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
  rw [cVecNodes_eq_sub_pow_ones G N r, Matrix.sub_mulVec, Pi.sub_apply]
  have hnn : 0 ≤ (((deleteNodes G N).adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
  linarith

end LossVectors

/-! ### 3. Counting Walks Through a Set of Edges -/

section EdgeWalkCounting

variable {V : Type*} [DecidableEq V]

/-- Deleting an edge subset `E ⊆ G.edgeSet` subtracts `∑ e ∈ E, edgeMatrix e` from `A`. -/
theorem adjMatrix_deleteEdges_eq_sub_sum_edgeMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj] :
    (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ = G.adjMatrix ℝ - ∑ e ∈ E, edgeMatrix e := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  have hsum : (∑ e ∈ E, edgeMatrix e i j) = if s(i, j) ∈ E then (1 : ℝ) else 0 := by
    rw [Finset.sum_congr rfl fun e he ↦
      edgeMatrix_apply_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (hE he)) i j]
    by_cases hs : s(i, j) ∈ E
    · rw [Finset.sum_eq_single s(i, j) (fun e _ hne ↦ by simp [hne.symm]) (fun h ↦ (h hs).elim)]
      simp [hs]
    · simp only [hs, ↓reduceIte]
      exact Finset.sum_eq_zero fun e he ↦ by simp [show s(i, j) ≠ e from fun h ↦ hs (h ▸ he)]
  rw [hsum]
  by_cases hadj : G.Adj i j
  · by_cases hs : s(i, j) ∈ E <;> simp [hadj, hs]
  · simp [hadj, show s(i, j) ∉ E from fun hmem ↦ hadj (hE hmem)]

variable [Fintype V]

/-- Noncommutative telescoping identity `A^r - B^r = ∑_{k=0}^{r-1} B^k (A - B) A^{r-k-1}`. -/
theorem pow_sub_pow_eq_sum (A B : Matrix V V ℝ) (r : ℕ) :
    A ^ r - B ^ r = ∑ k ∈ Finset.range r, B ^ k * (A - B) * A ^ (r - k - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, Matrix.one_mul]
    have hshift : (∑ x ∈ Finset.range r, B ^ (x + 1) * (A - B) * A ^ (r - x - 1)) =
        B * ∑ k ∈ Finset.range r, B ^ k * (A - B) * A ^ (r - k - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
    change A ^ (r + 1) - B ^ (r + 1) =
      (∑ x ∈ Finset.range r, B ^ (x + 1) * (A - B) * A ^ (r - x - 1)) + (A - B) * A ^ r
    rw [hshift, ← ih, Matrix.mul_sub, Matrix.sub_mul, pow_succ' A r, pow_succ' B r]; abel

/-- Single-edge walk-loss decomposition via powers of the edge-deleted adjacency matrix. -/
theorem cVecEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges ({s(u, v)} : Set (Sym2 V))).Adj] (r : ℕ) :
    cVecEdges G {s(u, v)} r = (∑ k ∈ Finset.range r,
      ((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ) ^ k *
        edgeMatrix s(u, v) * (G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ onesVec V := by
  have hmat : (G.deleteEdges (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V))).adjMatrix ℝ =
      (G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [cVecEdges_eq_sub_pow_ones G {s(u, v)} r, hmat, pow_sub_pow_eq_sum,
    adjMatrix_deleteEdges_singleton G huv, sub_sub_cancel]

private lemma mul_vecMulVec_mul_mulVec_apply (M N : Matrix V V ℝ) (u v : V) (x : V → ℝ) (i : V) :
    ((M * Matrix.vecMulVec (stdBasisVec u) (stdBasisVec v) * N) *ᵥ x) i = M i u * (N *ᵥ x) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply, stdBasisVec_apply]
  have hsum : ∀ j : V, (∑ y : V, M i y * ((if y = u then 1 else 0) * (if j = v then 1 else 0))) =
      if j = v then M i u else 0 := fun j ↦ by
    rw [Finset.sum_eq_single u (fun y _ hyu ↦ by simp [hyu]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hsum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single v
    (fun j _ hjv ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hjv])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise distance-shifted formula for single-edge walk loss. -/
theorem cVecEdges_singleton_apply_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges ({s(u, v)} : Set (Sym2 V))).Adj] (r : ℕ) (i : V) :
    cVecEdges G {s(u, v)} r i =
      ∑ k ∈ Finset.Ico (G.dist i u) r,
        (((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ) ^ k) i u *
          (((G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ onesVec V) v +
      ∑ k ∈ Finset.Ico (G.dist i v) r,
        (((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ) ^ k) i v *
          (((G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ onesVec V) u := by
  let Ae := (G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ; let A := G.adjMatrix ℝ
  rw [cVecEdges_singleton G huv r, Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ k : ℕ, ((Ae ^ k * edgeMatrix s(u, v) * A ^ (r - k - 1)) *ᵥ onesVec V) i =
      (Ae ^ k) i u * (A ^ (r - k - 1) *ᵥ onesVec V) v +
        (Ae ^ k) i v * (A ^ (r - k - 1) *ᵥ onesVec V) u := fun k ↦ by
    rw [edgeMatrix_mk, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, Pi.add_apply,
      mul_vecMulVec_mul_mulVec_apply, mul_vecMulVec_mul_mulVec_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib]
  have hsplit : ∀ x y : V,
      (∑ k ∈ Finset.range r, (Ae ^ k) i x * (A ^ (r - k - 1) *ᵥ onesVec V) y) =
        ∑ k ∈ Finset.Ico (G.dist i x) r, (Ae ^ k) i x * (A ^ (r - k - 1) *ᵥ onesVec V) y :=
    fun x y ↦ (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      fun k hk hnot ↦ by
        simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico, not_and] at hnot
        have hle : (Ae ^ k) i x ≤ (A ^ k) i x := by
          rw [adjMatrix_pow_apply_eq_card_walks, adjMatrix_pow_apply_eq_card_walks]; norm_cast
          exact Fintype.card_le_of_injective
            (fun q ↦ ⟨q.1.mapLe (G.deleteEdges_le _), by simp [q.2]⟩)
            fun a b hab ↦ Subtype.ext <|
              Walk.edges_injective (by simpa using congrArg (·.1.edges) hab)
        have hnn : 0 ≤ (Ae ^ k) i x := by
          rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
        have hz := adjMatrix_pow_eq_zero_of_lt_dist hG (show k < G.dist i x by omega)
        rw [le_antisymm (hle.trans (le_of_eq hz)) hnn, zero_mul]).symm
  rw [hsplit u v, hsplit v u]

/-- Dot-product form of the entrywise single-edge walk-loss formula. -/
theorem cVecEdges_singleton_apply_dotProduct (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges ({s(u, v)} : Set (Sym2 V))).Adj] (r : ℕ) (i : V) :
    cVecEdges G {s(u, v)} r i = stdBasisVec i ⬝ᵥ
      ((∑ k ∈ Finset.Ico (G.dist i u) r,
          ((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ) ^ k *
            Matrix.vecMulVec (stdBasisVec u) (stdBasisVec v) * (G.adjMatrix ℝ) ^ (r - k - 1) +
        ∑ k ∈ Finset.Ico (G.dist i v) r,
          ((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).adjMatrix ℝ) ^ k *
            Matrix.vecMulVec (stdBasisVec v) (stdBasisVec u) * (G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ
        onesVec V) := by
  rw [cVecEdges_singleton_apply_dist G hG huv r i, stdBasisVec_dotProduct]
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [mul_vecMulVec_mul_mulVec_apply]

/-- When `r ≤ min (G.dist i u) (G.dist i v)`, no length-`r` walk from `i` visits `s(u, v)`. -/
theorem cVecEdges_singleton_apply_eq_zero_of_le_min_dist (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} (huv : G.Adj u v)
    {r : ℕ} {i : V} (hr : r ≤ min (G.dist i u) (G.dist i v)) :
    cVecEdges G {s(u, v)} r i = 0 := by
  classical
  rw [cVecEdges_singleton_apply_dist G hG huv r i,
    Finset.Ico_eq_empty_of_le (le_trans hr (min_le_left _ _)),
    Finset.Ico_eq_empty_of_le (le_trans hr (min_le_right _ _))]
  simp

/-- Multi-edge walk-loss expansion over `e ∈ E` using powers of the `E`-deleted adjacency matrix. -/
theorem cVecEdges_eq_sum_edgeMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj] (r : ℕ) :
    cVecEdges G E r = ∑ e ∈ E, ((∑ k ∈ Finset.range r,
      ((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ) ^ k * edgeMatrix e *
        (G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ onesVec V) := by
  rw [cVecEdges_eq_sub_pow_ones G E r, pow_sub_pow_eq_sum,
    adjMatrix_deleteEdges_eq_sub_sum_edgeMatrix G E hE, sub_sub_cancel]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]; rw [Finset.sum_comm]

/-- Subadditivity bound `cVecEdges G E r i ≤ ∑ e ∈ E, cVecEdges G {e} r i`. -/
theorem cVecEdges_le_sum_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (r : ℕ) (i : V) :
    cVecEdges G E r i ≤ ∑ e ∈ E, cVecEdges G {e} r i := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp_rw [cVecEdges_apply_of_pos G _ (Nat.pos_of_ne_zero hr)]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_; norm_cast
    have hsub : (G.finsetWalkLength r i j).filter (fun p ↦ ∃ e ∈ E, VisitsEdge p e) ⊆
        E.biUnion (fun e ↦ (G.finsetWalkLength r i j).filter (fun p ↦ VisitsEdge p e)) := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hmem, e, he, hve⟩ := hp; exact ⟨e, he, hmem, hve⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [card_walkLength_and_eq_filter]
    refine hcard.trans_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [← card_walkLength_and_eq_filter]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

/-- At `r = 1`, `cVecEdges G E 1` equals `∑ e ∈ E, cVecEdges G {e} 1` when `E ⊆ G.edgeSet`. -/
theorem cVecEdges_one_eq_sum_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    cVecEdges G E 1 = ∑ e ∈ E, cVecEdges G {e} 1 := by
  classical
  rw [cVecEdges_eq_sum_edgeMatrix G E hE 1]; refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v => rw [cVecEdges_singleton G (hE he) 1]; simp

/-- Difference-of-sums form of `cVecEdges G E r`. -/
theorem cVecEdges_eq_sum_sub_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj] (r : ℕ) :
    cVecEdges G E r =
      (∑ k ∈ Finset.range r,
        ((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ) ^ k * (G.adjMatrix ℝ) ^ (r - k)) *ᵥ
        onesVec V -
      (∑ k ∈ Finset.range r, ((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ) ^ (k + 1) *
        (G.adjMatrix ℝ) ^ (r - k - 1)) *ᵥ onesVec V := by
  rw [cVecEdges_eq_sub_pow_ones G E r, pow_sub_pow_eq_sum, ← Matrix.sub_mulVec]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrk : r - k - 1 + 1 = r - k := by have := Finset.mem_range.mp hk; omega
  let Ae := (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ; let A := G.adjMatrix ℝ
  change Ae ^ k * (A - Ae) * A ^ (r - k - 1) = Ae ^ k * A ^ (r - k) - Ae ^ (k + 1) * A ^ (r - k - 1)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (Ae ^ k), ← pow_succ', hrk, ← pow_succ Ae k]

end EdgeWalkCounting

/-! ### 4. Counting Walks Through a Set of Nodes -/

section NodeWalkCounting

/-- When `inGraph G N = ⊥`, `(outGraph G N).adjMatrix ℝ` equals `A - A_N`. -/
theorem outGraph_adjMatrix_of_inGraph_eq_bot {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {N : Finset V} (hbot : inGraph G N = ⊥) :
    (outGraph G N).adjMatrix ℝ = G.adjMatrix ℝ - (deleteNodes G N).adjMatrix ℝ := by
  have hin : (inGraph G N).adjMatrix ℝ = 0 := by ext i j; simp [SimpleGraph.adjMatrix_apply, hbot]
  rw [adjMatrix_eq_deleteNodes_add_inGraph_add_outGraph G N, hin, add_zero]; abel

private lemma walk_subtype_heq {V : Type*} {G : SimpleGraph V} {i : V} (k : ℕ) {u₁ u₂ : V}
    (hu : u₁ = u₂) (q₁ : G.Walk i u₁) (h₁ : q₁.length = k)
    (q₂ : G.Walk i u₂) (h₂ : q₂.length = k) (he : q₁.edges = q₂.edges) :
    HEq (⟨q₁, h₁⟩ : {q : G.Walk i u₁ // q.length = k})
        (⟨q₂, h₂⟩ : {q : G.Walk i u₂ // q.length = k}) := by
  subst hu; exact heq_of_eq (Subtype.ext (Walk.edges_injective he))

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma deleteNodes_adjMatrix_mulVec_stdBasisVec_of_mem (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) {w : V} (hw : w ∈ N) (k : ℕ) :
    ((deleteNodes G N).adjMatrix ℝ ^ (k + 1)) *ᵥ stdBasisVec w = 0 := by
  have h1 : (deleteNodes G N).adjMatrix ℝ *ᵥ stdBasisVec w = 0 := by ext i; simp [hw]
  rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

private lemma deleteNodes_adjMatrix_pow_apply_eq_zero_of_mem (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) {i j : V} (hi : i ∉ N) (hj : j ∈ N) (k : ℕ) :
    ((deleteNodes G N).adjMatrix ℝ ^ k) i j = 0 := by
  cases k with
  | zero => simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
  | succ k => simpa using congrFun (deleteNodes_adjMatrix_mulVec_stdBasisVec_of_mem G N hj k) i

private lemma deleteNodes_adjMatrix_pow_mul_inGraph_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : Finset V) (k : ℕ) :
    (deleteNodes G N).adjMatrix ℝ ^ (k + 1) * (inGraph G N).adjMatrix ℝ = 0 := by
  have h1 : (deleteNodes G N).adjMatrix ℝ * (inGraph G N).adjMatrix ℝ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, deleteNodes_adj, inGraph_adj,
      Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x ∈ N <;> simp [hx]
  rw [pow_succ, Matrix.mul_assoc, h1, Matrix.mul_zero]

/-- Single-node walk-loss decomposition via powers of the node-deleted adjacency matrix. -/
theorem cVecNodes_singleton_eq (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    {r : ℕ} (hr : 0 < r) :
    cVecNodes G {w} r = (((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) w) • stdBasisVec w +
      ∑ k ∈ Finset.range r, (((G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) w) •
        (((deleteNodes G {w}).adjMatrix ℝ ^ k * G.adjMatrix ℝ) *ᵥ stdBasisVec w) := by
  let A := G.adjMatrix ℝ; let Aw := (deleteNodes G {w}).adjMatrix ℝ
  let P : Matrix V V ℝ := Matrix.vecMulVec (stdBasisVec w) (stdBasisVec w)
  have hPA : Matrix.vecMulVec (stdBasisVec w) (adjCol G w) = P * A := by
    ext i j; dsimp only [A]
    simp only [P, Matrix.vecMulVec_apply, adjCol_apply, Matrix.mul_apply, stdBasisVec_apply,
      SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_eq_single w (fun x _ hxw ↦ by simp [hxw]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [G.adj_comm]
  have hAP : Matrix.vecMulVec (adjCol G w) (stdBasisVec w) = A * P := by
    ext i j; dsimp only [A]
    simp only [P, Matrix.vecMulVec_apply, adjCol_apply, Matrix.mul_apply, stdBasisVec_apply,
      SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_eq_single w (fun x _ hxw ↦ by simp [hxw]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hdiff : A - Aw = P * A + A * P := by
    change G.adjMatrix ℝ - (deleteNodes G {w}).adjMatrix ℝ = P * A + A * P
    rw [adjMatrix_deleteNodes_singleton G w, sub_sub_cancel, hPA, hAP]
  rw [cVecNodes_eq_sub_pow_ones G {w} r, pow_sub_pow_eq_sum, hdiff]
  have hsum : (∑ k ∈ Finset.range r, Aw ^ k * (P * A + A * P) * A ^ (r - k - 1)) *ᵥ onesVec V =
      (∑ k ∈ Finset.range r, (Aw ^ k * P * A ^ (r - k)) *ᵥ onesVec V) +
        ∑ k ∈ Finset.range r, (Aw ^ k * A * P * A ^ (r - k - 1)) *ᵥ onesVec V := by
    rw [Matrix.sum_mulVec, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrk : r - k - 1 + 1 = r - k := by have := Finset.mem_range.mp hk; omega
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]; congr 1
    · congr 1; simp only [Matrix.mul_assoc, ← pow_succ', hrk]
    · congr 1; simp only [Matrix.mul_assoc]
  rw [hsum]; congr 1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; dsimp only [P]
        rw [Matrix.vecMulVec_mulVec, Matrix.mulVec_smul,
          deleteNodes_adjMatrix_mulVec_stdBasisVec_of_mem G {w} (Finset.mem_singleton_self w) k,
          smul_zero], zero_add, pow_zero, Matrix.one_mul, Nat.sub_zero]; ext i
    rw [show P * A ^ (m + 1) = (1 : Matrix V V ℝ) * Matrix.vecMulVec (stdBasisVec w) (stdBasisVec w)
        * A ^ (m + 1) by rw [Matrix.one_mul],
      mul_vecMulVec_mul_mulVec_apply, Matrix.one_apply, mul_comm]
    simp [stdBasisVec_apply, eq_comm]; rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i
    rw [show Aw ^ k * A * P * A ^ (r - k - 1) = (Aw ^ k * A) *
        Matrix.vecMulVec (stdBasisVec w) (stdBasisVec w) * A ^ (r - k - 1) from rfl,
      mul_vecMulVec_mul_mulVec_apply, Pi.smul_apply, smul_eq_mul, mulVec_stdBasisVec, mul_comm]

/-- Number of `F`-avoiding first-passage walks of length `k` from each vertex `i` to `w`. -/
def avoidingFpwVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (w : V) (k : ℕ) : V → ℝ :=
  fun i ↦ (Fintype.card {p : G.Walk i w // p.length = k ∧ IsAvoidingFPW F p} : ℝ)

/-- Definitional unfolding of `avoidingFpwVec`. -/
theorem avoidingFpwVec_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (w : V) (k : ℕ) : avoidingFpwVec G F w k =
      fun i ↦ (Fintype.card {p : G.Walk i w // p.length = k ∧ IsAvoidingFPW F p} : ℝ) := rfl

/-- Nonnegativity of `avoidingFpwVec`. -/
theorem avoidingFpwVec_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (w : V) (k : ℕ) (i : V) : 0 ≤ avoidingFpwVec G F w k i := Nat.cast_nonneg _

/-- At length `k = 0`, `avoidingFpwVec G F w 0 = stdBasisVec w`. -/
@[simp] theorem avoidingFpwVec_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (w : V) : avoidingFpwVec G F w 0 = stdBasisVec w := by
  ext i; rw [avoidingFpwVec_def, stdBasisVec_apply]
  by_cases hiw : i = w
  · subst hiw; simp only [↓reduceIte, Nat.cast_eq_one, Fintype.card_eq_one_iff]
    exact ⟨⟨Walk.nil, rfl, by simp⟩, fun ⟨p, hp, _⟩ ↦ by
      cases p with | nil => rfl | cons _ _ => simp at hp⟩
  · simp only [hiw, ↓reduceIte, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun p ↦ hiw (Walk.eq_of_length_eq_zero p.2.1)⟩

/-- `avoidingFpwVec` vanishes at any starting vertex `i ∈ F` when `w ∉ F`. -/
theorem avoidingFpwVec_apply_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset V} {w : V} (hw : w ∉ F) {i : V} (hi : i ∈ F) (k : ℕ) :
    avoidingFpwVec G F w k i = 0 := by
  rw [avoidingFpwVec_def, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨p, _, hfpw⟩ ↦ by cases p with
    | nil => exact hw hi
    | cons _ q =>
      exact hfpw.2 i (by simp [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]) hi⟩

/-- Self-entry `avoidingFpwVec G F w k w` equals `1` if `k = 0` and `0` otherwise. -/
theorem avoidingFpwVec_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (w : V) (k : ℕ) : avoidingFpwVec G F w k w = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [avoidingFpwVec_def, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Nat.cast_eq_zero,
      Fintype.card_eq_zero_iff]
    exact ⟨fun p ↦ hk <|
      p.2.1.symm.trans ((isFirstPassageWalk_closed_iff_length_eq_zero p.1).mp p.2.2.1)⟩

/-- Combinatorial-to-matrix formula for `F`-avoiding FPWs of length `k + 1`. -/
theorem avoidingFpwVec_succ_eq_pow_deleteNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset V} {w : V} (hw : w ∉ F) (k : ℕ) :
    avoidingFpwVec G F w (k + 1) =
      ((deleteNodes G (insert w F)).adjMatrix ℝ ^ k * (deleteNodes G F).adjMatrix ℝ) *ᵥ
        stdBasisVec w := by
  let N := insert w F; let GN := deleteNodes G N; let GF := deleteNodes G F
  ext i; rw [avoidingFpwVec_def]; dsimp only
  have hrhs : (((GN.adjMatrix ℝ ^ k * GF.adjMatrix ℝ) *ᵥ stdBasisVec w) i) =
      ∑ u ∈ Finset.univ.filter (fun u ↦ GF.Adj u w),
        (Fintype.card {q : GN.Walk i u // q.length = k} : ℝ) := by
    simp only [mulVec_stdBasisVec, Matrix.mul_apply, SimpleGraph.adjMatrix_apply,
      adjMatrix_pow_apply_eq_card_walks]
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  rw [hrhs]; norm_cast
  have heq : {p : G.Walk i w // p.length = k + 1 ∧ IsAvoidingFPW F p} ≃
      Σ u : {u : V // GF.Adj u w}, {q : GN.Walk i u.1 // q.length = k} :=
    { toFun := fun ⟨p, hlen, hfpw⟩ ↦
        let hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        let hdrop : p.dropLast.support = p.support.dropLast := p.support_dropLast hnp
        have hpen_mem : p.penultimate ∈ p.support.dropLast := by
          rw [← hdrop]; exact p.dropLast.end_mem_support
        have hpen_N : p.penultimate ∉ N := fun hm ↦
          (Finset.mem_insert.mp hm).elim
            (fun h ↦ hfpw.1 ((congrArg (· ∈ p.support.dropLast) h).mp hpen_mem))
            (hfpw.2 _ hpen_mem)
        have hedge : ∀ e ∈ p.dropLast.edges, e ∈ GN.edgeSet := fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            simp only [GN, SimpleGraph.mem_edgeSet, deleteNodes_adj]
            refine ⟨p.dropLast.adj_of_mem_edges he, fun ha ↦ ?_, fun hb ↦ ?_⟩
            · have has : a ∈ p.support.dropLast := by
                rw [← hdrop]; exact p.dropLast.fst_mem_support_of_mem_edges he
              exact (Finset.mem_insert.mp ha).elim
                (fun h ↦ hfpw.1 ((congrArg (· ∈ p.support.dropLast) h).mp has)) (hfpw.2 _ has)
            · have hbs : b ∈ p.support.dropLast := by
                rw [← hdrop]; exact p.dropLast.snd_mem_support_of_mem_edges he
              exact (Finset.mem_insert.mp hb).elim
                (fun h ↦ hfpw.1 ((congrArg (· ∈ p.support.dropLast) h).mp hbs)) (hfpw.2 _ hbs)
        ⟨⟨p.penultimate, ⟨p.adj_penultimate hnp,
            fun hF ↦ hpen_N (Finset.mem_insert_of_mem hF), hw⟩⟩,
          ⟨p.dropLast.transfer GN hedge, by simp [hlen]⟩⟩
      invFun := fun ⟨⟨u, hu⟩, q, hq⟩ ↦
        ⟨(q.mapLe (deleteNodes_le G N)).concat hu.1, by simp [hq], by
          have h1 : ¬ ((q.mapLe (deleteNodes_le G N)).concat hu.1).Nil := by
            simp [← Walk.length_eq_zero_iff]
          have hdrop :
              ((q.mapLe (deleteNodes_le G N)).concat hu.1).support.dropLast = q.support := by
            rw [← Walk.support_dropLast h1, Walk.dropLast_concat, Walk.support_copy,
              Walk.support_mapLe_eq_support]
          rw [isAvoidingFPW_iff, isFirstPassageWalk_iff, hdrop]
          have hq_not_N : ∀ x ∈ q.support, x ∉ N := fun x hx ↦ by
            cases k with
            | zero =>
              have hiu : i = u := Walk.eq_of_length_eq_zero hq; subst hiu
              have hqx : x = i := by cases q with | nil => simpa using hx | cons _ _ => simp at hq
              subst hqx; intro hm; exact (Finset.mem_insert.mp hm).elim hu.1.ne hu.2.1
            | succ m =>
              obtain ⟨e, he, hxe⟩ :=
                mem_edges_of_mem_support_of_not_nil q (Walk.not_nil_iff_lt_length.mpr (by omega)) hx
              have heGN := q.edges_subset_edgeSet he
              induction e using Sym2.ind with
              | _ a b =>
                simp only [GN, SimpleGraph.mem_edgeSet, deleteNodes_adj] at heGN
                rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> [exact heGN.2.1; exact heGN.2.2]
          exact ⟨fun hwq ↦ hq_not_N w hwq (Finset.mem_insert_self w F),
            fun z hz hzF ↦ hq_not_N z hz (Finset.mem_insert_of_mem hzF)⟩⟩
      left_inv := fun ⟨p, hlen, _⟩ ↦ Subtype.ext <| Walk.edges_injective <| by
        dsimp only
        have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        rw [Walk.edges_concat, Walk.edges_mapLe_eq_edges, Walk.edges_transfer,
          ← Walk.edges_concat (p.dropLast) (p.adj_penultimate hnp),
          Walk.concat_dropLast (p.adj_penultimate hnp)]
      right_inv := fun ⟨⟨u, hu⟩, q, hq⟩ ↦ by
        have hpen : ((q.mapLe (deleteNodes_le G N)).concat hu.1).penultimate = u :=
          Walk.penultimate_concat _ _
        exact Sigma.ext (Subtype.ext hpen) (walk_subtype_heq k hpen _ _ q hq (by simp)) }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  exact (Finset.sum_subtype (Finset.univ.filter fun u ↦ GF.Adj u w) (fun _ ↦ by simp)
    (fun u ↦ Fintype.card {q : GN.Walk i u // q.length = k})).symm

/-- Entrywise distance-shifted formula for `F`-avoiding FPWs when `i ≠ w`. -/
theorem avoidingFpwVec_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {F : Finset V} {w : V} (hw : w ∉ F) {i : V} (hiw : i ≠ w) (k : ℕ) :
    avoidingFpwVec G F w k i = if k < G.dist i w then 0 else
      (((deleteNodes G (insert w F)).adjMatrix ℝ ^ (k - 1) *
        (deleteNodes G F).adjMatrix ℝ) *ᵥ stdBasisVec w) i := by
  split_ifs with hk
  · rw [avoidingFpwVec_def, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun p ↦ by have hle := SimpleGraph.dist_le p.1; rw [p.2.1] at hle; omega⟩
  · have hpos : 0 < G.dist i w := hG.pos_dist_of_ne hiw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    simp only [Nat.add_sub_cancel]; exact congrFun (avoidingFpwVec_succ_eq_pow_deleteNodes G hw m) i

/-- Number of first-passage walks (FPWs) of length `k` from each vertex `i` to `w`. -/
def fpwVec (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) : V → ℝ :=
  fun i ↦ (Fintype.card {p : G.Walk i w // p.length = k ∧ IsFirstPassageWalk p} : ℝ)

/-- Definitional unfolding of `fpwVec`. -/
theorem fpwVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) : fpwVec G w k =
    fun i ↦ (Fintype.card {p : G.Walk i w // p.length = k ∧ IsFirstPassageWalk p} : ℝ) := rfl

/-- Nonnegativity of `fpwVec`. -/
theorem fpwVec_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) (i : V) :
    0 ≤ fpwVec G w k i := Nat.cast_nonneg _

/-- At `F = ∅`, `avoidingFpwVec` reduces to `fpwVec`. -/
@[simp] theorem avoidingFpwVec_empty (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) :
    avoidingFpwVec G ∅ w k = fpwVec G w k := by
  ext i; rw [avoidingFpwVec_def, fpwVec_def]
  exact congrArg Nat.cast (Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ by simp [isAvoidingFPW_iff]))

/-- At length `k = 0`, `fpwVec G w 0` equals `stdBasisVec w`. -/
@[simp] theorem fpwVec_zero (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    fpwVec G w 0 = stdBasisVec w := by rw [← avoidingFpwVec_empty]; exact avoidingFpwVec_zero G ∅ w

/-- Self-entry `fpwVec G w k w` equals `1` if `k = 0` and `0` otherwise. -/
theorem fpwVec_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) :
    fpwVec G w k w = if k = 0 then 1 else 0 := by
  rw [← avoidingFpwVec_empty]; exact avoidingFpwVec_apply_self G ∅ w k

/-- Combinatorial-to-matrix formula for FPWs of length `k + 1`. -/
theorem fpwVec_succ_eq_pow_deleteNodes_mul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) (k : ℕ) : fpwVec G w (k + 1) =
      ((deleteNodes G {w}).adjMatrix ℝ ^ k * G.adjMatrix ℝ) *ᵥ stdBasisVec w := by
  rw [← avoidingFpwVec_empty, avoidingFpwVec_succ_eq_pow_deleteNodes G (Finset.notMem_empty w) k,
    show (deleteNodes G (insert w ∅)).adjMatrix ℝ = (deleteNodes G {w}).adjMatrix ℝ by
      ext; simp [SimpleGraph.adjMatrix_apply],
    show (deleteNodes G ∅).adjMatrix ℝ = G.adjMatrix ℝ by ext; simp [SimpleGraph.adjMatrix_apply]]

/-- Entrywise distance-shifted formula for FPWs when `i ≠ w`. -/
theorem fpwVec_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w i : V} (hiw : i ≠ w) (k : ℕ) : fpwVec G w k i =
      if k < G.dist i w then 0
      else (((deleteNodes G {w}).adjMatrix ℝ ^ (k - 1) * G.adjMatrix ℝ) *ᵥ stdBasisVec w) i := by
  rw [← avoidingFpwVec_empty, avoidingFpwVec_apply_of_ne G hG (Finset.notMem_empty w) hiw k,
    show (deleteNodes G (insert w ∅)).adjMatrix ℝ = (deleteNodes G {w}).adjMatrix ℝ by
      ext; simp [SimpleGraph.adjMatrix_apply],
    show (deleteNodes G ∅).adjMatrix ℝ = G.adjMatrix ℝ by ext; simp [SimpleGraph.adjMatrix_apply]]

/-- Single-node walk-loss decomposition in terms of first-passage walks. -/
theorem cVecNodes_singleton_eq_sum_fpwVec (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    {r : ℕ} (hr : 0 < r) : cVecNodes G {w} r = ∑ k ∈ Finset.range (r + 1),
      (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) • fpwVec G w k := by
  rw [cVecNodes_singleton_eq G w hr, Finset.sum_range_succ']
  simp only [Nat.sub_zero, fpwVec_zero, fpwVec_succ_eq_pow_deleteNodes_mul_adjMatrix]; abel

/-- Entrywise distance-lower-bounded single-node walk-loss decomposition (at `i = w`,
`G.dist w w = 0`, so the `k = 0` term accounts for the diagonal contribution). -/
theorem cVecNodes_singleton_apply_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (w : V) {r : ℕ} (hr : 0 < r) (i : V) :
    cVecNodes G {w} r i = ∑ k ∈ Finset.Icc (G.dist i w) r,
      (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) * fpwVec G w k i := by
  rw [cVecNodes_singleton_eq_sum_fpwVec G w hr, Finset.sum_apply,
    show Finset.range (r + 1) = Finset.Ico 0 (r + 1) from by ext; simp,
    show Finset.Icc (G.dist i w) r = Finset.Ico (G.dist i w) (r + 1) from by ext; simp]
  symm; refine Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le _)) fun k hk hnot ↦ ?_
  simp only [Finset.mem_Ico] at hk hnot
  have hlt : k < G.dist i w := by omega
  simp [fpwVec_apply_of_ne G hG (show i ≠ w by rintro rfl; simp at hlt) k, hlt]

/-- Multi-node walk-loss formula using `inGraph`, `outGraph`, and `deleteNodes`. -/
theorem cVecNodes_eq_inGraph_add_sum_outGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) {r : ℕ} (hr : 0 < r) :
    cVecNodes G N r = ((inGraph G N).adjMatrix ℝ * G.adjMatrix ℝ ^ (r - 1)) *ᵥ onesVec V +
      ∑ k ∈ Finset.range r, ((deleteNodes G N).adjMatrix ℝ ^ k * (outGraph G N).adjMatrix ℝ *
        G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V := by
  let A := G.adjMatrix ℝ; let AN := (deleteNodes G N).adjMatrix ℝ
  let Ain := (inGraph G N).adjMatrix ℝ; let Aout := (outGraph G N).adjMatrix ℝ
  have hdiff : A - AN = Ain + Aout := by
    change G.adjMatrix ℝ - (deleteNodes G N).adjMatrix ℝ = Ain + Aout
    rw [adjMatrix_eq_deleteNodes_add_inGraph_add_outGraph G N]; abel
  rw [cVecNodes_eq_sub_pow_ones G N r, pow_sub_pow_eq_sum, hdiff]
  have hsplit : (∑ k ∈ Finset.range r, AN ^ k * (Ain + Aout) * A ^ (r - k - 1)) *ᵥ onesVec V =
      (∑ k ∈ Finset.range r, (AN ^ k * Ain * A ^ (r - k - 1)) *ᵥ onesVec V) +
        ∑ k ∈ Finset.range r, (AN ^ k * Aout * A ^ (r - k - 1)) *ᵥ onesVec V := by
    rw [Matrix.sum_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
  rw [hsplit]; congr 1; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
      rw [deleteNodes_adjMatrix_pow_mul_inGraph_eq_zero G N k, Matrix.zero_mul, Matrix.zero_mulVec],
    zero_add, pow_zero, Matrix.one_mul]; rfl

/-- When `inGraph G N = ⊥`, `cVecNodes G N r` decomposes as a sum over `w ∈ N` using powers of
`(deleteNodes G N).adjMatrix ℝ`. -/
theorem cVecNodes_eq_sum_of_inGraph_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset V} (hbot : inGraph G N = ⊥) {r : ℕ} (hr : 0 < r) :
    cVecNodes G N r = ∑ w ∈ N, ((∑ k ∈ Finset.range r, (deleteNodes G N).adjMatrix ℝ ^ k *
      (G.adjMatrix ℝ - (deleteNodes G {w}).adjMatrix ℝ) * G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ
      onesVec V) := by
  have hsum_diff : G.adjMatrix ℝ - (deleteNodes G N).adjMatrix ℝ =
      ∑ w ∈ N, (G.adjMatrix ℝ - (deleteNodes G {w}).adjMatrix ℝ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, SimpleGraph.adjMatrix_apply, deleteNodes_adj,
      Finset.mem_singleton]
    by_cases hij : G.Adj i j
    · have hno : ¬ (i ∈ N ∧ j ∈ N) := fun ⟨hi, hj⟩ ↦ by
        have h : (inGraph G N).Adj i j := ⟨hij, hi, hj⟩; rwa [hbot] at h
      by_cases hi : i ∈ N
      · have hj : j ∉ N := fun hj ↦ hno ⟨hi, hj⟩
        rw [Finset.sum_eq_single i (fun w hw hwi ↦ by
          simp [hij, hwi.symm, show j ≠ w from fun h ↦ hj (h ▸ hw)]) (fun h ↦ (h hi).elim)]
        simp [hij, hi]
      · by_cases hj : j ∈ N
        · rw [Finset.sum_eq_single j (fun w hw hwj ↦ by
            simp [hij, show i ≠ w from fun h ↦ hi (h ▸ hw), hwj.symm]) (fun h ↦ (h hj).elim)]
          simp [hij, hi, hj]
        · simp only [hij, ↓reduceIte, hi, not_false_eq_true, hj, and_self, sub_self]
          exact (Finset.sum_eq_zero fun w hw ↦ by
            simp [show i ≠ w from fun h ↦ hi (h ▸ hw), show j ≠ w from fun h ↦ hj (h ▸ hw)]).symm
    · simp [hij]
  rw [cVecNodes_eq_inGraph_add_sum_outGraph G N hr, outGraph_adjMatrix_of_inGraph_eq_bot G hbot,
    show (inGraph G N).adjMatrix ℝ = 0 by ext i j; simp [SimpleGraph.adjMatrix_apply, hbot],
    Matrix.zero_mul, Matrix.zero_mulVec, zero_add, hsum_diff]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]; exact Finset.sum_comm

/-- At `r = 1`, when `inGraph G N = ⊥`, `cVecNodes G N 1 = ∑ w ∈ N, cVecNodes G {w} 1`. -/
theorem cVecNodes_one_eq_sum_singleton_of_inGraph_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset V} (hbot : inGraph G N = ⊥) : cVecNodes G N 1 = ∑ w ∈ N, cVecNodes G {w} 1 := by
  rw [cVecNodes_eq_sum_of_inGraph_eq_bot G hbot Nat.one_pos]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [cVecNodes_eq_sub_pow_ones G {w} 1]; simp

/-- Multi-node walk-loss formula in terms of `(N.erase w)`-avoiding first-passage walks. -/
theorem cVecNodes_apply_eq_sum_avoidingFpwVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) {r : ℕ} (hr : 0 < r) (i : V) :
    cVecNodes G N r i = if i ∉ N then ∑ w ∈ N, ∑ k ∈ Finset.Icc 1 r,
        avoidingFpwVec G (N.erase w) w k i * (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w)
      else ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
  by_cases hiN : i ∈ N
  · simp only [hiN, not_true_eq_false, ↓reduceIte, cVecNodes_apply_of_pos G N hr i]
    have hcard : ∀ j : V, Fintype.card {p : G.Walk i j // p.length = r ∧ ∃ w ∈ N, VisitsNode p w} =
        Fintype.card {p : G.Walk i j // p.length = r} := fun j ↦
      Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, i, hiN, p.start_mem_support⟩⟩)
    simp_rw [hcard, ← adjMatrix_pow_apply_eq_card_walks]; simp [Matrix.mulVec, dotProduct]
  · simp only [hiN, not_false_eq_true, ↓reduceIte]
    rw [cVecNodes_eq_inGraph_add_sum_outGraph G N hr, Pi.add_apply]
    have hin0 : (((inGraph G N).adjMatrix ℝ * G.adjMatrix ℝ ^ (r - 1)) *ᵥ onesVec V) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, SimpleGraph.adjMatrix_apply,
        inGraph_adj]
      exact Finset.sum_eq_zero fun j _ ↦
        mul_eq_zero_of_left (Finset.sum_eq_zero fun x _ ↦ by simp [hiN]) _
    rw [hin0, zero_add, Finset.sum_apply]
    have hterm : ∀ k ∈ Finset.range r,
        (((deleteNodes G N).adjMatrix ℝ ^ k * (outGraph G N).adjMatrix ℝ *
          G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) i = ∑ w ∈ N,
          avoidingFpwVec G (N.erase w) w (k + 1) i *
            (((G.adjMatrix ℝ ^ (r - (k + 1))) *ᵥ onesVec V) w) := fun k _ ↦ by
      have hLHS : (((deleteNodes G N).adjMatrix ℝ ^ k * (outGraph G N).adjMatrix ℝ *
            G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) i = ∑ w : V, ∑ j : V,
              ((deleteNodes G N).adjMatrix ℝ ^ k) i j * (outGraph G N).adjMatrix ℝ j w *
                (((G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) w) := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        simp only [Matrix.mul_apply, Finset.sum_mul]
      have hsub := Finset.sum_subset (Finset.subset_univ N) (f := fun w ↦ ∑ j : V,
        ((deleteNodes G N).adjMatrix ℝ ^ k) i j * (outGraph G N).adjMatrix ℝ j w *
          (((G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) w)) fun w _ hwN ↦
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hjN : j ∈ N
          · rw [deleteNodes_adjMatrix_pow_apply_eq_zero_of_mem G N hiN hjN k, zero_mul, zero_mul]
          · simp [SimpleGraph.adjMatrix_apply, hwN, hjN]
      rw [hLHS, ← hsub]
      refine Finset.sum_congr rfl fun w hwN ↦ ?_
      have hsucc :=
        congrFun (avoidingFpwVec_succ_eq_pow_deleteNodes G (Finset.notMem_erase w N) k) i
      have hN : (deleteNodes G (insert w (N.erase w))).adjMatrix ℝ =
          (deleteNodes G N).adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, Finset.insert_erase hwN]
      rw [hN] at hsucc
      rw [hsucc, show r - (k + 1) = r - k - 1 by omega, ← Finset.sum_mul]
      refine congrArg (· * (((G.adjMatrix ℝ ^ (r - k - 1)) *ᵥ onesVec V) w)) ?_
      rw [mulVec_stdBasisVec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjN : j ∈ N
      · rw [deleteNodes_adjMatrix_pow_apply_eq_zero_of_mem G N hiN hjN k, zero_mul, zero_mul]
      · simp [SimpleGraph.adjMatrix_apply, hjN, hwN,
          show j ∉ N.erase w from fun h ↦ hjN (Finset.erase_subset w N h), Finset.notMem_erase w N]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show Finset.Icc 1 r = Finset.Ico 1 (r + 1) from by ext; simp, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm 1]

/-- Step-`k + 1` recurrence for `F`-avoiding first-passage walk count vectors. -/
theorem avoidingFpwVec_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset V} {w : V} (hw : w ∉ F) (k : ℕ) :
    avoidingFpwVec G F w (k + 1) = (G.adjMatrix ℝ) *ᵥ avoidingFpwVec G F w k -
      ∑ j ∈ insert w F, (((G.adjMatrix ℝ) *ᵥ avoidingFpwVec G F w k) j) • stdBasisVec j := by
  let N := insert w F
  have hmv : ∀ (M : Matrix V V ℝ) (v : V → ℝ) (i : V), (M *ᵥ v) i = ∑ j : V, M i j * v j :=
    fun _ _ _ ↦ rfl
  have hsum_ind : ∀ (v : V → ℝ) (i : V),
      (∑ j ∈ insert w F, v j * stdBasisVec j i) = if i ∈ N then v i else 0 := fun v i ↦ by
    simp only [stdBasisVec_apply, mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ N
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ (h hi).elim)]
      simp [hi]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
  cases k with
  | zero =>
    rw [avoidingFpwVec_zero, avoidingFpwVec_succ_eq_pow_deleteNodes G hw 0,
      pow_zero, Matrix.one_mul]
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum_ind,
      mulVec_stdBasisVec, SimpleGraph.adjMatrix_apply, deleteNodes_adj]
    by_cases hiw : i = w
    · subst hiw; simp [N]
    · by_cases hiF : i ∈ F <;> simp [N, hiw, hiF, hw]
  | succ m =>
    rw [avoidingFpwVec_succ_eq_pow_deleteNodes G hw (m + 1), pow_succ', Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← avoidingFpwVec_succ_eq_pow_deleteNodes G hw m]
    have hvan : ∀ j ∈ N, avoidingFpwVec G F w (m + 1) j = 0 := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjF
      · rw [avoidingFpwVec_apply_self, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero m h).elim]
      · exact avoidingFpwVec_apply_of_mem G hw hjF (m + 1)
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum_ind]
    by_cases hiN : i ∈ N
    · simp only [hiN, ↓reduceIte, sub_self]; rw [hmv]
      exact Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left
        (by simp [SimpleGraph.adjMatrix_apply, show i ∈ insert w F from hiN]) _
    · simp only [hiN, ↓reduceIte, sub_zero]; rw [hmv, hmv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjN : j ∈ N
      · rw [hvan j hjN, mul_zero, mul_zero]
      · exact congrArg (· * _) (by
          simp [SimpleGraph.adjMatrix_apply,
            show i ∉ insert w F from hiN, show j ∉ insert w F from hjN])

/-- Step-`k + 1` recurrence for standard first-passage walk count vectors. -/
theorem fpwVec_succ (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ) :
    fpwVec G w (k + 1) = (G.adjMatrix ℝ) *ᵥ fpwVec G w k -
      (((G.adjMatrix ℝ) *ᵥ fpwVec G w k) w) • stdBasisVec w := by
  simpa using avoidingFpwVec_succ G (Finset.notMem_empty w) k

end NodeWalkCounting

/-! ### 5. Five-Vertex Benchmark Network and Walk-Counting Counterexamples -/

section ToyGraph

/-- Five-vertex wheel graph (`0..4` correspond to vertices `1..5` of the toy network): 4-cycle
`0-1-2-3-0` together with central hub `4` adjacent to `0, 1, 2, 3`. -/
def toyGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 3 ∧ (v = 2 ∨ v = 0 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Decidable adjacency instance for `toyGraph`. -/
instance instDecidableRelToyGraphAdj : DecidableRel toyGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- `toyGraph` is connected. -/
theorem toyGraph_connected : toyGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h4 : ∀ x : Fin 5, toyGraph.Reachable x 4 := fun x ↦ by
    fin_cases x <;> first | exact Adj.reachable (by decide) | exact Reachable.refl 4
  exact (h4 u).trans (h4 v).symm

private def walk1Card (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj] (i : Fin 5) : ℕ :=
  (Finset.univ.filter (fun x : Fin 5 ↦ H.Adj i x)).card

private def walk2Card (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj] (i : Fin 5) : ℕ :=
  (Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ H.Adj i p.1 ∧ H.Adj p.1 p.2)).card

private lemma adjMatrix_mulVec_ones_eq_walk1Card (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (i : Fin 5) : (H.adjMatrix ℝ *ᵥ onesVec (Fin 5)) i = (walk1Card H i : ℝ) := by
  rw [walk1Card, Finset.card_filter]; push_cast
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]

private lemma adjMatrix_sq_mulVec_ones_eq_walk2Card (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (i : Fin 5) : ((H.adjMatrix ℝ ^ 2) *ᵥ onesVec (Fin 5)) i = (walk2Card H i : ℝ) := by
  rw [walk2Card, Finset.card_filter, Fintype.sum_prod_type]; push_cast
  simp only [pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply, onesVec_apply, mul_one,
    SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h1 : H.Adj i x <;> by_cases h2 : H.Adj x y <;> simp [h1, h2]

private lemma cVecNodes_one_eq_card (N : Finset (Fin 5)) (i : Fin 5) :
    cVecNodes toyGraph N 1 i =
      (walk1Card toyGraph i : ℝ) - (walk1Card (deleteNodes toyGraph N) i : ℝ) := by
  rw [cVecNodes_eq_sub_pow_ones, Matrix.sub_mulVec, Pi.sub_apply, pow_one, pow_one,
    adjMatrix_mulVec_ones_eq_walk1Card, adjMatrix_mulVec_ones_eq_walk1Card]

private lemma cVecNodes_two_eq_card (N : Finset (Fin 5)) (i : Fin 5) :
    cVecNodes toyGraph N 2 i =
      (walk2Card toyGraph i : ℝ) - (walk2Card (deleteNodes toyGraph N) i : ℝ) := by
  rw [cVecNodes_eq_sub_pow_ones, Matrix.sub_mulVec, Pi.sub_apply,
    adjMatrix_sq_mulVec_ones_eq_walk2Card, adjMatrix_sq_mulVec_ones_eq_walk2Card]

private lemma cVecEdges_two_eq_card (E : Finset (Sym2 (Fin 5))) (i : Fin 5) :
    cVecEdges toyGraph E 2 i = (walk2Card toyGraph i : ℝ) -
      (walk2Card (toyGraph.deleteEdges (E : Set (Sym2 (Fin 5)))) i : ℝ) := by
  rw [cVecEdges_eq_sub_pow_ones, Matrix.sub_mulVec, Pi.sub_apply,
    adjMatrix_sq_mulVec_ones_eq_walk2Card, adjMatrix_sq_mulVec_ones_eq_walk2Card]

/-- On `toyGraph` with `N = {0, 1}` and `r = 1`, `cVecNodes toyGraph {0, 1} 1 0 = 3`. -/
theorem cVecNodes_toyGraph_pair_one_zero : cVecNodes toyGraph {0, 1} 1 0 = 3 := by
  rw [cVecNodes_one_eq_card, show walk1Card toyGraph 0 = 3 by decide,
    show walk1Card (deleteNodes toyGraph {0, 1}) 0 = 0 by decide]; norm_num

/-- On `toyGraph`, `cVecNodes toyGraph {0} 1 0 + cVecNodes toyGraph {1} 1 0 = 4`. -/
theorem cVecNodes_toyGraph_singleton_sum_zero :
    cVecNodes toyGraph {0} 1 0 + cVecNodes toyGraph {1} 1 0 = 4 := by
  rw [cVecNodes_one_eq_card, cVecNodes_one_eq_card, show walk1Card toyGraph 0 = 3 by decide,
    show walk1Card (deleteNodes toyGraph {0}) 0 = 0 by decide,
    show walk1Card (deleteNodes toyGraph {1}) 0 = 2 by decide]; norm_num

/-- Double-counting inequality on `toyGraph`: `cVecNodes` for `{0, 1}` differs from the sum over
singletons at `r = 1`. -/
theorem cVecNodes_toyGraph_pair_ne_sum :
    cVecNodes toyGraph {0, 1} 1 ≠ ∑ w ∈ ({0, 1} : Finset (Fin 5)), cVecNodes toyGraph {w} 1 := by
  intro h; have h0 := congrFun h 0
  have hsum : (∑ w ∈ ({0, 1} : Finset (Fin 5)), cVecNodes toyGraph {w} 1) 0 =
      cVecNodes toyGraph {0} 1 0 + cVecNodes toyGraph {1} 1 0 := by simp [Finset.sum_apply]
  rw [hsum, cVecNodes_toyGraph_pair_one_zero, cVecNodes_toyGraph_singleton_sum_zero] at h0
  norm_num at h0

/-- Edge set of `deleteNodes toyGraph {0, 1}`. -/
theorem toyGraph_deleteNodes_edgeFinset :
    (deleteNodes toyGraph {0, 1}).edgeFinset = {s(2, 3), s(2, 4), s(3, 4)} := by
  ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

/-- Edge set of `inGraph toyGraph {0, 1}`. -/
theorem toyGraph_inGraph_edgeFinset : (inGraph toyGraph {0, 1}).edgeFinset = {s(0, 1)} := by
  ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

/-- Edge set of `outGraph toyGraph {0, 1}`. -/
theorem toyGraph_outGraph_edgeFinset :
    (outGraph toyGraph {0, 1}).edgeFinset = {s(1, 2), s(3, 0), s(0, 4), s(1, 4)} := by
  ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

/-- Edge subset `{s(0, 1), s(1, 2)}` is contained in `toyGraph.edgeSet`. -/
theorem toyGraph_prop2_edgeSet_subset :
    (({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) ⊆ toyGraph.edgeSet := by
  intro e he; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he; rcases he with rfl | rfl <;> decide

/-- On `toyGraph` with `E = {s(0, 1), s(1, 2)}` and `r = 2`, `cVecEdges toyGraph E 2 0 = 3`. -/
theorem cVecEdges_toyGraph_pair_two_zero : cVecEdges toyGraph {s(0, 1), s(1, 2)} 2 0 = 3 := by
  rw [cVecEdges_two_eq_card, show walk2Card toyGraph 0 = 10 by decide,
    show walk2Card (toyGraph.deleteEdges
      (({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))) 0 = 7 by decide]
  norm_num

/-- Sum of single-edge `cVecEdges` over `{s(0, 1)}` and `{s(1, 2)}` on `toyGraph` at `r = 2`. -/
theorem cVecEdges_toyGraph_singleton_sum_zero :
    cVecEdges toyGraph {s(0, 1)} 2 0 + cVecEdges toyGraph {s(1, 2)} 2 0 = 4 := by
  rw [cVecEdges_two_eq_card, cVecEdges_two_eq_card, show walk2Card toyGraph 0 = 10 by decide,
    show walk2Card (toyGraph.deleteEdges
      (({s(0, 1)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))) 0 = 7 by decide,
    show walk2Card (toyGraph.deleteEdges
      (({s(1, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))) 0 = 9 by decide]; norm_num

/-- Multi-edge walk-loss counterexample on `toyGraph`: `cVecEdges` for `{s(0, 1), s(1, 2)}` at
`r = 2` is strictly smaller than the sum of single-edge walk-loss vectors (`3 ≠ 4` at `0`). -/
theorem cVecEdges_toyGraph_pair_ne_sum : cVecEdges toyGraph {s(0, 1), s(1, 2)} 2 ≠
      ∑ e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 5))), cVecEdges toyGraph {e} 2 := by
  intro h; have h0 := congrFun h 0
  have hne : (s(0, 1) : Sym2 (Fin 5)) ≠ s(1, 2) := by decide
  have hsum : (∑ e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 5))), cVecEdges toyGraph {e} 2) 0 =
      cVecEdges toyGraph {s(0, 1)} 2 0 + cVecEdges toyGraph {s(1, 2)} 2 0 := by
    simp [Finset.sum_apply, hne]
  rw [hsum, cVecEdges_toyGraph_pair_two_zero, cVecEdges_toyGraph_singleton_sum_zero] at h0
  norm_num at h0

/-- Independent-node walk-loss counterexample on `toyGraph`: `inGraph toyGraph {0, 2} = ⊥`, yet
`cVecNodes toyGraph {0, 2} 2 ≠ ∑ w ∈ {0, 2}, cVecNodes toyGraph {w} 2` (`10 ≠ 13` at `0`). -/
theorem cVecNodes_toyGraph_indep_pair_ne_sum :
    inGraph toyGraph {0, 2} = ⊥ ∧ cVecNodes toyGraph {0, 2} 2 ≠
      ∑ w ∈ ({0, 2} : Finset (Fin 5)), cVecNodes toyGraph {w} 2 := by
  refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> decide, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  have hsum : (∑ w ∈ ({0, 2} : Finset (Fin 5)), cVecNodes toyGraph {w} 2) 0 =
      cVecNodes toyGraph {0} 2 0 + cVecNodes toyGraph {2} 2 0 := by simp [Finset.sum_apply]
  have hpair : cVecNodes toyGraph {0, 2} 2 0 = 10 := by
    rw [cVecNodes_two_eq_card, show walk2Card toyGraph 0 = 10 by decide,
      show walk2Card (deleteNodes toyGraph {0, 2}) 0 = 0 by decide]; norm_num
  have hsing : cVecNodes toyGraph {0} 2 0 + cVecNodes toyGraph {2} 2 0 = 13 := by
    rw [cVecNodes_two_eq_card, cVecNodes_two_eq_card, show walk2Card toyGraph 0 = 10 by decide,
      show walk2Card (deleteNodes toyGraph {0}) 0 = 0 by decide,
      show walk2Card (deleteNodes toyGraph {2}) 0 = 7 by decide]; norm_num
  rw [hsum, hpair, hsing] at h0; norm_num at h0

end ToyGraph

end Papers.arxiv_2411_19560
