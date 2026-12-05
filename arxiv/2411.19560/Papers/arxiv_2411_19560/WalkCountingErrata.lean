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

public import Papers.arxiv_2411_19560.WalkCounting

/-!
# Walk-Counting Formula Repairs and Counterexamples

Companion module to `WalkCounting` establishing the exact repaired identities and finite
connected counterexamples on `toyGraph` for the two Section 3 walk-counting discrepancies in
*Updating Katz Centrality by Counting Walks* (`arXiv:2411.19560`).

## Main declarations

- **Entrywise single-node FPW decomposition with Kronecker term**:
  `cVecNodes_singleton_apply_dist_with_delta`, `cVecNodes_singleton_delta_ne_toyGraph`.
- **Internal-edge adjacency matrix sum factor**:
  `sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph`, `inGraph_adjMatrix_eq_sum_edgeMatrix`,
  `sum_adjMatrix_smul_edgeMatrix_ne_inGraph_toyGraph`.

## Source correspondence

Corresponds to `main_arXiv.tex` (Section 3, lines 436, 512, 568):
- Entrywise display after `\label{prop:C_k}` (line 436):
  `cVecNodes_singleton_apply_dist_with_delta`, `cVecNodes_singleton_delta_ne_toyGraph`.
- Internal-edge sum `A^{\mathrm{in}}` (lines 512, 568):
  `sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph`, `inGraph_adjMatrix_eq_sum_edgeMatrix`,
  `sum_adjMatrix_smul_edgeMatrix_ne_inGraph_toyGraph`.

## Formalization notes

1. **Entrywise Proposition 3.1 (Section 3.1)**: Keeping `(e_w^T A^r 1) δ_{iw}` outside
   `∑_{k = dist(i, w)}^r` double-counts the `k = 0` term when `i = w`
   (`cVecNodes_singleton_delta_ne_toyGraph`: `6 ≠ 3` on `toyGraph` at `w = 0, r = 1`).
2. **Section 3.2 `A^{\mathrm{in}}` ordered sum (`main_arXiv.tex:512, 568`)**: Summing
   `A_{vw} (e_v e_w^T + e_w e_v^T)` over ordered pairs `(v, w) ∈ N × N` gives `2 A^{\mathrm{in}}`
   rather than `A^{\mathrm{in}}` (`sum_adjMatrix_smul_edgeMatrix_ne_inGraph_toyGraph`: `2 ≠ 1` at
   entry `(0, 1)` on `toyGraph` with `N = {0, 1}`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19560

open Matrix SimpleGraph

section WalkCountingErrata

/-- Repaired entrywise single-node walk-loss decomposition retaining the explicit Kronecker delta
term at `i = w`: the remaining sum starts at `max (G.dist i w) 1` so `k = 0` is not counted
twice. -/
theorem cVecNodes_singleton_apply_dist_with_delta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (w : V)
    {r : ℕ} (hr : 0 < r) (i : V) :
    cVecNodes G {w} r i =
      (if i = w then ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) w else 0) +
      ∑ k ∈ Finset.Icc (max (G.dist i w) 1) r,
        (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) * fpwVec G w k i := by
  rw [cVecNodes_singleton_apply_dist G hG w hr i]
  by_cases hiw : i = w
  · subst hiw
    simp only [↓reduceIte, SimpleGraph.dist_self, zero_le_one, max_eq_right]
    have hsplit : Finset.Icc 0 r = insert 0 (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), tsub_zero, fpwVec_apply_self]; simp
  · have hpos : 1 ≤ G.dist i w := hG.pos_dist_of_ne hiw
    simp [hiw, max_eq_left hpos]

/-- Counterexample on `toyGraph` (connected, `w = 0`, `r = 1`, `i = 0`) showing that adding
`(e_w^T A^r 1) δ_{iw}` outside `∑_{k = dist(i, w)}^r` overcounts `cVecNodes toyGraph {0} 1 0`:
the augmented formula evaluates to `6` whereas the true walk count is `3`. -/
theorem cVecNodes_singleton_delta_ne_toyGraph :
    cVecNodes toyGraph {0} 1 0 = 3 ∧
    ((toyGraph.adjMatrix ℝ ^ 1) *ᵥ onesVec (Fin 5)) 0 +
      ∑ k ∈ Finset.Icc (toyGraph.dist 0 0) 1,
        (((toyGraph.adjMatrix ℝ ^ (1 - k)) *ᵥ onesVec (Fin 5)) 0) *
          fpwVec toyGraph 0 k 0 = 6 ∧
    ((toyGraph.adjMatrix ℝ ^ 1) *ᵥ onesVec (Fin 5)) 0 +
      ∑ k ∈ Finset.Icc (toyGraph.dist 0 0) 1,
        (((toyGraph.adjMatrix ℝ ^ (1 - k)) *ᵥ onesVec (Fin 5)) 0) *
          fpwVec toyGraph 0 k 0 ≠ cVecNodes toyGraph {0} 1 0 := by
  have hdeg0 : ((toyGraph.adjMatrix ℝ ^ 1) *ᵥ onesVec (Fin 5)) 0 = 3 := by
    simp only [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_five, onesVec_apply, mul_one,
      SimpleGraph.adjMatrix_apply]
    have ha0 : ¬ toyGraph.Adj 0 0 := by decide
    have ha1 : toyGraph.Adj 0 1 := by decide
    have ha2 : ¬ toyGraph.Adj 0 2 := by decide
    have ha3 : toyGraph.Adj 0 3 := by decide
    have ha4 : toyGraph.Adj 0 4 := by decide
    simp only [ha0, ha1, ha2, ha3, ha4, ↓reduceIte]
    norm_num
  have hdel0 : (((deleteNodes toyGraph {0}).adjMatrix ℝ ^ 1) *ᵥ onesVec (Fin 5)) 0 = 0 := by
    simp only [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_five, onesVec_apply, mul_one,
      SimpleGraph.adjMatrix_apply, deleteNodes_adj, Finset.mem_singleton]
    simp
  have hc0 : cVecNodes toyGraph {0} 1 0 = 3 := by
    rw [cVecNodes_eq_sub_pow_ones, Matrix.sub_mulVec, Pi.sub_apply, hdeg0, hdel0, sub_zero]
  have hsum : ∑ k ∈ Finset.Icc (toyGraph.dist 0 0) 1,
      (((toyGraph.adjMatrix ℝ ^ (1 - k)) *ᵥ onesVec (Fin 5)) 0) *
        fpwVec toyGraph 0 k 0 = 3 := by
    rw [← cVecNodes_singleton_apply_dist toyGraph toyGraph_connected 0 Nat.one_pos 0, hc0]
  have hsix : ((toyGraph.adjMatrix ℝ ^ 1) *ᵥ onesVec (Fin 5)) 0 +
      ∑ k ∈ Finset.Icc (toyGraph.dist 0 0) 1,
        (((toyGraph.adjMatrix ℝ ^ (1 - k)) *ᵥ onesVec (Fin 5)) 0) *
          fpwVec toyGraph 0 k 0 = 6 := by
    rw [hdeg0, hsum]; norm_num
  exact ⟨hc0, hsix, by rw [hsix, hc0]; norm_num⟩

/-- Summing `A_{vw} • (e_v e_w^T + e_w e_v^T)` over all ordered pairs `(v, w) ∈ N × N` counts
every undirected internal edge twice, yielding `2 • (inGraph G N).adjMatrix ℝ`. -/
theorem sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    ∑ v ∈ N, ∑ w ∈ N, G.adjMatrix ℝ v w • edgeMatrix s(v, w) =
      2 • (inGraph G N).adjMatrix ℝ := by
  simp_rw [edgeMatrix_mk, smul_add, Finset.sum_add_distrib]
  have hfirst : (∑ v ∈ N, ∑ w ∈ N,
      G.adjMatrix ℝ v w • Matrix.vecMulVec (stdBasisVec v) (stdBasisVec w)) =
      (inGraph G N).adjMatrix ℝ := (adjMatrix_inGraph_eq_sum_vecMulVec G N).symm
  have hsecond : (∑ v ∈ N, ∑ w ∈ N,
      G.adjMatrix ℝ v w • Matrix.vecMulVec (stdBasisVec w) (stdBasisVec v)) =
      (inGraph G N).adjMatrix ℝ := by
    rw [Finset.sum_comm]
    have hsym : ∀ w v : V, G.adjMatrix ℝ w v = G.adjMatrix ℝ v w := fun w v ↦ by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    exact (adjMatrix_inGraph_eq_sum_vecMulVec G N).symm
  rw [hfirst, hsecond, two_smul]

/-- Exact expansion of `(inGraph G N).adjMatrix ℝ` as the sum of rank-2 matrices `edgeMatrix e`
over the undirected edge finset `(inGraph G N).edgeFinset`. -/
theorem inGraph_adjMatrix_eq_sum_edgeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (N : Finset V) [DecidableRel (inGraph G N).Adj] :
    (inGraph G N).adjMatrix ℝ = ∑ e ∈ (inGraph G N).edgeFinset, edgeMatrix e := by
  classical
  let H := inGraph G N
  have hE : ((H.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ H.edgeSet := by
    intro e he; simpa using he
  have hdel := adjMatrix_deleteEdges_eq_sub_sum_edgeMatrix H H.edgeFinset hE
  have hzero : (H.deleteEdges (H.edgeFinset : Set (Sym2 V))).adjMatrix ℝ = 0 := by
    ext u v; simp [SimpleGraph.adjMatrix_apply]
  rw [hzero] at hdel
  exact eq_of_sub_eq_zero hdel.symm

/-- Counterexample on `toyGraph` with `N = {0, 1}` showing that the ordered sum
`∑ v ∈ N, ∑ w ∈ N, A_{vw} (e_v e_w^T + e_w e_v^T)` evaluates to `2` at entry `(0, 1)`, whereas
`A^{\mathrm{in}}_{0, 1} = 1`. -/
theorem sum_adjMatrix_smul_edgeMatrix_ne_inGraph_toyGraph :
    (∑ v ∈ ({0, 1} : Finset (Fin 5)), ∑ w ∈ ({0, 1} : Finset (Fin 5)),
      toyGraph.adjMatrix ℝ v w • edgeMatrix s(v, w)) 0 1 = 2 ∧
    (inGraph toyGraph ({0, 1} : Finset (Fin 5))).adjMatrix ℝ 0 1 = 1 ∧
    (∑ v ∈ ({0, 1} : Finset (Fin 5)), ∑ w ∈ ({0, 1} : Finset (Fin 5)),
      toyGraph.adjMatrix ℝ v w • edgeMatrix s(v, w)) ≠
      (inGraph toyGraph ({0, 1} : Finset (Fin 5))).adjMatrix ℝ := by
  have hadj : toyGraph.Adj 0 1 := by decide
  have hin : (inGraph toyGraph ({0, 1} : Finset (Fin 5))).adjMatrix ℝ 0 1 = 1 := by
    simp [SimpleGraph.adjMatrix_apply, hadj]
  have hsum : (∑ v ∈ ({0, 1} : Finset (Fin 5)), ∑ w ∈ ({0, 1} : Finset (Fin 5)),
      toyGraph.adjMatrix ℝ v w • edgeMatrix s(v, w)) 0 1 = 2 := by
    rw [sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph toyGraph {0, 1}, Matrix.smul_apply,
      nsmul_eq_mul, hin]
    norm_num
  refine ⟨hsum, hin, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [hsum, hin] at h01
  norm_num at h01

end WalkCountingErrata

end Papers.arxiv_2411_19560
