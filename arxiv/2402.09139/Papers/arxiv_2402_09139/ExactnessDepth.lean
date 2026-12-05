module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isolde Adler, Eva Fluck, "Monotonicity of
   the cops and robber game for bounded depth treewidth", arXiv:2402.09139 (v1),
   https://arxiv.org/abs/2402.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessDepth
public import Papers.arxiv_2402_09139.ExactnessWidth
public import Papers.arxiv_2402_09139.PreTreeDecompEquiv

/-!
# Depth Monotonicity via Vertex Exchange, Exactness Theorem, and Branching Bound

Formalizes Claims `\label{cl:depth-leafs-new}`, `\label{cl:new-vertex-new}`, and
`\label{cl:remove-vertex-new}`, Lemma `\label{lem:depth}`, Theorem `\label{thm:exactness}` of
Section 5 (`\label{sec:make-exact}`), and the Conclusion `Corollary` (L901–903) of Section 7 from
`arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».claim_depth_leafs_new`,
  `Papers.«arxiv-2402.09139».ncard_sdiff_child_le_branching`: `\label{cl:depth-leafs-new}` and its
  branching-indicator refinement.
* `Papers.«arxiv-2402.09139».claim_new_vertex_new`: `\label{cl:new-vertex-new}`.
* `Papers.«arxiv-2402.09139».claim_remove_vertex_new`: `\label{cl:remove-vertex-new}`.
* `Papers.«arxiv-2402.09139».preTdNodeDepth_exactSeqBags_le`,
  `Papers.«arxiv-2402.09139».preTdDepth_exactSeqBags_final_le`,
  `Papers.«arxiv-2402.09139».hasPreTdDepthLe_exactSeqBags_final`: `\label{lem:depth}`.
* `Papers.«arxiv-2402.09139».branchingCount`,
  `Papers.«arxiv-2402.09139».preTdDepth_exactSeqBags_final_le_max_leaf_branching`: Section 7
  Conclusion `Corollary` (L901–903).
* `Papers.«arxiv-2402.09139».exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure`,
  `Papers.«arxiv-2402.09139».hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure`:
  `\label{thm:exactness}` (at the sharp bag-size bound $k$, i.e., width $\le k - 1$).

## Source correspondence

* `\label{cl:depth-leafs-new}` (L734–745) — `claim_depth_leafs_new`.
* `\label{cl:new-vertex-new}` (L750–765) — `claim_new_vertex_new`.
* `\label{cl:remove-vertex-new}` (L770–790) — `claim_remove_vertex_new`.
* `\label{lem:depth}` (L724–728, L792–811) — `preTdNodeDepth_exactSeqBags_le`,
  `preTdDepth_exactSeqBags_final_le`, `hasPreTdDepthLe_exactSeqBags_final`.
* `\label{thm:exactness}` (L536–538, L813–816) —
  `exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure`,
  `hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure`.
* Section 7 `Corollary` (L901–903) — `preTdDepth_exactSeqBags_final_le_max_leaf_branching`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Incident-Edge Boundary Helpers -/

/-! ### 2. Frontier Child Claim (`cl:depth-leafs-new`) and Branching Indicator Bound -/

/-- Claim (`\label{cl:depth-leafs-new}`): at step $i$, for every child $c$ of $s_i$,
$\beta_{i+1}(c) \setminus \beta_{i+1}(s_i) \subseteq \beta(c) \setminus \beta(s_i)$. -/
theorem claim_depth_leafs_new {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {c : S.I}
    (hsc : S.hT.IsChild S.r (bfs.equiv i) c) :
    exactSeqBags S bfs (i.1 + 1) c \ exactSeqBags S bfs (i.1 + 1) (bfs.equiv i) ⊆
      S.bag c \ S.bag (bfs.equiv i) :=
  SimpleGraph.PlacementCopRobber.exactSeqBags_child_sdiff_subset_initial S bfs i hsc

/-- Branching-indicator refinement of `\label{cl:depth-leafs-new}` (used for the Section 7
Conclusion `Corollary`, L900–903): $|\beta_{i+1}(c) \setminus \beta_{i+1}(s_i)| \le
\mathbf{1}_{\mathrm{isBranching}(c)}$. -/
theorem ncard_sdiff_child_le_branching {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {c : S.I}
    (hsc : S.hT.IsChild S.r (bfs.equiv i) c) :
    (exactSeqBags S bfs (i.1 + 1) c \ exactSeqBags S bfs (i.1 + 1) (bfs.equiv i)).ncard ≤
      if S.isBranching c = true then 1 else 0 :=
  SimpleGraph.PlacementCopRobber.ncard_sdiff_child_le_branching S bfs i hsc

/-! ### 3. Newly Added and Newly Removed Bag-Vertex Claims (`cl:new-vertex-new`,
`cl:remove-vertex-new`) -/

/-- Claim (`\label{cl:new-vertex-new}`): if $t \in V(T_{i-1})$ and
$v \in \beta_{i+1}(t) \setminus \beta_i(t)$, then $v \in \beta_{i+1}(t^*)$ for every node $t^*$ on
the unique tree path between $t$ and $s_i$. -/
theorem claim_new_vertex_new {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {t t_star : S.I}
    (ht_prev : t ∈ bfsSubtreeVerts bfs i.1)
    (hsupp : t_star ∈ (S.hT.uniquePath t (bfs.equiv i)).support) {v : V}
    (hv : v ∈ exactSeqBags S bfs (i.1 + 1) t \ exactSeqBags S bfs i.1 t) :
    v ∈ exactSeqBags S bfs (i.1 + 1) t_star :=
  SimpleGraph.PlacementCopRobber.mem_exactSeqBags_succ_of_mem_uniquePath S bfs i ht_prev hsupp hv

/-- Claim (`\label{cl:remove-vertex-new}`): if $t \in V(T_{i-1})$ and
$v \in \beta_i(t) \setminus \beta_{i+1}(t)$, then $v \notin \beta_{i+1}(t^*)$ for every
$t^* \in V(T_{i-1})$ whose unique tree path to $s_i$ passes through $t$. -/
theorem claim_remove_vertex_new {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {t t_star : S.I}
    (ht_prev : t ∈ bfsSubtreeVerts bfs i.1) (ht_star_prev : t_star ∈ bfsSubtreeVerts bfs i.1)
    (hsupp : t ∈ (S.hT.uniquePath t_star (bfs.equiv i)).support) {v : V}
    (hv : v ∈ exactSeqBags S bfs i.1 t \ exactSeqBags S bfs (i.1 + 1) t) :
    v ∉ exactSeqBags S bfs (i.1 + 1) t_star :=
  SimpleGraph.PlacementCopRobber.notMem_exactSeqBags_succ_of_mem_uniquePath S bfs i ht_prev
    ht_star_prev hsupp hv

/-! ### 4. Greatest Common Ancestor, Vertex Exchange, `lem:depth`, and Conclusion `Corollary` -/

/-- Number of branching nodes on the root-to-$t$ path in a strategy tree. -/
noncomputable abbrev branchingCount {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (t : S.I) : ℕ := SimpleGraph.PlacementCopRobber.branchingCount S t

theorem branchingCount_root {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) : branchingCount S S.r = 0 :=
  SimpleGraph.PlacementCopRobber.branchingCount_root S

theorem branchingCount_of_isChild {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {p c : S.I} (hc : S.hT.IsChild S.r p c) :
    branchingCount S c = branchingCount S p + (if S.isBranching c = true then 1 else 0) :=
  SimpleGraph.PlacementCopRobber.branchingCount_of_isChild S hc

theorem branchingCount_le_q {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (t : S.I) : branchingCount S t ≤ q :=
  SimpleGraph.PlacementCopRobber.branchingCount_le_q S t

/-- Lemma (`\label{lem:depth}`, pointwise on $V(T_m)$): at every BFS step $m \le n_T$ and every
node $t \in V(T_m)$, $\mathrm{dp}(t; \beta_m) \le \mathrm{dp}(t; \beta)$. -/
theorem preTdNodeDepth_exactSeqBags_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {t : S.I} (ht : t ∈ bfsSubtreeVerts bfs m) :
    preTdNodeDepth S.hT S.r (exactSeqBags S bfs m) t ≤ preTdNodeDepth S.hT S.r S.bag t :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_exactSeqBags_le S bfs hm ht

/-- Lemma (`\label{lem:depth}`, global at $n_T$):
$\mathrm{dp}(T, r, \beta_{n_T}, \gamma_{n_T}) \le \mathrm{dp}(T, r, \beta, \gamma)$. -/
theorem preTdDepth_exactSeqBags_final_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    preTdDepth S.hT S.r (exactSeqBags S bfs bfs.n) ≤ preTdDepth S.hT S.r S.bag :=
  SimpleGraph.PlacementCopRobber.preTdDepth_exactSeqBags_final_le S bfs

/-- At step $n_T$, `exactSeqBags S bfs bfs.n` satisfies `HasPreTdDepthLe ... q`. -/
theorem hasPreTdDepthLe_exactSeqBags_final {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    HasPreTdDepthLe S.hT S.r (exactSeqBags S bfs bfs.n) q :=
  SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_exactSeqBags_final S bfs

/-- Pointwise branching bound: at step $n_T$, every node's pre-tree depth is bounded by the number
of branching nodes on its root-to-node path. -/
theorem preTdNodeDepth_exactSeqBags_final_le_branching {V : Type*} [Finite V] {G : SimpleGraph V}
    {k q : ℕ} (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) (t : S.I) :
    preTdNodeDepth S.hT S.r (exactSeqBags S bfs bfs.n) t ≤ branchingCount S t :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_exactSeqBags_final_le_branching S bfs t

/-- Section 7 Conclusion `Corollary` (L901–903):
$\mathrm{dp}(T, r, \beta_{n_T}, \gamma_{n_T}) \le
\max_{\ell \in L(T)} |\{t \in P_\ell \mid t \text{ is branching}\}|$. -/
theorem preTdDepth_exactSeqBags_final_le_max_leaf_branching {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (S : StrategyTreeData G k q) (bfs : BfsOrder S.hT S.r) :
    preTdDepth S.hT S.r (exactSeqBags S bfs bfs.n) ≤
      ⨆ ℓ : {ℓ : S.I // IsNonRootLeaf S.hT S.r ℓ}, branchingCount S ℓ.1 :=
  SimpleGraph.PlacementCopRobber.preTdDepth_exactSeqBags_final_le_max_leaf_branching S bfs

/-! ### 5. Exactness Theorem (`thm:exactness`) -/

/-- Exact pre-tree decomposition part of `\label{thm:exactness}` (L814): if the cop player wins
$\mathrm{CR}^k_q(G^\circ)$ on a finite graph $G$, then $G^\circ$ admits an exact pre-tree
decomposition on `Fin n` with bag sizes at most $k$ (width at most $k - 1$) and depth at most
$q$. -/
theorem exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hwin : IsEdgeCopWin (loopClosure G) k q) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
      (β_bag : Fin n → Set V) (γ : Fin n → Fin n → Set (Sym2 V)),
      IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ ∧
        HasPreTdWidthLe β_bag k ∧
        HasPreTdDepthLe hT r β_bag q :=
  SimpleGraph.PlacementCopRobber.exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure hwin

/-- Theorem (`\label{thm:exactness}`, L536–538 & L813–816): if the cop player wins
$\mathrm{CR}^k_q(G^\circ)$ on a finite graph $G$, then $G$ admits a tree decomposition of width at
most $k - 1$ (bag sizes at most $k$) and depth at most $q$ (`G.HasBoundedDepthTreewidth k q`). -/
theorem hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hwin : IsEdgeCopWin (loopClosure G) k q) :
    G.HasBoundedDepthTreewidth k q :=
  SimpleGraph.PlacementCopRobber.hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure hwin

end Papers.arxiv_2402_09139
