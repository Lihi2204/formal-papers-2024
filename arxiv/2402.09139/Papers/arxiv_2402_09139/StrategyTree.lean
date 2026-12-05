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

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.StrategyTree
public import Papers.arxiv_2402_09139.PreTreeDecomp
public import Papers.arxiv_2402_09139.EdgeCopGame

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Strategy Trees and Section 4 Observations

Formalizes Section 4 strategy trees (`\label{def:strat-tree}`), extraction from winning strategies
in $\mathrm{CR}^k_q(G^\circ)$, and `\label{obs:monotone-exact}`, `\label{obs:self-loops-gamma}`,
and `\label{obs:self-loops}` from `arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».StrategyTreeData`: rooted strategy tree on `loopClosure G`, with
  `root_edges_exact`, `branching_implies_place`, `branching_count_le`, `depth_le`, and
  `exists_leaf_cone_eq_singleton`.
* `Papers.«arxiv-2402.09139».StrategyTreeData.monotone_iff_exact`,
  `StrategyTreeData.strict_subset_of_not_exact`, `StrategyTreeData.selfLoops_gamma`,
  `StrategyTreeData.selfLoops_iff`: Section 4 monotonicity and self-loop observations.
* `Papers.«arxiv-2402.09139».exists_strict_step_of_edgeCopWinFrom`,
  `StrategyTreeData.of_isEdgeCopWin`: extraction from `IsEdgeCopWin (loopClosure G) k q`.
* `Papers.«arxiv-2402.09139».not_obs_selfLoops_gamma_at_leaf`: leaf counterexample for
  `\label{obs:self-loops-gamma}`.

## Source correspondence

* `\label{def:strat-tree}` (`arXiv:2402.09139v1`) — `StrategyTreeData`, `of_isEdgeCopWin`.
* `\label{obs:monotone-exact}` (`arXiv:2402.09139v1`) — `monotone_iff_exact`,
  `strict_subset_of_not_exact`.
* `\label{obs:self-loops-gamma}` (`arXiv:2402.09139v1`) — `selfLoops_gamma`,
  `not_obs_selfLoops_gamma_at_leaf`.
* `\label{obs:self-loops}` (`arXiv:2402.09139v1`) — `selfLoops_iff`.

## Formalization notes

* `\label{obs:self-loops-gamma}`: fails at captured leaves $\ell$ (vertices in $\beta(\ell)$ need
  not have $vv \in \gamma(\ell, p_\ell)$ and $\ell$ has no children); see `selfLoops_gamma` and
  `not_obs_selfLoops_gamma_at_leaf`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Strategy Tree Data (`def:strat-tree`) -/

/-- A strategy tree $(T, r, \beta, \gamma)$ for the edge-robber placement game on `loopClosure G`
with at most $k$ cops and placement budget $q$. -/
abbrev StrategyTreeData {V : Type*} (G : SimpleGraph V) (k q : ℕ) : Type _ :=
  SimpleGraph.PlacementCopRobber.StrategyTree G k q

namespace StrategyTreeData

/-- Every tree edge incident to the root of a strategy tree is exact. -/
theorem root_edges_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {c : S.I} (hc : S.hT.IsChild S.r S.r c) :
    IsExactEdge (loopClosure G) S.γ S.r c :=
  SimpleGraph.PlacementCopRobber.StrategyTree.root_edges_exact S hc

/-- Every branching node is a placement node. -/
theorem branching_implies_place {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {t : S.I} (h : S.isBranching t = true) :
    S.isPlace t = true := SimpleGraph.PlacementCopRobber.StrategyTree.branching_implies_place S h

/-- On any root-to-node path, the number of branching nodes is at most `q`. -/
theorem branching_count_le {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) (t : S.I) :
    ((@Finset.erase _ (Classical.decEq S.I)
      (@SimpleGraph.IsTree.ancestorFinset _ S.T S.hT (Classical.decEq S.I) S.r t) S.r).filter
      (fun s ↦ S.isBranching s = true)).card ≤ q :=
  SimpleGraph.PlacementCopRobber.StrategyTree.branching_count_le S t

/-- A strategy tree satisfies `HasPreTdDepthLe S.hT S.r S.bag q`. -/
theorem depth_le {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) : HasPreTdDepthLe S.hT S.r S.bag q :=
  SimpleGraph.PlacementCopRobber.StrategyTree.depth_le S

/-- Every edge $e \in E(G^\circ)$ lies in a unique singleton leaf cone $\gamma(p_\ell, \ell) =
\{e\}$ of some non-root leaf $\ell$. -/
theorem exists_leaf_cone_eq_singleton {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {e : Sym2 V} (he : e ∈ E(loopClosure G)) :
    ∃ ℓ : S.I, IsNonRootLeaf S.hT S.r ℓ ∧ S.γ (S.hT.treeParent S.r ℓ) ℓ = {e} :=
  SimpleGraph.PlacementCopRobber.StrategyTree.exists_leaf_cone_eq_singleton S he

/-! ### 2. Monotonicity and Self-Loop Observations (`obs:monotone-exact`, `obs:self-loops-gamma`,
`obs:self-loops`) -/

/-- Observation (`\label{obs:monotone-exact}`, part 1): for parent-child edge $pc$, $pc$ is exact
if and only if every edge component $\gamma^{\beta(c)}_e$ for $e \in \gamma(p, c)$ remains
contained in $\gamma(p, c)$. -/
theorem monotone_iff_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {p c : S.I} (hpc : S.hT.IsChild S.r p c) :
    IsExactEdge (loopClosure G) S.γ p c ↔
      ∀ e ∈ S.γ p c, edgeComponent (loopClosure G) (S.bag c) e ⊆ S.γ p c :=
  SimpleGraph.PlacementCopRobber.StrategyTree.monotone_iff_exact S hpc

/-- Observation (`\label{obs:monotone-exact}`, part 2): if $pc$ is not exact, then $c$ is a
non-placement internal node with $\beta(c) \subsetneq \beta(p)$. -/
theorem strict_subset_of_not_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {p c : S.I} (hpc : S.hT.IsChild S.r p c)
    (hnex : ¬ IsExactEdge (loopClosure G) S.γ p c) :
    S.isPlace c = false ∧ ¬ IsNonRootLeaf S.hT S.r c ∧ S.bag c ⊂ S.bag p :=
  SimpleGraph.PlacementCopRobber.StrategyTree.strict_subset_of_not_exact S hpc hnex

/-- Observation (`\label{obs:self-loops-gamma}`): at any non-leaf node $s$, for every
$v \in \beta(s)$, either $s \ne r$ and $vv \in \gamma(s, p_s)$, or $s$ has a child $c$ with
$\gamma(s, c) = \{vv\}$. -/
theorem selfLoops_gamma {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {s : S.I} (hnl : ¬ IsNonRootLeaf S.hT S.r s) {v : V}
    (hv : v ∈ S.bag s) :
    (s ≠ S.r ∧ s(v, v) ∈ S.γ s (S.hT.treeParent S.r s)) ∨
      ∃ c : S.I, S.hT.IsChild S.r s c ∧ S.γ s c = {s(v, v)} :=
  SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_gamma S hnl hv

/-- Observation (`\label{obs:self-loops}`): for any non-isolated vertex $v$ in $G$ and any node
$s$, $s$ has a child $c$ with $\gamma(s, c) = \{vv\}$ if and only if $s$ is a branching node and
`placedVertex s = some v`. -/
theorem selfLoops_iff {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTreeData G k q) {v : V} (hadj : ∃ u : V, G.Adj v u) (s : S.I) :
    (∃ c : S.I, S.hT.IsChild S.r s c ∧ S.γ s c = {s(v, v)}) ↔
      S.isBranching s = true ∧ S.placedVertex s = some v :=
  SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_iff S hadj s

end StrategyTreeData

/-! ### 3. Strategy Tree Extraction from `IsEdgeCopWin` (`def:strat-tree`) -/

/-- Strict-progress decomposition of a winning position `(X, e, rem)` in `loopClosure G` when `e`
is not yet captured by `X`: either a strict drop `X' ⊂ X` wins with the same budget, or a fresh
placement `v ∉ X` wins with strictly smaller budget `m` (`m + 1 ≤ rem`). -/
theorem exists_strict_step_of_edgeCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {e : Sym2 V} {rem : ℕ} (hwin : EdgeCopWinFrom (loopClosure G) k X e rem)
    (he : e ∈ E(loopClosure G)) (hnc : ¬ IsCapturedBy (loopClosure G) X e) :
    (∃ X' ⊂ X, X'.Finite ∧ X'.ncard ≤ k ∧
      ∀ e' ∈ edgeComponent (loopClosure G) X' e, ¬ IsCapturedBy (loopClosure G) X' e' →
        EdgeCopWinFrom (loopClosure G) k X' e' rem) ∨
    (∃ (m : ℕ) (v : V), m + 1 ≤ rem ∧ v ∉ X ∧ (insert v X).Finite ∧ (insert v X).ncard ≤ k ∧
      ∀ e' ∈ edgeComponent (loopClosure G) X e, ¬ IsCapturedBy (loopClosure G) (insert v X) e' →
        EdgeCopWinFrom (loopClosure G) k (insert v X) e' m) :=
  SimpleGraph.PlacementCopRobber.exists_strict_step_of_edgeCopWinFrom hwin he hnc

/-- Extraction of a strategy tree from a winning strategy in `IsEdgeCopWin (loopClosure G) k q`
(`\label{def:strat-tree}`). -/
theorem StrategyTreeData.of_isEdgeCopWin {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (hwin : IsEdgeCopWin (loopClosure G) k q) : Nonempty (StrategyTreeData G k q) :=
  SimpleGraph.PlacementCopRobber.StrategyTree.of_isEdgeCopWin hwin

/-! ### 4. Leaf Counterexample for Self-Loop Observation (`obs:self-loops-gamma`) -/

/-- Counterexample showing `\label{obs:self-loops-gamma}` fails at a captured leaf: on
`completeGraph (Fin 2)` with `(k, q) = (2, 2)`, there is a strategy tree and a non-root leaf $\ell$
such that $v \in \beta(\ell)$ has $s(v, v) \notin \gamma(\ell, p_\ell)$ and $\ell$ has no
children. -/
theorem not_obs_selfLoops_gamma_at_leaf :
    ∃ (S : StrategyTreeData (completeGraph (Fin 2)) 2 2) (ℓ : S.I) (v : Fin 2),
      IsNonRootLeaf S.hT S.r ℓ ∧ v ∈ S.bag ℓ ∧
        s(v, v) ∉ S.γ ℓ (S.hT.treeParent S.r ℓ) ∧
        ¬ ∃ c : S.I, S.hT.IsChild S.r ℓ c ∧ S.γ ℓ c = {s(v, v)} := by
  have hwin : IsEdgeCopWin (loopClosure (completeGraph (Fin 2))) 2 2 := by
    rw [isEdgeCopWin_iff]; intro e _
    refine .place (0 : Fin 2) (Set.toFinite _) (by simp) fun e' _ _ ↦ ?_
    refine .place (1 : Fin 2) (Set.toFinite _) (by simp) fun e'' _ hnc ↦ False.elim <| hnc ?_
    rw [SimpleGraph.PlacementCopRobber.isCapturedBy_iff]; intro w _; fin_cases w <;> simp
  obtain ⟨S⟩ := StrategyTreeData.of_isEdgeCopWin hwin
  obtain ⟨ℓ, hℓ, heq⟩ := S.exists_leaf_cone_eq_singleton (e := s((0 : Fin 2), 0)) (by simp)
  let p := S.hT.treeParent S.r ℓ
  have hdiff : S.γ ℓ p = E(loopClosure (completeGraph (Fin 2))) \ {s((0 : Fin 2), 0)} := by
    rw [S.preTD.cone_eq_sdiff_of_isExactEdge (S.hT.adj_treeParent (isNonRootLeaf_iff.mp hℓ).1)
      (S.leaf_exact ℓ hℓ), heq]
  have hv_bag : (0 : Fin 2) ∈ S.bag ℓ := by
    apply S.preTD.boundary_subset ℓ
    rw [SimpleGraph.PlacementCopRobber.nodePartBoundary_of_isNonRootLeaf hℓ,
      hdiff, SimpleGraph.PlacementCopRobber.edgeBoundary_sdiff_self]
    exact mem_edgeBoundary_loopClosure_singleton_loop_iff.mpr ⟨rfl, 1, by simp⟩
  refine ⟨S, ℓ, 0, hℓ, hv_bag, ?_, fun ⟨c, hlc, _⟩ ↦ hℓ.not_isChild hlc⟩
  rw [hdiff]; simp

end Papers.arxiv_2402_09139
