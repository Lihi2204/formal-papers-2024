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

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.PreTreeDecomp
public import Papers.arxiv_2402_09139.Partitions

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Pre-Tree Decompositions and Exactness

This module formalizes Lemma 2 (`\label{lem:tdec-conn}`), the pre-tree decomposition
definitions (`\label{sec:predec}`), and the exactness observations (`\label{obs:exact-path}`,
`\label{obs:exact-subtree}`, `\label{obs:exact-subtree-depth}`) of `arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».connected_induce_bagFiber`
* `Papers.«arxiv-2402.09139».IsNonRootLeaf`, `Papers.«arxiv-2402.09139».IsNodeConePartition`,
  `Papers.«arxiv-2402.09139».nodePartBoundary`, `Papers.«arxiv-2402.09139».nodeEdgePartition`
* `neighborSet_root_eq_children`, `neighborSet_eq_insert_treeParent`,
  `treeParent_notMem_children`: rooted-tree neighborhood helpers for `(PT3)`.
* `Papers.«arxiv-2402.09139».IsPreTreeDecomp`, `Papers.«arxiv-2402.09139».IsExactEdge`,
  `Papers.«arxiv-2402.09139».IsExactPreTreeDecomp`
* `Papers.«arxiv-2402.09139».HasPreTdWidthLe`, `Papers.«arxiv-2402.09139».preTdMaxBagSize`,
  `Papers.«arxiv-2402.09139».preTdWidth`, `Papers.«arxiv-2402.09139».preTdNodeDepth`,
  `Papers.«arxiv-2402.09139».preTdDepth`, `Papers.«arxiv-2402.09139».HasPreTdDepthLe`
* `Papers.«arxiv-2402.09139».cone_subset_of_adj_ne_of_isExactEdge`,
  `Papers.«arxiv-2402.09139».exact_path_cones_antitone`
* `Papers.«arxiv-2402.09139».exact_subtree_leaf_cones_partition`,
  `Papers.«arxiv-2402.09139».not_exact_subtree_partition_without_child_complete`
* `Papers.«arxiv-2402.09139».preconnected_induce_nodePartBoundary_of_exact_subtree`,
  `Papers.«arxiv-2402.09139».sum_nodePartBoundary_sdiff_eq_ncard_iUnion`

## Source correspondence

* `\label{lem:tdec-conn}` (`arXiv:2402.09139v1`) — `connected_induce_bagFiber`.
* `\label{sec:predec}` definitions — `IsNonRootLeaf`, `IsNodeConePartition`, `nodePartBoundary`,
  `nodeEdgePartition`, `IsPreTreeDecomp`, `IsExactEdge`, `IsExactPreTreeDecomp`,
  `HasPreTdWidthLe`, `preTdMaxBagSize`, `preTdWidth`, `preTdNodeDepth`, `preTdDepth`,
  `HasPreTdDepthLe`.
* `\label{obs:exact-subtree}` — `exact_subtree_leaf_cones_partition`,
  `exact_leaf_cones_partition`, `not_exact_subtree_partition_without_child_complete`.
* `\label{obs:exact-subtree-depth}` — `preconnected_induce_nodePartBoundary_of_exact_subtree`,
  `sum_nodePartBoundary_sdiff_eq_ncard_iUnion`.
* `\label{obs:exact-path}` — `cone_subset_of_adj_ne_of_isExactEdge`,
  `exact_path_cones_antitone`.

## Formalization notes

* Leaf definition on rooted trees: the preliminaries define $L(T) = \{v \mid |N(v)| = 1\}$,
  which classifies a degree-$1$ root as a leaf without a parent in `(PT3)`. `IsNonRootLeaf`
  (`t ≠ r ∧ hT.children r t = ∅`) isolates non-root leaves, each having a unique parent.
* `\label{obs:exact-subtree}`: leaf cones of an exact rooted subtree $S$ partition $E(H)$ when
  $S$ is child-complete at its internal nodes and has a root child whenever $E(H) \ne \emptyset$;
  see `not_exact_subtree_partition_without_child_complete`.
* `\label{lem:tw-ptw}`: the equivalence and its formalization note are documented in
  `Papers/arxiv-2402.09139/PreTreeDecompEquiv.lean`.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Connected Subtrees of Tree Decompositions (`lem:tdec-conn`) -/

/-- For a connected subset $U \subseteq V(G)$ and a tree decomposition $(T, X)$ of $G$, the
induced subgraph $T[\{t \mid U \cap X(t) \ne \emptyset\}]$ is connected. -/
theorem connected_induce_bagFiber {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {U : Set V} (hTD : G.IsTreeDecomposition T X)
    (hU : (G.induce U).Connected) : (T.induce {t : I | (U ∩ X t).Nonempty}).Connected :=
  SimpleGraph.PlacementCopRobber.connected_induce_bagFiber hTD hU

/-! ### 2. Non-Root Leaves and Node Cone Partitions -/

/-- A vertex $t$ of a rooted tree $(T, r)$ is a non-root leaf if $t \ne r$ and it has no
children. -/
abbrev IsNonRootLeaf {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r t : I) : Prop :=
  SimpleGraph.PlacementCopRobber.IsNonRootLeaf hT r t

theorem isNonRootLeaf_def {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r t : I) :
    IsNonRootLeaf hT r t = (t ≠ r ∧ hT.children r t = ∅) :=
  SimpleGraph.PlacementCopRobber.isNonRootLeaf_def hT r t

theorem isNonRootLeaf_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r t : I} :
    IsNonRootLeaf hT r t ↔ t ≠ r ∧ hT.children r t = ∅ :=
  SimpleGraph.PlacementCopRobber.isNonRootLeaf_iff

theorem not_isNonRootLeaf_root {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    ¬ IsNonRootLeaf hT r r := SimpleGraph.PlacementCopRobber.not_isNonRootLeaf_root hT r

theorem IsNonRootLeaf.not_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r t c : I}
    (h : IsNonRootLeaf hT r t) : ¬ hT.IsChild r t c :=
  SimpleGraph.PlacementCopRobber.IsNonRootLeaf.not_isChild h

theorem isNonRootLeaf_iff_forall_not_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r t : I} : IsNonRootLeaf hT r t ↔ t ≠ r ∧ ∀ c : I, ¬ hT.IsChild r t c :=
  SimpleGraph.PlacementCopRobber.isNonRootLeaf_iff_forall_not_isChild

/-- At the root $r$, `T.neighborSet r = hT.children r r`. -/
theorem neighborSet_root_eq_children {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    T.neighborSet r = hT.children r r :=
  SimpleGraph.PlacementCopRobber.neighborSet_root_eq_children hT r

/-- For $t \ne r$, `T.neighborSet t = insert (hT.treeParent r t) (hT.children r t)`. -/
theorem neighborSet_eq_insert_treeParent {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r t : I} (ht : t ≠ r) :
    T.neighborSet t = insert (hT.treeParent r t) (hT.children r t) :=
  SimpleGraph.PlacementCopRobber.neighborSet_eq_insert_treeParent hT ht

/-- The parent of $t \ne r$ is never a child of $t$. -/
theorem treeParent_notMem_children {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {r t : I}
    (ht : t ≠ r) : hT.treeParent r t ∉ hT.children r t :=
  SimpleGraph.PlacementCopRobber.treeParent_notMem_children hT ht

/-- The neighbor set of a non-root leaf $\ell$ is $\{p_\ell\}$. -/
theorem IsNonRootLeaf.neighborSet_eq_singleton {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r ℓ : I} (hℓ : IsNonRootLeaf hT r ℓ) : T.neighborSet ℓ = {hT.treeParent r ℓ} :=
  SimpleGraph.PlacementCopRobber.IsNonRootLeaf.neighborSet_eq_singleton hℓ

/-- Node-level cone partition condition `(PT3)` at $t \in V(T)$. -/
abbrev IsNodeConePartition {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) : Prop :=
  SimpleGraph.PlacementCopRobber.IsNodeConePartition H hT r γ t

theorem isNodeConePartition_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I) :
    IsNodeConePartition H hT r γ t =
      ((IsNonRootLeaf hT r t → γ t (hT.treeParent r t) ⊆ E(H)) ∧
        (¬ IsNonRootLeaf hT r t →
          (∀ u ∈ T.neighborSet t, γ t u ⊆ E(H)) ∧
            (T.neighborSet t).PairwiseDisjoint (γ t) ∧
            (⋃ u ∈ T.neighborSet t, γ t u) = E(H))) :=
  SimpleGraph.PlacementCopRobber.isNodeConePartition_def H hT r γ t

theorem isNodeConePartition_of_isNonRootLeaf {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (ht : IsNonRootLeaf hT r t) :
    IsNodeConePartition H hT r γ t ↔ γ t (hT.treeParent r t) ⊆ E(H) :=
  SimpleGraph.PlacementCopRobber.isNodeConePartition_of_isNonRootLeaf ht

theorem isNodeConePartition_of_not_isNonRootLeaf {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (ht : ¬ IsNonRootLeaf hT r t) :
    IsNodeConePartition H hT r γ t ↔
      (∀ u ∈ T.neighborSet t, γ t u ⊆ E(H)) ∧
        (T.neighborSet t).PairwiseDisjoint (γ t) ∧
        (⋃ u ∈ T.neighborSet t, γ t u) = E(H) :=
  SimpleGraph.PlacementCopRobber.isNodeConePartition_of_not_isNonRootLeaf ht

/-- Under `IsNodeConePartition`, every outgoing cone $\gamma(t, u)$ lies in $E(H)$. -/
theorem IsNodeConePartition.cone_subset_edgeSet {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) : γ t u ⊆ E(H) :=
  SimpleGraph.PlacementCopRobber.IsNodeConePartition.cone_subset_edgeSet hp hadj

/-- Under `IsNodeConePartition`, outgoing cones over `T.neighborSet t` are pairwise disjoint. -/
theorem IsNodeConePartition.pairwiseDisjoint {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (hp : IsNodeConePartition H hT r γ t) : (T.neighborSet t).PairwiseDisjoint (γ t) :=
  SimpleGraph.PlacementCopRobber.IsNodeConePartition.pairwiseDisjoint hp

theorem IsNodeConePartition.disjoint_of_adj_ne {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t u v : I}
    (hp : IsNodeConePartition H hT r γ t) (hu : T.Adj t u) (hv : T.Adj t v) (hne : u ≠ v) :
    Disjoint (γ t u) (γ t v) :=
  SimpleGraph.PlacementCopRobber.IsNodeConePartition.disjoint_of_adj_ne hp hu hv hne

theorem IsNodeConePartition.biUnion_eq_of_not_isNonRootLeaf {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (hp : IsNodeConePartition H hT r γ t) (ht : ¬ IsNonRootLeaf hT r t) :
    (⋃ u ∈ T.neighborSet t, γ t u) = E(H) :=
  SimpleGraph.PlacementCopRobber.IsNodeConePartition.biUnion_eq_of_not_isNonRootLeaf hp ht

/-- The vertex boundary $\delta(\pi_t)$ of the node partition $\pi_t$ at $t \in V(T)$. -/
abbrev nodePartBoundary {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) : Set V :=
  SimpleGraph.PlacementCopRobber.nodePartBoundary H hT r γ t

theorem nodePartBoundary_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) :
    nodePartBoundary H hT r γ t =
      {v : V | (IsNonRootLeaf hT r t ∧ v ∈ edgeBoundary H (γ t (hT.treeParent r t))) ∨
        (¬ IsNonRootLeaf hT r t ∧ ∃ u ∈ T.neighborSet t, v ∈ edgeBoundary H (γ t u))} :=
  SimpleGraph.PlacementCopRobber.nodePartBoundary_def H hT r γ t

/-- At every node $t$, `nodePartBoundary H hT r γ t = ⋃ u ∈ T.neighborSet t, δ_H(γ t u)`. -/
theorem nodePartBoundary_eq_biUnion {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I) :
    nodePartBoundary H hT r γ t = ⋃ u ∈ T.neighborSet t, edgeBoundary H (γ t u) :=
  SimpleGraph.PlacementCopRobber.nodePartBoundary_eq_biUnion H hT r γ t

theorem mem_nodePartBoundary_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} {v : V} :
    v ∈ nodePartBoundary H hT r γ t ↔ ∃ u, T.Adj t u ∧ v ∈ edgeBoundary H (γ t u) :=
  SimpleGraph.PlacementCopRobber.mem_nodePartBoundary_iff

theorem nodePartBoundary_of_isNonRootLeaf {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (ht : IsNonRootLeaf hT r t) :
    nodePartBoundary H hT r γ t = edgeBoundary H (γ t (hT.treeParent r t)) :=
  SimpleGraph.PlacementCopRobber.nodePartBoundary_of_isNonRootLeaf ht

theorem edgeBoundary_subset_nodePartBoundary {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) {t u : I} (hadj : T.Adj t u) :
    edgeBoundary H (γ t u) ⊆ nodePartBoundary H hT r γ t :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_subset_nodePartBoundary H hT r γ hadj

/-- Concrete `SetPartition E(H)` witness $\pi_t$ at node $t$ on a finite tree. -/
noncomputable abbrev nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) : SetPartition E(H) :=
  SimpleGraph.PlacementCopRobber.nodeEdgePartition H hT r γ t hp

/-- Index in `nodeEdgePartition` corresponding to a neighbor $u$ of $t$. -/
noncomputable abbrev nodeEdgePartitionIdx {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u : I} (hadj : T.Adj t u) :
    Fin (nodeEdgePartition H hT r γ t hp).size :=
  SimpleGraph.PlacementCopRobber.nodeEdgePartitionIdx H hT r γ t hp hadj

theorem nodeEdgePartition_parts_idx {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u : I} (hadj : T.Adj t u) :
    (nodeEdgePartition H hT r γ t hp).parts
        (nodeEdgePartitionIdx H hT r γ t hp hadj) = γ t u :=
  SimpleGraph.PlacementCopRobber.nodeEdgePartition_parts_idx H hT r γ t hp hadj

theorem nodeEdgePartitionIdx_ne_of_ne {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u w : I} (hadj_u : T.Adj t u) (hadj_w : T.Adj t w)
    (hne : u ≠ w) :
    nodeEdgePartitionIdx H hT r γ t hp hadj_u ≠ nodeEdgePartitionIdx H hT r γ t hp hadj_w :=
  SimpleGraph.PlacementCopRobber.nodeEdgePartitionIdx_ne_of_ne H hT r γ t hp hadj_u hadj_w hne

theorem partBoundary_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) :
    partBoundary H (nodeEdgePartition H hT r γ t hp) = nodePartBoundary H hT r γ t :=
  SimpleGraph.PlacementCopRobber.partBoundary_nodeEdgePartition H hT r γ t hp

theorem partWidth_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) :
    partWidth H (nodeEdgePartition H hT r γ t hp) = (nodePartBoundary H hT r γ t).ncard :=
  SimpleGraph.PlacementCopRobber.partWidth_nodeEdgePartition H hT r γ t hp

/-- Extending `nodeEdgePartition` at neighbor $u$ by $F$ gives `nodePartBoundary H hT r γ' t`. -/
theorem partBoundary_extend_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) {γ γ' : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) (F : Set β)
    (hu : γ' t u = (γ t u ∪ F) ∩ E(H))
    (hne : ∀ w, T.Adj t w → w ≠ u → γ' t w = γ t w \ F) :
    partBoundary H
        ((nodeEdgePartition H hT r γ t hp).extend
          (nodeEdgePartitionIdx H hT r γ t hp hadj) F) =
      nodePartBoundary H hT r γ' t :=
  SimpleGraph.PlacementCopRobber.partBoundary_extend_nodeEdgePartition H hT r hp hadj F hu hne

theorem partWidth_extend_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) {γ γ' : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) (F : Set β)
    (hu : γ' t u = (γ t u ∪ F) ∩ E(H))
    (hne : ∀ w, T.Adj t w → w ≠ u → γ' t w = γ t w \ F) :
    partWidth H
        ((nodeEdgePartition H hT r γ t hp).extend
          (nodeEdgePartitionIdx H hT r γ t hp hadj) F) =
      (nodePartBoundary H hT r γ' t).ncard :=
  SimpleGraph.PlacementCopRobber.partWidth_extend_nodeEdgePartition H hT r hp hadj F hu hne

/-! ### 3. Pre-Tree Decompositions, Exactness, Width, and Depth -/

/-- A rooted pre-tree decomposition $(T, r, \beta, \gamma)$ of $H$ satisfying `(PT1)`–`(PT4)`. -/
abbrev IsPreTreeDecomp {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (γ : I → I → Set β) : Prop :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp H hT r β_bag γ

theorem IsPreTreeDecomp.nodePartBoundary_root_eq_empty {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) : nodePartBoundary H hT r γ r = ∅ :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.nodePartBoundary_root_eq_empty hP

theorem IsPreTreeDecomp.cone_subset_edgeSet {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t) : γ s t ⊆ E(H) :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.cone_subset_edgeSet hP hadj

/-- An edge $st \in E(T)$ is *exact* if $\gamma(s, t) \cup \gamma(t, s) = E(H)$. -/
abbrev IsExactEdge {V β I : Type*} (H : Graph V β) (γ : I → I → Set β) (s t : I) : Prop :=
  SimpleGraph.PlacementCopRobber.IsExactEdge H γ s t

theorem isExactEdge_def {V β I : Type*} (H : Graph V β) (γ : I → I → Set β) (s t : I) :
    IsExactEdge H γ s t = (γ s t ∪ γ t s = E(H)) :=
  SimpleGraph.PlacementCopRobber.isExactEdge_def H γ s t

theorem isExactEdge_iff {V β I : Type*} {H : Graph V β} {γ : I → I → Set β} {s t : I} :
    IsExactEdge H γ s t ↔ γ s t ∪ γ t s = E(H) := SimpleGraph.PlacementCopRobber.isExactEdge_iff

theorem IsExactEdge.symm {V β I : Type*} {H : Graph V β} {γ : I → I → Set β} {s t : I}
    (h : IsExactEdge H γ s t) : IsExactEdge H γ t s :=
  SimpleGraph.PlacementCopRobber.IsExactEdge.symm h

theorem IsPreTreeDecomp.cone_eq_sdiff_of_isExactEdge {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t)
    (hex : IsExactEdge H γ s t) : γ t s = E(H) \ γ s t :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.cone_eq_sdiff_of_isExactEdge hP hadj hex

theorem IsPreTreeDecomp.edgeBoundary_eq_of_isExactEdge {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t)
    (hex : IsExactEdge H γ s t) : edgeBoundary H (γ s t) = edgeBoundary H (γ t s) :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.edgeBoundary_eq_of_isExactEdge hP hadj hex

/-- A pre-tree decomposition is *exact* if every edge is exact and $\beta(t) = \delta(\pi_t)$
for all $t$. -/
abbrev IsExactPreTreeDecomp {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (γ : I → I → Set β) : Prop :=
  SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp H hT r β_bag γ

theorem isExactPreTreeDecomp_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (β_bag : I → Set V) (γ : I → I → Set β) :
    IsExactPreTreeDecomp H hT r β_bag γ =
      (IsPreTreeDecomp H hT r β_bag γ ∧
        (∀ s t : I, T.Adj s t → IsExactEdge H γ s t) ∧
        (∀ t : I, β_bag t = nodePartBoundary H hT r γ t)) :=
  SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_def H hT r β_bag γ

theorem isExactPreTreeDecomp_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β} :
    IsExactPreTreeDecomp H hT r β_bag γ ↔
      IsPreTreeDecomp H hT r β_bag γ ∧
        (∀ s t : I, T.Adj s t → IsExactEdge H γ s t) ∧
        (∀ t : I, β_bag t = nodePartBoundary H hT r γ t) :=
  SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_iff

theorem IsExactPreTreeDecomp.isPreTreeDecomp {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) : IsPreTreeDecomp H hT r β_bag γ :=
  SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.isPreTreeDecomp h

theorem IsExactPreTreeDecomp.isExactEdge {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t) :
    IsExactEdge H γ s t := SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.isExactEdge h hadj

theorem IsExactPreTreeDecomp.bag_eq_nodePartBoundary {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) (t : I) :
    β_bag t = nodePartBoundary H hT r γ t :=
  SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.bag_eq_nodePartBoundary h t

/-- Bag-size bound $\max_t |\beta(t)| \le k$ (width $\le k - 1$). -/
abbrev HasPreTdWidthLe {I V : Type*} (β_bag : I → Set V) (k : ℕ) : Prop :=
  SimpleGraph.PlacementCopRobber.HasPreTdWidthLe β_bag k

theorem hasPreTdWidthLe_def {I V : Type*} (β_bag : I → Set V) (k : ℕ) :
    HasPreTdWidthLe β_bag k = (∀ t : I, (β_bag t).Finite ∧ (β_bag t).ncard ≤ k) :=
  SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_def β_bag k

theorem hasPreTdWidthLe_iff {I V : Type*} {β_bag : I → Set V} {k : ℕ} :
    HasPreTdWidthLe β_bag k ↔ ∀ t : I, (β_bag t).Finite ∧ (β_bag t).ncard ≤ k :=
  SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_iff

/-- Maximum bag size $\max_{t \in V(T)} |\beta(t)|$. -/
noncomputable abbrev preTdMaxBagSize {I V : Type*} (β_bag : I → Set V) : ℕ :=
  SimpleGraph.PlacementCopRobber.preTdMaxBagSize β_bag

theorem preTdMaxBagSize_def {I V : Type*} (β_bag : I → Set V) :
    preTdMaxBagSize β_bag = ⨆ t : I, (β_bag t).ncard :=
  SimpleGraph.PlacementCopRobber.preTdMaxBagSize_def β_bag

theorem preTdMaxBagSize_le_iff {I V : Type*} [Finite I] {β_bag : I → Set V} {k : ℕ} :
    preTdMaxBagSize β_bag ≤ k ↔ ∀ t : I, (β_bag t).ncard ≤ k :=
  SimpleGraph.PlacementCopRobber.preTdMaxBagSize_le_iff

/-- Width $\mathrm{wd}(T, r, \beta, \gamma) = \max_{t \in V(T)} |\beta(t)| - 1$. -/
noncomputable abbrev preTdWidth {I V : Type*} (β_bag : I → Set V) : ℕ :=
  SimpleGraph.PlacementCopRobber.preTdWidth β_bag

theorem preTdWidth_def {I V : Type*} (β_bag : I → Set V) :
    preTdWidth β_bag = preTdMaxBagSize β_bag - 1 :=
  SimpleGraph.PlacementCopRobber.preTdWidth_def β_bag

/-- On a finite vertex type and for $k \ge 1$, `preTdWidth β_bag ≤ k - 1` is equivalent to
`HasPreTdWidthLe β_bag k`. -/
theorem preTdWidth_le_sub_one_iff_hasPreTdWidthLe {I V : Type*} [Finite I] [Finite V]
    {β_bag : I → Set V} {k : ℕ} (hk : 1 ≤ k) :
    preTdWidth β_bag ≤ k - 1 ↔ HasPreTdWidthLe β_bag k :=
  SimpleGraph.PlacementCopRobber.preTdWidth_le_sub_one_iff_hasPreTdWidthLe hk

/-- Cumulative root-to-node bag-increment sum
$\sum_{s \in P_t \setminus \{r\}} |\beta(s) \setminus \beta(p_s)|$. -/
noncomputable abbrev preTdNodeDepth {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (t : I) : ℕ := SimpleGraph.PlacementCopRobber.preTdNodeDepth hT r β_bag t

theorem preTdNodeDepth_eq_sum {I V : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (t : I) :
    preTdNodeDepth hT r β_bag t =
      ∑ s ∈ (hT.ancestorFinset r t).erase r, (β_bag s \ β_bag (hT.treeParent r s)).ncard :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_eq_sum hT r β_bag t

theorem preTdNodeDepth_root {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : preTdNodeDepth hT r β_bag r = 0 :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_root hT r β_bag

theorem preTdNodeDepth_of_ne_root {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) {t : I} (ht : t ≠ r) :
    preTdNodeDepth hT r β_bag t =
      preTdNodeDepth hT r β_bag (hT.treeParent r t) +
        (β_bag t \ β_bag (hT.treeParent r t)).ncard :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_of_ne_root hT r β_bag ht

theorem preTdNodeDepth_of_isChild {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) {p c : I} (hc : hT.IsChild r p c) :
    preTdNodeDepth hT r β_bag c = preTdNodeDepth hT r β_bag p + (β_bag c \ β_bag p).ncard :=
  SimpleGraph.PlacementCopRobber.preTdNodeDepth_of_isChild hT r β_bag hc

/-- Depth $\mathrm{dp}(T, r, \beta, \gamma) = \max_{t \in V(T)} \mathrm{preTdNodeDepth}(t)$. -/
noncomputable abbrev preTdDepth {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : ℕ := SimpleGraph.PlacementCopRobber.preTdDepth hT r β_bag

theorem preTdDepth_def {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : preTdDepth hT r β_bag = ⨆ t : I, preTdNodeDepth hT r β_bag t :=
  SimpleGraph.PlacementCopRobber.preTdDepth_def hT r β_bag

/-- Depth bound predicate `∀ t, preTdNodeDepth hT r β_bag t ≤ q`. -/
abbrev HasPreTdDepthLe {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (q : ℕ) : Prop :=
  SimpleGraph.PlacementCopRobber.HasPreTdDepthLe hT r β_bag q

theorem hasPreTdDepthLe_def {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (q : ℕ) :
    HasPreTdDepthLe hT r β_bag q = (∀ t : I, preTdNodeDepth hT r β_bag t ≤ q) :=
  SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_def hT r β_bag q

theorem hasPreTdDepthLe_iff {I V : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {q : ℕ} :
    HasPreTdDepthLe hT r β_bag q ↔ ∀ t : I, preTdNodeDepth hT r β_bag t ≤ q :=
  SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_iff

theorem preTdDepth_le_iff {I V : Type*} [Finite I] {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {q : ℕ} :
    preTdDepth hT r β_bag ≤ q ↔ HasPreTdDepthLe hT r β_bag q :=
  SimpleGraph.PlacementCopRobber.preTdDepth_le_iff

/-! ### 4. Exact Paths, Exact Subtrees, and Boundary Connectivity (`obs:exact-path`,
`obs:exact-subtree`, `obs:exact-subtree-depth`) -/

/-- Single-step cone antitonicity (`\label{obs:exact-path}`). -/
theorem cone_subset_of_adj_ne_of_isExactEdge {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s₁ s₂ s₃ : I} (hadj₁ : T.Adj s₁ s₂)
    (hadj₂ : T.Adj s₂ s₃) (hne : s₁ ≠ s₃) (hex : IsExactEdge H γ s₁ s₂) :
    γ s₂ s₃ ⊆ γ s₁ s₂ :=
  SimpleGraph.PlacementCopRobber.cone_subset_of_adj_ne_of_isExactEdge hP hadj₁ hadj₂ hne hex

/-- Path cone antitonicity (`\label{obs:exact-path}`). -/
theorem exact_path_cones_antitone {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w : I} {p : T.Walk u w} (hp : p.IsPath)
    (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.length) :
    γ (p.getVert j) (p.getVert (j + 1)) ⊆ γ (p.getVert i) (p.getVert (i + 1)) :=
  SimpleGraph.PlacementCopRobber.exact_path_cones_antitone hP hp hex hij hj

/-- Along a nontrivial exact path $p : u \leadsto w$,
$\gamma(p.\mathrm{penultimate}, w) \subseteq \gamma(u, p.\mathrm{snd})$. -/
theorem cone_penultimate_subset_cone_snd_of_isPath {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w : I} {p : T.Walk u w} (hp : p.IsPath)
    (hne : u ≠ w) (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y) :
    γ p.penultimate w ⊆ γ u p.snd :=
  SimpleGraph.PlacementCopRobber.cone_penultimate_subset_cone_snd_of_isPath hP hp hne hex

/-- Along a nontrivial exact path $p : u \leadsto w$, for any neighbor $z$ of $w$ other than
$p.\mathrm{penultimate}$, $\gamma(w, z) \subseteq \gamma(u, p.\mathrm{snd})$. -/
theorem cone_adj_subset_cone_snd_of_isPath {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w z : I} {p : T.Walk u w} (hp : p.IsPath)
    (hne : u ≠ w) (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y)
    (hadj : T.Adj w z) (hz : z ≠ p.penultimate) :
    γ w z ⊆ γ u p.snd :=
  SimpleGraph.PlacementCopRobber.cone_adj_subset_cone_snd_of_isPath hP hp hne hex hadj hz

/-- Non-root leaves of a rooted subtree vertex set $S \subseteq V(T)$. -/
abbrev subtreeLeaves {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (S : Set I) : Set I :=
  SimpleGraph.PlacementCopRobber.subtreeLeaves hT r S

theorem subtreeLeaves_def {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (S : Set I) :
    subtreeLeaves hT r S = {ℓ ∈ S | ℓ ≠ r ∧ ∀ c ∈ S, ¬ hT.IsChild r ℓ c} :=
  SimpleGraph.PlacementCopRobber.subtreeLeaves_def hT r S

theorem mem_subtreeLeaves_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {S : Set I} {ℓ : I} :
    ℓ ∈ subtreeLeaves hT r S ↔ ℓ ∈ S ∧ ℓ ≠ r ∧ ∀ c ∈ S, ¬ hT.IsChild r ℓ c :=
  SimpleGraph.PlacementCopRobber.mem_subtreeLeaves_iff

theorem subtreeLeaves_univ {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    subtreeLeaves hT r Set.univ = {ℓ : I | IsNonRootLeaf hT r ℓ} :=
  SimpleGraph.PlacementCopRobber.subtreeLeaves_univ hT r

/-- Leaf-cone partition on child-complete exact rooted subtrees (`\label{obs:exact-subtree}`). -/
theorem exact_subtree_leaf_cones_partition {V β I : Type*} [Finite I] {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I} (hr : r ∈ S)
    (hparent : ∀ ⦃t : I⦄, t ∈ S → t ≠ r → hT.treeParent r t ∈ S)
    (hchild : ∀ ⦃t : I⦄, t ∈ S → (∃ c ∈ S, hT.IsChild r t c) → hT.children r t ⊆ S)
    (hroot : E(H) = ∅ ∨ ∃ c ∈ S, hT.IsChild r r c)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) :
    (∀ ℓ ∈ subtreeLeaves hT r S, γ (hT.treeParent r ℓ) ℓ ⊆ E(H)) ∧
      ((subtreeLeaves hT r S).PairwiseDisjoint fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
      (⋃ ℓ ∈ subtreeLeaves hT r S, γ (hT.treeParent r ℓ) ℓ) = E(H) :=
  SimpleGraph.PlacementCopRobber.exact_subtree_leaf_cones_partition hP hr hparent hchild hroot hex

/-- Specialization of `exact_subtree_leaf_cones_partition` to $S = V(T)$. -/
theorem exact_leaf_cones_partition {V β I : Type*} [Finite I] {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hEx : IsExactPreTreeDecomp H hT r β_bag γ) :
    ({ℓ : I | IsNonRootLeaf hT r ℓ}.PairwiseDisjoint fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
      (⋃ ℓ ∈ {ℓ : I | IsNonRootLeaf hT r ℓ}, γ (hT.treeParent r ℓ) ℓ) = E(H) :=
  SimpleGraph.PlacementCopRobber.exact_leaf_cones_partition hEx

/-- Counterexample showing child-completeness cannot be omitted from
`exact_subtree_leaf_cones_partition` (`\label{obs:exact-subtree}` discrepancy): on
`loopClosure (⊥ : SimpleGraph (Fin 2))` with the star tree `starGraph (0 : Fin 3)`, the rooted
subtree $S = \{0, 1\}$ omits the second root child and its leaf cones fail to cover $E(H)$. -/
theorem not_exact_subtree_partition_without_child_complete :
    ∃ (T : SimpleGraph (Fin 3)) (hT : T.IsTree) (β_bag : Fin 3 → Set (Fin 2))
      (γ : Fin 3 → Fin 3 → Set (Sym2 (Fin 2))) (S : Set (Fin 3)),
      let H := loopClosure (⊥ : SimpleGraph (Fin 2))
      IsExactPreTreeDecomp H hT 0 β_bag γ ∧
        (0 : Fin 3) ∈ S ∧
        (∀ ⦃t : Fin 3⦄, t ∈ S → t ≠ 0 → hT.treeParent 0 t ∈ S) ∧
        (∃ c ∈ S, hT.IsChild 0 0 c) ∧
        (T.induce S).IsTree ∧
        (⋃ ℓ ∈ subtreeLeaves hT 0 S, γ (hT.treeParent 0 ℓ) ℓ) ≠ E(H) := by
  let H := loopClosure (⊥ : SimpleGraph (Fin 2))
  let T : SimpleGraph (Fin 3) := starGraph 0
  have hT : T.IsTree := isTree_starGraph 0
  let e₀ : Sym2 (Fin 2) := s(0, 0)
  let e₁ : Sym2 (Fin 2) := s(1, 1)
  have heH : E(H) = {e₀, e₁} := by
    ext e; induction e using Sym2.ind with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [H, e₀, e₁]
  have hch_iff : ∀ p c : Fin 3, hT.IsChild 0 p c ↔ p = 0 ∧ c ≠ 0 := by
    intro p c
    have h0 : ∀ x : Fin 3, x ≠ 0 → hT.IsChild 0 0 x := fun x hx ↦
      (hT.isChild_def 0 0 x).mpr ⟨starGraph_center_adj hx.symm, hT.isAncestor_root 0 x⟩
    refine ⟨fun hc ↦ ⟨hc.unique_parent (h0 c hc.ne_root), hc.ne_root⟩,
      fun ⟨hp, hne⟩ ↦ hp ▸ h0 c hne⟩
  have hpar_eq : ∀ x : Fin 3, x ≠ 0 → hT.treeParent 0 x = 0 :=
    fun x hx ↦ (hT.treeParent_eq_iff hx).mpr ((hch_iff 0 x).mpr ⟨rfl, hx⟩)
  have hleaf_iff : ∀ x : Fin 3, IsNonRootLeaf hT 0 x ↔ x ≠ 0 := by
    intro x; rw [isNonRootLeaf_iff_forall_not_isChild]
    exact ⟨And.left, fun hx ↦ ⟨hx, fun c hc ↦ hx ((hch_iff x c).mp hc).1⟩⟩
  let γ : Fin 3 → Fin 3 → Set (Sym2 (Fin 2)) := fun u v ↦
    match u, v with
    | 0, 1 => {e₀}
    | 1, 0 => {e₁}
    | 0, 2 => {e₁}
    | 2, 0 => {e₀}
    | _, _ => ∅
  let β_bag : Fin 3 → Set (Fin 2) := fun _ ↦ ∅
  have hbd_empty : ∀ t : Fin 3, nodePartBoundary H hT 0 γ t = ∅ := by
    intro t; ext v; simp [H]
  let S : Set (Fin 3) := {0, 1}
  have hEx : IsExactPreTreeDecomp H hT 0 β_bag γ := by
    rw [isExactPreTreeDecomp_iff]
    refine ⟨⟨rfl, ?_, ?_, ?_,
        fun t v (hv : v ∈ nodePartBoundary H hT 0 γ t) ↦ (hbd_empty t ▸ hv).elim, ?_⟩, ?_,
      fun t ↦ (hbd_empty t).symm⟩
    · intro C
      obtain ⟨v, hv⟩ := C.property.nonempty
      have hC_sub : V(C.1) = {v} := by
        ext w; refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hv⟩
        have hreach : H.Reachable v w :=
          (C.property.connected.reachable hv hw).mono C.property.le
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
          ((Graph.toSimpleGraph_connectedComponentMk_eq_iff (G := H)
            (z := ⟨v, by simp [H]⟩) (w := ⟨w, by simp [H]⟩)).mpr hreach)
        have hconst : ∀ {a b : V(H)}, H.toSimpleGraph.Walk a b → a = b := by
          intro a b q; induction q with
          | nil => rfl
          | cons hab _ _ =>
            have h1 := hab.2; simp only [loopClosure_adj_iff, bot_adj, or_false, H] at h1
            exact (hab.1 (Subtype.ext h1)).elim
        exact (congrArg Subtype.val (hconst p)).symm
      have hE_eq : E(C.1) = {s(v, v)} := by
        ext e; rw [C.1.edge_mem_iff_exists_isLink, mem_singleton_iff]
        constructor
        · rintro ⟨a, b, hl⟩
          have ha : a = v := by simpa [hC_sub] using hl.left_mem
          have hb : b = v := by simpa [hC_sub] using hl.right_mem
          subst ha hb; exact (loopClosure_isLink_iff.mp (hl.mono C.property.le)).1
        · rintro rfl
          exact ⟨v, v, C.property.isInducedSubgraph.isLink_of_mem_mem
            (loopClosure_isLink_iff.mpr ⟨rfl, Or.inl rfl⟩) hv hv⟩
      fin_cases v
      · exact ⟨1, (hch_iff 0 1).mpr ⟨rfl, by decide⟩, by simp [γ, e₀, hE_eq]⟩
      · exact ⟨2, (hch_iff 0 2).mpr ⟨rfl, by decide⟩, by simp [γ, e₁, hE_eq]⟩
    · intro ℓ hℓ
      have hne := (hleaf_iff ℓ).mp hℓ
      rw [hpar_eq ℓ hne]
      fin_cases ℓ <;> simp at hne
      · exact ⟨by simp [γ], finite_singleton _⟩
      · exact ⟨by simp [γ], finite_singleton _⟩
    · intro t
      fin_cases t
      · change IsNodeConePartition H hT 0 γ 0
        rw [isNodeConePartition_of_not_isNonRootLeaf (not_isNonRootLeaf_root hT 0)]
        have hnb : T.neighborSet 0 = {1, 2} := by ext u; fin_cases u <;> simp [T, starGraph_adj]
        rw [hnb]
        refine ⟨fun u hu ↦ by rcases hu with rfl | rfl <;> simp [γ, heH], ?_, ?_⟩
        · intro u hu v hv huv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> try exact (huv rfl).elim
          · change Disjoint ({e₀} : Set _) {e₁}; simp [e₀, e₁]
          · change Disjoint ({e₁} : Set _) {e₀}; simp [e₀, e₁]
        · ext e; simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop, heH]
          exact ⟨fun ⟨u, hu, he⟩ ↦ hu.elim (fun h ↦ Or.inl (by simpa [h, γ] using he))
              (fun h ↦ Or.inr (by simpa [h, γ] using he)),
            fun h ↦ h.elim (fun he ↦ ⟨1, Or.inl rfl, by simp [γ, he]⟩)
              (fun he ↦ ⟨2, Or.inr rfl, by simp [γ, he]⟩)⟩
      · change IsNodeConePartition H hT 0 γ 1
        rw [isNodeConePartition_of_isNonRootLeaf ((hleaf_iff 1).mpr (by decide)),
          hpar_eq 1 (by decide)]
        simp [γ, heH]
      · change IsNodeConePartition H hT 0 γ 2
        rw [isNodeConePartition_of_isNonRootLeaf ((hleaf_iff 2).mpr (by decide)),
          hpar_eq 2 (by decide)]
        simp [γ, heH]
    · intro s t hadj
      fin_cases s <;> fin_cases t <;> simp [T, starGraph_adj] at hadj <;> simp [γ, e₀, e₁]
    · intro s t hadj
      fin_cases s <;> fin_cases t <;> simp [T, starGraph_adj] at hadj <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, isExactEdge_iff,
          union_singleton, heH, γ] <;>
        exact Set.pair_comm e₁ e₀
  have hS_tree : (T.induce S).IsTree := by
    have heq : T.induce S = starGraph ⟨0, by simp [S]⟩ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      fin_cases x <;> fin_cases y <;> simp [S, T, starGraph_adj] at hx hy ⊢
    rw [heq]; exact isTree_starGraph _
  refine ⟨T, hT, β_bag, γ, S, hEx, by simp [S], ?_,
    ⟨1, by simp [S], (hch_iff 0 1).mpr ⟨rfl, by decide⟩⟩, hS_tree, ?_⟩
  · intro t _ hne; rw [hpar_eq t hne]; simp [S]
  · have hsubL : subtreeLeaves hT 0 S = {1} := by
      ext x; simp only [mem_subtreeLeaves_iff, mem_singleton_iff]
      fin_cases x <;> simp [S, hch_iff]
    rw [hsubL, biUnion_singleton, hpar_eq 1 (by decide)]
    intro heq
    have hmem : e₁ ∈ ({e₀} : Set (Sym2 (Fin 2))) := by
      change e₁ ∈ γ 0 1; rw [heq, heH]; simp
    simp [e₀, e₁] at hmem

/-! ### Observation 8: Boundary Connectivity and Telescoping Depth (`obs:exact-subtree-depth`) -/

/-- Boundary connectivity on exact rooted subtrees (`\label{obs:exact-subtree-depth}`, part 1). -/
theorem preconnected_induce_nodePartBoundary_of_exact_subtree {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I}
    (hdown : ∀ ⦃s t : I⦄, t ∈ S → hT.IsAncestor r s t → s ∈ S)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) (v : V) :
    (T.induce {t ∈ S | v ∈ nodePartBoundary H hT r γ t}).Preconnected :=
  SimpleGraph.PlacementCopRobber.preconnected_induce_nodePartBoundary_of_exact_subtree hP hdown hex
    v

/-- Telescoping boundary sum on exact rooted subtrees (`\label{obs:exact-subtree-depth}`,
part 2). -/
theorem sum_nodePartBoundary_sdiff_eq_ncard_iUnion {V β I : Type*} [Finite V] [DecidableEq I]
    {H : Graph V β} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set β} (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I}
    (hdown : ∀ ⦃s t : I⦄, t ∈ S → hT.IsAncestor r s t → s ∈ S)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) {t : I}
    (ht : t ∈ S) :
    (∑ s ∈ (hT.ancestorFinset r t).erase r,
        (nodePartBoundary H hT r γ s \
          nodePartBoundary H hT r γ (hT.treeParent r s)).ncard) =
      (⋃ s ∈ {s : I | hT.IsAncestor r s t}, nodePartBoundary H hT r γ s).ncard :=
  SimpleGraph.PlacementCopRobber.sum_nodePartBoundary_sdiff_eq_ncard_iUnion hP hdown hex ht

/-- In an exact pre-tree decomposition on `[Finite V]`, `preTdNodeDepth` equals the root-to-$t$
bag-union cardinality. -/
theorem IsExactPreTreeDecomp.preTdNodeDepth_eq_ncard_iUnion {V β I : Type*} [Finite V]
    {H : Graph V β} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set β} (hEx : IsExactPreTreeDecomp H hT r β_bag γ) (t : I) :
    preTdNodeDepth hT r β_bag t =
      (⋃ s ∈ {s : I | hT.IsAncestor r s t}, β_bag s).ncard :=
  SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.preTdNodeDepth_eq_ncard_iUnion hEx t

end Papers.arxiv_2402_09139
