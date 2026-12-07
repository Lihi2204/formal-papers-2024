# Monotonicity of the Cops and Robber Game for Bounded-Depth Treewidth (`arXiv:2402.09139v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2402.09139v1`)

This document records five minor, repairable statement discrepancies identified while formalizing Isolde Adler and Eva Fluck, *"Monotonicity of the cops and robber game for bounded depth treewidth"*, `arXiv:2402.09139v1` (`exactness-tree-dec-arxiv.tex`). None of these discrepancies affects the validity of the main monotonicity, game-equivalence, or homomorphism-distinguishing closure theorems; in each case we provide both a concrete genuine-carrier counterexample to the literal unamended statement and the sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Observation 3.2 (`exactness-tree-dec-arxiv.tex:275-278`, `arXiv:2402.09139v1`)

- **Source statement**: For any subtree $(T', r)$ of $(T, r)$ sharing the root $r$, if all edges in $T'$ are exact, then $\{\gamma(t, \ell) \mid \ell \in L(T'),\, t \text{ parent of } \ell\}$ is a partition of $E(G)$.
- **Discrepancy**: In an arbitrary rooted subtree $(T', r)$ containing $r$, an internal node $t$ of $T'$ may retain some—but not all—of its children from $(T, r)$, leaving edges of $\gamma(t, c)$ for an omitted child $c \notin V(T')$ uncovered by the leaf cones of $T'$ (and similarly at $t = r$ when $V(T') = \{r\}$ and $E(G) \neq \emptyset$). In the intended application across Section 5 (`exactness-tree-dec-arxiv.tex:546-550`), every prefix subtree $T_i$ is closed under taking *all* children of each expanded node (`bfsSubtreeVerts`).
- **Counterexample theorem**: `Papers.arxiv_2402_09139.not_exact_subtree_partition_without_child_complete` (`Papers/arxiv-2402.09139/PreTreeDecomp.lean`), proved under standard Lean axioms on `loopClosure (⊥ : SimpleGraph (Fin 2))` ($\overline{K_2}$ with self-loops) and `starGraph (0 : Fin 3)` (a three-vertex, two-leaf star tree) with $S = \{0, 1\}$ omitting child $2$.
- **Repaired theorem**: `Papers.arxiv_2402_09139.exact_subtree_leaf_cones_partition` (`Papers/arxiv-2402.09139/PreTreeDecomp.lean`), adding child-completeness at internal nodes of $T'$ (`∀ t ∈ S, (∃ c ∈ S, hT.IsChild r t c) → hT.children r t ⊆ S`) and `E(H) = ∅ ∨ ∃ c ∈ S, hT.IsChild r r c`.

---

### 2. Claim 3.6 inside Lemma 3.5 and Off-by-One Width Typo (`exactness-tree-dec-arxiv.tex:339-349,367`, `arXiv:2402.09139v1`)

- **Source statement**: In the proof of Lemma 3.5, lines 342–349 define $\beta'(t) := \{v\}$ only when *"$\gamma(r, t) = \{vv\}$ and $r$ is parent of $t$"* (setting $\beta'(t) := \beta(t)$ otherwise), and lines 339, 348, and 367 write width *"$\le k$"* inside a proof whose theorem statement (`L335`) is width *"$\le k - 1$"*.
- **Discrepancy**: Nothing in the definition of an exact pre-tree decomposition (`L263–273`) forces a leaf $\ell$ with incoming self-loop cone $\gamma(p_\ell, \ell) = \{vv\}$ for an isolated vertex $v \in I(G)$ to be a direct child of the root $r$: if the branch from $r$ to $\ell$ is subdivided by internal degree-$2$ nodes, then $p_\ell \neq r$ while $\delta_{G^\circ}(\{vv\}) = \emptyset$, so adjusting only direct children of $r$ leaves $v \notin \bigcup_{t \in V(T)} \beta'(t)$ and violates `(T1)`. Adjusting *every* non-root leaf $\ell \in L(T)$ whose parent cone is $\{vv\}$ restores `(T1)`–`(T2)` while keeping bag sizes at most $\max(1, k) = k$ (width $\le k - 1$) and depth at most $\max(1, q) = q$ for $k, q \ge 1$.
- **Counterexample theorem**: `Papers.arxiv_2402_09139.not_isTreeDecomposition_if_only_root_children_adjusted` (`Papers/arxiv-2402.09139/PreTreeDecompEquiv.lean`), proved under standard Lean axioms on `⊥ : SimpleGraph (Fin 1)` and `pathGraph 3` rooted at `0`.
- **Repaired definition and theorem**: `Papers.arxiv_2402_09139.adjustedBags`, `Papers.arxiv_2402_09139.isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp`, and `Papers.arxiv_2402_09139.hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp` (`Papers/arxiv-2402.09139/PreTreeDecompEquiv.lean`), establishing the sharp width bound $\le k - 1$ (bag size $\le k$) and depth bound $\le q$ for all $k, q \ge 1$.

---

### 3. Parameter Domain $k, q \ge 1$ in Lemma 4.4 (`exactness-tree-dec-arxiv.tex:473-477`, `arXiv:2402.09139v1`)

- **Source statement**: *"Let $G$ be a graph and $k, q \in \mathbb{N}$. The cop player wins $\mathrm{mon\text{-}CR}^k_q(G)$ if and only if $G \in \mathcal{T}^k_q$."*
- **Discrepancy**: By Definition 4.3 (`L448`), *"If $G$ does not contain any edges the cop player wins immediately."* On any nonempty edgeless graph such as $G = \overline{K_1}$ (`⊥ : SimpleGraph (Fin 1)`), the cop player therefore wins $\mathrm{mon\text{-}CR}^0_1(G)$ and $\mathrm{mon\text{-}CR}^1_0(G)$ vacuously, whereas no nonempty graph admits a tree decomposition with bag size $\le 0$ (width $\le -1$) or root-to-leaf union size $\le 0$ (`L884–885`). Notably, Definition 2.1 (`L238`), Definition 4.3 (`L444`), and Theorem 5.9 (`L822`) already restrict to $k, q \ge 1$.
- **Counterexample theorems**: `Papers.arxiv_2402_09139.isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_left`, `Papers.arxiv_2402_09139.not_hasBoundedDepthTreewidth_bot_fin1_zero_left`, `Papers.arxiv_2402_09139.isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_right`, and `Papers.arxiv_2402_09139.not_hasBoundedDepthTreewidth_bot_fin1_zero_right` (`Papers/arxiv-2402.09139/PreTreeDecompEquiv.lean`).
- **Repaired theorems**: `Papers.arxiv_2402_09139.isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth` (`Papers/arxiv-2402.09139/HomClosure.lean`) for $1 \le k$ and $1 \le q$ on `Graph.ofSimpleGraph G`, together with `Papers.arxiv_2402_09139.isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth` and `Papers.arxiv_2402_09139.isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth` holding unconditionally for all $k, q \in \mathbb{N}$ on $G^\circ$ and in the vertex-robber game.

---

### 4. Non-Leaf Hypothesis in Observation 4.7 (`exactness-tree-dec-arxiv.tex:518-521`, `arXiv:2402.09139v1`)

- **Source statement**: For a graph $G$ without isolated vertices and strategy tree $(T, r, \beta, \gamma)$ of $G^\circ$, for every $s \in V(T) \setminus \{r\}$ with parent $p$ and every $v \in \beta(s)$, either $vv \in \gamma(s, p)$ or there exists a child $c$ of $s$ with $vv \in \gamma(s, c)$.
- **Discrepancy**: When $s \in L(T)$ is a leaf of the strategy tree where an edge $e = uv$ incident to $v \in \beta(s)$ is captured, $s$ has no children in $T$, and by construction (`L493, L498`) $\gamma(p, s) = \{e\}$ and $\gamma(s, p) = E(G^\circ) \setminus \{e\}$. Specifically, if a cop was placed on $v$ at a leaf capture of $vv$ (so $\gamma(p, s) = \{vv\}$ and $vv \notin \gamma(s, p)$), neither disjunct holds at the leaf $s$. Every downstream invocation (`L744`) applies Observation 4.7 exclusively at an internal node $t^i_j \notin L(T)$.
- **Counterexample theorem**: `Papers.arxiv_2402_09139.not_obs_selfLoops_gamma_at_leaf` (`Papers/arxiv-2402.09139/StrategyTree.lean`), proved under standard Lean axioms on $K_2$ (`completeGraph (Fin 2)`), which has no isolated vertices.
- **Repaired theorem**: `Papers.arxiv_2402_09139.StrategyTreeData.selfLoops_gamma` (`Papers/arxiv-2402.09139/StrategyTree.lean`), including the hypothesis `¬ IsNonRootLeaf S.hT S.r s`.

---

### 5. Unvisited Frontier Children in BFS Update (`L609`), Prose Direction Swap (`L621`), and Width Bound in Theorem 5.1 (`exactness-tree-dec-arxiv.tex:537,609,621,814`, `arXiv:2402.09139v1`)

- **Source statements**:
  1. In the BFS step definition at step $i$ (`L606–610`), for $p \in V(T_{i-1}) \setminus \{s_i\}$ and $c$ a child of $p$ in $T$, the displayed formula sets $\gamma_i(c, p) := \gamma_{i-1}(c, p) \setminus F^i$ if $p \in P_{s_i}$ and $c \in P_{s_i}$, and $\gamma_i(c, p) := \gamma_{i-1}(c, p) \cup F^i$ *"otherwise"*.
  2. Line 621 summarizes this in prose as *"adds $F^i$ to all cones pointing away from $s_i$ and removes $F^i$ from all cones pointing towards $s_i$"*.
  3. Theorem 5.1 (`L537` and `L814`) writes *"width $\le k$"* instead of *"width $\le k - 1$"* (whereas Theorem 5.9 at `L824–826`, proved directly from Theorem 5.1 at `L837`, states the sharp bound *"width at most $k - 1$"*).
- **Discrepancy**:
  1. When $p \in V(T_{i-1}) \setminus \{s_1, \dots, s_i\}$ is a not-yet-processed leaf of $T_{i-1}$ that has an unvisited child $c \in V(T) \setminus V(T_i)$ in $T$ (and $c$ is itself internal in $T$), $c$ lies outside $T_i$, so its other outgoing cones $\gamma_i(c, gc) = \gamma(c, gc)$ remain untouched (`L617`). Applying the *"otherwise"* branch $\gamma_i(c, p) := \gamma_{i-1}(c, p) \cup F^i$ to $c \notin V(T_i)$ then causes $\gamma_i(c, p)$ to overlap $\gamma_i(c, gc)$ whenever $F^i \cap \gamma(c, gc) \neq \emptyset$, violating `(PT3)` at $c$ and contradicting the paper's own proof at lines 647, 657, and 740 that outgoing cones from every node outside $V(T_i)$ equal the initial cones $\gamma$. Restricting updates to directed edges whose tail lies in $V(T_i)$ (so for $u \in V(T_{i-1}) \setminus \{s_i\}$, $F^i$ is added to the single cone $\gamma_{i-1}(u, \mathrm{parent}_{s_i}(u))$ pointing *towards* $s_i$ and removed from all other outgoing cones $\gamma_{i-1}(u, w)$ pointing *away from* $s_i$, including unvisited children $w \notin V(T_i)$, while leaving $\gamma_i(c, \cdot) = \gamma_{i-1}(c, \cdot)$ for $c \notin V(T_i)$) matches Figure 1 (`L550–586`) and every proof in Section 5.
  2. Line 621's informal prose swaps *"towards $s_i$"* and *"away from $s_i$"* relative to Figure 1 and lines 601–610.
  3. Because every strategy-tree bag has $|\beta(t)| \le k$ (Definition 4.5, `L494`) and Lemma 5.4 (`L674`) preserves $\max_t |\beta_{n_T}(t)| \le \max_t |\beta(t)| \le k$, the resulting exact pre-tree decomposition and tree decomposition have width $\le k - 1$ (bag size $\le k$).
- **Counterexample theorem**: `Papers.arxiv_2402_09139.not_nodeConePartition_if_unvisited_child_updated` (`Papers/arxiv-2402.09139/ExactnessWidth.lean`), proved under standard Lean axioms on a concrete 27-node `StrategyTreeData (pathGraph 5) 3 5` ($P_5$, tree rooted at `0`) at 0-indexed BFS step `i = 3` (`s_3 = 3`, `p = 4`, unvisited child `c = 10` with child `gc = 11`, where `optStepChoice` puts `s(0, 0) ∈ F^3`).
- **Repaired construction and theorems**: `Papers.arxiv_2402_09139.exactStepCones` and `Papers.arxiv_2402_09139.isExactPreTreeDecomp_exactSeq_final` (`Papers/arxiv-2402.09139/ExactnessSteps.lean`), `Papers.arxiv_2402_09139.hasPreTdWidthLe_exactSeqBags` (`Papers/arxiv-2402.09139/ExactnessWidth.lean`), and `Papers.arxiv_2402_09139.exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure` + `Papers.arxiv_2402_09139.hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure` (`Papers/arxiv-2402.09139/ExactnessDepth.lean`).

## Source & Attribution

- **Title**: *Monotonicity of the cops and robber game for bounded depth treewidth*
- **Author(s)**: Isolde Adler, Eva Fluck
- **Copyright**: Copyright (c) 2024 Isolde Adler and Eva Fluck (`\Copyright{Isolde Adler, and Eva Fluck}`)
- **Source**: https://arxiv.org/abs/2402.09139 (`arXiv:2402.09139v1`, `arXiv:2402.09139`); arXiv cs.DM / math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2402.09139v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, observations, claims, theorems, and corollaries of `arXiv:2402.09139v1` (`exactness-tree-dec-arxiv.tex`) inside `namespace Papers.arxiv_2402_09139`:

1. **Core monotonicity & bounded-depth treewidth equivalences (Sections 2–5 and Section 7 — standard Lean axioms)**:
   Every result in Sections 2, 3, 4, 5, and 7—culminating in the Exactness Theorem (`hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure`), monotonicity of the $q$-placement $k$-cops-and-robber games (`isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin`, `isEdgeCopWin_ofSimpleGraph_iff_isMonEdgeCopWin`), the seven-way equivalence theorem (`boundedDepthTreewidth_cops_tfae`), and the Section 7 branching-depth corollary (`preTdDepth_exactSeqBags_final_le_max_leaf_branching`)—is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
2. **Homomorphism-distinguishing closure (Section 6 — standard Lean axioms)**:
   Section 6 (`isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph` and `isHomDistinguishingClosed_hasBoundedDepthTreewidth`) derives homomorphism-distinguishing closedness of $\mathrm{CR}^k_q(G)$ ($k, q \ge 1$) and of the bounded-depth treewidth class $\mathcal{T}^k_q$ ($k, q \ge 0$) from the monotonicity equivalence together with the theorem proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `PaperLib.Combinatorics.GraphMinor.CopRobberPillar`:
   - `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin`: E. Fluck, T. Seppelt, and G. L. Spitzer, *"Going Deep and Going Wide: Counting Logic and Homomorphism Indistinguishability over Graphs of Bounded Treedepth and Treewidth"*, in *32nd EACSL Annual Conference on Computer Science Logic (CSL 2024)*, LIPIcs vol. 288, pp. 27:1–27:17, 2024, `doi:10.4230/LIPIcs.CSL.2024.27` (showing that the non-monotone vertex-robber $(k, q)$-placement cop-win graph class is homomorphism distinguishing closed for $k, q \ge 1$, proved via CFI constructions, oddomorphisms, and game monotonicity under standard Lean axioms; the degenerate cases $k = 0$ and $q = 0$ are likewise proved directly under standard Lean axioms).

Five minor statement discrepancies in `arXiv:2402.09139v1` (boundary conditions for $k = 0$ or $q = 0$, subtree child-completeness, non-root leaf bag adjustment, non-leaf hypothesis on self-loop cones, and unvisited frontier children in the BFS step update) are repaired in full, accompanied by concrete genuine-carrier counterexamples proved under standard Lean axioms; see [Formalization Notes](#formalization-notes).

## Reusable `PaperLib` Foundations

Sixteen paper-independent `PaperLib` modules support the formalization on canonical `SimpleGraph` and `Graph` carriers:

| Module | Contents |
| :--- | :--- |
| `PaperLib.Combinatorics.SimpleGraph.HomDistinguishing` | Finite homomorphism counts `Nat.card (F →g G)`, homomorphism indistinguishability `SimpleGraph.IsHomIndistinguishable`, homomorphism-distinguishing closure `SimpleGraph.IsHomDistinguishingClosed`, and elementary closed classes (`IsEmpty`, `G = ⊥`). |
| `PaperLib.Combinatorics.GraphMinor.BoundedDepthTreewidth` | Rooted $(k, q)$-bounded-depth tree decompositions `SimpleGraph.IsTreeDecompositionOfDepthLe` and `SimpleGraph.HasBoundedDepthTreewidth` ($\mathcal{T}^k_q$), comparison with `SimpleGraph.HasTreewidthLe`, boundary characterizations for $k \in \{0, 1\}$ and $q \in \{0, 1\}$, and tight witnesses on $P_3$ and $K_3$. |
| `PaperLib.Combinatorics.GraphMinor.PlacementCopRobber` | Non-monotone, monotone, and simultaneous-move vertex-robber $q$-placement $k$-cops-and-robber games (`SimpleGraph.IsVertexPlacementCopWin`, `SimpleGraph.IsMonVertexPlacementCopWin`, `SimpleGraph.IsSimVertexPlacementCopWin`), parameter/subgraph monotonicity, isomorphism invariance, and tight separations on $P_3$ and $K_3$. |
| `PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.*` (`Partitions`, `PreTreeDecomp`, `EdgeComponentGraph`, `EdgeCopGame`, `PreTreeEquivalence`, `StrategyTree`, `ExactnessSteps`, `ExactnessWidth`, `ExactnessDepth`, `Monotonicity`, `CFIHomomorphism`, `OddomorphismPullback`) | Reusable graph-game and pre-tree exactification library: reflexive loop closures `loopClosure`, submodular edge-partition width, pre-tree decompositions and equivalence with $\mathcal{T}^k_q$, edge-component graphs $H^X$, edge-robber games `IsEdgeCopWin`/`IsMonEdgeCopWin`, strategy-tree extraction, BFS exactification with width/depth monotonicity, full game–treewidth monotonicity equivalences, and CFI oddomorphism pullback machinery. |
| `PaperLib.Combinatorics.GraphMinor.CopRobberPillar` | Unconditional homomorphism-distinguishing closure in all boundary regimes ($k \in \{0, 1\}$ or $q \in \{0, 1\}$), sharpness obstructions (`not_isHomDistinguishingClosed_of_not_empty`, `not_isHomDistinguishingClosed_card_le_one`), and the unconditional proof under standard Lean axioms of the CSL 2024 theorem `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin` with its corollaries. |

## Paper Module Architecture

The ten paper submodules directly recall the canonical `SimpleGraph.PlacementCopRobber.*` definitions and theorems from `PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.*` via reducible abbreviations and one-line recalls, while adding paper-specific `Graph.ofSimpleGraph` bisimulations, general-graph tree decompositions, the seven-way equivalence, Section 6 closure, and discrepancy counterexample witnesses.

| Module | Lines | Scope |
| :--- | ---: | :--- |
| `Papers/arxiv-2402.09139.lean` | 86 | Root umbrella module re-exporting all ten submodules. |
| `Papers/arxiv-2402.09139/Partitions.lean` | 520 | Canonical recall of `loopClosure` ($G^\circ$), `edgeBoundary` ($\delta_H(X)$), `SetPartition` with `SetPartition.extend`, and submodularity of `partWidth`. |
| `Papers/arxiv-2402.09139/PreTreeDecomp.lean` | 700 | Canonical recall of pre-tree decompositions `IsPreTreeDecomp`, exactness `IsExactPreTreeDecomp`, `preTdWidth`, `preTdDepth`, exact-path/subtree/telescoping lemmas, plus the Observation 3.2 child-completeness counterexample. |
| `Papers/arxiv-2402.09139/EdgeComponentGraph.lean` | 265 | Canonical recall of `edgeComponentGraph` ($H^X$), edge bijection `edgeComponentGraph_edgeEquiv` ($\Psi$), component classification `edgeComponentGraph_componentEquiv`, and `edgeComponent` ($\gamma^X_e$). |
| `Papers/arxiv-2402.09139/EdgeCopGame.lean` | 445 | Canonical recall of `IsEdgeCopWin` ($\mathrm{CR}^k_q$) and `IsMonEdgeCopWin` ($\mathrm{mon\text{-}CR}^k_q$) with vertex-game bisimulations on $G^\circ$, plus paper-specific transfers to `Graph.ofSimpleGraph G`. |
| `Papers/arxiv-2402.09139/PreTreeDecompEquiv.lean` | 286 | Canonical recall of `adjustedBags`, Lemma 3.5, and forward monotonicity on $G^\circ$, plus the `adjustedBags` discrepancy counterexample, `Graph.ofSimpleGraph G` forward strategy, and $k=0$ / $q=0$ boundary witnesses. |
| `Papers/arxiv-2402.09139/StrategyTree.lean` | 195 | Canonical recall of finite strategy trees `StrategyTreeData` (`.bag` / `.γ`), monotonicity-vs.-exactness, and self-loop characterizations, plus the Observation 4.7 leaf counterexample. |
| `Papers/arxiv-2402.09139/ExactnessSteps.lean` | 472 | Canonical recall of `BfsOrder`, `optStepChoice`, `exactSeqCones` / `exactSeqBags`, cone shrinking (Observation 5.2), and final exactness (Lemma 5.3). |
| `Papers/arxiv-2402.09139/ExactnessWidth.lean` | 1484 | Canonical recall of pointwise and global width monotonicity (Lemma 5.4), plus the L609 unvisited-frontier-child counterexample `not_nodeConePartition_if_unvisited_child_updated`. |
| `Papers/arxiv-2402.09139/ExactnessDepth.lean` | 190 | Canonical recall of Claims 5.6, 5.7, and 5.8, depth monotonicity (Lemma 5.5), the Section 7 branching bound, and Theorem 5.1. |
| `Papers/arxiv-2402.09139/HomClosure.lean` | 419 | General-graph tree decompositions and bag-fiber connectivity, full game–treewidth biconditionals, the seven-way equivalence `boundedDepthTreewidth_cops_tfae`, and Section 6 homomorphism-distinguishing closure. |

## Source-to-Lean Correspondence

All line numbers refer to `exactness-tree-dec-arxiv.tex` (`arXiv:2402.09139v1`).

| Source Item | TeX Lines | Lean Declaration(s) (in `Papers.arxiv_2402_09139` unless noted) |
| :--- | :--- | :--- |
| Partitions, $P_{X_i \leftarrow F}$, submodular $w$ | L196–205 | `SetPartition`, `SetPartition.extend`, `IsSubmodularPartFn` (`Partitions.lean`) |
| Loop closure $G^\circ$ | L213 | `loopClosure` (`Partitions.lean`) |
| Definition 2.1, $\mathcal{T}^k_q$ | L225–238 | `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.IsTreeDecompositionOfDepthLe`, `SimpleGraph.HasBoundedDepthTreewidth`; `IsGraphTreeDecomposition`, `IsGraphTreeDecompositionOfDepthLe`, `HasGraphBoundedDepthTreewidth` (`HomClosure.lean`) |
| Lemma 2.2 | L241–246 | `connected_induce_bagFiber` (`PreTreeDecomp.lean`), `IsGraphTreeDecomposition.connected_bagFiber`, `isTreeDecomposition_connected_bagFiber` (`HomClosure.lean`); `SimpleGraph.IsTreeDecomposition.connected_bagFiber` |
| Definition 3.1 (edge/partition boundary, pre-tree decomposition, exactness) | L254–273 | `edgeBoundary`, `partBoundary` (`Partitions.lean`); `nodePartBoundary`, `IsPreTreeDecomp`, `IsExactEdge`, `IsExactPreTreeDecomp` (`PreTreeDecomp.lean`) |
| Observation 3.2 | L275–278 | `exact_subtree_leaf_cones_partition` (counterexample without child-completeness: `not_exact_subtree_partition_without_child_complete`, `PreTreeDecomp.lean`) |
| Definition 3.3 ($\mathrm{wd}(\pi)$, $\mathrm{wd}$, $\mathrm{dp}$) | L282–296 | `partWidth` (`Partitions.lean`); `preTdWidth`, `HasPreTdWidthLe`, `preTdNodeDepth`, `preTdDepth`, `HasPreTdDepthLe` (`PreTreeDecomp.lean`) |
| Lemma 3.4 ($\mathrm{wd}$ is submodular) | L302–324 | `partWidth_add_partWidth_extend_le`, `isSubmodularPartFn_partWidth` (`Partitions.lean`) |
| Lemma 3.5 & Claim 3.6 | L331–394 | `adjustedBags`, `isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp`, `exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe`, `hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp` (discrepancy witness: `not_isTreeDecomposition_if_only_root_children_adjusted`, `PreTreeDecompEquiv.lean`) |
| Observation 3.7 | L396–409 | `preconnected_induce_nodePartBoundary_of_exact_subtree`, `sum_nodePartBoundary_sdiff_eq_ncard_iUnion`, `IsExactPreTreeDecomp.preTdNodeDepth_eq_ncard_iUnion` (`PreTreeDecomp.lean`) |
| Observation 3.8 | L411–418 | `cone_subset_of_adj_ne_of_isExactEdge`, `exact_path_cones_antitone`, `cone_penultimate_subset_cone_snd_of_isPath`, `cone_adj_subset_cone_snd_of_isPath` (`PreTreeDecomp.lean`) |
| Definition 4.1 (edge-component graph $G^X$) & Observation 4.2 ($\Psi$ bijection) | L425–440 | `edgeComponentGraph`, `edgeComponentGraph_edgeEquiv`, `edgeComponentGraph_componentEquiv`, `edgeComponent` (`EdgeComponentGraph.lean`) |
| Definition 4.3 ($\mathrm{CR}^k_q$, $\mathrm{mon\text{-}CR}^k_q$) | L442–465 | `IsCapturedBy`, `EdgeCopWinFrom`, `IsEdgeCopWin`, `MonEdgeCopWinFrom`, `IsMonEdgeCopWin`, `isEdgeCopWin_ofSimpleGraph_iff_loopClosure`, `isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin` (`EdgeCopGame.lean`) |
| Lemma 4.4 | L473–477 | `isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth`, `isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth`, `isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth` (`HomClosure.lean`; $k=0$ / $q=0$ counterexamples in `PreTreeDecompEquiv.lean`) |
| Definition 4.5 (strategy tree) | L481–508 | `StrategyTreeData`, `StrategyTreeData.of_isEdgeCopWin` (`StrategyTree.lean`) |
| Observation 4.6 | L510–516 | `StrategyTreeData.monotone_iff_exact`, `StrategyTreeData.strict_subset_of_not_exact` (`StrategyTree.lean`) |
| Observation 4.7 | L518–521 | `StrategyTreeData.selfLoops_gamma` (leaf counterexample: `not_obs_selfLoops_gamma_at_leaf`, `StrategyTree.lean`) |
| Observation 4.8 | L523–528 | `StrategyTreeData.selfLoops_iff` (`StrategyTree.lean`) |
| Theorem 5.1 | L534–538, L813–816 | `exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure`, `hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure` (`ExactnessDepth.lean`) |
| BFS construction $(T_i, \beta_i, \gamma_i)$ | L542–622 | `BfsOrder`, `bfsSubtreeVerts`, `IsValidStepChoice`, `optStepChoice`, `exactStepCones`, `exactSeqCones`, `exactSeqBags` (`ExactnessSteps.lean`; unvisited-child discrepancy witness `not_nodeConePartition_if_unvisited_child_updated` in `ExactnessWidth.lean`) |
| Observation 5.2 | L624–634 | `exactSeqCones_outside_eq_initial`, `exactSeqCones_subset_initial_of_lt` (`ExactnessSteps.lean`) |
| Lemma 5.3 | L636–671 | `isPreTreeDecomp_exactSeq`, `isExactEdge_exactSeq`, `isExactPreTreeDecomp_exactSeq_final` (`ExactnessSteps.lean`) |
| Lemma 5.4 | L673–703 | `ncard_exactSeqBags_step_le`, `ncard_exactSeqBags_le_initial`, `preTdWidth_exactSeqBags_le`, `hasPreTdWidthLe_exactSeqBags` (`ExactnessWidth.lean`) |
| Lemma 5.5 | L710–731, L792–811 | `preTdNodeDepth_exactSeqBags_le`, `preTdDepth_exactSeqBags_final_le`, `hasPreTdDepthLe_exactSeqBags_final` (`ExactnessDepth.lean`) |
| Claim 5.6 | L733–746 | `claim_depth_leafs_new`, `ncard_sdiff_child_le_branching` (`ExactnessDepth.lean`) |
| Claim 5.7 | L749–766 | `claim_new_vertex_new` (`ExactnessDepth.lean`) |
| Claim 5.8 | L769–790 | `claim_remove_vertex_new` (`ExactnessDepth.lean`) |
| Theorem 5.9 | L820–845 | `boundedDepthTreewidth_cops_tfae`, `isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin`, `isEdgeCopWin_ofSimpleGraph_iff_isMonEdgeCopWin` (`HomClosure.lean`) |
| Lemma 6.1 | L868–872 | `isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph`, `isHomDistinguishingClosed_isMonEdgeCopWin_ofSimpleGraph` (`HomClosure.lean`) |
| Theorem 6.2 ($\mathcal{T}^k_q$ is hdc) | L876–889 | `isHomDistinguishingClosed_hasBoundedDepthTreewidth`, `isHomDistinguishingClosed_isMonVertexPlacementCopWin` (`HomClosure.lean`) |
| Corollary 7.1 (Branching Corollary) | L901–903 | `branchingCount`, `preTdNodeDepth_exactSeqBags_final_le_branching`, `preTdDepth_exactSeqBags_final_le_max_leaf_branching` (`ExactnessDepth.lean`) |
