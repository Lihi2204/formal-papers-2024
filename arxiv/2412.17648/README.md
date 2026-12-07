# Characterization of Word-Representable Graphs using Modular Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of `arXiv:2412.17648v1`.

## Formalization Notes

The notes below record two boundary-case statement discrepancies observed while formalizing
Tithi Dwary and K. V. Krishna, *"Characterization of Word-Representable Graphs using Modular
Decomposition"*, `arXiv:2412.17648v1` (`main.tex`). Both arise at
single-element boundary configurations ($|V(G)| = 1$ and $k = 1$) within the paper's standing class
of finite, simple, nonempty, connected graphs (`main.tex`, lines 64–66).

---

### 1. Nontriviality ($|V(G)| \ge 2$) of the Base Graph in Theorem 3, Theorem 4, and Theorem 6

* **Compiled source location (`arXiv:2412.17648v1`)**:
  * Theorem 3 (`main.tex`, lines 184–186): states that for a word-representable
    graph $G$ and comparability graph $M$ with $\mathcal{R}(G) = k$ and $\mathcal{R}^p(M) = k'$,
    $\mathcal{R}(G_a[M]) = \max\{k, k'\}$.
  * Theorem 4 (`main.tex`, lines 191–198): states that $G_a[M]$ is
    word-representable if and only if $G$ is word-representable and $M$ is a comparability graph.
  * Theorem 6 (`main.tex`, lines 234–240): states that the lexicographical product
    $G[G']$ is word-representable if and only if $G$ is word-representable and $G'$ is a
    comparability graph, with $\mathcal{R}(G[G']) = \max\{\mathcal{R}(G), \mathcal{R}^p(G')\}$.
* **Note**:
  In the proof of Theorem 4 (`main.tex`, line 197, also invoked in Theorem 3 and
  Theorem 6), the necessity argument writes: *"Since $G$ is connected, there exists a
  vertex, say $b$ of $G$, such that $b \in N_G(a)$."* For a connected graph $G$, $N_G(a)$ is
  nonempty if and only if $|V(G)| \ge 2$. When $G \cong K_1$ is the connected $1$-vertex graph on
  $\{a\}$ (noting that $1$-vertex graphs appear as singleton module subgraphs $G[\{v\}] \cong K_1$
  in Theorem 8), $N_G(a) = \varnothing$ and both $G_a[M]$ and $G[M]$ are
  isomorphic to $M$:
  * Taking $G = K_1$ and $M = G' = C_5$ (both finite, simple, and connected), $(K_1)_a[C_5] \cong
    K_1[C_5] \cong C_5$ is word-representable ($\mathcal{R}(C_5) = 2$), whereas $C_5$ is not a
    comparability graph.
  * Taking $G = K_1$ ($\mathcal{R}(K_1) = 1$) and $M = G' = C_6$ (finite, simple, connected
    comparability graph with $\mathcal{R}(C_6) = 2$ and $\mathcal{R}^p(C_6) = 3$),
    $\mathcal{R}((K_1)_a[C_6]) = \mathcal{R}(K_1[C_6]) = \mathcal{R}(C_6) = 2 \neq
    \max\{1, 3\} = 3$.
* **Lean counterexamples**:
  * `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_fin_one_cycleGraph_five` and
    `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_fin_one_cycleGraph_six_ne` in
    `Papers/arxiv_2412_17648/ModuleTheorems.lean`.
  * `Papers.arxiv_2412_17648.lexProd_fin_one_cycleGraph_five_isWordRepresentable` and
    `Papers.arxiv_2412_17648.representationNumber_lexProd_fin_one_cycleGraph_six_ne` in
    `Papers/arxiv_2412_17648/Characterization.lean`.
* **Amended Lean statements**:
  Adding `[Nontrivial V]` on the connected base graph $G$ (and `[Nonempty V']` on $M$ / $G'$)
  ensures $N_G(a) \neq \varnothing$ and makes all three theorems hold in full:
  * `Papers.arxiv_2412_17648.representationNumber_replaceWithModule` and
    `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff`
    (`Papers/arxiv_2412_17648/ModuleTheorems.lean`), alongside the neighbor-witness forms
    `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_of_exists_adj`,
    `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff_of_exists_adj`, and the
    unconditional upper bound `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_le`.
  * `Papers.arxiv_2412_17648.isWordRepresentable_lexProd_iff` and
    `Papers.arxiv_2412_17648.representationNumber_lexProd`
    (`Papers/arxiv_2412_17648/Characterization.lean`), alongside the unconditional sufficiency and
    upper bound `Papers.arxiv_2412_17648.IsWordRepresentable.lexProd` and
    `Papers.arxiv_2412_17648.representationNumber_lexProd_le`.

---

### 2. Exclusion of the Single-Block Partition $\mathcal{P} = \{V\}$ ($k = 1$) in Theorem 8 Parts 1 and 2

* **Compiled source location (`arXiv:2412.17648v1`)**:
  * Theorem 8 Parts 1 and 2 (`main.tex`, lines 261–267) and proof of
    Part 1 (`main.tex`, line 274).
* **Note**:
  In Section 1, the whole vertex set $V$ is defined to be a (trivial) module of $G$ (`main.tex`,
  line 76), and a modular partition $\mathcal{P} = \{M_1, M_2, \ldots, M_k\}$ is defined as any
  partition of $V$ into modules of $G$ (`main.tex`, line 79) without restricting to $k \ge 2$.
  Theorem 8 assumes that $G$ is a decomposable (connected) graph and
  $\mathcal{P} = \{M_1, \ldots, M_k\}$ is a modular partition of $G$, and the proof of Part 1
  (`main.tex`, line 274) applies Lemma 1 to each $M_i$. However, Lemma 1
  requires $M_i$ to be a *non-trivial* module (in particular $M_i \neq V$).
  When $k = 1$ ($\mathcal{P} = \{V\}$):
  * On the $6$-vertex finite, simple, connected, decomposable, word-representable graph
    $G = (C_5)_0[K_2]$, $\mathcal{P} = \{V\}$ is a modular partition of $G$, yet $G[M_1] = G$ is
    not a comparability graph (contradicting Part 1).
  * On the $7$-vertex finite, simple, connected, decomposable comparability graph
    $G' = (C_6)_0[K_2]$, $\mathcal{P} = \{V'\}$ is a modular partition of $G'$, yet
    $\mathcal{R}(G') = 2 \neq 3 = \max\{\mathcal{R}(G' / \mathcal{P}), \mathcal{R}^p(G'[V'])\}$
    (contradicting Part 2).
* **Lean counterexamples**:
  * `Papers.arxiv_2412_17648.modularPartition_unit_univ_erratum` and
    `Papers.arxiv_2412_17648.modularPartition_unit_univ_representationNumber_erratum` in
    `Papers/arxiv_2412_17648/Characterization.lean`.
* **Amended Lean statements**:
  Requiring `[Nontrivial I]` ($k \ge 2$, equivalent on nonempty vertex sets to every block being a
  proper subset $M_i \neq V$ via `Papers.arxiv_2412_17648.IsModularPartition.nontrivial_iff_forall_ne_univ`)
  repairs Parts 1 and 2 in full (`Papers.arxiv_2412_17648.IsModularPartition.isWordRepresentable_iff`
  and `Papers.arxiv_2412_17648.IsModularPartition.representationNumber_eq_sup` in
  `Papers/arxiv_2412_17648/Characterization.lean`), while Part 3 holds unconditionally even for
  $k = 1$ (`Papers.arxiv_2412_17648.IsModularPartition.permRepresentationNumber_eq_sup`). Moreover,
  for any maximal modular partition (`Papers.arxiv_2412_17648.IsMaximalModularPartition`), $k \ge 2$
  holds automatically with no extra hypothesis
  (`Papers.arxiv_2412_17648.IsMaximalModularPartition.isWordRepresentable_iff` and
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.representationNumber_eq_sup`).

## Source & Attribution

* **Title**: Characterization of Word-Representable Graphs using Modular Decomposition
* **Authors**: Tithi Dwary and K. V. Krishna (Indian Institute of Technology Guwahati, India)
* **Copyright**: Copyright © 2024 Tithi Dwary and K. V. Krishna (retained under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2412.17648v1](https://arxiv.org/abs/2412.17648v1) (`arXiv:2412.17648v1`, submitted 2024-12-23, `math.CO`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: All Lean 4 `.lean` files under `Papers/arxiv_2412_17648.lean` and `Papers/arxiv_2412_17648/` together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2412.17648v1`. No endorsement by, or affiliation with, Tithi Dwary, K. V. Krishna, or their institution is implied.

## Scope

Every definition, remark, example, lemma, and theorem of `arXiv:2412.17648v1` (together with all cited graph- and order-theoretic prerequisites invoked in the proofs, including Kitaev–Pyatkin uniformization and neighborhood comparability, Kitaev–Seif permutation-comparability equivalence, Hiraguchi/Dushnik–Miller poset dimension realizers, Habib–Paul maximal modular partitions, and Golumbic–Möhring modular comparability) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillar assumptions. Two single-element boundary conditions ($|V(G)| \ge 2$ on the connected base graph in Theorem 3, Theorem 4, and Theorem 6, and $k \ge 2$ blocks in Theorem 8 Parts 1–2) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview and Section Mapping

| Paper section / item (`arXiv:2412.17648v1`) | Lean module | Key declarations (in `Papers.arxiv_2412_17648`) |
|:--- |:--- |:--- |
| Section 1 (`main.tex` lines 64–69): words, subwords $u \ll w$, restrictions $w_B$, alternation, word-representable and $k$-word-representable graphs, $\mathcal{R}(G)$, permutational representability, $\mathcal{R}^p(G)$, Kitaev–Pyatkin uniformization | `Papers/arxiv_2412_17648/Defs.lean` | `wordRestrict`, `WordAlternates`, `IsWordRepresentable`, `representationNumber`, `IsPermRepresentable`, `permRepresentationNumber`, `isWordRepresentable_iff_exists_isKWordRepresentable`, `IsKWordRepresentable.isKPermRepresentable_induce_neighborSet` |
| Section 1 (`main.tex` lines 71–73, 88–90, Theorem 1): transitive orientations, comparability graphs, poset dimension realizers, Golumbic–Möhring modular comparability theorem | `Papers/arxiv_2412_17648/Comparability.lean` | `IsTransitiveOrientation`, `IsComparabilityGraph`, `Order.IsLinearExtensionList`, `Order.orderDimension`, `IsModularPartition.isComparabilityGraph_iff` |
| Section 1 & Section 2 (`main.tex` lines 76–85, 103, 228–230, Remark 1, Remark 3): strong/maximal modules, Habib–Paul maximal modular partitions, vertex-module replacement $G_a[M]$, wheel-graph and iterative substitution isomorphisms | `Papers/arxiv_2412_17648/ModularReplacement.lean` | `ModulesOverlap`, `IsStrongModule`, `IsMaximalStrongModule`, `IsMaximalModularPartition`, `isMaximalModularPartition_maximalStrongModule`, `replaceWithModule`, `completeGraphTwoReplaceIsoWheel`, `Iso.lexProdSubst` |
| Section 1 (`main.tex` lines 71–73) & Section 2 (`main.tex` lines 106–218, Remark 2, Figure 1, Theorem 2, Example 1, Theorem 3, Theorem 4, Theorem 5) | `Papers/arxiv_2412_17648/ModuleTheorems.lean` | `isComparabilityGraph_iff_isPermRepresentable`, `IsComparabilityGraph.exists_partialOrder_orderDimension_eq`, `IsWordRepresentable.replaceWithModule`, `representationNumber_replaceWithModule`, `isWordRepresentable_replaceWithModule_iff`, `isComparabilityGraph_replaceWithModule_iff`, `permRepresentationNumber_replaceWithModule`, `not_isWordRepresentable_wheelGraph_five`, `representationNumber_wheelGraph_six` |
| Section 2 (`main.tex` lines 220–281, Theorem 6, Theorem 7, Lemma 1, Theorem 8) & Section 3 (`main.tex` line 286) | `Papers/arxiv_2412_17648/Characterization.lean` | `isWordRepresentable_lexProd_iff`, `representationNumber_lexProd`, `isComparabilityGraph_lexProd_iff`, `permRepresentationNumber_lexProd`, `IsModule.isComparabilityGraph_induce_of_not_isTrivialModule`, `IsModularPartition.isWordRepresentable_iff`, `IsModularPartition.representationNumber_eq_sup`, `IsModularPartition.permRepresentationNumber_eq_sup`, `IsMaximalModularPartition.isWordRepresentable_iff`, `not_isWordRepresentable_of_exists_isMaximalStrongModule_not_isComparabilityGraph` |
| Top-level paper export | `Papers/arxiv_2412_17648.lean` | Publicly re-exports all modules above |
