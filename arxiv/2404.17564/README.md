# Half-Space Separation in Monophonic Convexity

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v3`, submitted 2024-04-26).

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled LaTeX source `content.tex` (`arXiv:2404.17564v3`, submitted 2024-04-26) under the paper's standing assumptions, together with compiling counterexamples and amended statements in Lean 4.

### 1. Empty-Boundary Edge Case in Lemma 5(2)

- **Source location**: `content.tex` (`arXiv:2404.17564v3`), §3.3, Lemma 5, line 453 and proof lines 473–476.
- **Original claim**: For a connected graph $G$ and disjoint, linked, saturated subsets $A, B \subseteq V(G)$, item (2) states unconditionally that
  $$F(A, \overline{A}) = F(A, N(A \cup B)) \text{ is a clique.}$$
- **Note**: When $A \cup B = V(G)$ (so $N(A \cup B) = \emptyset$), one has $F(A, N(A \cup B)) = A \cap N[\emptyset] = \emptyset$, whereas $A$ and $B$ are linked, so there exist $a \in A$ and $b \in B \subseteq \overline{A}$ with $ab \in E(G)$, giving $a \in F(A, \overline{A}) \neq \emptyset$. In general, $\overline{A} = B \cup \overline{A \cup B}$ gives $F(A, \overline{A}) = F(A, B) \cup F(A, N(A \cup B))$, and the inclusion $F(A, B) \subseteq F(A, N(A \cup B))$ relies on choosing at least one vertex $v \in N(A \cup B)$ adjacent to all of $F(A, B)$ by the first part of Lemma 5. The clique conclusion $F(A, \overline{A})$ being a clique remains true unconditionally, because $B \cup N(A \cup B)$ is nonempty and connected in $G - A$ even when $N(A \cup B) = \emptyset$.
- **Lean counterexample**: `Papers.arxiv_2404_17564.lem_neighbors_equal_erratum_counterexample` in [`FrontierClique.lean`](Papers/arxiv_2404_17564/FrontierClique.lean) takes $G = P_4$ (`SimpleGraph.pathGraph 4`), $A = \{0, 1\}$, and $B = \{2, 3\}$, proves all standing hypotheses (`G.Connected`, `Disjoint A B`, `IsLinked G A B`, `IsSaturated G A B`), and exhibits `G.innerFrontier A Aᶜ ≠ G.innerFrontier A (G.externalNeighborSet (A ∪ B))` (`{1} ≠ ∅`).
- **Amended formalization**:
  - `Papers.arxiv_2404_17564.isClique_innerFrontier_compl_of_saturated` and `isClique_innerFrontier_compl_right_of_saturated` prove unconditionally that `G.IsClique (G.innerFrontier A Aᶜ)` and `G.IsClique (G.innerFrontier B Bᶜ)`.
  - `Papers.arxiv_2404_17564.lem_neighbors_equal_compl_eq` and `lem_neighbors_equal_compl_eq_right` prove `G.innerFrontier A Aᶜ = G.innerFrontier A (G.externalNeighborSet (A ∪ B))` (and symmetrically for `B`) under the additional hypothesis `(G.externalNeighborSet (A ∪ B)).Nonempty`.

## Source & Attribution

- **Title**: *Half-space separation in monophonic convexity*
- **Author(s)**: Mohammed Elaroussi, Lhouari Nourine, Simon Vilmin
- **Copyright**: Copyright © 2024 Mohammed Elaroussi, Lhouari Nourine, Simon Vilmin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17564 (`arXiv:2404.17564v3`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries compiled in `content.tex` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero axiomatized external theorems:

- **Main Theorem (`\label{thm:separability-polynomial}`, §§1–3)**: Formalized unconditionally in deterministic polynomial time (`Computability.InP SimpleGraph.encodeFinGraphSep SimpleGraph.monophonicHalfSpaceSeparableLanguage`) via the explicit multi-stack Turing-machine decider `monophonicHalfSpaceSepDecider` in `Papers/arxiv_2404_17564/MainAlgorithm.lean`, reducing disconnected graphs to connected components, taking monophonic hulls, splitting along canonical BFS shortest paths, saturating `(A_t, B_t)`, and testing conflict-free bipartiteness of `G_{AB}`.
- **Monophonic $2$-Partition Corollary (§§1, 4)**: `exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair` and `inP_monophonicTwoPartitionLanguage` decide whether a finite graph admits a nontrivial partition into two nonempty monophonically convex sets in `Computability.InP SimpleGraph.encodeFinGraph`.
- **Carathéodory-$3$ $\mathrm{NP}$-Completeness (`\label{thm:hardness-cara}`, §4)**: Formalized in `Papers/arxiv_2404_17564/Hardness.lean` as `cara3HullSepLanguage_isNPComplete` (`Computability.IsNPComplete encodeCara3HullSep cara3HullSepLanguage`), encoding the §4 3-uniform-hypergraph convexity spaces $(V', \mathcal{C})$ of exact Carathéodory number $3$ with explicit polynomial-time hull evaluation `cara3HullBit`, reduced in polynomial time from Lovász's 3-uniform hypergraph 2-coloring (`Computability.threeUniformTwoColorableLanguage`), alongside the general upper bound `inNP_halfSpaceSeparable_of_polyTimeHull` for encoded finite convexity families with polynomial-time hull membership. (Rather than quantifying over arbitrary black-box Turing-machine programs as a promise language, $\mathrm{NP}$-completeness is proved for the explicit §4 polynomial-time-hull family `Cara3HullSepInstance`.)
- **Formalization notes**: Lemma 5(2) requires `(G.externalNeighborSet (A ∪ B)).Nonempty` for the frontier equality `F(A, Aᶜ) = F(A, N(A ∪ B))`, while `G.IsClique (G.innerFrontier A Aᶜ)` holds unconditionally; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2404_17564.lean`](Papers/arxiv_2404_17564/) — root export importing all paper modules.
- [`Basic.lean`](Papers/arxiv_2404_17564/Basic.lean) — §2 cited monophonic preliminaries (`dourado_convex_iff`, `gonzalez_clique_separator_convex`, `monophonicConvex_connected`, `duchet_caratheodory_number`) and §3.1 shortest-path linkage (`IsLinked`, `ab_shortestPath_split`, `areMonophonicHalfSpaceSeparable_iff_exists_split`, `isLinked_split_hull`).
- [`Saturation.lean`](Papers/arxiv_2404_17564/Saturation.lean) — §2 shadow-overlap remark and §3.2 forbidden sets (`IsForbidden`, `mfs`), pre-saturation (`lem_pre_saturation`), saturation (`saturation`, `IsSaturated`, `saturationSeq_stabilizes_card`, `lem_saturation`), and `k2JoinIndepThree_saturated_not_separable` / `fiveVertexGem_preSaturation_strict_growth` witnesses.
- [`SaturationPoly.lean`](Papers/arxiv_2404_17564/SaturationPoly.lean) — §2 polynomial-time hull (`dourado_poly`) and §3.2 polynomial-time shadow, pre-saturation (`prop_saturation_polynomial`), and saturation (`cor_saturation_polynomial`).
- [`FrontierClique.lean`](Papers/arxiv_2404_17564/FrontierClique.lean) — §3.3 frontier/clique analysis (`prop_convex_hull_inter_nonempty_iff`, `prop_convex_mem_hull_of_adj_frontier_sdiff`, `lem_neighbors_equal_*`, formalization note counterexample `lem_neighbors_equal_erratum_counterexample`, `lem_mfs_eq`, `lem_alternative`, `cor_central_clique`, `lem_convex_clique_one`, `lem_intermediate_cobip`).
- [`EquivalenceGraph.lean`](Papers/arxiv_2404_17564/EquivalenceGraph.lean) — §3.3 components outside `N[A ∪ B]` (`lem_connected_components`), equivalence relation `≡_{AB}` (`prop_equivalence_relation`, `lem_equivalence_relation`, `prop_self_conflict`), quotient conflict graph `equivGraph`, `lem_convex_clique_two`, and `thm_linked_separability`.
- [`ReachabilityPoly.lean`](Papers/arxiv_2404_17564/ReachabilityPoly.lean) — reusable `SimpleGraph.FinGraph` bit-vector builders and exact walk characterization of `SimpleGraph.reachList`.
- [`ShortestPathPoly.lean`](Papers/arxiv_2404_17564/ShortestPathPoly.lean) — polynomial-time BFS distance `bfsDist`, canonical shortest walk `canonicalShortestWalk`, prefix `shortestPathPrefixList`, and suffix identity `shortestPathSuffix_eq_sdiff`.
- [`EquivalencePoly.lean`](Papers/arxiv_2404_17564/EquivalencePoly.lean) — polynomial-time external neighborhood `extNeighborBit`, auxiliary equivalence graph `equivAuxFinGraph`, and equivalence-relation decider `equivABBit`.
- [`LinkedSepPoly.lean`](Papers/arxiv_2404_17564/LinkedSepPoly.lean) — §3.3 polynomial-time conflict graph and Theorem 6 (`linkedSatSepDecider`, `thm_linked_separability_poly`).
- [`ComponentReduction.lean`](Papers/arxiv_2404_17564/ComponentReduction.lean) — §3 componentwise separability equivalence (`areMonophonicHalfSpaceSeparable_iff_forall_component`) and polynomial-time component graph/subset compression (`compSepInstance`, `compSepInstance_connected`, `compSepInstance_separable_iff`, `computableInPolyTime_compSepInstance`).
- [`ConnectedSepPoly.lean`](Papers/arxiv_2404_17564/ConnectedSepPoly.lean) — §3 connected-graph split-saturation decider (`splitStepBit`, `splitStepBit_eq_true_iff`, `connectedSepDecider`, `computableInPolyTime_connectedSepDecider`, `connectedSepDecider_eq_true_iff`).
- [`MainAlgorithm.lean`](Papers/arxiv_2404_17564/MainAlgorithm.lean) — §1/§3 main decider `monophonicHalfSpaceSepDecider`, Theorem 1 (`thm_separability_polynomial`, `inP_monophonicHalfSpaceSeparableLanguage`), 2-partition corollary (`exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair`, `inP_monophonicTwoPartitionLanguage`), and concrete witnesses (`monophonicHalfSpaceSepDecider_pathGraphThree_eq_true`, `monophonicHalfSpaceSepDecider_k2JoinIndepThree_eq_false`, `disconnectedPathPairPosWitness`, `disconnectedPathPairNegWitness`, `pathGraphThree_mem_monophonicTwoPartitionLanguage`, `completeFinTwo_mem_monophonicTwoPartitionLanguage`, `completeFinOne_not_mem_monophonicTwoPartitionLanguage`).
- [`Hardness.lean`](Papers/arxiv_2404_17564/Hardness.lean) — §4 Carathéodory-3 convexity construction (`hypergraphCara3Convexity`, `Cara3HullSepInstance`) and unconditional $\mathrm{NP}$-completeness (`cara3HullSepLanguage_isNPComplete`, `cara3HullSep_npComplete_caratheodoryThree`).
