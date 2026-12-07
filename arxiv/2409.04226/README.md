# Formalization of `arXiv:2409.04226v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Greedy and randomized heuristics for optimization of $k$-domination models in digraphs and road networks* by Lukas Dijkstra, Andrei Gagarin, Padraig Corcoran, and Rhyd Lewis.

## Source & Attribution

- **Title**: *Greedy and randomized heuristics for optimization of k-domination models in digraphs and road networks*
- **Author(s)**: Lukas Dijkstra, Andrei Gagarin, Padraig Corcoran, Rhyd Lewis
- **Copyright**: Copyright © 2024 Lukas Dijkstra, Andrei Gagarin, Padraig Corcoran, Rhyd Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04226 (`arXiv:2409.04226v1`); arXiv cs.DM / math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All mathematical definitions, algorithms, lemmas, propositions, theorems, corollaries, and counterexample witnesses in `DiGraphs_v14a_arXiv.tex` (`arXiv:2409.04226v1`) are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical benchmarks in Section 4 (C++ execution timings, Gurobi solver runtimes, and OpenStreetMap/OSMnx Birmingham conurbation tables) are computational experiments rather than mathematical theorems; the underlying mathematical formulations—the ILP equivalence and optimality theorems, Erdős–Rényi digraph pair probabilities and expected arc counts and degrees, vertex-weighted facility cost, Dijkstra's nonnegative-weight simple-path equivalence versus a regenerative-braking negative-weight counterexample, in-degree parameter ordering and clamping, dead-end minimum in-degree zero, best-of-$T$ trial selection, and concrete `Fin 5` Birmingham-style network computations—are formalized in full.

## Module Map

### Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib/Combinatorics/Digraph/KDomination/Basic.lean`: directed $k$-coverage `Digraph.kCoveredSet` (`ℕ∞`-valued for arbitrary vertex types), `Digraph.IsKDominatingSet`, minimal $k$-domination, redundancy (`Digraph.redundantSet`), finite neighborhood finsets (`Digraph.outNbrFinset`, `Digraph.inNbrFinset`, `Digraph.closedOutNbrFinset`, `Digraph.closedInNbrFinset`), `Digraph.kDominationNumber`, isomorphism invariance, simple-graph specialization (`SimpleGraph.kDominationNumber`), ILP characterization (`Digraph.IsKDominatingILP`), and directed $3$-cycle witnesses.
- `PaperLib/Combinatorics/Digraph/KDomination/ProbabilisticBound.lean`: `Digraph.averageOutDegree`, `Digraph.averageInDegree`, directed handshaking (`Digraph.averageOutDegree_eq_averageInDegree`), `Digraph.medianInDegree` (odd/even formulas and bounds), `SimpleGraph.minInDegree_toDigraph_eq_minDegree`, probabilistic upper bound function `Digraph.probDomUpperBound`, global optimum `Digraph.probDomOptimalProb`, `Digraph.kDominationNumber_le_probDomUpperBound`, `Digraph.kDominationNumber_le_probBound`, `SimpleGraph.kDominationNumber_le_probBound`, and looplessness sharpness counterexample.

### Paper Modules (`Papers.arxiv_2409_04226`)

- `Papers/arxiv_2409_04226.lean`: top-level module re-exporting all four paper modules below.
- `Papers/arxiv_2409_04226/RoadNetworkReachability.lean` (Sections 1.1–1.3, 4.1, 4.3, Figure 1):
  - Undirected adjacency `AreAdjacent`, simple-graph arc count `simpleGraph_toDigraph_arcCount`, directed degree-sum and average-degree identities.
  - Arc-weighted road networks `RoadNetwork`, walk weights `walkWeight`, reachability digraphs `reachabilityDigraph`, monotonicity (`reachabilityDigraph_mono`, `kDominationNumber_reachabilityDigraph_anti`, `kDominationNumber_reverse_reachabilityDigraph_anti`).
  - Nonnegative-weight simple-path reduction `exists_isPath_walkWeight_le` and `reachabilityDigraph_adj_iff_isPath_of_nonneg` vs. regenerative-braking counterexample `regenerativeRoadNetwork_nonSimple_lt_isPath`.
  - Refuelling vs. emergency facility duality (`isKDominatingFinset_reverse_reachabilityDigraph_iff`, `isKDominatingFinset_reachabilityDigraph_iff`), ILP equivalence and optimality (`roadNetwork_ilp_equivalence`, `roadNetwork_ilp_optimality`), and the `Fin 5` Birmingham sample witness `birminghamSampleNetwork`.
- `Papers/arxiv_2409_04226/GreedyHeuristics.lean` (Section 3.1):
  - Non-hereditary redundancy witness `redundancyNonHereditaryWitness` on `Digraph.cycleFinThree`.
  - Algorithm 1 (`Basic Greedy`): `bgGain`, `basicGreedyBuild`, `basicGreedy`, `isMinimalKDominatingFinset_basicGreedy`, `kDominationNumber_le_card_basicGreedy`.
  - Algorithm 2 (`Minimal k-Dominating Subset`): `mdsWithChoice`, `minimalKDominatingSubset`, `isMinimalKDominatingFinset_minimalKDominatingSubset`.
  - Algorithm 3 (`Deficiency Coverage Greedy`): `deficiency`, `slotCoverage`, `totalDeficiency`, marginal decrease `totalDeficiency_sdiff_insert`, $k = 1$ reduction `slotCoverage_eq_bgGain_of_one`, uniform-choice PMF `dcgPMF`, and tie-breaking selector `dcgWithChoice`.
  - Algorithm 4 (`Two-Criteria Greedy`): `outImportance`, double-counting `sum_outImportance_eq_sum_inDegree_sq`, degree-sum balance `sum_outDegree_eq_sum_inDegree_greedy`, `twoCriteriaGreedyBuildFrom`, `twoCriteriaGreedyFrom`, `twoCriteriaGreedy`, and the `Fin 6` comparison witness `greedyComparisonWitness`.
- `Papers/arxiv_2409_04226/ErdosRenyiAndExperiments.lean` (Sections 1.2, 3.2.2, 4, 4.2, 4.3):
  - Erdős–Rényi digraph model `erdosRenyiDigraphMeasure` (via `Digraph.binomialRandomMeasure`): exact pair probabilities (`erdosRenyi_single_arc_prob`, `erdosRenyi_exclusive_arc_prob`, `erdosRenyi_both_arcs_prob`, `erdosRenyi_areAdjacent_prob`, `erdosRenyi_no_arc_prob`, `erdosRenyi_areAdjacent_prob_eq_exclusive_add_both`, `erdosRenyi_pair_outcome_partition`) and expected arc counts and degrees (`erdosRenyi_expected_arcCount`, `erdosRenyi_expected_inDegree`, `erdosRenyi_expected_outDegree`).
  - Vertex-weighted facility cost (`weightedDominationCost`, `minWeightedKDominationCost`, attainment, unit-weight reduction `minWeightedKDominationCost_const_one`, reachability antitonicity).
  - Degree-parameter ordering `roadNetwork_degree_parameter_ordering`, dead-end minimum in-degree zero `roadNetwork_deadEnd_minInDegree_zero`, and exact Birmingham degree statistics (`birminghamSample_minInDegree_zero`, `birminghamSample_maxInDegree_four`, `birminghamSample_averageInDegree`, `birminghamSample_medianInDegree`).
- `Papers/arxiv_2409_04226/RandomizedHeuristic.lean` (Sections 3.2, 4, 4.3):
  - Simple-graph minimum-degree symmetry `simpleGraph_minDegree_toDigraph_eq` vs. loopless digraph asymmetry witness `exists_loopless_digraph_minInDegree_ne_minOutDegree`, and Theorem 1 (`simpleGraph_kDominationNumber_le_probBound`).
  - Theorem 2 (`digraph_kDominationNumber_le_probBound`) together with the binomial and sub-neighborhood proof decomposition (`probBound_binom_le_binom_mul`, `probBound_binomial_sum_eq`, `setBernoulli_inNbrSubset_layer_prob`, `not_kCoveredSet_subset_iUnion_layer`, `setBernoulli_not_kCoveredSet_le_binomSum`).
  - Eq. (1) tuned inclusion probability `tunedProb`, boundary formula `tunedProb_eq_at_k`, clamping `tunedParam` for parameters below $k$, unit-interval realization `tunedProbUnit`, and interval validity `tunedProb_degreeParams_mem_Ioo` / `tunedProb_degreeParams_of_le`.
  - Algorithm 5 (`randomizedHeuristicRun`, `randomizedHeuristicMeasure`), almost-sure minimality, deterministic Dirac reductions at $p = 0$, $p = 1$, and $k = 0$, multi-trial selection (`bestOfTrials`, `bestOfTenTrials`), and `birminghamSample_randomized_witness`.
