# Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction (`arXiv:2402.00921`)

Complete Lean 4 (`v4.36.0`) formalization of *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction* by Nina Chiarelli, Clément Dallard, Andreas Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, and Ulrich Pferschy (`arXiv:2402.00921`).

All definitions, combinatorial characterizations, `NP`-completeness reductions, linear-time Word-RAM implementations, and multi-tape Turing-machine polynomial-time complexity results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction*
- **Author(s)**: Nina Chiarelli, Clément Dallard, Andreas Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy
- **Copyright**: Copyright © 2025 Nina Chiarelli, Clément Dallard, Andreas Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00921 (`arXiv:2402.00921`); arXiv:2402.00921
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every theorem, lemma, observation, corollary, algorithm, and example in `main.tex` holds as stated, with two local subcase formulas inside the inductive proof of Theorem 14 (`thm:series-parallel`) requiring minor adjustments and one minor typographical slip in the out-cactus definition:

1. **Theorem 14 (`thm:series-parallel`), Claim 2 — series composition recurrence (`main.tex:1154–1156`, `arXiv:2402.00921`)**:
   In the series composition $G = G_1 \circ G_2$ (identifying $t_1 = s_2$), `main.tex:1154–1156` writes $k_1 = \min\{k, |V(G_1)|\}$ and $k_2 = \min\{k - k_1, |V(G_2)|\}$ when $|V(G_1)| < k$. Because the junction vertex $c = t_1 = s_2$ is already assigned in $G_1$ and plays the role of the source of $G_2$ (receiving label $\bot$ in $\lambda_2^{(k_2)}$), taking $k_2 = k - |V(G_1)|$ allocates only $k_2 - 1$ non-source agents to $V(G_2) \setminus \{s_2\}$ and leaves one agent unassigned on $G$.
   - **Compiling counterexample (standard Lean axioms)**: `Papers.arxiv_2402_00921.series_paper_formula_counterexample` (`SeriesParallelDefs.lean`) constructs the 3-vertex path $P_2 = \mathrm{edge} \circ \mathrm{edge}$ with $k = 3$ ($k_1 = 2$, $k_2 = 1$), verifies both sub-labelings $\lambda_1^{(2)}, \lambda_2^{(1)}$ are good on `SPTree.edge`, and proves the literal combined labeling is not good (only $2$ agents dominate the sink $t$).
   - **Sharp repair**: `Papers.arxiv_2402_00921.spLabelCore` (`SeriesParallel.lean`) sets $k_2 = k - |V(G_1)| + 1$ when $|V(G_1)| < k$ (mapping non-source labels of $G_2$ onto the remaining $k - |V(G_1)|$ agents $\{|V(G_1)|, \dots, k - 1\}$), yielding unconditional proofs of `spAllocation_isGood`, `spAllocation_isOptimal`, and `isSTSeriesParallel_exists_good_allocation`.

2. **Theorem 14 (`thm:series-parallel`), Claim 1 — parallel composition shift (`main.tex:1130–1132, 1146–1147`, `arXiv:2402.00921`)**:
   In the parallel composition $G = G_1 \parallel G_2$ (identifying $s_1 = s_2$ and $t_1 = t_2$), when $k_1 + k_2 \ge k + 2$, shifting labels of $v \in V(G_2) \setminus \{s, t\}$ by $(\lambda_2^{(k_2)}(v) + k_1 - 1) \bmod (k - 1)$ can collide with the sink label from $G_1$ and leave an agent completely unused if $V(G_2) \setminus \{s, t\}$ does not realize all $k_2 - 1$ non-source labels of $\lambda_2^{(k_2)}$ (for instance, when a label appears only at the sink $t_2$ of $G_2$, as produced by Claim 1 on $P_2 \parallel P_2$).
   - **Compiling counterexample (standard Lean axioms)**: `Papers.arxiv_2402_00921.parallel_paper_formula_counterexample` (`SeriesParallelDefs.lean`) takes $H = P_2 \parallel (P_2 \parallel P_2)$ ($|V| = 5$, $k = 5$, $k_1 = 3$, $k_2 = 4$), verifies both sub-labelings are good, and proves that under the literal modular shift agent $4 \in \mathrm{Fin}\,5$ is never assigned, violating $\{t\}$-goodness.
   - **Sharp repair**: `Papers.arxiv_2402_00921.spLabelCore` (`SeriesParallel.lean`) enforces the stronger inductive invariant that $t$ receives label $k - 1$ (when $k \ge 2$) and never clashes with interior labels when $|V| \ge k$, combining parallel branches by explicitly dispatching on $k \le |V_1|$, $|V_1| < k \le |V_1| + |V_2| - 2$, and $k = |V_1| + |V_2| - 2$ (assigning the sink the final agent $k - 1$), proving Theorem 14 unconditionally.

3. **Out-cactus cycle-entry convention (`main.tex:1179`, `arXiv:2402.00921`)**:
   `main.tex:1179` writes that an out-cactus has at most one vertex $s \in V(C)$ reachable from the root $r$ without using arcs of $C$, and states that "all arcs entering the cycle $C$ in $G$ have $s$ as their tail". The following sentence and the proof of Theorem 15 (`main.tex:1208`, asserting every vertex has in-degree at most $2$) confirm that arcs entering $C$ from outside have $s$ as their *head* (tail in $V \setminus V(C)$ and head $s \in V(C)$), which `Papers.arxiv_2402_00921.IsOutCactus` (`OutCactusDefs.lean`) formalizes.

## Module Overview

- [`Papers/arxiv_2402_00921.lean`](Papers/arxiv_2402_00921/): root export module.
- [`Defs.lean`](Papers/arxiv_2402_00921/Defs.lean): directed preference graphs (`Digraph`), DAG partial order, `pred`/`predClosed`/`succClosed`, `width`, `Allocation`, `dissatisfaction`, `totalDissatisfaction`, `IsOptimal`, `optDissatisfaction`.
- [`Preliminaries.lean`](Papers/arxiv_2402_00921/Preliminaries.lean): Lemma 1, Observation 2, Lemma 3, Lemma 4 (Eq. 1), Definition 5, Lemma 6, Corollary 7, and Theorem 8 (combinatorial core).
- [`Hardness.lean`](Papers/arxiv_2402_00921/Hardness.lean): one-way directed bipartite graphs, `xGraph`, Lemma 9, Figure 3, `MinSumLang`/`MinSumFixedK`/`MinSumBipartiteInDegTwo`, `NP` membership, and Theorem 10 (`NP`-completeness for all fixed $k \ge 3$).
- [`WidthTwo.lean`](Papers/arxiv_2402_00921/WidthTwo.lean): Appendix A Lemma 16 (padded Hungarian minimum-weight $k$-matching) and Theorem 11 (Dilworth 2-chain partition + optimal width-$\le 2$ allocation).
- [`OutTree.lean`](Papers/arxiv_2402_00921/OutTree.lean): polyforests, polytrees, out-trees, Observation 12, cyclic intervals $[a, b]_k$, and Example 2 (Figure 2).
- [`Polytree.lean`](Papers/arxiv_2402_00921/Polytree.lean): Algorithm 1 (`MINSUM oriented trees`), Claims 1–7, Theorem 13 for polytrees and polyforests, and optimality on Example 2.
- [`SeriesParallelDefs.lean`](Papers/arxiv_2402_00921/SeriesParallelDefs.lean), [`SeriesParallel.lean`](Papers/arxiv_2402_00921/SeriesParallel.lean): `SPTree`, `IsSTSeriesParallel`, Claim 1 & 2 counterexamples, sharp recursive construction `spLabelCore`/`spAllocation`, and Theorem 14.
- [`OutCactusDefs.lean`](Papers/arxiv_2402_00921/OutCactusDefs.lean), [`OutCactus.lean`](Papers/arxiv_2402_00921/OutCactus.lean): `IsCactus`, `IsOutCactus`, Theorem 15, 7-vertex witness, and incomparability with $st$-series-parallel digraphs.
- [`LinearTime.lean`](Papers/arxiv_2402_00921/LinearTime.lean), [`OutTreeLinearTime.lean`](Papers/arxiv_2402_00921/OutTreeLinearTime.lean), [`PolytreeAtomic.lean`](Papers/arxiv_2402_00921/PolytreeAtomic.lean), [`PolytreeLinearTime.lean`](Papers/arxiv_2402_00921/PolytreeLinearTime.lean): verified $O(|V| + |A|)$ and $O(|V|)$ Word-RAM implementations of Theorem 8, Observation 12, and Algorithm 1 (Theorem 13 / Claim 8).
- [`Complexity.lean`](Papers/arxiv_2402_00921/Complexity.lean), [`WidthTwoComplexity.lean`](Papers/arxiv_2402_00921/WidthTwoComplexity.lean): Example 1 (Figure 1), `Cslib.Complexity.P` / `PromiseP` complexity theorems for Theorems 8, 11, 13, 14, 15 and Observation 12, and multi-tape Turing-machine `ComputableInPolyTime` lifts of all Word-RAM solvers.

## Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2402_00921.*`) | Module |
| :--- | :--- | :--- |
| Example 1 / Fig. 1 (`ex:illustrative`, `fig:toy`, L245–315) | `toyPreferenceGraph`, `toyPreferenceGraph_isOutTree`, `toyPreferenceGraph_outTreeAllocation_optimal` | `Complexity.lean` |
| Example 2 / Fig. 2 (`ex:diss`, `fig:polytree`, L325–384) | `examplePolytree`, `exampleAllocation`, `examplePolytree_isPolytree`, `examplePolytree_dissatisfactions_base`, `examplePolytree_dissatisfactions` | `OutTree.lean`, `Polytree.lean` |
| Lemma 1 (`th:kgreatern`, L531–544) | `canonical_isGood_of_embedding`, `canonical_optimal_of_embedding`, `canonical_optimal_of_card_le` | `Preliminaries.lean` |
| Observation 2 (`obs:disconnected`, L549–563) | `disjointUnion`, `combineAllocations`, `isOptimal_combineAllocations`, `optDissatisfaction_disjointUnion` | `Preliminaries.lean` |
| Lemma 3 (`structure-of-optimal-solutions`, L569–586) | `exists_optimal_nonempty_antichains` | `Preliminaries.lean` |
| Lemma 4 / Eq. (1) (`lem:boundSum`, L597–610) | `lowerBound`, `lowerBound_le_totalDissatisfaction`, `lowerBound_int_le_totalDissatisfaction` | `Preliminaries.lean` |
| Definition 5 (`def:good`, L618–625) | `IsGoodOn`, `IsGood`, `isGood_iff`, `isGood_iff_card_dominatingAgents` | `Preliminaries.lean`, `OutTree.lean` |
| Lemma 6 (`good allocation result`, L627–645) | `totalDissatisfaction_eq_lowerBound_iff_isGood` | `Preliminaries.lean` |
| Corollary 7 (`good-implies-optimal`, L649–651) | `IsGood.isOptimal`, `IsGood.optDissatisfaction_eq_lowerBound` | `Preliminaries.lean` |
| Theorem 8 (`th:2agents`, L659–667) | `twoAgentAllocation_isGood`, `twoAgentAllocation_isOptimal`, `twoAgent_optDissatisfaction_eq_card_sources`, `computesListInTime_twoAgentProgram`, `computesInTime_twoAgentOptProgram`, `computableInPolyTime_twoAgentWords`, `minSumFixedK_two_mem_P` | `Preliminaries.lean`, `LinearTime.lean`, `Complexity.lean` |
| Lemma 9 (`lemma:bipartite-good-allocation-coloring`, L676–693) | `IsOneWayBipartite`, `xGraph`, `exists_good_iff_xGraph_colorable` | `Hardness.lean` |
| Figure 3 (`fig:notgood`, L697–728) | `figNotGood_exists_good_four`, `figNotGood_not_exists_good_three` | `Hardness.lean` |
| Theorem 10 (`th:3agents`, L733–758) | `MinSumFixedK`, `MinSumBipartiteInDegTwo`, `minSumBipartiteInDegTwo_npComplete`, `minSumFixedK_npComplete` | `Hardness.lean` |
| Theorem 11 (`th:width-two-MINMAX-MINSUM`, L766–768, L1264–1317) | `widthTwoOptimalAllocation_isOptimal`, `optDissatisfaction_width_le_two_eq_minWeightKMatching`, `isWidthLeTwoBool_eq_true_iff`, `computableInPolyTime_widthTwoOptVal`, `computableInPolyTime_widthTwoAssignment`, `minSumWidthLeTwo_mem_P` | `WidthTwo.lean`, `WidthTwoComplexity.lean` |
| Observation 12 (`th:same-tree-const-MINSUM`, L782–784) | `outTreeAllocation_isGood`, `outTreeAllocation_isOptimal`, `executesList_outTreeBFSProgram_linear`, `computableInPolyTime_outTreeBFSWords`, `minSumOutTree_mem_P` | `OutTree.lean`, `OutTreeLinearTime.lean`, `Complexity.lean` |
| Algorithm 1 (`MINSUM oriented trees`, L805–842) | `polytreeInit`, `polytreeStep`, `polytreeIter`, `polytreeAllocation`, `atomicPTStep`, `polytreeProgram` | `Polytree.lean`, `PolytreeAtomic.lean`, `PolytreeLinearTime.lean` |
| Claims 1–7 (`notnullifonlist`–`morethangood`, L854–1061) | `polytree_claim1_notnullifonlist`, `polytree_claim2_notnull`, `polytree_claim3_adding_to_L`, `polytree_claim4_complete_allocation`, `polytree_claim5_listconnected`, `polytree_claim6_predecessors`, `polytree_claim7_morethangood` | `Polytree.lean` |
| Claim 8 (`lem:linear-time`, L1063–1087) | `polytreeWords_decode_isOptimal`, `computesListInTime_polytreeProgram`, `executesList_polytreeProgram_linear`, `computableInPolyTime_polytreeWords` | `PolytreeAtomic.lean`, `PolytreeLinearTime.lean`, `Complexity.lean` |
| Theorem 13 (`thm:forests`, L844–846) | `polytreeAllocation_isGood`, `polytreeAllocation_isOptimal`, `polyforest_exists_good_allocation`, `minSumPolytree_mem_P`, `minSumPolyforest_mem_P` | `Polytree.lean`, `Complexity.lean` |
| Theorem 14 & Claims 1–2 (`thm:series-parallel`, L1109–1174) | `IsSTSeriesParallel`, `series_paper_formula_counterexample`, `parallel_paper_formula_counterexample`, `spLabelCore_spec`, `spAllocation_isGood`, `spAllocation_isOptimal`, `isSTSeriesParallel_exists_good_allocation`, `minSumSeriesParallel_mem_PromiseP` | `SeriesParallelDefs.lean`, `SeriesParallel.lean`, `Complexity.lean` |
| Theorem 15 (`thm:out-cactus`, L1185–1232) | `IsOutCactus`, `IsOutCactus.card_inNeighbors_le_two`, `isOutCactus_exists_good_allocation`, `isOutCactus_exists_optimal_allocation`, `outCactus_incomparable_seriesParallel`, `minSumOutCactus_mem_PromiseP` | `OutCactusDefs.lean`, `OutCactus.lean`, `Complexity.lean` |
| Appendix A Lemma 16 (`matching-k-min-sum`, L1278–1280) | `IsKMatching`, `IsMinWeightKMatching`, `exists_isMinWeightKMatching_real`, `isMinWeightKMatching_minWeightKMatching`, `matchingCost_hungarian_paddedKMatchingCost` | `WidthTwo.lean` |

## Upstream Library Reuse

- **`Mathlib`**: `Relation.ReflTransGen`, `Relation.TransGen`, `SimpleGraph` (`IsAcyclic`, `IsTree`, `Connected`, `ConnectedComponent`, `Walk`, `Path`, `Coloring`, `Colorable`), `Finset`, `Fintype`.
- **`CslibFrontier`**:
  - Complexity classes & reductions: `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PromiseP`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.Graph`, `Cslib.Complexity.KColoring_npHard`, `Turing.MultiTapeTM.ComputableInPolyTime`.
  - Combinatorial optimization & Word-RAM algorithms: `Cslib.Algorithms.Lean.MaxFlow.{minChainCover,hungarian}`, `Cslib.Algorithms.WordRAM.DFS.{Graph,CSRAt,transposeCSRCode}`, `Cslib.Algorithms.WordRAM.ChainCover.{PosetInstance,chainLabelsProgram}`, `Cslib.Algorithms.WordRAM.Hungarian.{Instance,minCostProgram,assignmentProgram}`, `Cslib.WordRAM.{Code,Program,ExecutesList,ComputesListInTime}`, and the Word-RAM-to-Turing-machine simulation theorems `Cslib.WordRAM.Program.{ComputesInTime,ComputesListInTime}.turingComputableInPolyTime_of_width`.
