# Arcee: An OCM-Solver (`arXiv:2411.17596`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical theory, reduction rules,
exact algorithms, lower bounds, cutwidth properties, and concrete examples in:

> Kimon Boehmer, Lukas Lee George, Fanny Hauser, and Jesse Palarus,
> *"Arcee: An OCM-Solver"*, `arXiv:2411.17596` (2024).

All definitions and theorems live in `namespace Papers.arxiv_2411_17596` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero megatheorem axioms.

## Modules

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2411_17596.lean`](Papers/arxiv_2411_17596/) | Top-level re-export umbrella for the package. |
| [`Defs.lean`](Papers/arxiv_2411_17596/Defs.lean) | `OCMInstance`, straight-line segment crossing geometry, crossing matrices $M$ and $M'$, trivial lower bound $L$, `WeightedDigraph`, penalty graph $G_p$, Weighted FAS, topological orderings, and simple directed cycles. |
| [`PenaltyGraph.lean`](Papers/arxiv_2411_17596/PenaltyGraph.lean) | Trivial lower bound, identity $\mathrm{cr}(\pi) = L + w(X(\pi))$, OCM $\leftrightarrow$ Weighted FAS equivalence, SCC splitting, non-overlapping neighborhood-interval partition splitting, isolated vertices, and literal triple-exclusion counterexample. |
| [`ReductionRules.lean`](Papers/arxiv_2411_17596/ReductionRules.lean) | Soundness of `RR1`, `RR2`, original and modified `RRlarge` (with strict dominance), simultaneous combined reduction + transitive closure, `RRLO1`, and unconstrained `RR1` counterexamples. |
| [`ExactSolver.lean`](Papers/arxiv_2411_17596/ExactSolver.lean) | Linear Ordering ILP (+ lazy transitivity row generation), simple-cycle acyclicity and Cycle ILP, Algorithm 1 (lazy cycle generation), branch-and-bound branching rule, edge-disjoint packing LB, and improved residual-weight cycle LB. |
| [`AlgorithmsAndExamples.lean`](Papers/arxiv_2411_17596/AlgorithmsAndExamples.lean) | Adjacent-swap $M'$ delta, sifting monotonicity, sweep-line crossing counter, reverse-topological DAG transitive closure, graph cutwidth + degree bound, verifications of Figures 1, 2/3, 2 cutwidth, and 5, plus non-vacuity and separation witnesses. |

## Source-to-Lean Mapping

Every compiled mathematical claim, reduction rule, algorithm invariant, and figure in
`main.tex` (`arXiv:2411.17596`) is formalized as follows:

| Source (`main.tex`) | Mathematical content | Lean declaration(s) |
| :--- | :--- | :--- |
| §1 (`main.tex:157-170`) | OCM instance, parallel-line straight-line crossing criterion, crossing count $\mathrm{cr}(\pi)$ | `OCMInstance`, `StraightLineSegmentsCross`, `straightLineSegmentsCross_iff`, `OCMInstance.edgePairCrossings_eq_crossingCount` |
| Fig. 1 (`main.tex:179-238`) | Example instance: $(4,5,6)$ has 5 crossings; $(6,5,4)$ has 0 crossings (optimal) | `fig1Instance`, `fig1Order456`, `fig1Order654`, `fig1_verified` |
| §2 (`main.tex:246-253`) | Open neighborhoods, pairwise crossing number $c_{uv}$, crossing matrix $M$ | `OCMInstance.freeNeighbors`, `OCMInstance.crossingNum`, `OCMInstance.crossingMatrix` |
| Fig. 2–3 (`main.tex:254-342`) | Cyclic 3-vertex penalty graph $10 \xrightarrow{1} 11 \xrightarrow{1} 12 \xrightarrow{3} 10$, $L = 9$, optimal FAS $\{(10,11)\}$, optimal order $(11,12,10)$ with 10 crossings | `fig2Instance`, `fig2OptimalOrder`, `fig2_verified` |
| §2 (`main.tex:335-342`), §5 (`main.tex:501`) | Penalty graph $G_p$, identity $\mathrm{cr}(\pi) = L + w(X(\pi))$, OCM $\leftrightarrow$ Weighted FAS equivalence | `OCMInstance.penaltyWeightedDigraph`, `OCMInstance.crossingCount_eq_trivialLowerBound_add_fasWeight`, `OCMInstance.optCrossings_eq_trivialLowerBound_add_optFASWeight`, `OCMInstance.isOptimalOrder_of_isOptimalFAS_topological`, `OCMInstance.isOptimalFAS_reversedArcs_of_isOptimalOrder` |
| §3.1 (`main.tex:352-356`) | Splitting along SCCs of $G_p$ in condensation topological order | `OCMInstance.isSCCCondensation_penaltyGraph_sccs`, `OCMInstance.sccSplitting_isOptimalOrder`, `nonvacuity_scc_and_reduction_rules` |
| §3.1 (`main.tex:358-364`) | Large-graph partition splitting (non-overlapping neighborhood intervals) and isolated free vertices | `OCMInstance.HasNonOverlappingIntervals`, `OCMInstance.partitionSplitting_isOptimalOrder`, `OCMInstance.partitionSplitting_isOptimalOrder_of_strict`, `OCMInstance.isolated_vertex_crossingCount_eq`, `OCMInstance.isOptimalOrder_of_isolated_restrict`, `counterexample_tripleFree_partition_not_optimal` |
| Fig. 5 (`main.tex:419-457`) | Two-block separated OCM example (`{5,7,9}` before `{6,8,10}`) | `fig5Instance`, `fig5Block`, `fig5Order`, `fig5_verified` |
| §3.2 (`main.tex:465`) | Data-reduction rule `RR1` ($c_{ab} = 0$, strict $c_{ab} = 0 < c_{ba}$, and simultaneous acyclicity) | `OCMInstance.rr1_strict_of_isOptimalOrder`, `OCMInstance.rr1_single_pair_safe`, `OCMInstance.rr1Strict_isStrictOrder`, `counterexample_rr1_without_pos_not_asymmetric`, `counterexample_rr1_isolated_three_cycle` |
| §3.2 (`main.tex:466`) | Data-reduction rule `RR2` (twin vertices $N(a) = N(b)$) | `OCMInstance.crossingCount_swapOrder_of_twins`, `OCMInstance.exists_isOptimalOrder_respecting_rr2` |
| §3.2 (`main.tex:467, 470-476`) | Original `RRlarge` ($c_{ba} > U$) and modified `RRlarge` ($c_{ba} + L - c_{ab} > U$), with strict dominance | `OCMInstance.rrLarge_original_of_isOptimalOrder`, `OCMInstance.crossingNum_lt_of_modifiedRRLarge`, `OCMInstance.modifiedRRLarge_of_isOptimalOrder`, `OCMInstance.modifiedRRLarge_of_rrLarge_original` |
| §3.2 (`main.tex:468, 479`) | Combined exhaustive reduction (`RR1` + `RR2` + modified `RRlarge` + transitivity) and `RRLO1` | `OCMInstance.combinedReduction_sound`, `IsDeterminedBy`, `position_eq_of_isDeterminedBy`, `OCMInstance.crossingCount_eq_remove_determined`, `OCMInstance.rrlo1_sound` |
| §4 (`main.tex:488-490`), §7 (`main.tex:597`) | Adjacent-swap difference matrix $M' = M - M^\top$ and sifting monotonicity | `OCMInstance.crossingDiffMatrix`, `OCMInstance.crossingCount_swapOrder_adjacent_sub`, `OCMInstance.sifting_step_exists_le` |
| §5 (`main.tex:508-519, 535`) | Linear Ordering ILP and lazy transitivity row generation | `LinearOrderingILPFeasible`, `linearOrderingILP_opt_eq_optFASWeight`, `linearOrderingILP_rowGen_optimal` |
| §5 (`main.tex:521-527`) | Simple-cycle characterization of acyclicity and Cycle ILP equivalence | `acyclic_iff_no_simpleCycle`, `isFeedbackArcSet_iff_hits_all_simpleCycles`, `CycleILPFeasible`, `cycleILP_opt_eq_optFASWeight` |
| §5 Alg. 1 (`main.tex:538-557`) | Exact solver via lazy cycle generation: stopping conditions, contradicting-arc progress, termination, and optimality | `alg1_stop_matches_heuristic`, `alg1_stop_topological`, `alg1_contradicting_edge_on_cycle`, `lazyCycleGenLoop`, `exactSolverLazyCycleGen`, `exactSolverLazyCycleGen_isOptimalOrder` |
| §5 (`main.tex:560-573`) | Branch-and-bound branching rule, edge-disjoint cycle packing LB, and improved residual-weight cycle LB | `branching_rule_sound`, `disjointCyclePackingLB_le_fasWeight`, `residualCycleLB_le_fasWeight`, `residualCycleLB_le_optFASWeight`, `residualCycleLB_eq_disjointCyclePackingLB`, `witness_residualCycleLB_strictly_beats_disjointPacking` |
| §6 (`main.tex:578-583`) | Graph cutwidth $\mathrm{cw}(G)$, degree lower bound, Figure 2 cutwidth witness, and star $K_{1,5}$ comparison | `cutAt`, `numberingCutwidth`, `graphCutwidth`, `degree_div_two_le_graphCutwidth`, `fig2_cutwidth_verified`, `counterexample_starK15_cutwidth_gt_ocmCrossings` |
| §7 (`main.tex:599-603`) | Sweep-line range-sum crossing calculation and reverse topological-order DAG transitive closure | `OCMInstance.sweepCrossings`, `OCMInstance.sweepCrossings_eq_crossingCount`, `revTopoReach`, `mem_revTopoReach_iff_transGen` |

## Upstream Library Reuse

- `Mathlib`: `SimpleGraph`, `Matrix`, `Finset`, `Fintype`, `Equiv`, `Relation.TransGen`, and order/algebra libraries.
- `Cslib.Foundations.Relation.Defs`: `Relation.Acyclic` for DAG acyclicity across `Defs.lean`, `PenaltyGraph.lean`, `ReductionRules.lean`, and `ExactSolver.lean`.
- `CslibFrontier.Algorithms.Lean.DFS.{Basic,TopologicalSort,SCC}`: `Edge`, `IsTopologicalOrder`, `topologicalSort`, `acyclic_iff_exists_isTopologicalOrder`, `IsSCCCondensation`, `sccs`, `isSCCCondensation_sccs`, `indexComponents`, and `indexComponents_le_of_edge`, wired directly into `acyclic_iff_exists_isTopologicalOrdering` and `isSCCCondensation_penaltyGraph_sccs` / `sccSplitting_isOptimalOrder`.

## Formalization Notes

During formalization of `arXiv:2411.17596` (`main.tex`), four minor
statement subtleties were identified, verified with compiling counterexamples under standard Lean
axioms, and formalized alongside their exact intended formulations:

1. **Large-graph partition splitting (`main.tex:358-363`)**: The prose in `main.tex:358` states that
   no triple $u < v < w$ exists with $u, w \in N(B_i)$ and $v \in N(B_j)$ ($i \neq j$), and then
   uses non-overlapping neighborhood intervals (`main.tex:359, 363`) to order the partitions. On its
   own, the literal triple-exclusion condition holds vacuously whenever $|A| \le 2$ and allows two
   blocks whose neighborhood intervals overlap (`B_0 = {0, 1}` with $N(0) = \{0\}, N(1) = \{1\}$ and
   `B_1 = {2}` with $N(2) = \{0, 1\}$), for which every contiguous block ordering incurs at least 1
   crossing while the interleaved ordering `(0, 2, 1)` incurs 0 crossings
   (`Papers.arxiv_2411_17596.counterexample_tripleFree_partition_not_optimal`). Under the
   intended non-overlapping neighborhood-interval condition (`OCMInstance.HasNonOverlappingIntervals`,
   including the strict variant `HasStrictlyOrderedIntervals`), partition splitting is proved
   unconditionally optimal (`OCMInstance.partitionSplitting_isOptimalOrder`).
2. **Simultaneous application of Rule `RR1` (`main.tex:465, 479`)**: `main.tex:465` states Rule
   `RR1` as "if $c_{ab} = 0$, commit $a \prec b$" (omitting the asymmetry guard $c_{ba} > 0$). For
   any single pair $a \neq b$ with $c_{ab} = 0$, there indeed exists an optimal ordering with
   $a \prec b$ (`OCMInstance.rr1_single_pair_safe`). However, when applied simultaneously across
   all pairs to form a partial order (`main.tex:479`), pairs with $c_{ab} = c_{ba} = 0$ immediately
   introduce directed 2-cycles (`Papers.arxiv_2411_17596.counterexample_rr1_without_pos_not_asymmetric`),
   and even asymmetric tie-breaking in the presence of an isolated vertex can create a directed
   3-cycle (`Papers.arxiv_2411_17596.counterexample_rr1_isolated_three_cycle`). Adding the
   intended condition $c_{ab} = 0 < c_{ba}$ (`OCMInstance.RR1Strict`, matching the standard Dujmović–Whitesides
   rule) makes `RR1Strict` a strict partial order (`OCMInstance.rr1Strict_isStrictOrder`), forces
   $a \prec b$ in every optimal ordering (`OCMInstance.rr1_strict_of_isOptimalOrder`), and guarantees
   simultaneous acyclicity and optimality together with consistent `RR2` tie-breaking, modified
   `RRlarge`, and transitive closure (`OCMInstance.combinedReduction_sound`).
3. **Figure 2 cutwidth sequence indexing (`main.tex:582`)**: The exact cutwidth of `fig:ocm_cycle`
   is indeed `3` (`Papers.arxiv_2411_17596.fig2_cutwidth_verified`), matching the lower bound
   $\lceil \deg(12)/2 \rceil = 3$ (`degree_div_two_le_graphCutwidth`). Interpreting the printed
   list `[11, 3, 7, 12, 6, 2, 1, 5, 10, 9, 8, 4]` as the position-assignment vector
   $v \mapsto \pi(v)$ (`fig2PositionVector`) attains cutwidth `3`, whereas interpreting it literally
   as the left-to-right vertex sequence along the line (`fig2LiteralSequence`) yields cutwidth `6`
   at cut `i = 4`.
4. **Cutwidth vs. crossing number remark (`main.tex:583`)**: Citing Djidjev–Vrt'o (2003),
   `main.tex:583` notes informally that cutwidth is a lower bound on the crossing number without
   displaying the additive degree-square term $\sum_{v \in V} \deg(v)^2$. As verified by
   `Papers.arxiv_2411_17596.counterexample_starK15_cutwidth_gt_ocmCrossings`, the star graph
   $K_{1,5}$ is planar with OCM crossing number `0` yet has cutwidth `3`.

## Source & Attribution

- **Title**: *Arcee: An OCM-Solver*
- **Author(s)**: Kimon Boehmer, Lukas Lee George, Fanny Hauser, Jesse Palarus
- **Copyright**: Copyright © 2024 Kimon Boehmer, Lukas Lee George, Fanny Hauser, Jesse Palarus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17596 (`arXiv:2411.17596v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
