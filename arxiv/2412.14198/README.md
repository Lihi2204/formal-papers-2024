# Formalization of `arXiv:2412.14198v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ernestine Großmann, Kenneth Langedal, and Christian Schulz,
*"Accelerating Reductions Using Graph Neural Networks and a New Concurrent Local Search for the Maximum Weight Independent Set Problem"* (`arXiv:2412.14198v2`).

## Source & Attribution

- **Title**: *Accelerating Reductions Using Graph Neural Networks and a New Concurrent Local Search for the Maximum Weight Independent Set Problem*
- **Author(s)**: Ernestine Großmann, Kenneth Langedal, Christian Schulz
- **Copyright**: Copyright © 2025 Ernestine Großmann, Kenneth Langedal, and Christian Schulz
- **Source**: https://arxiv.org/abs/2412.14198 (`arXiv:2412.14198v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of the compiled LaTeX source (`arXiv:2412.14198v2`), two statement refinements in Section 4.1 were verified with explicit Lean witnesses and repaired formulations:

1. **Extended Twin, Case 2 (`red:e_twin`, `tex_subfiles/41_reduction_rules.tex:73–74`, proof `83–95`, `arXiv:2412.14198v2`)**: When $\omega(u) + \omega(v) < \omega(I_{N(v)})$ and $I_{N(v)}$ is the unique independent set in $N(v)$ exceeding $\omega(u) + \omega(v)$, the source specifies $N_{G'}(v') = N(N[\{u, v\}])$ instead of $N_{G'}(v') = N_G(I_{N(v)}) \setminus N[\{u, v\}]$. Because a vertex outside $N[\{u, v\}]$ can be adjacent to $N(v) \setminus I_{N(v)}$ without being adjacent to $I_{N(v)}$, the literal rule gives a strict gap in $\alpha_\omega$ and invalidates MWIS reconstruction (`Papers.arxiv_2412_14198.twinCase2Counterexample_discrepancy` on the 5-vertex graph `twinCase2CounterexampleGraph` with weights `![2, 2, 5, 1, 10]`: $\alpha_\omega(G) = 15$ versus $14$). Defining $N_{G'}(v') = \{x \notin N[\{u, v\}] \mid \exists w \in I_{N(v)},\, G.\mathrm{Adj}\ x\ w\}$ (`extendedTwinFoldGraph`) yields exact offset and reconstruction (`maxIndepWeight_eq_extendedTwinFoldGraph_add`, `isMaxWeightIndepSet_extendedTwinFoldReconstruct`) and agrees with the literal formula whenever $I_{N(v)} = N(v)$ (`extendedTwinFoldGraph_eq_literal_of_coe_eq_neighborSet`).
2. **Extended Unconfined Vertices, Case 2 (`red:e_unconfined`, `tex_subfiles/41_reduction_rules.tex:198–200`, `arXiv:2412.14198v2`)**: Under the non-strict satellite condition $\omega(x) \ge \omega(S \cap N(x)) + \omega(\tilde{I}_y)$ (`IsSatelliteFrom`), Lemma 4.1.2 (`lem:unconfined`) relies on the standing contradiction assumption that $S$ lies in *every* MWIS; consequently, at an equality boundary, Case 2 ("every maximum weight independent set that contains $v$, also contains $S$") does not hold unconditionally, as verified by `Papers.arxiv_2412_14198.unconfined_case2_confining_counterexample` on `Fin 5` (`![5, 5, 3, 2, 2]`, where $S = \{0, 2\}$ terminates in Case 2 while $\{0, 3, 4\}$ is an MWIS containing `0` and omitting `2`). Strengthening the satellite condition to strict $>$ (`StrictIsSatelliteFrom`, `StrictUnconfinedReachable`) yields the unconditional Case 2 implication (`subset_of_strictUnconfinedReachable`); the non-strict rule remains sound whenever Case 1 removes `v` (`exists_isMaxWeightIndepSet_notMem_of_isExtendedUnconfined`).

## Formalization Scope and Module Structure

The formalization covers the mathematical definitions, exact data reduction rules, GNN layer models and single-layer expressivity, Learn-and-Reduce trace exactness, Alternating Augmenting Path (`AAP`) and Difference-Core (`D-Core`) local search guarantees, CHILS invariants, and non-degenerate finite-graph witnesses (including Figures 1–3). Section 6 consists of empirical runtime and solution-quality plots (`figures/perf.tex`, `figures/perf-non-vr.tex`, `figures/parallel.tex`, `figures/kernel_chils_perf_profile.tex`) outside the mathematical claims.

### Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.SimpleGraph.WeightedIndepSet`: weighted independent set carriers (`vertexSetWeight`, `maxIndepWeight`, `IsMaxWeightIndepSet`), complement cliques and vertex covers, and general inclusion/exclusion reduction templates.
- `PaperLib.Combinatorics.SimpleGraph.WeightedStruction`: Gellner et al. extended weighted struction graph transformation (`extendedStructionGraph`, `maxIndepWeight_eq_extendedStructionGraph_add`, `isMaxWeightIndepSet_structionReconstruct`) and concrete witnesses.
- `PaperLib.Combinatorics.SimpleGraph.SimplicialTransfer`: simplicial collapse and Simplicial Weight Transfer (`simplicialTransferWeight`, `simplicialSubWeight`, `maxIndepWeight_eq_deleteVertex_simplicialTransfer_add`, `isMaxWeightIndepSet_simplicialTransferReconstruct`, and `pawSimplicialGraph` witness).

### `Papers.arxiv_2412_14198` Modules

- `Papers/arxiv_2412_14198.lean`: root export module importing all paper modules.
- `Papers/arxiv_2412_14198/Defs.lean`: positive weight predicate (`HasPositiveWeights`), Section 2 complement and vertex-cover preliminaries, edge addition (`addEdge`), and MWIS inclusion/exclusion lifting helpers.
- `Papers/arxiv_2412_14198/DominationReductions.lean`: Simplicial Vertex (`red:clique`, Rule 3.1), Simplicial Weight Transfer (`red:clique_weight_transfer`, Rule 3.2), Domination (`red:dom`, Rule 4.1), Extended Domination (`red:e_dom`) and almost-twin remark, Extended Domination Reversed (`red:e_dom_rev`) with round-trip cancellation, Neighborhood Removal (`red:neighborhood`, Rule 2.2), Basic Single Edge (`red:bse`, Rule 4.2), Extended Single Edge (`red:ese`, Rule 4.3), and 4-vertex joint witness (`pawDom_reduction_witness`).
- `Papers/arxiv_2412_14198/TwinReductions.lean`: Twin (`red:twin`, Rule 7.1), Extended Twin (`red:e_twin`, Cases 1–3 with repaired Case 2 and counterexample `twinCase2Counterexample_discrepancy`), Almost Twin (`red:a_twin`), and Figure 1 witness (`almostTwinFig1_verification`).
- `Papers/arxiv_2412_14198/FunnelReduction.lean`: $u$-$v$-funnel (`IsUVFunnel`), Extended Weighted Struction derivation (`lem_struction`, `lem_struction_reconstruct`), Weighted Funnel (`red:wFunnel`, Cases 1–2, with both reconstruction branches in `weightedFunnelLtReconstruct`), and Figure 2 witness (`fig2Funnel_verification`).
- `Papers/arxiv_2412_14198/HeavyUnconfined.lean`: Heavy Set (`red:heavy_set`, Rule 2.7), Heavy Set 3 (`red:heavy_set3`), Critical Weight Independent Set (`red:cwis`, Rule 6.8), Extended Unconfined (`lem:unconfined`, `red:e_unconfined`), Case 2 counterexample (`unconfined_case2_confining_counterexample`), strict repair (`StrictIsSatelliteFrom`, `StrictUnconfinedReachable`, `subset_of_strictUnconfinedReachable`), and positive witnesses (`heavyWitness_joint_verification`, `path3_unconfined_positive_witness`).
- `Papers/arxiv_2412_14198/LearnAndReduce.lean`: `relu` / `sigmoid` activations, GCN (`alg:gcn`), GraphSAGE (`alg:graphsage`), and Learn-and-Reduce (`alg:lnr`) GNN propagation rules with graph-isomorphism equivariance, single-layer detection of Extended Single Edge (`learnAndReduceLayer_eseDetector_pos_iff`), 3-class labels (`ReductionLabel`), queue screening modes (`Always`, `Initial`, `Initial-Tight`), `ReductionStep` (including `simplicialWeightTransfer`), exact multi-step `ScreenedReductionTrace` preservation (`alg:learnAndReduce`), and 2-step trace witness (`pawTwoStep_trace_witness`).
- `Papers/arxiv_2412_14198/LocalSearch.lean`: Neighborhood Swap (`neighborhoodSwap`), Two-One Swap (`twoOneSwap`, `oneTightNeighbors`), Alternating Augmenting Paths (`AAPReachable`, `AAPTightReachable`, `applyAAP`), Difference-Core (`dCoreGraph`, `dCoreOffset`, `applyDCore` bounds), Figure 3 (`figures/d_core.tex`, `tikz/chilsCore.tex`) witnesses (`chils_fig3_dCore_witness`, `chils_fig3_aap_and_applyDCore_witness`), and `BASELINE` / `CHILS` invariants (`baselineIter`, `chilsDCoreStep`, `chilsParallelPerturb`).
