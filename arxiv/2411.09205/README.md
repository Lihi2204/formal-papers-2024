# FlexFlood: Efficiently Updatable Learned Multi-dimensional Index (`arXiv:2411.09205`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the data structure, threshold properties, and worst-case and amortized
update time complexity proofs from Fuma Hidaka and Yusuke Matsui, *"FlexFlood: Efficiently
Updatable Learned Multi-dimensional Index"* (`arXiv:2411.09205`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *FlexFlood: Efficiently Updatable Learned Multi-dimensional Index*
- **Author(s)**: Fuma Hidaka, Yusuke Matsui
- **Copyright**: Copyright © 2024 Fuma Hidaka, Yusuke Matsui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09205 (`arXiv:2411.09205v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, data-structure correctness invariants,
threshold properties, and complexity proofs in `main.tex`
(Sections 3–4, Appendix B.1, and Appendix C), together with concrete joint-hypothesis
non-vacuity witnesses matching all three experimental configurations in Table 1
(`main.tex:166-168`). The empirical C++ runtime benchmarks, heatmaps, and dataset generation
descriptions (Sections 5–6, Appendices A, B.2, D, and E) contain no mathematical theorems and
are outside formalization scope.

## Modules

All declarations live in `namespace Papers.arxiv_2411_09205` and are re-exported by
`Papers/arxiv_2411_09205.lean`:

- **`Papers/arxiv_2411_09205/Defs.lean`** — Orthogonal range queries (`Hyperrectangle`),
  one-dimensional axis partitions (`AxisPartition`, `locateBin`, `splitAt`, `mergeAt`,
  `equalizeAt`), the `D`-dimensional FlexFlood grid index (`GridIndex`, `search`, `insert`,
  `erase`, `splitSlice`, `mergeSlices`, `equalizeSlices`), per-cell B-tree alias `CellBTree`
  (reusing `Cslib.DataStructure.BTree`), re-partitioning thresholds (`baselineCount`,
  `splitThreshold`, `mergeEqualizeThreshold`, `switchThreshold`), and Assumption (2) predicates
  (`SatisfiesAssumptionTwo`, `SatisfiesAssumptionTwoLog2`).
- **`Papers/arxiv_2411_09205/DataStructure.lean`** — Functional correctness of orthogonal range
  search (`GridIndex.search_correct`), idempotent insert/erase semantics
  (`GridIndex.points_insert`, `GridIndex.insert_idempotent_of_mem`, `GridIndex.points_erase`,
  `GridIndex.erase_eq_self_of_not_mem`), invariance of stored points and search results plus exact
  cell-count updates (`+X/x_d`, `-X/x_d`, `0`) under split, merge, and equalize
  (`GridIndex.totalCells_splitSlice`, `GridIndex.totalCells_mergeSlices`,
  `GridIndex.totalCells_equalizeSlices`), per-cell `Cslib.DataStructure.BTree` correctness and
  range-scan specifications (`cellBTree_insert_wf_and_lookup`, `cellBTree_erase_wf_and_lookup`,
  `cellBTree_range_correct`), and Appendix B.1 threshold theorems (`switchThreshold_eq_midpoint`,
  `split_post_count_eq_baseline`, `merge_post_count_bounds`, `equalize_post_count_bounds`,
  `half_threshold_merge_exceeds_baseline`).
- **`Papers/arxiv_2411_09205/WorstCase.lean`** — Verified binary search on sorted axis
  boundaries (`binarySearch_correct`, `binarySearch_eq_locateBin`,
  `binarySearch_comparisons_le_clog`), per-cell `Cslib.DataStructure.BTree` height and insert/erase
  comparison complexity bounds (`cellBTree_height_le_log`, `cellBTree_insert_comparisons_le_log`,
  `cellBTree_erase_comparisons_le_log`, `cellBTree_insert_comparisons_le_real_log`,
  `cellBTree_erase_comparisons_le_real_log`), Appendix C.1 worst-case vector update `O(log N)`
  bounds (`sum_log_eq_log_prod`, `vectorUpdateCost_le_of_totalCells_lt`,
  `vectorUpdateCost_isBigO`, `concrete_vector_insert_comparisons_le`), and Appendix C.2 worst-case
  cell re-partition bounds (`emptyCellSlideCost_le_two_mul`, `splitMergeWorstCost_le`,
  `splitMergeWorstCost_isBigO`, `equalizeWorstCost_isBigO`).
- **`Papers/arxiv_2411_09205/Amortized.lean`** — Appendix C.3 macro-rate derivation
  (`insert_erase_counts_of_linear_growth`, `split_trigger_identity`,
  `no_split_of_le_two_mul_delta`, `erasion_trigger_identity`, `growth_trigger_identity`,
  `growth_wait_minimized_at_baseline`, `growth_triggers_le_of_tripling`,
  `repartition_count_sum_eq`, `repartition_coeff_bounds`, `repartition_interval_bounds`),
  main `O(D log N)` amortized update theorems (`flexflood_amortized_update_bound`,
  `flexflood_amortized_update_bound_log2`, `flexflood_amortized_update_isBigO`), discrete
  operational Tarjan potential-function strengthening (`slicePotential_split_drop`,
  `slicePotential_merge_drop`, `slicePotential_equalize_drop`,
  `operational_repartition_potential_ineq`, `operational_repartition_count_bound`,
  `operational_flexflood_amortized_bound`), edge-case witnesses, and unconditional Table 1
  non-vacuity witnesses (`nonvacuity_table1_normal3D`, `nonvacuity_table1_stock4D`,
  `nonvacuity_table1_osm5D`, `nonvacuity_concrete_grid_trace_and_btree`).

## Upstream Libraries Reused

- **`CslibFrontier.DataStructure.BTree`**: `Cslib.DataStructure.BTree`, `IsWF`, `insert`, `erase`,
  `lookup`, `range`, `height`, `IsWF.height_le_log`, `insertQ`, `eraseQ`,
  `countQueries_insertQ_le_log`, `countQueries_eraseQ_le_log`, `mem_range_iff`.
- **`Mathlib`**: `Asymptotics.IsBigO`, `Real.log`, `Real.logb`, `Nat.clog`, `Finset.card_biUnion`,
  `Finset.sum_fiberwise_of_maps_to`.

## Formalization Notes

1. **Unpartitioned sort axis (`x_d = 1`) and `x_d = 2, Δ = 1` boundary in Appendix C.3
   (`main.tex:353`, `arXiv:2411.09205`)**: Table 1 (`main.tex:166-168`) lists `x_d = 1` for the
   sort dimension, while Appendix C.3 states the intensive-insertion split interval
   `N / (x_d - 2 Δ)` and the combined re-partition count upper bound
   `k ((5 + Δ) x_d - 3 Δ - 5 Δ²) / (4 N)` for each axis `d ∈ {1, …, D}` and `Δ ∈ [0, 1]`.
   - At `x_d = 1` and `Δ = 1`, `(5 + Δ) x_d - 3 Δ - 5 Δ² = -2 < 0`, making the unguarded count
     formula strictly negative (`Papers.arxiv_2411_09205.repartition_coeff_neg_at_unit_partition`).
   - At `x_d = 2` and `Δ = 1`, the denominator `x_d - 2 Δ` vanishes
     (`Papers.arxiv_2411_09205.split_denom_zero_at_two_one`).
   - **Clarified statement**: When `0 < x_d ≤ 2 Δ`, consecutive insertions never catch up to the
     moving split threshold (`Papers.arxiv_2411_09205.no_split_of_le_two_mul_delta`), and an
     unpartitioned axis (`x_d = 1`) never triggers re-partitioning. Clamping the split term to
     `max 0 (x_d - 2 Δ)` (and setting the rate to `0` for `x_d ≤ 1` in `repartitionRateAxis`)
     gives the uniform bound `0 ≤ repartitionRateAxis N x_d Δ ≤ 3 x_d / (2 N)` for all `x_d ≥ 1`
     and `Δ ∈ [0, 1]` (`repartitionRateAxis_bounds`), and the paper's exact unguarded formula
     satisfies `2 x_d ≤ repartitionCoeff x_d Δ ≤ 6 x_d` on every partitioned axis `x_d ≥ 2`
     (`repartition_coeff_bounds`).

2. **Non-strict vs. strict inequality under Assumption (2) (`main.tex:355`, `arXiv:2411.09205`)**:
   Appendix C.3 deduces `(X / N) ∑_{d=1}^D x_d < D log N` from Assumption (2)
   `(\prod_{d=1}^D x_d)(\sum_{d=1}^D x_d) ≤ D N log N`. At equality in Assumption (2), the strict
   inequality `<` fails (`Papers.arxiv_2411_09205.assumption_two_strict_ineq_counterexample`).
   The non-strict inequality `(X / N) ∑_{d=1}^D x_d ≤ D log N`
   (`Papers.arxiv_2411_09205.totalCells_div_mul_sum_le_of_assumptionTwo`) holds unconditionally
   for `N > 0` and suffices for the `O(D log N)` bound.

3. **Logarithm base and operational potential-function analysis**: Table 1 (`main.tex:166-168`)
   evaluates `D N log N` using base-2 logarithms, while asymptotic statements hold for any fixed
   base (`> 1`). Both natural-log (`flexflood_amortized_update_bound`,
   `flexflood_amortized_update_isBigO`) and base-2-log (`flexflood_amortized_update_bound_log2`)
   versions are proved, and all three Table 1 rows satisfy both variants. In addition to the
   paper's macro linear-growth rate analysis (`N = N₀ + k Δ` with baseline reset `N / x_d`),
   `Amortized.lean` includes an unconditional discrete Tarjan potential-function proof
   (`operational_repartition_count_bound`, `operational_flexflood_amortized_bound`) covering
   arbitrary interleaved sequences of `insert`, `erase`, `split`, `merge`, and `equalize` steps.
