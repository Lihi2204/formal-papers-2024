# Selective Algorithm Processing of Subset Sum Distributions (`arXiv:2409.11076v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algorithms, data-structure invariants, decision/recovery correctness,
efficiency tradeoffs, and space/time complexity analyses in Nick Dawes, *"Selective Algorithm
Processing of Subset Sum Distributions"* (`arXiv:2409.11076v1`), verified entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Selective algorithm processing of subset sum distributions*
- **Author(s)**: Nick Dawes
- **Copyright**: Copyright © 2024 Nick Dawes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11076 (`arXiv:2409.11076v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2409.11076v1`) is written in prose without formal theorem environments,
combining algorithmic specifications (Sections 3–4) with an empirical C++ evaluation (Section 5;
Tables 1–2) and explicitly noting that its worst-case `O(max(T, n^2))` time complexity remains
unproven in general (`main.tex:20,204-205`). This formalization faithfully captures every
mathematical and algorithmic component of Sections 1–4 and Section 5.2 under standard Lean axioms,
while keeping the empirical benchmark tables (Section 5.1, Tables 1–2) and the open worst-case
conjecture honestly out of scope for unconditional proof.

### Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2409_11076.Defs` | `HasSubsetSum` on `Multiset ℕ`, `achievableSums`, `BinConfig` (`sdp_bin_span_le_one`), `UncomputedList` (`O(1)` removal and `walkDown`/`walkUp`), `BinSummary`, `SelectiveState`. |
| `Papers.arxiv_2409_11076.SelectiveDP` | Candidate recording, additive DP, subtractive DP (`sdp_exact_eq_dp_new_sums`), work estimators (`sdpInspected_length_le_estimateSDP_add_two`), useful-bin heuristic (`nonUsefulSourceBin_no_new_sums`), RVDP (`rvdp_step_complete`, `sum_card_recent_le_target`). |
| `Papers.arxiv_2409_11076.SelectiveRun` | Full selective solver (`runSelective`, `solveSelective` using `O(n log n)` `List.mergeSort`), backtracking recovery (`backtrack_sound`), end-to-end decision/witness correctness (`runSelective_decides_subsetSum`, `solveSelective_sound_and_complete`), and `naive_inplace_dp_false_positive`. |
| `Papers.arxiv_2409_11076.SpecialCases` | Dynamic partitioning (`runPartitionedSelective_iff`, `solvePartitionedSelective_sound_and_complete`, `partition_reinit_cost_le`), multi-phase IPSCD (`runIPSCDPhases_decides_and_backtracks`, `ipscd_divisor_strict_descent`, `ipscd_geometric_cost_bound_rat`, `ipscd_geometric_cost_bound_nat`), significant GCD selection, and `literal_ipscd_reject_all_even_counterexample`. |
| `Papers.arxiv_2409_11076.OnlineDrivers` | Online mid-run dynamic-partitioning driver (`runOnlinePartitioned`, `solveOnlinePartitioned`, `runOnlinePartitioned_iff`, `solveOnlinePartitioned_sound_and_complete`) wiring `shouldPartition` with cumulative efficiency `e = min(T / z, 1)` into `stepValue`; online IPSCD driver (`buildIPSCDPhases`, `runIPSCD`, `solveIPSCD`, `buildIPSCDPhases_valid_and_perm`, `buildIPSCDPhases_strictDivisorChain`, `runIPSCD_decides_subsetSum`, `solveIPSCD_sound_and_complete`); and the unified instrumented combined online solver (`runCombinedExec`, `runCombined`, `solveCombined`, `runCombinedExec_bounds`, `runCombined_decides_subsetSum`, `solveCombined_sound_and_complete`) combining `List.mergeSort`, IPSCD, dynamic partitioning, and selective DP. |
| `Papers.arxiv_2409_11076.EfficiencyComplexity` | Global efficiency `e = min(T/z, 1)` (`work_le_of_efficiency_ge`), bin efficiency `e* = a/b` (`selective_maximizes_binEfficiency`), finite uniform-subset average tradeoff (`uniform_avg_dp_sdp_efficiency`, `unequal_density_below_half`), global aggregation (`efficiency_ge_of_step_efficiency_ge`), unconditional `O(max(T, n))` space (`spaceWords_bound_linear_max`), conditional `O(max(T, n^2))` time (`conditional_time_bound_max_T_nsq`, `runSelective_conditional_time_bound`, `runCombined_conditional_time_bound`), fixed bin-size overhead (`fixed_bin_size_overhead`), and all-even bin saturation (`all_even_bin_saturation_collapse`, `all_even_bin_saturation_state_collapse`). |
| `Papers.arxiv_2409_11076.Witnesses` | Concrete unconditional non-degenerate ground witnesses jointly inhabiting all main structures and headline theorems, including mid-run `shouldPartition` splitting, multi-phase `selectSignificantGcd` online IPSCD execution, instantiated `runCombined_conditional_time_bound`, and instantiated DP/SDP bin-saturation collapse. |

### Key Formalized Theorems

- **Two-bin span (`main.tex:102-110`)**: `BinConfig.sdp_bin_span_le_one` proves that shifting any
  single bin's computed interval `[c₁, c₂]` by `v` and clamping at `T` always spans at most two
  adjacent bins (`b2 ≤ b1 + 1`), including the last bin.
- **Exact DP = SDP equivalence (`main.tex:37,90-111`)**: `sdp_exact_eq_dp_new_sums` proves that
  SDP and additive DP discover the exact same set of newly computed sums on every bin.
- **Useful-bin heuristic invariance (`main.tex:135-139`)**: `nonUsefulSourceBin_no_new_sums`
  proves that skipping non-useful bins drops zero newly achievable subset sums.
- **RVDP completeness & `O(T)` global work (`main.tex:113-118`)**: `rvdp_step_complete` proves
  that repeated values need only expand the previous step's increment `h`, and
  `sum_card_recent_le_target` proves that the increments `h_k` are pairwise disjoint subsets of
  `1..T`, bounding total RVDP candidate evaluations across an entire run by `T`.
- **End-to-end decision & backtracking (`main.tex:15,33,45-49`)**:
  `runSelective_decides_subsetSum`, `backtrack_sound`, and `solveSelective_sound_and_complete`
  establish soundness and completeness for deciding `HasSubsetSum` and recovering a valid
  sub-multiset summing to `T`.
- **Dynamic partitioning (`main.tex:145`)**: `runPartitionedSelective_iff` and
  `solvePartitionedSelective_sound_and_complete` prove full meet-in-the-middle decision and
  witness-recovery correctness for arbitrary splits, `runOnlinePartitioned_iff` and
  `solveOnlinePartitioned_sound_and_complete` extend this to the online mid-run driver wiring
  `shouldPartition` directly into `stepValue` using `e = min(T/z, 1)`, and
  `partition_reinit_cost_le` gives the `O(max(T, g))` reinit bound.
- **IPSCD & unified combined solver (`main.tex:148-168`)**:
  `runIPSCDPhases_decides_and_backtracks`, `runIPSCD_decides_subsetSum`,
  `solveIPSCD_sound_and_complete`, `runCombined_decides_subsetSum`, and
  `solveCombined_sound_and_complete` prove exactness of multi-phase strided divisor processing
  (both standalone and unified with mid-run dynamic partitioning and `List.mergeSort`),
  `ipscd_divisor_strict_descent` and `buildIPSCDPhases_strictDivisorChain` prove `2 * x_{k+1} ≤ x_k`
  on residual batches, and `ipscd_geometric_cost_bound_rat` / `ipscd_geometric_cost_bound_nat`
  prove `∑ T / d_k < T` across nontrivial divisor phases (`d_k ≥ 2`), feeding
  `runCombinedExec_bounds` (`binOps ≤ n * g`, `ipscdWork ≤ 2 * T`, `partWork ≤ 3 * T + g`).
- **Efficiency tradeoff, space & complexity (`main.tex:16,20,35,39,41,143,198`)**:
  `uniform_avg_dp_sdp_efficiency` derives `e*_DP = 1 - q`, `e*_SDP = p`, and homogeneous
  `max(p, 1 - p) ≥ 1/2` from exact finite uniform averaging over `Finset.powersetCard`;
  `spaceWords_bound_linear_max` proves unconditional `O(max(T, n))` space;
  `conditional_time_bound_max_T_nsq`, `runSelective_conditional_time_bound`, and
  `runCombined_conditional_time_bound` prove `O(max(T, n^2))` total work whenever `e ≥ ε > 0`
  (binding all instrumented operation counts directly on `runCombinedExec`);
  `fixed_bin_size_overhead` proves the `Ω(nT / l)` overhead of fixed-width bins; and
  `all_even_bin_saturation_collapse` / `all_even_bin_saturation_state_collapse` prove that for
  all-even inputs and even incoming items (`2 ∣ vi`) on even-width non-last bins (`l = 2 * m`,
  `2 ≤ m`) with saturated target bin(s) `b₁` (and `b₂` when `b₂ ≠ b₁`), the actual newly created
  DP and SDP candidate counts (`dpNew`, `sdpExactCandidates`, `sdpCandidates`) collapse to `0` and
  `binEfficiency` over `(dpCandidates st vi j).length` and `(sdpInspected st vi j).length` (with
  `0 < (sdpInspected st vi j).length`) collapses to `0` without IPSCD.

### Implementation Details

- **Same-bin SDP guard (`main.tex:108-110`)**: When `a1` and `a2` fall in the same bin (`b1 = b2`),
  downward traversal from `maxUncomputed b1` down to `a1` already covers `[a1, a2]`; skipping the
  redundant upward walk in `b2` when `b1 = b2` avoids scanning values `< v_i`.
- **Inclusive endpoint slack in `c2` (`main.tex:130-132`)**: The continuous difference formulas
  `u₁ - a₁` and `a₂ - u₂` undercount inclusive endpoints by up to `1` per walk, reflected in
  `sdpInspected_length_le_estimateSDP_add_two` (`≤ estimateSDP + 2`), which affects only the
  heuristic DP/SDP choice and never correctness.

## Formalization Notes

1. **Pre-step snapshot isolation vs. immediate in-place updates (§3.1 / §3.1.3 / §3.1.5,
   `main.tex:48,81-83,100,110`, `arXiv:2409.11076v1`)**: The prose in Section 3.1 describes
   processing bins `j = 1..g` in ascending order while immediately setting `s_x ← i` and appending
   `x` to bin `d = x / l` (`main.tex:81-83`), and testing `s_{y - v_i} > 0` during SDP
   (`main.tex:100,110`). Taken literally without restricting source queries to sums computed at
   strictly earlier steps (`0 < s_x < i`), a sum created during step `i` in a higher bin can be
   re-expanded by the same value `v_i` within the same step. The public counterexample
   `Papers.arxiv_2409_11076.naive_inplace_dp_false_positive` verifies that on input `[1, 2]`
   with target `5` and 3 bins of width 2, literal immediate in-place ascending bin updates set
   `s 5 = 2 > 0` even though `¬ HasSubsetSum ([1, 2] : Multiset ℕ) 5`. In our formalization of
   `stepValue` and `processBin`, source bins, `firstIdx` lookups, and `uncomp` scans read from the
   pre-step snapshot `st₀` (equivalently enforcing `0 < s_x < i`), under which full soundness,
   completeness, and backtracking hold unconditionally.

2. **Threshold inequality direction in significant GCD selection (§4.1.1 Step 3, `main.tex:165`,
   `arXiv:2409.11076v1`)**: Step 3 of Section 4.1.1 states *"reject all divisors with `c_d > limit`
   to ensure some level of significance of this divisor for these chosen values. This limit was set
   at 20 in testing for all divisors except `d = 2`, whose limit was set at 32."* The inequality
   direction `c_d > limit` is reversed relative to the stated intent (keeping divisors with high
   divisibility count `c_d ≥ limit`, with a stricter threshold `32` for `d = 2`). The public
   counterexample `Papers.arxiv_2409_11076.literal_ipscd_reject_all_even_counterexample` proves
   that on the 40 distinct positive even integers `4 * i + 2` (`2, 6, ..., 158`), `c_2 = 40`, so
   the literal condition `c_d > limit` rejects `d = 2`, whereas the repaired threshold
   `c_d ≥ limit d` accepts `d = 2` and uniquely selects `some 2`.
