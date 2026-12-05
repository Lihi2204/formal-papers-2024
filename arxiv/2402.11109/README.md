# Online Flexible Busy Time Scheduling on Heterogeneous Machines (`arXiv:2402.11109`)

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, competitive-ratio bounds, run-time analyses, adaptive adversary lower bounds, and appendix constructions in *Online Flexible Busy Time Scheduling on Heterogeneous Machines* (`arXiv:2402.11109`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Online Flexible Busy Time Scheduling on Heterogeneous Machines*
- **Author(s)**: Adrian Calinescu, Gruia Calinescu, Sami Davies, Samir Khuller, Shirley Zhang
- **Copyright**: Copyright © 2024 Adrian Calinescu, Gruia Calinescu, Sami Davies, Samir Khuller, Shirley Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11109 (`arXiv:2402.11109`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

Run-time bounds in Theorems `thm: agreeable` and `thm: main` are verified in the `Cslib` time-complexity monad `Cslib.Algorithms.Lean.TimeM` using `Cslib.Algorithms.Lean.TimeM.mergeSort` (`Cslib.Algorithms.Lean.MergeSort.MergeSort`) alongside a verified `O(log n)` Braun min-heap (`Papers.arxiv_2402_11109.BraunHeap`).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_11109/Defs.lean` | Core carriers (`Job`, `MachineSpec`, `Pow2MachineSpec`, `Batch`, `IsValidSchedule`, `optCost`, `Agreeable`, `OnlineAlgorithm`). |
| `Papers/arxiv_2402_11109/BraunHeap.lean` | Verified `O(log n)` Braun-tree min-heap in `Cslib.Algorithms.Lean.TimeM ℕ`. |
| `Papers/arxiv_2402_11109/Agreeable.lean` | Algorithm 1 (`greedyOnlineAlg`), DP subroutine `getOptimalBatches`, Lemma `two_disjoint`, and 2-competitiveness on agreeable instances. |
| `Papers/arxiv_2402_11109/AgreeableRuntime.lean` | `O(n K + n log n)` `TimeM ℕ` implementation `greedyTimed` and Theorem `thm: agreeable` (`theorem_agreeable`). |
| `Papers/arxiv_2402_11109/Reduction.lean` | Power-of-2 cost reduction (`prop_cost_ratios`, `MachineSpec.toPow2Spec`, `OnlineAlgorithm.liftFromPow2`), Proposition `prop: cost-per-person`, and Proposition `prop:UB-K` bounds + counterexamples. |
| `Papers/arxiv_2402_11109/LowerBoundOpt.lean` | Definition `def: characterization` (`IsValidIntervalAssignment`, `sigma`), Claims 1–3, Lemma `lem: valid-assgn-lb`, and Appendix B Lemma `l_lb_tight`. |
| `Papers/arxiv_2402_11109/MainAlgorithm.lean` | Algorithms `alg: main` and `alg: type` (`mainPow2OnlineAlg`, `mainOnlineAlg`), Lemmas `lem: cond-1-2` and `lem: cond-4`, Proposition `prop: cond-3`, and 8-competitiveness (`main_eight_competitive`). |
| `Papers/arxiv_2402_11109/MainAlgorithmRuntime.lean` | `O(n log n)` event-driven `TimeM ℕ` implementation `mainPow2RawTimed` / `mainPow2Timed` on `Pow2MachineSpec`. |
| `Papers/arxiv_2402_11109/TheoremMain.lean` | Linear-time virtual-to-original batch translation `mainTimed` and Theorem `thm: main` (`theorem_main`). |
| `Papers/arxiv_2402_11109/AdversaryLowerBound.lean` | Adaptive adversary construction (`advSpec`, `adversary_ratio_bound`) and Theorem `thm: lb` (`theorem_lb`). |
| `Papers/arxiv_2402_11109/AppendixA.lean` | Appendix A non-constant-competitiveness lower bounds for Algorithm 1 on non-agreeable instances (`Ω(2^{K/2})`) and lazy batching (`5^{K/2}`). |
| `Papers/arxiv_2402_11109/Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (`K = 3`, `n = 4, 5`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2402_11109.*`) |
| :--- | :--- |
| Section 1.2 Preliminaries (`main.tex:239-279`) | `Job`, `MachineSpec`, `Batch`, `scheduleCost`, `IsValidSchedule`, `optCost`, `Agreeable`, `OnlineAlgorithm` |
| Theorem `thm: main` (`main.tex:177-180`) | `theorem_main`, `main_eight_competitive`, `mainTimed_spec` |
| Theorem `thm: agreeable` (`main.tex:184-189`) | `theorem_agreeable`, `greedy_two_competitive`, `greedyTimed_spec` |
| Theorem `thm: lb` (`main.tex:193-195`) | `theorem_lb`, `adversary_ratio_bound` |
| Algorithm 1 `algo:greedy` (`main.tex:303-321`) & `GetOptimalBatches` | `greedyOnlineAlg`, `getOptimalBatches`, `greedyTimed`, `computeDPTable`, `packFromTable` |
| Lemma `two_disjoint` (`main.tex:348-355`) | `greedy_three_times_disjoint`, `greedy_intervals_at_most_two_overlap` |
| Proposition `prop: cost-ratios` (`main.tex:499-513`) | `prop_cost_ratios`, `MachineSpec.toPow2Spec`, `OnlineAlgorithm.liftFromPow2_competitive` |
| Assumption `assm: cost-ratios` (`main.tex:516-518`) | `Pow2MachineSpec` |
| Proposition `prop: cost-per-person` (`main.tex:528-544`) | `prop_cost_per_person` |
| Proposition `prop:UB-K` (`main.tex:550-559`) | `prop_UB_K_le_log_add_one`, `prop_UB_K_relevant_le_clog_add_one` (see `## Formalization Notes`) |
| Definition `def: characterization` (`main.tex:575-587`) | `IntervalEntry`, `intervalTargetCard`, `IsValidIntervalAssignment`, `sigma` |
| Lemma `lem: valid-assgn-lb` (`main.tex:592-599`) | `valid_interval_assignment_schedule_lb`, `valid_interval_assignment_opt_lb` |
| Claim `claim: helper-1` (`main.tex:618-630`) | `claim_helper_1` |
| Claim `claim: helper-2` (`main.tex:632-637`) | `claim_helper_2` |
| Claim `claim: helper-3` (`main.tex:639-644`) | `claim_helper_3` |
| Algorithm `alg: main` (`main.tex:679-698`) | `mainPow2OnlineAlg`, `mainOnlineAlg`, `mainPow2Timed`, `mainTimed` |
| Algorithm `alg: type` (`main.tex:717-745`) | `decideNextBatch`, `decideTypeLoop` |
| Lemma `lem: cond-1-2` (`main.tex:769-773`) | `lem_cond_1_2` |
| Proposition `prop: cond-3` (`main.tex:859-865`) | `prop_cond_3` |
| Lemma `lem: cond-4` (`main.tex:871-876`) | `lem_cond_4` |
| Section 3.3 `O(n log n)` runtime (`main.tex:903-921`) | `mainPow2Alg_maxType_le`, `mainPow2RawTimed_spec`, `mainPow2Timed_spec`, `mainTimed_spec` |
| Section 4 adversary (`main.tex:924-996`) | `advSpec`, `adversary_ratio_bound`, `theorem_lb` |
| Appendix A (`sec: app-algs`, `main.tex:1046-1090`) | `appASpec`, `greedy_not_const_competitive_general`, `appendixA_lazy_ratio` |
| Appendix B Lemma `l_lb_tight` (`main.tex:1102-1195`) | `valid_interval_assignment_lb_tight` |

## Formalization Notes

1. **Proposition `prop:UB-K` (`main.tex:550-559`, `arXiv:2402.11109`)**:
   - The proposition states that under Assumption `assm: cost-ratios` (and Proposition `prop: cost-per-person`, which yields `B_k ≥ 2^k`), the number `K` of distinct machine types satisfies `K ≤ log₂ n` for `n` jobs, arguing that any type `k` with `B_k > n` can be discarded.
   - Two edge details arise in the literal inequality `K ≤ log₂ n`:
     1. **Off-by-one for `0`-indexed types (`0, 1, ..., ⌊log₂ n⌋`)**: Even when discarding every type with `B_k > n`, the surviving types `{k | B_k ≤ n}` for `(B_k, c_k) = (2^k, 2^k)` and `n = 4` are `{0, 1, 2}`, which has cardinality `K = 3 > 2 = log₂ 4` (verified under standard Lean axioms by `Papers.arxiv_2402_11109.prop_UB_K_literal_counterexample`).
     2. **One type with `B_k > n` can still be uniquely optimal**: When `B_{k-1} < n < B_k`, a single machine of type `k` (cost `2^k`) can be strictly cheaper than covering all `n` jobs with types satisfying `B_ℓ ≤ n` (for example, `n = 5` simultaneous jobs with `K = 3` types `(1, 1), (2, 2), (10, 4)` achieve optimal cost `≤ 4` using type `2`, whereas every valid schedule using only types with `B_ℓ ≤ 5` has cost at least `5`, verified under standard Lean axioms by `Papers.arxiv_2402_11109.prop_UB_K_above_n_relevant_counterexample`). Thus only types with `B_{k-1} ≥ n` (equivalently `k ≥ 1` and `n ≤ B_{k-1}`) are strictly dominated.
   - **Sharp repaired bounds proved in Lean**:
     - `Papers.arxiv_2402_11109.prop_UB_K_le_log_add_one`: for any `Pow2MachineSpec` and `n ≥ 1`, every type `k` with `B_k ≤ n` satisfies `k ≤ Nat.log 2 n`, so at most `Nat.log 2 n + 1` types satisfy `B_k ≤ n`.
     - `Papers.arxiv_2402_11109.prop_UB_K_relevant_le_clog_add_one`: every non-dominated type `k` (`k = 0` or `B_{k-1} < n`) satisfies `k ≤ Nat.clog 2 n`, so at most `Nat.clog 2 n + 1` non-dominated types exist, and every valid schedule transforms into an equal-or-lower-cost valid schedule using only types `k ≤ Nat.clog 2 n`.
   - Crucially, `Papers.arxiv_2402_11109.mainPow2Alg_maxType_le` proves that Algorithm `alg: main` only ever emits types `k ≤ Nat.clog 2 n`, so the `O(n log n)` runtime bound of Theorem `thm: main` holds unconditionally with zero loss.
