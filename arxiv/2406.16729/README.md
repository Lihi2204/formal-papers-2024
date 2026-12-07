# Formalization of *Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation* (`arXiv:2406.16729`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation*
- **Author(s)**: Nazma Akter Zinnia, Eisuke Hanada
- **Copyright**: Copyright © 2024 Nazma Akter Zinnia, Eisuke Hanada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16729 (`arXiv:2406.16729v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all algorithmic definitions, correctness properties, exact operation and
loop-iteration counts, query-complexity bounds, asymptotic complexity classifications, and the
Table 2 worked example from `arXiv:2406.16729v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All declarations reside in `namespace Papers.arxiv_2406_16729` and build directly on canonical
upstream definitions from `Mathlib` (`Asymptotics.IsBigO`, `Asymptotics.IsTheta`,
`Asymptotics.IsLittleO`, `Nat.log`, `Nat.clog`, `List.Pairwise`), `Cslib`
(`Cslib.Algorithms.Lean.TimeM`, `Cslib.FreeM`, `Cslib.Query.UpperBound`, `Cslib.Query.LowerBound`,
`Cslib.Query.IsSort.lowerBound_infinite`), and `CslibFrontier`
(`Cslib.Algorithms.Lean.lowerBound`, `Cslib.Query.ProbeQuery`, `Cslib.Query.lowerBoundQ`,
`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram_computesListInTime`).

Hardware/OS requirement tables (§2, Table 1), JavaScript file-generation scripts (§5.2), and
empirical wall-clock timing experiments across four machines (§5.1, §5.3, Tables 3–4) are
non-mathematical experimental observations and are outside the scope of formal proof.

## Module Structure & Source Mapping

| Source section (`arXiv:2406.16729v1`) | Main Lean declarations (`Papers.arxiv_2406_16729.*`) | Summary |
| :--- | :--- | :--- |
| Abstract, §3.1, §4.3 | `linearSearchM`, `linearSearchQ`, `linearSearchM_eq_some_iff`, `linearSearchM_isSome_iff`, `linearSearchM_best_case`, `linearSearchM_time_le`, `linearSearchM_time_of_eq_none`, `linearSearchM_sum_time_of_nodup`, `linearSearchQ_upperBound`, `linearSearchQ_lowerBound`, `linearSearch_avg_isTheta_id` | Standard linear search correctness on arbitrary arrays; exact comparison counts (`1` best, `n` worst, `(n + 1) / 2` uniform average, `Θ(n)`). |
| Abstract, §3.2, §4.3 | `binarySearchM`, `binarySearchViaLowerBound`, `binarySearchLowerBoundQ`, `binarySearchM_sound`, `binarySearchM_isSome_iff`, `binarySearchM_unsorted_counterexample`, `binarySearchM_best_case`, `binarySearchM_time_le`, `binarySearchM_worst_case_tight`, `binarySearchM_sum_time_le`, `binarySearchViaLowerBound_isSome_iff`, `binarySearchLowerBoundQ_upperBound`, `wordRAM_binarySearch_time`, `binarySearch_worst_isTheta_log` | 3-way early-exit binary search and `CslibFrontier` threshold-probe / WordRAM binary search; sorted correctness, unsorted failure witness, `1` best case, tight `Nat.log 2 n + 1 = Θ(log n)` worst case, and `O(log n)` average bound. |
| Abstract, §3.3 | `sort_query_lowerBound`, `linear_lt_sort_lowerBound`, `linear_isLittleO_sortLowerBound`, `binarySearch_isLittleO_twoPointer` | Binary search `O(log n)` strictly beats linear/two-pointer `Θ(n)` on sorted data; sorting unsorted data first requires `≥ Nat.clog 2 (n!)` comparisons (`Cslib.Query.IsSort.lowerBound_infinite`), strictly exceeding `n` for all `n ≥ 4` and satisfying `n = o(Nat.clog 2 (n!))`. |
| §4.1–§4.2, §4.3, §5.3 | `twoPointerSearchM`, `twoPointerSearchCmpM`, `twoPointerSearchQ`, `twoPointerSearchAllM`, `twoPointerSearchM_isSome_iff`, `twoPointerSearchM_best_case_left`, `twoPointerSearchM_best_case_right`, `twoPointerSearchM_time_le`, `twoPointerSearchM_time_of_eq_none`, `twoPointerSearchM_of_nodup`, `twoPointerSearchM_sum_time_of_nodup`, `twoPointerSearchCmpM_time_le`, `twoPointerSearchCmpM_time_of_eq_none`, `twoPointerSearchCmpM_of_nodup`, `twoPointerSearchCmpM_sum_time_of_nodup`, `twoPointerSearchQ_isUnsortedSearchAlg`, `twoPointerSearchQ_upperBound`, `twoPointerSearchQ_lowerBound`, `twoPointerSearchAllM_mem_iff`, `twoPointerSearchAllM_nodup`, `twoPointerSearchAllM_length_eq_count`, `twoPointerSearchAllM_time` | Full correctness on arbitrary arrays; best case `1` iteration (`≤ 2` comparisons) at either endpoint; worst case `⌈n / 2⌉` iterations and `n` comparisons (`Θ(n)`); uniform average sum `⌊(n + 1)² / 4⌋` iterations (strictly less than linear search for `n ≥ 2`) and `n(n + 1)/2` comparisons (equal to linear search); duplicate-collecting scan collecting exact `a.toList.count x` unique indices in `⌈n / 2⌉` iterations. |
| Abstract, §4.3, §5.3 & Unsorted Lower Bound | `IsUnsortedSearchAlg`, `unsorted_search_lowerBound`, `isUnsortedSearchAlg_nonvacuity_witness`, `twoPointer_worst_iters_lt_linear`, `twoPointer_sum_iters_lt_linear`, `twoPointer_sum_cmps_eq_linear`, `twoPointer_cmp_gt_linear_left_interior`, `twoPointer_cmp_lt_linear_right_tail`, `twoPointer_worst_iters_isTheta_id`, `twoPointer_avg_iters_isTheta_id`, `not_twoPointer_isBigO_binary`, `not_twoPointer_isLittleO_linear` | Adversary lower bound proving every deterministic unsorted-array equality-probe algorithm requires `≥ n` worst-case queries (showing `twoPointerSearchQ` and `linearSearchQ` are worst-case query-optimal); sharp index regions where two-pointer uses more (`0 < k ≤ (n - 1) / 2`) vs. fewer (`2n ≤ 3k`) comparisons than linear search; asymptotic comparisons. |
| §4.3, Table 2 Example | `table2Array`, `table2_linearSearch`, `table2_twoPointerSearch`, `table2_binarySearch_threeWay`, `table2_binarySearch_lowerBoundQ` | Exact evaluation on `#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]` searching for the 9th element (`9`, 0-based index `8`). |

## Formalization Notes

During formalization of `arXiv:2406.16729v1`, several statement-level discrepancies in the source
pseudocode and prose were identified, witnessed by compiling counterexamples under standard Lean
axioms, and paired with sharp corrected formulations:

1. **§4.2 Version-1 pseudocode initialization and reported index:**
   Step 1 initializes `i = 1` and `j = n - 1` (mixing 1-based and 0-based indexing, unlike §4.1,
   which writes `i = 0, j = n - 1`), and Step 6 unconditionally prints `index i` whenever
   `A[i] = x ∨ A[j] = x`. Under 0-based indexing, `twoPointerLiteralV1_misses_index_zero` proves
   that `twoPointerLiteralV1 #[42, 7] 42 = none` despite `#[42, 7][0] = 42`, and
   `twoPointerLiteralV1_wrong_index_on_right_hit` proves that searching `#[10, 20, 30]` for `30`
   reports `some 1` (or `some 0` even after fixing initialization to `i = 0`), where the element at
   the reported index does not equal `30`. The repaired 0-based algorithm `twoPointerSearchM`
   (matching §4.1 and §4.2 Version 2) distinguishes left and right hits and is proved sound and
   complete in `twoPointerSearchM_isSome_iff`.

2. **Asymptotic complexity comparison in the Abstract and §5.3 Discussion:**
   The Abstract states that *"the two pointer technique provides better time complexity than a
   normal linear or binary search"* before noting in the next sentence that its best-case (`O(1)`)
   and average-case (`O(n)`) complexities match standard linear search. Formally:
   - `twoPointer_worst_iters_isTheta_id` and `twoPointer_avg_iters_isTheta_id` prove that
     two-pointer search has exact asymptotic order `Θ(n)` (both worst-case and uniform average-case
     loop iterations).
   - `not_twoPointer_isBigO_binary` and `binarySearch_isLittleO_twoPointer` prove that `⌈n / 2⌉` is
     not `O(log n)` and that binary search is strictly faster asymptotically (`o(two-pointer)`) on
     already-sorted arrays.
   - `not_twoPointer_isLittleO_linear` proves that `⌈n / 2⌉` is not `o(n)`.
   - `unsorted_search_lowerBound` proves that *no* deterministic equality-probe algorithm on
     unsorted arrays can use fewer than `n` worst-case element queries, and
     `twoPointer_sum_cmps_eq_linear` proves that uniform average-case element comparisons are
     identically `(n + 1) / 2` for both algorithms (while `twoPointer_cmp_gt_linear_left_interior`
     shows two-pointer performs strictly *more* element comparisons on left-half interior indices
     `0 < k ≤ (n - 1) / 2`).
   - Where two-pointer linear search genuinely improves over standard linear search is in **loop
     iterations** (`twoPointer_worst_iters_lt_linear`: `⌈n / 2⌉ < n`, and
     `twoPointer_sum_iters_lt_linear`: `⌊(n + 1)² / 4⌋ < n(n + 1) / 2` for `n ≥ 2`), in **right-end
     targets** (`twoPointer_cmp_lt_linear_right_tail`: strictly fewer comparisons for `2n ≤ 3k`),
     and over sort-then-binary-search on unsorted data (`linear_isLittleO_sortLowerBound`).

3. **§4.3 Table 2 worked example comparison counts:**
   For the 10-element sorted array `table2Array = #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]` searching for
   the 9th element (`9`, 0-based index `8`):
   - `table2_linearSearch` confirms exactly `9` comparisons for linear search.
   - `table2_twoPointerSearch` confirms `2` loop iterations (matching Table 2's reported `2`) and
     `4` individual element equality comparisons (`a[0], a[9], a[1], a[8]`).
   - `table2_binarySearch_threeWay` shows that §3.2's literal 3-way early-exit binary search
     (`mid = ⌊(beg + end) / 2⌋`) locates `9` in `3` midpoint probes (`mid = 4, 7, 8`), whereas the
     worst case on 10 elements (locating the 10th element `10`) takes `4` probes
     (`Nat.log 2 10 + 1 = 4`). By contrast, `table2_binarySearch_lowerBoundQ` shows that the
     threshold-probe `lowerBoundQ` algorithm plus `1` final equality test takes `3 + 1 = 4`
     comparisons on `9`.

4. **§5.3 first-iteration claim for unique values:**
   Section 5.3 states that *"for a unique value, it gives the expected result in the first
   iteration, regardless of if it is from the left or right side."* This holds for the two
   endpoints `k = 0` and `k = n - 1` (`twoPointerSearchM_best_case_left`,
   `twoPointerSearchM_best_case_right`), but does not hold for interior unique elements:
   `twoPointerSearchM_not_first_iter_on_interior` proves that searching `#[10, 20, 30]` for the
   unique middle element `20` takes `2` iterations.

## Verification

All modules build cleanly with `warningAsError = true` under Lean `v4.36.0` using
`lake build`, pass `module-system`, `axioms`, `runLinter`, and repository
static checks with zero `sorry`, zero `admit`, and only standard Lean axioms.
