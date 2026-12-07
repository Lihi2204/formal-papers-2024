# Rahmani Sort (`arXiv:2402.19107`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algorithms, correctness properties, exact sequential-RAM step counts,
comparison-query complexity, and uniform-permutation average-case analysis from Mohammad Khalid
Imam Rahmani's preprint *"Rahmani Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn)
Complexity"* (`arXiv:2402.19107v1`).

## Source & Attribution

- **Title**: *Rahmani Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity*
- **Author(s)**: Mohammad Khalid Imam Rahmani
- **Copyright**: Copyright © 2024 Mohammad Khalid Imam Rahmani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19107v1 (`arXiv:2402.19107v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all sound mathematical definitions, algorithms, and complexity analyses of
`arXiv:2402.19107v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and provides formal machine-checked refutations (with explicit counterexamples and
asymptotic proofs) for several claims in the preprint that do not hold in the sequential RAM model
specified in Section 4.3. All declarations live inside
`namespace Papers.arxiv_2402_19107` and are exported via `Papers/arxiv_2402_19107.lean`.

### Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2402_19107.Defs` | Definitions 1–2 (`IsPartialOrderRel`, `IsValidSortResult`, `IsStableSortOn`), `inversionCount`, cost-instrumented `RAHMANI-SORT` / `ISEARCH` / `stableRahmaniSortBy` / `INSERTION-SORT`, step-count monoids and weight structures (Tables 2–3), and benchmark inputs (`sortedInput`, `revInput`, `nearlyRevInput`, `permList`). |
| `Papers.arxiv_2402_19107.Correctness` | Full sorting correctness (`rahmaniSort_isValidSortResult`, `rahmaniSort_eq_insertionSort`), Definition 2 worked example, exact inversion-count identity for shifts, counterexamples refuting Table 1 stability (`not_isStableSortOn_rahmaniSortBy`), and stability proofs for `stableRahmaniSortBy` and `insertionSortBy`. |
| `Papers.arxiv_2402_19107.Complexity` | Universal Table 3 step-count invariants, `O(n log n)` key-comparison bound, `O(n²)` sequential-RAM upper bound, exact `Θ(n)` best-case and `Θ(n²)` reverse-sorted costs, formal disproof of `O(n log n)` total sequential-RAM time, `Tᵢ' = 1` unit-insertion counterfactual (`O(n log n)` worst-case and `Θ(n)` on `revInput`), and `nearlyRevInput` refinement. |
| `Papers.arxiv_2402_19107.InsertionSort` | Exact Table 2 analysis of classical `INSERTION-SORT`: universal invariants, `O(n²)` upper bound, `Θ(n)` best-case (confirming Section 4.2.1's remark on Eq. 1), `Θ(n²)` reverse-sorted worst-case, and key-comparison separation against `RAHMANI-SORT`. |
| `Papers.arxiv_2402_19107.AverageCase` | Exact uniform-permutation expectations over `Equiv.Perm (Fin n)`: `n(n - 1)/4` shifts for both algorithms, `Θ(n²)` average-case costs, `Hₙ - 1` harmonic expectations for Table 3 lines 3 and 6, and formal disproofs of `O(n log n)` average-case time, the `1/3` probability assumption, `checkStart = n - 1`, and Section 4.4.3's average-slower-than-worst claim. |
| `Papers.arxiv_2402_19107.QueryComplexity` | Comparison-query decision-tree formalization (`rahmaniSortQ`) reusing `Cslib.Query.IsSort`, `Cslib.Query.UpperBound`, and `Cslib.Query.IsSort.lowerBound_infinite` (`⌈log₂(n!)⌉` lower bound), agreement with `Cslib.Query.insertionSort` and `Cslib.Query.mergeSort`, and unconditional joint non-vacuity witnesses. |

## Formalization Notes

### Refuted Claims

Under all standing assumptions of `arXiv:2402.19107v1` (specifically the single-CPU sequential RAM
model with positive step costs `C₁, …, C₁₂` stated in Section 4.3), the following
claims of the preprint are formally refuted in Lean 4 under standard Lean axioms:

- **Section 3.2 `O(n log n)` total running-time claim (Title, Section 3.2, and Section 6, `arXiv:2402.19107v1`)**:
  disproved by `Papers.arxiv_2402_19107.not_costIsBigO_nlogn_rahmaniSort`,
  `Papers.arxiv_2402_19107.not_isBigO_nlogn_rahmaniSort_revInput`, and
  `Papers.arxiv_2402_19107.not_isBigO_nlogn_averageRahmaniCost`. While key comparisons are
  `O(n log n)` (`Papers.arxiv_2402_19107.rahmaniSort_comparisons_costIsBigO_nlogn`), array
  shifting in lines 9–11 executes `n(n - 1)/2` writes on `revInput n` and `n(n - 1)/4` writes in
  expectation over `Equiv.Perm (Fin n)`, forcing `Θ(n²)` sequential-RAM time whenever
  `C₉ + C₁₀ + C₁₁ > 0`.
- **Table 1 stability claim (Section 2.7, Table 1, `arXiv:2402.19107v1`)**:
  disproved by `Papers.arxiv_2402_19107.not_isStableSortOn_rahmaniSortBy`, backed by concrete
  counterexamples `Papers.arxiv_2402_19107.rahmaniSortBy_counterexample_boundary` (line 5
  `if a[i] ≤ a[1]` on `[(1, 0), (2, 0), (1, 1)]`) and
  `Papers.arxiv_2402_19107.rahmaniSortBy_counterexample_isearch` (`ISEARCH` `if key = a[mid]
  then return mid + 1` on `[(0, 0), (1, 0), (1, 1), (2, 0), (1, 2)]`). A repaired variant using
  strict `<` and upper-bound binary search is proved stable in
  `Papers.arxiv_2402_19107.stableRahmaniSortBy_stable`.
- **Table 3 & Section 4.4.3 uniform `1/3` probabilities and `checkStart = n - 1` (Section 4.3 Table 3 and Section 4.4.3, `arXiv:2402.19107v1`)**:
  disproved for every `n ≥ 2` by `Papers.arxiv_2402_19107.averageContBranch_ne_third`,
  `Papers.arxiv_2402_19107.averageSetFirst_ne_third`,
  `Papers.arxiv_2402_19107.averageContBranch_four` (`13/12 ≠ 1` at `n = 4`), and
  `Papers.arxiv_2402_19107.averageCheckStart_lt_pred`. The exact expectations over uniform
  `Equiv.Perm (Fin n)` are the harmonic numbers `Hₙ - 1 = ∑_{k=2}^n 1/k`
  (`Papers.arxiv_2402_19107.averageContBranch_eq_harmonic_sub_one`,
  `Papers.arxiv_2402_19107.averageSetFirst_eq_averageContBranch`), and line 5 obeys the universal
  structural identity `checkStart = n - 1 - contBranch`
  (`Papers.arxiv_2402_19107.rahmaniSortByTime_invariants`).
- **Section 4.4.3 average-slower-than-worst claim (Section 4.4.3, `arXiv:2402.19107v1`)**:
  disproved asymptotically for every weight assignment with `C₉ + C₁₀ + C₁₁ > 0` by
  `Papers.arxiv_2402_19107.averageRahmaniCost_eventually_lt_revInput`: average-case cost is
  `(C₉ + C₁₀ + C₁₁)/4 · n² + O(n log n)` whereas `revInput n` requires at least
  `(C₉ + C₁₀ + C₁₁)/2 · n²`.

Downstream results not formalized (depend on the four refuted claims above): None beyond the four
directly refuted claims themselves; every other formalizable claim in `arXiv:2402.19107v1` is proved
directly in this package.

### Additional Formalization Notes

- **Sequential RAM cost vs. comparison complexity (Title, Sections 3.2, 4.4.2, and 4.4.3, `arXiv:2402.19107v1`)**:
  Section 4.4.2 and Section 4.4.3 already observe that the shifting
  loop (lines 9–11) makes the sequential-RAM cost quadratic `O(n²)` / `Θ(n²)`, in tension with the
  title and Section 3.2's `O(n log n)` headline. Formalizing both the exact sequential-RAM cost
  (`totalCost`) and the comparison count (`keyComparisons` / `rahmaniSortQ`) clarifies the exact
  boundary: key comparisons are `O(n log n)` across all inputs, total sequential-RAM time is `Θ(n²)`
  in both worst and average cases, and substituting the paper's `Tᵢ' = 1` unit-insertion
  counterfactual (`unitInsertCost`) yields `Θ(n)` on `revInput n` (confirming Section 4.4.2) and
  `O(n log n)` across all inputs and in expectation (clarifying Section 4.4.3).
- **Reverse-sorted input vs. global worst-case cost (Section 4.4.2, `arXiv:2402.19107v1`)**:
  On `revInput n`, line 5 (`a[i] ≤ a[1]`) always succeeds so `ISEARCH` is never called (`Tᵢ = 0`).
  If `C₇ > 0`, placing the minimum first via `nearlyRevInput n = [0, n - 1, n - 2, …, 1]` invokes
  `ISEARCH` at every step `i ≥ 3` (`Ω(n log n)` iterations) while losing only `n - 1` shift writes;
  `Papers.arxiv_2402_19107.rahmaniSort_nearlyRevInput_exceeds_revInput` proves that
  `nearlyRevInput n` strictly exceeds `revInput n` in total sequential-RAM cost for all sufficiently
  large `n`.
- **Stability of `RAHMANI-SORT` and repaired variant (Section 2.7 Table 1 and Section 3.3, `arXiv:2402.19107v1`)**:
  Both non-strict boundary insertion (`if a[i] ≤ a[1] then j ← 1`) and early-exit binary search
  (`if key = a[mid] then return mid + 1`) invert equal-key records. Replacing `≤` by strict `<` and
  `ISEARCH` by an upper-bound binary search (`upperBoundSearchLoop`) produces `stableRahmaniSortBy`,
  which is proved both sorting-correct and stable (`stableRahmaniSortBy_stable`).
- **Classical `INSERTION-SORT` best-case equation (Section 4.2.1, Eq. 1, `arXiv:2402.19107v1`)**:
  Section 4.2.1 prints `O(n²)` in Eq. 1 and immediately notes `"The Eq. 1 is not correct."` in
  Section 4.2.1. `Papers.arxiv_2402_19107.insertionSort_bestCase_isTheta_linear` and
  `Papers.arxiv_2402_19107.not_isTheta_sq_insertionSort_bestCase` formally confirm Table 1's
  linear `Θ(n)` best-case bound and Section 4.2.1's remark.
- **Empirical software sections (Sections 3.4 and 5, `arXiv:2402.19107v1`)**:
  Section 3.4 provides a Java implementation and Section 5 reports empirical nanosecond timing
  tables on Java benchmark datasets of sizes `500` to `2,500,000`. As experimental hardware timings
  rather than mathematical theorems, Sections 3.4 and 5 are not formalized.

## Source-to-Lean Correspondence

| Source Item (`arXiv:2402.19107v1`) | Lean Declaration(s) (`Papers.arxiv_2402_19107.*`) | Status |
| :--- | :--- | :--- |
| Section 2.1, Definition 1 | `IsPartialOrderRel`, `isPartialOrderRel_le` | Formalized |
| Section 2.1, Definition 2 & worked example | `IsValidSortResult`, `rahmaniSort_paper_example` | Formalized |
| Sections 1 & 2.3, Comparison lower bound | `rahmaniSortQ`, `rahmaniSortQ_isSort`, `rahmaniSortQ_lowerBound`, `rahmaniSortQ_upperBound` | Formalized (via `Cslib.Query`) |
| Section 2.7, Table 1 (`INSERTION-SORT`) | `insertionSortImperative_isValidSortResult`, `insertionSortBy_stable`, `insertionSort_bestCase_isTheta_linear`, `insertionSort_worstCase_isTheta_sq`, `averageInsertionCost_isTheta_sq` | Formalized |
| Section 2.7, Table 1 (`RAHMANI-SORT` stability) | `not_isStableSortOn_rahmaniSortBy`, `rahmaniSortBy_counterexample_boundary`, `rahmaniSortBy_counterexample_isearch`, `stableRahmaniSortBy_stable` | Refuted + repaired variant |
| Title, §3.2 & §6 `O(n log n)` claim | `not_costIsBigO_nlogn_rahmaniSort`, `not_isBigO_nlogn_rahmaniSort_revInput`, `not_isBigO_nlogn_averageRahmaniCost`, `rahmaniSort_comparisons_costIsBigO_nlogn` | Refuted (comparisons `O(n log n)`) |
| §3.3.1–3.3.2 `RAHMANI-SORT` & `ISEARCH` | `iSearchLoop`, `shiftLoop`, `rahmaniSortByTime`, `rahmaniSort`, `rahmaniSort_isValidSortResult`, `rahmaniSort_eq_insertionSort` | Formalized |
| §4.2, Table 2 `INSERTION-SORT` | `insertionSortByTime_invariants`, `insertionSortByTime_of_pairwise_le`, `not_isTheta_sq_insertionSort_bestCase`, `insertionSortByTime_of_pairwise_gt`, `insertionSort_totalCost_costIsBigO_sq`, `averageInsertionCost_eq`, `comparison_separation_revInput` | Formalized |
| §4.3, Table 3 `RAHMANI-SORT` invariants | `RahmaniStepCounts`, `RahmaniWeights`, `rahmaniSortByTime_invariants`, `rahmaniSortTime_shiftWrite_eq_inversionCount` | Formalized |
| §4.4.1 Best case `Ω(n)` / `Θ(n)` | `rahmaniSortByTime_of_pairwise_le`, `rahmaniSortTime_sortedInput_totalCost`, `rahmaniSort_bestCase_isTheta_linear`, `rahmaniSort_bestCase_optimal` | Formalized |
| §4.4.2 Worst case `O(n²)` & `Tᵢ'=1` | `rahmaniSortByTime_of_pairwise_gt`, `rahmaniSort_totalCost_costIsBigO_sq`, `rahmaniSort_revInput_isTheta_sq`, `rahmaniSort_revInput_unitInsertCost_isTheta_linear`, `rahmaniSort_unitInsertCost_costIsBigO_nlogn`, `rahmaniSort_nearlyRevInput_exceeds_revInput` | Formalized + refined |
| §4.4.3 Average case `Θ(n²)` & refutations | `averageRahmaniShifts_eq`, `averageRahmaniCost_isTheta_sq`, `averageRahmaniUnitInsertCost_isBigO_nlogn`, `averageContBranch_eq_harmonic_sub_one`, `averageContBranch_ne_third`, `averageSetFirst_ne_third`, `averageCheckStart_lt_pred`, `averageRahmaniCost_eventually_lt_revInput` | `Θ(n²)` proved; `1/3` & avg-vs-worst refuted |
| Non-vacuity witnesses | `nonvacuous_paper_predicates` | Formalized |

## Upstream Declarations Reused

- **Mathlib**: `List.insertionSort`, `List.Perm`, `List.Pairwise`, `Equiv.Perm`, `Nat.log`,
  `Real.log`, `Asymptotics.IsBigO`, `Asymptotics.IsTheta`, `Asymptotics.IsLittleO`,
  `isLittleO_log_rpow_atTop`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.FreeM`, `Cslib.Query.LEQuery`,
  `Cslib.Query.IsSort`, `Cslib.Query.IsSort.eval_eq`, `Cslib.Query.IsSort.lowerBound_infinite`,
  `Cslib.Query.UpperBound`, `Cslib.Query.LowerBound`, `Cslib.Query.insertionSort`,
  `Cslib.Query.mergeSort`.
- **CslibFrontier**: `Cslib.CostIsBigO`, `Cslib.CostIsBigO.of_le_nat`.
