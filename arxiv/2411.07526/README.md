# QR Sort: A Novel Non-Comparative Sorting Algorithm (`arXiv:2411.07526`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, theorems, propositions,
corollaries, optimizations, and Appendix A algorithms from *QR Sort: A Novel Non-Comparative
Sorting Algorithm* (`arXiv:2411.07526`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *QR Sort: A Novel Non-Comparative Sorting Algorithm*
- **Author(s)**: Randolph T. Bushman, Tanya M. Tebcherani, Alhassan S. Yasin
- **Copyright**: Copyright © 2024 Randolph T. Bushman, Tanya M. Tebcherani, Alhassan S. Yasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07526 (`arXiv:2411.07526v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical content of Sections 2–3 and Appendix A of
`arXiv:2411.07526` inside `namespace Papers.arxiv_2411_07526`:

- **Section 2 (General Algorithm, Correctness & Stability):** normalized remainder and quotient
  keys `r_i = (s_i - min(S)) mod d` and `q_i = ⌊(s_i - min(S)) / d⌋` (Equations (1)–(2)),
  Definition 1 (`IsStableKeySort`), Lemma 1 (`lemma_quotient_lt`), Theorem 1
  (`theorem_qrSort_sorted`), Theorem 2 (`theorem_qrSort_stable`), and equivalence with Mathlib's
  canonical stable sort `Tuple.sort`.
- **Section 3 (Implementation & Optimizations):** Counting Sort subroutine verification,
  Proposition 1 (`OptimalDivisorTheorem_RQ`) via real calculus (Equations (8)–(10)) plus exact
  discrete optimality of the integer divisor `d = ⌊√m⌋`, asymptotic `O(n + √m)` and `O(n)`
  (`m = O(n^2)`) bounds, Corollary 1 (`theorem_4_bypass_quotiet`) for bypassing the quotient sort
  at `d = m + 1` in `O(n)` time and space when `m = O(n)`, subtraction-free sorting for nonnegative
  inputs (Section 3.4), and bitwise key extraction for power-of-two divisors `d = 2^c` (Section
  3.5, Equations (12)–(13)).
- **Appendix A (Algorithms 1 & 2):** executable `Cslib.Algorithms.Lean.TimeM`-instrumented
  implementations of Counting Sort (`countingSortM`) and QR Sort (`qrSortM`, including both the
  `max_quot = 0` bypass branch and the two-pass branch), with exact correctness, stability, step
  count, and auxiliary-space proofs.
- **Out-of-scope empirical sections:** Sections 4–5 (`SortTester_C` C benchmark measurements,
  Table 2, and Figures 3–4) report empirical computational-unit experiments rather than
  mathematical theorems and are not formalized.

### Modeling Conventions

- Nonempty integer sequences of length `n > 0` are represented as `S : Fin n → ℤ` (with
  `hn : 0 < n`). Sorting permutations map each input index `i : Fin n` to its output position
  `dest i : Fin n` (so the sorted sequence is `S ∘ dest.symm` and "`s_i ⟶ s_j` in `S'`" is
  `dest i < dest j`), matching `Cslib.Algorithms.CountingSort.position` and Mathlib's
  `(Tuple.sort K).symm`.
- Proposition 1 is formalized in both continuous form (Equations (8)–(10) proving `d = √m`
  uniquely minimizes `qrCost n m d = n + d + m / d` on `(0, ∞)`) and discrete integer form
  (`natSqrt_minimizes_bucketCount` proving `d = Nat.sqrt m` globally minimizes the counting-bin
  sum `d + ⌊(m - 1) / d⌋ + 1` over all positive integers `d`, matching Figure 1's `d = ⌊√74⌋ = 8`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_07526.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2411_07526/Defs.lean` | `minVal`, `maxVal`, `rangePlusOne`, Eqs. (1)–(2), Definition 1 (`IsStableKeySort`), `countingSortDest`, `qrSortDest`, `qrSortSeq` |
| `Papers/arxiv_2411_07526/Correctness.lean` | Lemma 1, Theorem 1, Theorem 2, quotient-sort bypass correctness, Section 3.4 subtraction-free sorting, Section 3.5 bitwise keys (Eqs. (12)–(13)) |
| `Papers/arxiv_2411_07526/Algorithms.lean` | Appendix A Algorithms 1 & 2 (`countingSortM`, `qrSortM`) in `TimeM ℕ` with exact correctness, stability, time, and auxiliary-space theorems |
| `Papers/arxiv_2411_07526/Complexity.lean` | Proposition 1 (Eqs. (8)–(10), global minimization, `natSqrt_minimizes_bucketCount`, `O(n + √m)`, `m = O(n^2) → O(n)`) and Corollary 1 (`O(n)` bypass) |
| `Papers/arxiv_2411_07526/Witnesses.lean` | Unconditional non-degenerate witnesses covering signed duplicates, Figure 1 (`m = 74`, `d = 8 = 2^3`), Corollary 1 bypass, and Section 3.4 bin savings |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_07526` |
| :--- | :--- |
| Eqs. (1)–(2), normalized keys (`main.tex:118-124`) | `remainderKey`, `quotientKey`, `coe_remainderKey`, `coe_quotientKey`, `coe_quotientKey_eq_floor`, `quotient_remainder_eq` |
| Quotient bypass criterion `⌊m/d⌋ = 0` (`main.tex:126`) | `quotientKey_eq_zero_of_div_eq_zero`, `qrSortDest_eq_remPass_of_maxQuot_eq_zero`, `remPass_isStableKeySort_of_div_eq_zero` |
| Lemma 1 (`\label{Lemma}`, `main.tex:133-135`) | `quotientKey_le_of_lt`, `lemma_quotient_lt` |
| Definition 1 (`\label{stable_def}`, `main.tex:167-169`) | `IsStableKeySort`, `isStableKeySort_iff_monotone_and_isStable`, `isStableKeySort_iff_eq_sort_symm` |
| Theorem 1 (`\label{SortTheorem}`, `main.tex:171-173`) | `theorem_qrSort_sorted`, `qrSortSeq_monotone`, `qrSortSeq_perm_and_sortedLE` |
| Theorem 2 (`\label{StableTheorem}`, `main.tex:183-185`) | `theorem_qrSort_stable`, `qrSort_isStableKeySort`, `qrSortDest_eq_tupleSort_symm` |
| Proposition 1 (`\label{OptimalDivisorTheorem_RQ}`, `main.tex:217-219`) | `qrCost`, `hasDerivAt_qrCost`, `qrCost_deriv_eq_zero_iff`, `hasDerivAt_qrCost_deriv`, `qrCost_second_deriv_pos`, `qrCost_sqrt_le`, `isMinOn_qrCost_sqrt`, `qrCost_sqrt_isBigO`, `natSqrt_minimizes_bucketCount`, `qrSortM_optimalDivisor_isBigO` |
| Abstract `m ≤ O(n^2)` linear regime (`main.tex:64, 339`) | `qrSortM_linear_of_quadratic_range_isBigO` |
| Corollary 1 (`\label{theorem_4_bypass_quotiet}`, `main.tex:247-249`) | `div_eq_zero_iff_succ_le`, `corollary_bypass_quotient_qrCost`, `corollary_bypass_quotient_algorithm`, `corollary_bypass_quotient_isBigO` |
| Section 3.4, Subtraction-Free Sorting (`main.tex:259-260`) | `rawRemainderKey`, `rawQuotientKey`, `rawQRSortDest`, `rawQRSort_isStableKeySort`, `normalized_quotientBins_le_raw`, `normalized_quotientBins_lt_raw` |
| Section 3.5, Bitwise Substitution, Eqs. (12)–(13) (`main.tex:262-273`) | `bitwiseRemainderKey`, `bitwiseQuotientKey`, `bitwiseRemainderKey_eq`, `bitwiseQuotientKey_eq`, `bitwiseQRSortDest_eq_qrSortDest`, `bitwiseQRSort_isStableKeySort` |
| Algorithm 1 (`\label{pseudo_code_counting_key_sort}`, `main.tex:364-418`) | `countingSortM`, `countingSortAuxSpace`, `countingSortM_snd_ret`, `countingSortM_fst_ret`, `countingSortM_time`, `countingSortM_time_le` |
| Algorithm 2 (`\label{psuedo_code_qr_sort}`, `main.tex:423-480`) | `qrSortM`, `qrSortAuxSpace`, `qrSortM_ret_eq_qrSortSeq`, `qrSortM_ret_eq_comp_tupleSort`, `qrSortM_perm_and_sortedLE`, `qrSortM_time_of_bypass`, `qrSortM_time_of_twoPass`, `qrSortM_time_le`, `qrSortM_time_le_qrCost`, `qrSortAuxSpace_le_qrCost` |

## Upstream Libraries Reused

- **`CslibFrontier.Algorithms.Sorting.Counting`**: `Cslib.Algorithms.CountingSort.position`,
  `count_lt_succ`, `position_lt`, `position_lt_key`, `position_lt_same`, `position_bijective`.
- **`Cslib.Algorithms.Lean.TimeM`**: `Cslib.Algorithms.Lean.TimeM`, `TimeM.tick`, `TimeM.ret`,
  `TimeM.time`.
- **`Mathlib`**: `Tuple.sort`, `IsStable`, `Tuple.eq_sort_iff`, `Tuple.isStable_iff`,
  `List.SortedLE`, `Asymptotics.IsBigO`, `HasDerivAt`, `Real.sqrt`, `Nat.sqrt`,
  `Nat.and_two_pow_sub_one_eq_mod`, `Nat.shiftRight_eq_div_pow`.
