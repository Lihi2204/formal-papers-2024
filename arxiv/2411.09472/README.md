# Formalization of `arXiv:2411.09472`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rao Li, *An Algorithm for the Longest Common Subsequence and Substring
Problem for Multiple Strings* (`arXiv:2411.09472`), verified with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Algorithm for the Longest Common Subsequence and Substring Problem for Multiple Strings*
- **Author(s)**: Rao Li
- **Copyright**: Copyright © 2024 Rao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09472 (`arXiv:2411.09472v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Given strings $X_1, \dots, X_s$ and $Y_1, \dots, Y_t$ over an arbitrary alphabet $\Sigma$ (`α : Type*`) with $t > 0$, the $(s, t)$-longest common subsequence and substring (LCSS) problem asks for a longest string $H$ that is simultaneously a subsequence of every $X_u$ (`H.Sublist (X u)`) and a substring (infix) of every $Y_v$ (`H <:+: Y v`).

This formalization covers all definitions, Section 2 claims and remarks, the Section 3 dynamic-programming algorithm (**Algorithm A**), its correctness, and its time and space complexity bounds, together with a formal analysis and repair of Step 1's table initialization when $s + t \ge 3$ (see `## Formalization Notes`).

### Modules

- `Papers/arxiv_2411_09472.lean` — Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2411_09472/Defs.lean` — Problem specifications (`IsCommonSubseqSubstr`, `IsLongestCommonSubseqSubstr`), prefix-subsequence/prefix-suffix optimality (`IsPrefixSubseqSuffix`, `IsOptimalSuffixLcss`), existence and uniqueness of `Z[i₁, ..., iₛ; j₁, ..., jₜ]` (`suffixLcss`), optimal length `lcssLength`, and table index types (`TableIdx`, `PosIdx`).
- `Papers/arxiv_2411_09472/Claims.lean` — Section 2 results: Claims 1–4, Remark 1 / Claim 4', Remark 2, and Claim 5.
- `Papers/arxiv_2411_09472/Algorithm.lean` — Computable mixed-radix flat-array encoding (`finProd`, `encodeFinPi`, `encodeTableIdx`, `encodePosIdx`), lexicographic nested-loop enumeration (`lexFinPi`, `lexPosIdx`), Algorithm A (`algA`), table and output correctness (`algARun_table_eq`, `algARun_maxLength_eq`, `algA_correct`), and Step-1 axis-only vs. full-boundary initialization analysis (`isOnCoordAxis_iff_isOnBoundary_one_one`, `algAOptBoundaryInit_sound`, `algABoundaryInitWithBg_eq`, `algAOptAxisInit_counterexample`, `algAAxisInitWithBg_counterexample`).
- `Papers/arxiv_2411_09472/Complexity.lean` — `Cslib.Algorithms.Lean.TimeM ℕ`-instrumented Algorithm A (`algATimed`), exact and asymptotic $O(m_1 \cdots m_s n_1 \cdots n_t)$ time and space complexity bounds (`algA_space_eq`, `algA_space_le`, `algA_space_isBigO`, `algATimed_time_le`, `algATimed_time_isBigO`), and a concrete non-degenerate $(2, 2)$ joint non-vacuity witness (`witness_main_nonvacuous`).

### Upstream Library Reuse

- `Cslib.Algorithms.Lean.TimeM`: time-complexity monad (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) used to instrument Algorithm A and prove the $O(m_1 \cdots m_s n_1 \cdots n_t)$ time bound.
- `CslibFrontier.Foundations.Data.List.Extract`: adjacent factor lemma `List.take_eq_take_append_extract` used to identify suffixes of prefixes with `List.extract` slices for Step 4 of Algorithm A.
- `Mathlib`: `List.Sublist`, `List.IsInfix`, `List.IsSuffix`, `IsGreatest`, `Finset.sup`, `Nat.sum_range_choose`, `Fin.prod_univ_succ`, and `Asymptotics.IsBigO`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_09472.*`) |
| :--- | :--- |
| $(s, t)$-LCSS problem (Section 1, lines 53–57) | `IsCommonSubseqSubstr`, `IsLongestCommonSubseqSubstr`, `lcssLength`, `isGreatest_lcssLength` |
| Conditions `(1.1)`–`(1.s)`, `(2.1)`–`(2.t)`, `(3.1)` & `Z[i; j]` (Section 2, lines 73–92) | `IsPrefixSubseqSuffix`, `IsOptimalSuffixLcss`, `IsOptimalSuffixLcss.unique`, `suffixLcss`, `suffixLcss_spec` |
| Claim 1 (lines 94–102) | `claim1`, `claim1_length` |
| Claim 2 (lines 104–173) | `suffixLcss_match_all`, `claim2` |
| Claim 3 (lines 175–246) | `claim3` |
| Claim 4 (lines 248–338) | `claim4` (via `suffixLcss_eq_of_mismatch`) |
| Remark 1 / Claim 4' (lines 341–348) | `claim4_prime` (via `suffixLcss_eq_of_mismatch`) |
| Remark 2 (lines 349–353) | `remark2_sum_choose`, `remark2_formats_card` |
| Claim 5 (lines 355–379) | `claim5`, `claim5_isGreatest`, `lcssLength_eq_sup_posIdx` |
| Algorithm A & correctness (Section 3, lines 414–473) | `algARun`, `algA`, `algARun_table_eq`, `algARun_maxLength_eq`, `algA_correct`, `algA_length_eq` |
| Time complexity $O(m_1 \cdots m_s n_1 \cdots n_t)$ (lines 473–475) | `algATimed`, `algATimed_correct`, `algATimed_time_le_general`, `algATimed_time_le`, `algATimed_time_isBigO` |
| Space complexity $O(m_1 \cdots m_s n_1 \cdots n_t)$ (lines 474–475) | `algA_space_eq`, `algA_space_le`, `algA_space_isBigO` |

## Formalization Notes

1. **Step 1 table initialization in Algorithm A (`main.tex`:415–436, `arXiv:2411.09472`)**:
   In Step 1 of Algorithm A (`main.tex`:415–436), the pseudocode sets $W(i_1, \dots, i_s, j_1, \dots, j_t) \leftarrow 0$ only along the $s + t$ one-dimensional coordinate axes where a single index varies and all other $s + t - 1$ indices are $0$ (`IsOnCoordAxis`). For $s = t = 1$, these coordinate axes coincide with the full boundary of the table (`isOnCoordAxis_iff_isOnBoundary_one_one`). However, whenever $s + t \ge 3$, the dynamic-programming transitions in Claims 2, 3, 4, and 4' can read boundary cells having one zero coordinate and two or more positive coordinates (for example, cell $(0, 1; 1)$ when $s = 2, t = 1$).
   - **Counterexamples (under standard Lean axioms)**: On the valid positive-dimension, nonempty-string instance $s = 2, t = 1$, $X_1 = [0], X_2 = [1], Y_1 = [1]$ (`axisCounterX`, `axisCounterY`), the theorem `Papers.arxiv_2411_09472.algAOptAxisInit_counterexample` verifies in an `Option ℕ` uninitialized-memory model that literal axis-only Step 1 leaves cell $(0, 1; 1)$ uninitialized (`none`), causing the Claim 4 transition at $(1, 1; 1)$ to evaluate to `none` instead of `some 0`. Under nonzero background memory `bg = 1`, `Papers.arxiv_2411_09472.algAAxisInitWithBg_counterexample` verifies that literal axis-only Step 1 returns `[1]`, which is not a subsequence of $X_1 = [0]$, whereas the true optimal solution is `[]`.
   - **Repair**: Initializing all boundary cells (`IsOnBoundary`, i.e. all cells with at least one zero coordinate) — or equivalently the entire $(m_1+1) \times \cdots \times (n_t+1)$ array — to $0$ eliminates all uninitialized reads (`algAOptBoundaryInit_sound`), makes the output independent of background memory (`algABoundaryInitWithBg_eq`), yields full correctness for all $s \ge 0, t > 0$ (`algA_correct`), and preserves the $O(m_1 \cdots m_s n_1 \cdots n_t)$ time and space complexity for fixed $s, t$.
2. **Complexity bounds (`main.tex`:473–475, `arXiv:2411.09472`)**:
   As is standard in the asymptotic statement $O(m_1 \cdots m_s n_1 \cdots n_t)$, the bounds treat $s, t$ as fixed parameters and assume nonempty input strings ($m_u \ge 1, n_v \ge 1$). In `Complexity.lean`, we prove explicit non-asymptotic bounds with constants $2^{s+t}$ (space) and $2^{s+t} + s + t + 2$ (time under the `TimeM ℕ` cost model counting table writes, character comparisons, and output extraction), as well as the corresponding Mathlib `Asymptotics.IsBigO` theorems (`algA_space_isBigO`, `algATimed_time_isBigO`).
