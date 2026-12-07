# Formalization of `arXiv:2404.01597v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *On the permutations that strongly avoid the pattern 312 or 231*
**Authors:** Junyao Pan, Pengfei Guo
**Source:** `arXiv:2404.01597v1` (*Graphs and Combinatorics*, DOI `10.1007/s00373-024-02881-7`), compiled scope `main.tex`
**Verification:** Unconditional in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *On the permutations that strongly avoid the pattern 312 or 231*
- **Author(s)**: Junyao Pan, Pengfei Guo
- **Copyright**: Copyright © 2024 Junyao Pan, Pengfei Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01597 (`arXiv:2404.01597v1`); DOI: https://doi.org/10.1007/s00373-024-02881-7; Graphs and Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers every compiled definition, lemma, theorem, and conjecture in `arXiv:2404.01597v1` inside `namespace Papers.arxiv_2404_01597`, including the proof of Archer and Geary's conjecture on `(231, 1432 : 231)`-chain-avoiding permutations and all length-3 and length-4 enumeration formulas in Sections 3 and 4. Permutations are modeled directly on symmetric groups `Equiv.Perm (Fin n)` and pattern containment `PatternPerm`, using `Equiv.Perm.ChainAvoids`, `Equiv.Perm.StronglyAvoids`, `Equiv.Perm.chainAvoidingCount`, `Equiv.Perm.chainAvoidingCountAt`, `Equiv.Perm.bonaSmithPerm`, `Nat.fib`, and `Nat.lucas`.

One statement and proof-step discrepancy in the paper's `(231, 123 : 231)` / `(312, 123 : 312)` formula (reported in Section 3 and row 1 of the summary table) is corrected to the sharp formula (`3` at $n = 3$ and $n + 1$ for $n \ge 4$, rather than $2n - 3$) and accompanied by compiling counterexamples; see [Formalization Notes](#formalization-notes).

## Module Layout

- [`Papers/arxiv_2404_01597.lean`](Papers/arxiv_2404_01597/) — Root paper module exporting all formalization modules.
- [`Preliminaries.lean`](Papers/arxiv_2404_01597/Preliminaries.lean) — Reverse-complement symmetry for general and pair chains, Bóna–Smith strong `312`-avoidance bridge and `bonaSmithPerm` pattern avoidance, ceiling summation formulas, and block-decomposition helpers at `ω p = 0`.
- [`LengthThree.lean`](Papers/arxiv_2404_01597/LengthThree.lean) — Section 3 enumerations (`123` repaired with counterexamples, `321`, `132`/`213`, `312`/`231`, and `213`/`132`).
- [`LengthFour.lean`](Papers/arxiv_2404_01597/LengthFour.lean) — Conjecture 1.1 and Section 4 enumerations (`1432`/`3214`, `1423`/`2314`, `1243`/`2134`, and `2143`/`2143`).
- [Formalization Notes](#formalization-notes) — Statement and proof-step discrepancy notes with references to compiling Lean counterexamples.

## Source-to-Lean Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2404_01597`.

| Source Reference | Result | Lean Declarations (`Papers.arxiv_2404_01597`) |
| :--- | :--- | :--- |
| Conjecture 1.1 | $c_n(231, 1432 : 231) = L_{n+1} - \lceil n/2 \rceil - 1$ ($n \ge 1$) | `chainAvoidingCount_231_1432_eq_lucas_sub_ceil_sub_one` |
| Lemma 2.1 | $c_n(S_1 : \dots : S_k) = c_n(S_1^{rc} : \dots : S_k^{rc})$ and pair case | `chainAvoidingCount_revComplement`, `chainAvoidingCount_eq_of_revComplement`, `chainAvoidingCount_pair_revComplement`, `chainAvoidingCount_231_eq_312` |
| Theorem 2.2 | Bóna–Smith unimodal characterization of strongly `312`-avoiding permutations ending in $1$ | `stronglyAvoids_perm312_last_eq_zero_iff`, `stronglyAvoids_perm312_fin_last_eq_zero_iff`, `chainAvoidingCountAt_last_strongly312` |
| Lemma 2.3 | $\sum_{i=1}^n \lceil i/2 \rceil$ closed forms ($n \ge 1$) | `sum_Icc_ceil_div_two_two_mul`, `sum_Icc_ceil_div_two_two_mul_add_one`, `sum_Icc_ceil_div_two` |
| Theorem 3.1 (`\label{pan3-1}`, Table row 1) | Sharp repaired count for `(231, 123 : 231)` and `(312, 123 : 312)` ($n \ge 3$), plus disproof of $2n - 3$ | `chainAvoidingCount_231_and_312_123_of_three_le`, `chainAvoidingCount_231_and_312_123_of_four_le`, `exists_ge_three_chainAvoidingCount_123_ne_two_mul_sub_three`, `chainAvoidingCountAt_312_123_proof_step_counterexample_at_five` |
| Theorem 3.2 (`\label{pan3-2}`, Table row 2) | $c_n(231, 321 : 231) = c_n(312, 321 : 312) = F_n$ (`Nat.fib (n + 1)`) | `chainAvoidingCount_231_and_312_321_eq_fib` |
| Theorem 3.3 (`\label{pan3-3}`, Table row 3) | $c_n(231, 132 : 231) = c_n(312, 213 : 312)$ ($k^2 + 1$ / $k^2 + k + 1$) | `chainAvoidingCount_231_132_eq_312_213` (+ parity variants) |
| Theorem 3.4 (`\label{pan3-4}`, Table row 4) | $c_n(231, 312 : 231) = c_n(312, 231 : 312) = 2^{n-1}$ | `chainAvoidingCount_231_312_eq_312_231` |
| Theorem 3.5 (`\label{pan3-5}`, Table row 5) | $c_n(231, 213 : 231) = c_n(312, 132 : 312)$ ($k^2 + 1$ / $k^2 + k + 1$) | `chainAvoidingCount_231_213_eq_312_132` (+ parity variants) |
| Theorem 4.1 (`\label{pan4-1}`, Table row 6) | $c_n(231, 1432 : 231) = c_n(312, 3214 : 312) = L_{n+1} - \lceil n/2 \rceil - 1$ | `chainAvoidingCount_231_1432_eq_312_3214`, `nat_ceil_div_two_add_one_le_lucas_succ` |
| Theorem 4.2 (`\label{pan4-2}`, Table row 7) | $c_n(231, 1423 : 231) = c_n(312, 2314 : 312)$ ($\mathbb{N}$ and $\mathbb{Q}$ formulas, $n > 1$) | `chainAvoidingCount_231_1423_eq_312_2314`, `chainAvoidingCount_231_1423_eq_312_2314_rat` (+ parity variants) |
| Theorem 4.3 (`\label{pan4-3}`, Table row 8) | $c_n(231, 1243 : 231) = c_n(312, 2134 : 312)$ ($\mathbb{N}$ and $\mathbb{Q}$ formulas, $n \ge 1$) | `chainAvoidingCount_231_1243_eq_312_2134`, `chainAvoidingCount_231_1243_eq_312_2134_rat` (+ parity variants) |
| Theorem 4.4 (`\label{pan4-4}`, Table row 9) | $c_n(231, 2143 : 231) = c_n(312, 2143 : 312)$ ($\mathbb{N}$ and $\mathbb{Q}$ formulas, $n \ge 1$) | `chainAvoidingCount_231_2143_eq_312_2143`, `chainAvoidingCount_231_2143_eq_312_2143_rat` (+ parity variants) |

## Formalization Notes

**Source:** Junyao Pan and Pengfei Guo, *On the permutations that strongly avoid the pattern 312 or 231*, `arXiv:2404.01597v1` (compiled LaTeX source `main.tex`).

### 1. Statement and Proof-Step Discrepancy in Theorem 3.1

### Source Location
- Summary Table, row 1 (`main.tex:195`)
- Theorem 3.1 (`\label{pan3-1}`, `main.tex:293–295`)
- Proof of Theorem 3.1 (`main.tex:298`)

### Discrepancy Description
Theorem 3.1 and row 1 of the summary table state that for all $n \ge 3$,
$$c_n(231, 123 : 231) = c_n(312, 123 : 312) = 2n - 3.$$
While $2n - 3$ agrees with the true count at $n = 3$ ($3$) and $n = 4$ ($5$), for every $n \ge 4$ the exact count is $n + 1$, so the two expressions diverge for all $n \ge 5$ (for example, at $n = 5$ the count is $6 \neq 7 = 2 \cdot 5 - 3$).

The discrepancy enters in the proof at `main.tex:298`. For $2 < i \le n - 1$ (in $1$-based indexing), the proof states that $\pi \in C_n^{(i)}(312, 123 : 312)$ if and only if $\pi = \sigma \oplus \delta_{n-i}$ with $\sigma \in C_i^{(i)}(312, 123 : 312)$, and therefore concludes $c_n^{(i)}(312, 123 : 312) = 2$ for $3 < i \le n - 1$ using $c_i^{(i)}(312, 123 : 312) = 2$. In fact, the non-decreasing prefix of the permutation $\sigma = (i - 1) i (i - 2) \cdots 1 \in C_i^{(i)}(312, 123 : 312)$ begins with an ascent $(i - 1) < i$; taking the direct sum with $\delta_{n-i}$ (which has $n - i \ge 1$ entries strictly larger than $i$) creates a $123$ occurrence using positions $1, 2$, and any position in the upper block $\delta_{n-i}$. Only $\sigma = \delta_i$ avoids introducing a $123$ pattern in $\sigma \oplus \delta_{n-i}$, so $c_n^{(i)}(312, 123 : 312) = 1$ for every $1 \le i \le n - 1$, while $c_n^{(n)}(312, 123 : 312) = 2$ for $n \ge 4$, yielding
$$c_n(231, 123 : 231) = c_n(312, 123 : 312) = (n - 1) \cdot 1 + 2 = n + 1 \qquad (n \ge 4).$$

### Lean Counterexamples and Repaired Formalization
All declarations below live in `Papers/arxiv_2404_01597/LengthThree.lean` inside `namespace Papers.arxiv_2404_01597`:
- **Statement counterexample (`n = 5`)**: `exists_ge_three_chainAvoidingCount_123_ne_two_mul_sub_three` proves `∃ n ≥ 3, c_n(231, 123 : 231) ≠ 2 * n - 3 ∧ c_n(312, 123 : 312) ≠ 2 * n - 3`, witnessed at $n = 5$ where both counts equal $6 \neq 7$.
- **Proof-step counterexample (`n = 5, i = 4`)**: `chainAvoidingCountAt_312_123_proof_step_counterexample_at_five` exhibits `ω = (bonaSmithPerm 4 2 _) ⊕ 1` (i.e., `34215` in $1$-based notation), proving that `3421 ∈ C_4^{(4)}(312, 123 : 312)` and `δ_1 = 1` while `34215` maps position $4$ ($0$-based `3`) to $1$ (`0`) and contains `123` (at positions `0, 1, 4`), and confirming `c_5^{(4)}(312, 123 : 312) = 1`.
- **Repaired theorem**: `chainAvoidingCount_231_and_312_123_of_three_le` establishes $c_n(231, 123 : 231) = c_n(312, 123 : 312)$ and the exact piecewise formula (`3` at $n = 3$, `n + 1` for $n \ge 4$), alongside `chainAvoidingCount_231_and_312_123_of_four_le` (`= n + 1` for $n \ge 4$).

### 2. Formalization Notes on Indexing Conventions (Not Errata)

- **Fibonacci indexing in Theorem 3.2**: The paper uses the combinatorial indexing $F_1 = 1, F_2 = 2, F_3 = 3$ (`main.tex:306`), which equals `Nat.fib (n + 1)` in Mathlib's $0$-indexed Fibonacci sequence (`Nat.fib 0 = 0`, `Nat.fib 1 = 1`, `Nat.fib 2 = 1`, `Nat.fib 3 = 2`).
- **Lucas indexing in Conjecture 1.1 and Theorem 4.1**: The paper's Lucas sequence $L_0 = 2, L_1 = 1, L_2 = 3, L_3 = 4, \dots$ matches `Nat.lucas` directly, and `Nat.ceil ((n : ℚ) / 2) + 1 ≤ Nat.lucas (n + 1)` holds for all $n \ge 1$ (`nat_ceil_div_two_add_one_le_lucas_succ`).
- All remaining theorems (`pan1-1`, `pan2-1`–`pan2-3`, `pan3-2`–`pan3-5`, `pan4-1`–`pan4-4`) hold verbatim as stated.
