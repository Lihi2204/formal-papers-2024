# Formalization of *On sums of powers of natural numbers* (`arXiv:2411.11859v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On sums of powers of natural numbers*
- **Author(s)**: Eteri Samsonadze
- **Copyright**: Copyright © 2024 Eteri Samsonadze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11859 (`arXiv:2411.11859v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and auxiliary identities in Eteri Samsonadze, *"On sums of powers of natural numbers"* (`arXiv:2411.11859v1`), working over an arbitrary characteristic-zero field $K$ (and specializing to $\mathbb{Q}$ and $\mathbb{Z}$ where appropriate). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In accordance with the source paper's convention $\mathbb{N} = \{1, 2, 3, \dots\}$ for the exponent $n$ in $S_n(m) = \sum_{x=1}^m x^n$, results ranging over natural numbers $n$ carry the explicit positivity hypothesis `1 ≤ n` in Lean 4's $0$-indexed `ℕ`.

## File & Declaration Map

| Source item (`main.tex`) | Lean module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definitions of $d_i$ and rising-factorial expansion (Eqs. (2.1)–(2.2)) | `Papers/arxiv_2411_11859/Defs.lean` | `risingDiffCoeff`, `risingPolyExpansion` |
| Definition of $g(m) = \sum_{x=1}^m f(x)$ and interpolating polynomial | `Papers/arxiv_2411_11859/Defs.lean` | `polyPrefixSum`, `polyPrefixSumPoly` |
| Definitions of $a_i$ and $S_n(m) = \sum_{x=1}^m x^n$ (Eqs. (1.1)–(1.2), (2.7)–(2.8)) | `Papers/arxiv_2411_11859/Defs.lean` | `powerSumCoeff`, `powerSum`, `powerSumPoly` |
| Lemma 2.1 (rising-factorial expansion of polynomials of degree $\le n$) | `Papers/arxiv_2411_11859/PolynomialInterpolation.lean` | `lemma_2_1_poly`, `lemma_2_1` |
| Equation (2.5) ($\sum_{x=1}^m x(x+1)\cdots(x+i-1) = \frac{1}{i+1} m(m+1)\cdots(m+i)$) | `Papers/arxiv_2411_11859/PolynomialInterpolation.lean` | `sum_Icc_ascPochhammer_eval` |
| Theorem 2.2 (explicit formula for $g(m) = \sum_{x=1}^m f(x)$, Eq. (2.6)) | `Papers/arxiv_2411_11859/PolynomialInterpolation.lean` | `theorem_2_2`, `polyPrefixSum_eq_eval_polyPrefixSumPoly` |
| Corollary 2.3 (polynomiality and divisibility by $X$) | `Papers/arxiv_2411_11859/PolynomialInterpolation.lean` | `corollary_2_3`, `X_dvd_polyPrefixSumPoly` |
| Theorem 2.4 (explicit formula for $S_n(m)$, Eqs. (1.1)–(1.2), (2.7)–(2.8)) | `Papers/arxiv_2411_11859/PowerSums.lean` | `theorem_2_4`, `theorem_2_4_binomial` |
| Divisibility of $S_n(m)$ by $m(m+1)$ | `Papers/arxiv_2411_11859/PowerSums.lean` | `X_mul_X_add_one_dvd_powerSumPoly` |
| Equations (1.3), (2.9), and (2.10) ($a_1 = -\frac{1}{2}$, $a_n = \frac{(-1)^n}{n+1}$) | `Papers/arxiv_2411_11859/Defs.lean`, `Papers/arxiv_2411_11859/PowerSums.lean` | `powerSumCoeff_one`, `powerSumCoeff_self` |
| Theorem 2.5 (factored formula for $S_n(m)$ when $n \ge 3$) | `Papers/arxiv_2411_11859/PowerSums.lean` | `theorem_2_5`, `theorem_2_5_split` |
| Proposition 2.6 ($\sum_{k=1}^n (-1)^k \binom{n}{k} k^n = (-1)^n n!$) | `Papers/arxiv_2411_11859/PowerSums.lean` | `proposition_2_6`, `proposition_2_6_int` |
| Low-degree specializations ($n = 1, 2, 3$) | `Papers/arxiv_2411_11859/PowerSums.lean` | `powerSum_one_eq`, `powerSum_two_eq`, `powerSum_three_eq` |
