# Degenerate Eulerian Polynomials and Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Degenerate Eulerian polynomials and numbers* (`arXiv:2412.03119v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Degenerate Eulerian polynomials and numbers*
- **Author(s)**: Dae San Kim, Taekyun Kim
- **Copyright**: Copyright © 2024 Dae San Kim, Taekyun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03119 (`arXiv:2412.03119v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, intermediate identities, propositions, theorems, and corollaries in Sections 1–3 of `main.tex` (`arXiv:2412.03119v1`), stated over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (commutative rings, commutative $\mathbb{Q}$-algebras, binomial rings, characteristic-zero fields, $\mathbb{R}$, polynomials $R[X]$, formal power series $R\llbracket X \rrbracket$, and symmetric groups $\mathfrak{S}_n$) inside `namespace Papers.arxiv_2412_03119`:

- **Foundations & Alternating Formula (`Papers/arxiv_2412_03119/Defs.lean`)**:
  - Classical Eulerian polynomial expansions, alternating binomial formula, convergent real power-sum generating series on $|x| < 1$, and symmetric-group descent/excedance generating identities (Section 1 Eqs. (1), (3), (5), (10) and Section 3).
  - Degenerate Eulerian polynomials $A_{n, \lambda}(X)$ and numbers $A_\lambda(n, k)$ defined via the formal power-series numerator $(1 - X)^{n + 1} \sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j$, Carlitz–Stirling basis expansion, degree bounds, convergent real generating series on $|x| < 1$, $\lambda \to 0$ limits, and the explicit alternating binomial formula $A_\lambda(n, k) = \sum_{i = 0}^k \binom{n + 1}{i} (-1)^i (k - i + 1)_{n, \lambda}$ (Section 2 Eqs. (19), (22), (23) and Theorem 2.2).
- **Exponential Generating Function & Bernoulli Values (`Papers/arxiv_2412_03119/GeneratingSeries.lean`)**:
  - Formal and real-analytic exponential generating identity $\frac{x - 1}{x - e_{-\lambda}((x - 1) t)} = \sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{t^n}{n!}$ (Section 1 Eq. (8), Section 2 Eq. (21), and Proposition 2.1).
  - Convolutional polynomial recurrence $A_{n, \lambda}(X) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_{i, \lambda}(X) (1)_{n - i, -\lambda} (X - 1)^{n - i - 1}$ for $n \ge 1$ and its rational Laurent form (Section 1 Eq. (9), Section 2 Eqs. (24)–(27), and Theorem 2.3).
  - Evaluation of the third Carlitz degenerate Bernoulli number $\beta_{3, \lambda} = -\frac{1}{4}\lambda + \frac{1}{4}\lambda^3$ and the alternating evaluation $A_{n, \lambda}(-1) = \sum_{k = 0}^n A_\lambda(n, k)(-1)^k = 2^{n + 1} \frac{2^{n + 1}\beta_{n + 1, \lambda / 2} - \beta_{n + 1, \lambda}}{n + 1}$ for $n \ge 1$ (Section 1 Eq. (13), Section 2 Eq. (28), Theorem 2.4, and Corollary 2.5).
- **Recurrences, Worpitzky's Identity & Stirling–Bernoulli Relations (`Papers/arxiv_2412_03119/WorpitzkyAndStirling.lean`)**:
  - Triangular recurrence $A_\lambda(n, k) = ((n - k) + (n - 1)\lambda) A_\lambda(n - 1, k - 1) + (k + 1 - (n - 1)\lambda) A_\lambda(n - 1, k)$ for $n \ge 1$, $0 \le k \le n$ (Section 1 Eq. (6), Section 2 Eqs. (29)–(30), and Theorem 2.6).
  - Degenerate Worpitzky identity $\sum_{k = 0}^n \binom{x + k}{n} A_{-\lambda}(n, k) = (x)_{n, \lambda}$ over binomial rings and integers (Section 1 Eq. (7), Section 2 Eqs. (31)–(37), and Theorem 2.7).
  - Degenerate Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda = \frac{1}{k!} \sum_{j = 0}^n A_{-\lambda}(n, j) \binom{j}{n - k}$ for $0 \le k \le n$ (Section 2 Eqs. (38)–(40) and Theorem 2.8).
  - Degenerate power-sum formulas $\sum_{k = 1}^m (k)_{n, \lambda} = \sum_{j = 0}^n A_{-\lambda}(n, j) \binom{m + j + 1}{n + 1} = \frac{\beta_{n + 1, \lambda}(m + 1) - \beta_{n + 1, \lambda}}{n + 1}$ for $n \ge 1$ (Section 2 Eqs. (41)–(43) and Theorems 2.9 and 2.10).
  - Real degenerate Euler differential operator $(x \frac{d}{dx})_{n, \lambda}$ acting on $(1 - x)^{-1}$ and Stirling-of-the-second-kind inversion $A_\lambda(n, k - 1) = (-1)^k \sum_{j = 0}^k (-1)^j \binom{n - j}{n - k} j!\, \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda$ for $1 \le k \le n$ (Section 1 Eq. (2), Section 2 Eqs. (20), (44)–(49), and Theorem 2.11).

## Paper-to-Lean Index

| Paper Item (`main.tex`) | Module | Lean Declaration(s) in `Papers.arxiv_2412_03119` |
|:--- |:--- |:--- |
| Section 1, Eqs. (1), (3), (5), (10) | `Defs.lean` | `tsum_succ_pow_mul_pow`, `parametrizedEulerianPoly_one_eq_sum_eulerianNumber`, `sum_choose_neg_one_pow_succ_pow`, `tsum_pos_pow_mul_pow_eq_sum_eulerianNumber` |
| Section 1, Eqs. (2), (6), (7) | `WorpitzkyAndStirling.lean` | `tsum_succ_pow_eq_inv_mul_deriv`, `eulerianNumber_rec`, `sum_choose_add_mul_eulerianNumber` |
| Section 1, Eqs. (8), (9), (13) | `GeneratingSeries.lean` | `eventually_tsum_parametrizedEulerianPoly_one`, `parametrizedEulerianPoly_one_eq_sum_choose`, `degenerateBernoulliNum_three` |
| Section 2, Eq. (19) | `Defs.lean` | `degenerateEulerianPoly`, `one_sub_X_pow_mul_mk_degenerateDescFactorial`, `tsum_degenerateDescFactorial_succ_mul_pow`, `tendsto_eval_degenerateEulerianPoly_zero` |
| Section 2, Eq. (20) | `WorpitzkyAndStirling.lean` | `tsum_degenerateDescFactorial_eq_inv_mul_deriv` |
| Section 2, Proposition 2.1 | `GeneratingSeries.lean` | `C_sub_one_mul_inv_sub_degExp`, `eventually_hasSum_degenerateEulerianPoly`, `eventually_tsum_degenerateEulerianPoly` |
| Section 2, Eq. (22) & Theorem 2.2 | `Defs.lean` | `degenerateEulerian`, `degenerateEulerian_eq_sum_choose`, `sum_choose_neg_one_pow_degenerateDescFactorial`, `tendsto_degenerateEulerian_zero` |
| Section 2, Theorem 2.3 | `GeneratingSeries.lean` | `degenerateEulerianPoly_eq_sum_choose`, `eval_degenerateEulerianPoly_eq_sum_choose`, `eval_degenerateEulerianPoly_div_sub_sum_zpow` |
| Section 2, Theorem 2.4 & Corollary 2.5 | `GeneratingSeries.lean` | `eval_neg_one_degenerateEulerianPoly`, `eval_neg_one_degenerateEulerianPoly_field`, `sum_degenerateEulerian_mul_neg_one_pow`, `sum_degenerateEulerian_mul_neg_one_pow_field` |
| Section 2, Theorem 2.6 | `WorpitzkyAndStirling.lean` | `degenerateEulerian_succ_succ`, `degenerateEulerian_rec` |
| Section 2, Theorem 2.7 | `WorpitzkyAndStirling.lean` | `sum_choose_add_mul_degenerateEulerian_succ`, `sum_choose_add_mul_degenerateEulerian`, `sum_nat_choose_add_mul_degenerateEulerian` |
| Section 2, Theorem 2.8 | `WorpitzkyAndStirling.lean` | `factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian`, `degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian`, `degenerateStirlingSecond_eq_sum_degenerateEulerian_field` |
| Section 2, Theorem 2.9 | `WorpitzkyAndStirling.lean` | `sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian` |
| Section 2, Eq. (43) & Theorem 2.10 | `WorpitzkyAndStirling.lean` | `sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli`, `sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli`, `sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli_field` |
| Section 2, Theorem 2.11 | `WorpitzkyAndStirling.lean` | `iteratedDegEulerDeriv_inv_one_sub_eq_double_sum`, `X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond`, `degenerateEulerian_pred_eq_sum_degenerateStirlingSecond` |
| Section 3, Descent & Excedance Identities | `Defs.lean` | `sum_X_pow_descentCount`, `sum_X_pow_excedanceCount`, `sum_pow_descentCount_eq_parametrizedEulerianPoly`, `sum_pow_excedanceCount_eq_parametrizedEulerianPoly` |
