# Formalization of *On a problem of Pongsriiam* (`arXiv:2402.07931v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a problem of Pongsriiam* (arXiv metadata title: *On a problem of Pongsriiam on the sum of divisors*)
- **Author**: Rui-Jing Wang (School of Mathematical Sciences, Jiangsu Second Normal University)
- **Copyright**: Copyright © 2024 Rui-Jing Wang, retained under the license below.
- **Source**: https://arxiv.org/abs/2402.07931 (`arXiv:2402.07931v2`, submitted 2024-02-06, updated 2024-05-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2402.07931/`, the umbrella file `Papers/arxiv-2402.07931.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2402.07931v2`, translating its definitions, lemmas, and theorems into machine-checked Lean 4 proofs. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

This directory provides a complete, unconditional formalization of all definitions, lemmas, and theorems in the compiled LaTeX source of `arXiv:2402.07931v2` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external pillar assumptions, and zero open-conjecture hypotheses.

Let $\sigma_1(n) = \sum_{d \mid n} d$ (`ArithmeticFunction.sigma 1 n`) denote the sum of positive divisors of $n$. Following the paper's standing convention that $m, n, K$ range over positive integers, the formalization establishes:

1. **Main Inequality (`Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add`)**: For every integer $1 \le k \le 29$ coprime to $30$ and every integer $K \ge 1$,
   $$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + k).$$
2. **Resolution of Pongsriiam's Problem (`Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add_one`)**: Specializing to $k = 1$, for every integer $K \ge 1$,
   $$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + 1).$$

Note on finite range $1 \le K < 1000$: where Section 3 of the preprint remarks that the inequality for $1 \le K < 1000$ is easily checked by computation, `SmallCases.lean` proves the stronger pointwise inequality $\sigma_1(30m + k) < \sigma_1(30m)$ for all $1 \le m < 1000$ and $1 \le k \le 29$ with $\gcd(k, 30) = 1$ via prime-factor abundancy bounds and divisor scaling.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2402.07931v2`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1, Problem 1.1 ($k = 1$) | `Papers/arxiv-2402.07931/MainTheorem.lean` | `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add_one` |
| Section 1, Theorem 1.1 | `Papers/arxiv-2402.07931/MainTheorem.lean` | `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add` |
| Section 2, congruence counts $B_0(d), B_k(d)$ and Dirichlet series $\beta_0, \beta_k$ | `Papers/arxiv-2402.07931/CongruenceSeries.lean` | `Papers.arxiv_2402_07931.modThirtyCongruenceCount`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_mul`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_not_dvd`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_not_dvd`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_mem`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_mem`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_le_thirty`, `Papers.arxiv_2402_07931.modThirtyCongruenceCount_le_one`, `Papers.arxiv_2402_07931.modThirtyDirichletConst`, `Papers.arxiv_2402_07931.hasProd_euler_modThirtyDirichletConst`, `Papers.arxiv_2402_07931.hasProd_one_sub_prime_sq_inv_not_dvd_thirty`, `Papers.arxiv_2402_07931.modThirtyDirichletConst_zero`, `Papers.arxiv_2402_07931.modThirtyDirichletConst_of_coprime` |
| Section 2, Lemma 2.1 | `Papers/arxiv-2402.07931/Estimations.lean` | `Papers.arxiv_2402_07931.sigmaThirtyRecipSum`, `Papers.arxiv_2402_07931.sigmaThirtyRecipError`, `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_eq_add_error`, `Papers.arxiv_2402_07931.sigmaThirtyRecipError_gt`, `Papers.arxiv_2402_07931.sigmaThirtyRecipError_lt`, `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_bounds` |
| Section 2, Lemma 2.2 | `Papers/arxiv-2402.07931/Estimations.lean` | `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`, `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError`, `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_eq_add_error`, `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_gt`, `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_lt`, `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_bounds` |
| Section 2, Lemma 2.3 | `Papers/arxiv-2402.07931/Estimations.lean` | `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt` |
| Section 2, Lemma 2.4 | `Papers/arxiv-2402.07931/Estimations.lean` | `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_add_lt` |
| Section 3, Asymptotic regime $x \ge 1000$ | `Papers/arxiv-2402.07931/Estimations.lean` | `Papers.arxiv_2402_07931.fifteen_mul_modThirtyDirichletConst_gt`, `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_thousand_le_real` |
| Section 3, Finite regime $1 \le K < 1000$ | `Papers/arxiv-2402.07931/SmallCases.lean` | `Papers.arxiv_2402_07931.seventy_two_mul_le_sigma_thirty_mul`, `Papers.arxiv_2402_07931.sigma_thirty_mul_add_lt_sigma_thirty_mul`, `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_lt_thousand` |
| Umbrella re-export | `Papers/arxiv-2402.07931.lean` | Re-exports all four modules above |
