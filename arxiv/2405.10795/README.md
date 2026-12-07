# Non trivial optimal sampling rate for estimating a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria, and Berk Tan Perçin, *Non trivial optimal sampling rate for estimating a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise* (`arXiv:2405.10795v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Sign in the third term of the displayed upper bound in Theorem 1.1 (`mean_reverting_OU.tex`, Section 1, equation (1.8), lines 156–160 vs. Section 4.1, lines 394–397)**:
   - **Note**: In equation (1.8) (line 158), the third term on the right-hand side is printed with a leading minus sign as
     $$-2\frac{K^2}{N^2}\frac{\beta^{2N}-\beta^{N+1}}{\alpha^2},$$
     whereas the derivation in Section 4.1 (line 396) yields
     $$-\frac{2}{1-\beta}\frac{K^2}{N^2}\frac{\beta^{2N}-\beta^{N+1}}{\beta-1} = +2\frac{K^2}{N^2}\frac{\beta^{2N}-\beta^{N+1}}{\alpha^2}$$
     (since $1 - \beta = \alpha$ and $\beta - 1 = -\alpha$, so $(1-\beta)(\beta-1) = -\alpha^2$).
   - **Mathematical impact & counterexample**: For $\alpha \in (0, 1)$ and $N \ge 2$, we have $\beta = 1 - \alpha \in (0, 1)$ and $\beta^{2N} - \beta^{N+1} < 0$. Consequently, the displayed right-hand side in (1.8) exceeds the derived expression in line 396 by $-4\frac{K^2}{N^2}\frac{\beta^{2N}-\beta^{N+1}}{\alpha^2} > 0$ whenever $K > 0$. Thus the inequality (1.8) remains valid as a non-sharp upper bound (`mse_recursiveEstimator_le_printed`), while the sharpness claim in Theorem 1.1 ("if the unknown drift $t \mapsto m^{\star}(t)$ is linear, then it becomes an equality") holds for the Section 4.1 expression (`sharpUpperBound`, proved in `mse_recursiveEstimator_le` and `mse_recursiveEstimator_eq_of_linear`) and does not hold for (1.8) as displayed. In particular, for $N = 2$, $\theta = 1$, $\sigma = 1$, $K = 1$, $\alpha = 1/2$, and linear drift $m^{\star}(t) = t$ on a stationary Ornstein-Uhlenbeck observation process (`printedUpperBound_not_sharp_counterexample` in `Papers/arxiv_2405_10795/MainTheorem.lean`), the true mean square error equals `sharpUpperBound 1 1 1 (1 / 2) 2`, which is strictly smaller than `printedUpperBound 1 1 1 (1 / 2) 2` by $1/4$.

2. **Step-size constant in the stochastic gradient ascent reformulation (`mean_reverting_OU.tex`, Section 1, line 150)**:
   - **Note**: In the unnumbered inline display on lines 146–150, the step size relating the recursive update $\hat{m}_t = \hat{m}_{t-1} + \alpha(X_{t/N} - \hat{m}_{t-1})$ to gradient ascent on the Gaussian log-likelihood $\ln p(X_{t/N} \mid \hat{m})$ with variance $\sigma^2 / (2\theta)$ is written as $\tilde{\alpha} := \frac{2\alpha\theta}{\sigma^2}$.
   - **Resolution**: Differentiating $\ln\left(\frac{1}{\sqrt{\pi\sigma^2/\theta}} \exp\left(-\frac{(X_{t/N}-\hat{m})^2}{\sigma^2/\theta}\right)\right)$ with respect to $\hat{m}$ gives $\frac{2\theta}{\sigma^2}(X_{t/N} - \hat{m})$, so matching $\hat{m}_{t-1} + \alpha(X_{t/N} - \hat{m}_{t-1})$ requires the reciprocal scaling $\tilde{\alpha} = \frac{\alpha\sigma^2}{2\theta}$ (`recursiveEstimator_eq_sga` in `Papers/arxiv_2405_10795/Model.lean`).

## Source & Attribution

- **Title**: *Non trivial optimal sampling rate for estimating a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise*
- **Author(s)**: Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria, Berk Tan Perçin
- **Copyright**: Copyright © 2024 Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria, Berk Tan Perçin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10795 (`arXiv:2405.10795v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Results

All results are formalized in namespace `Papers.arxiv_2405_10795` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Observation Model & Recursive Estimator (`Papers/arxiv_2405_10795/Model.lean`)**:
  - `IsLipschitzOnUnitInterval` and `abs_drift_sub_le`: `K`-Lipschitz condition on `[0, 1]` and its discrete grid increment bound `|m^*(t/N) - m^*(s/N)| ≤ (K/N)|t - s|`.
  - `IsOrnsteinUhlenbeckSample` and `isOrnsteinUhlenbeckSample_canonicalOUProcess`: stationary Gaussian marginal and exponential covariance specification for equally spaced observations `X_{t/N}`, together with a concrete constructive realization `canonicalOUProcess` on the i.i.d. standard Gaussian product space `canonicalOUMeasure`.
  - `recursiveEstimator`, `recursiveEstimator_eq_sum`, `recursiveEstimator_eq_sga`, and `integral_recursiveEstimator_sub_drift`: recursive exponential smoothing estimator `\hat{m}_t`, its closed-form expansion, its equivalence to online stochastic gradient ascent on the Gaussian log-likelihood (with exact step size `\tilde{\alpha} = \alpha\sigma^2/(2\theta)`), and its exact bias expansion.
- **Main Mean Square Error Bound, Sharpness, and Asymptotics (`Papers/arxiv_2405_10795/MainTheorem.lean`)**:
  - `mse_recursiveEstimator_one` and `mse_recursiveEstimator_rec`: base identity `\mathbb{E}[|\hat{m}_1 - m^\star(1/N)|^2] = \sigma^2/(2\theta)` and the exact recursive second-moment identity.
  - `mse_recursiveEstimator_le` and `mse_recursiveEstimator_eq_of_linear`: the sharp closed-form upper bound `sharpUpperBound` derived in Section 4.1 and its attainment with exact equality for linear drifts `m^\star(t) = m_0 \pm Kt`.
  - `mse_recursiveEstimator_le_printed` and `printedUpperBound_not_sharp_counterexample`: validity of the displayed bound `printedUpperBound` from Section 1 and a concrete linear-drift counterexample showing that the displayed expression has a sign discrepancy in its third term and is not sharp for `K > 0` (see `## Formalization Notes`).
  - `beta_mul_exp_sub_one_ne_zero_iff`, `tendsto_sharpUpperBound_atTop`, `taylorApproxUpperBound_lt_stationaryVar`, and `eventually_sharpUpperBound_lt_stationaryVar`: denominator characterization, convergence of the bound to `\sigma^2/(2\theta)` as `N \to \infty`, strict bound `< \sigma^2/(2\theta)` for the first-order Taylor approximation, and eventual approach of `sharpUpperBound` to `\sigma^2/(2\theta)` from below.
- **Static Drift Comparison (`Papers/arxiv_2405_10795/StaticComparison.lean`)**:
  - `timeVaryingEstimator_eq_arithmeticMean` and `mse_arithmeticMean_eq`: equivalence of the time-varying `\alpha_t = 1/t` scheme with the sample arithmetic mean and exact closed-form mean square error in the constant-drift regime (`K = 0`).
  - `ouCovMatrix_mul_ouPrecisionMatrix`, `ouPrecisionMatrix_mul_ouCovMatrix`, `sum_ouPrecisionMatrix`, `globalMLE_eq_argmax`, and `mse_globalMLE_eq`: explicit tridiagonal inverse of the stationary Ornstein-Uhlenbeck covariance matrix, unique global maximization of the multivariate Gaussian likelihood by `\hat{M}`, and exact closed-form mean square error of the global maximum likelihood estimator.

Numerical illustration plots in Section 2 and Figures 1–5 (`mean_reverting_OU.tex`, lines 180–225, 243–258, and 281–296) are visual illustrations of the closed-form formulas formalized above and are not separate mathematical theorems.
