# Formalization of *A Novel Theoretical Framework for Exponential Smoothing* (`arXiv:2403.04345v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the definitions, lemmas, propositions,
remarks, examples, and main theorem in Enrico Bernardi, Alberto Lanconelli, and Christopher S. A.
Lauria, *"A Novel Theoretical Framework for Exponential Smoothing"* (`arXiv:2403.04345v1`).

## Formalization Notes

The notes below record four discrepancies between the compiled source text
(`Smoothing_arxiv.tex`, version `arXiv:2403.04345v1`) and the
exact mathematical statements formalized in Lean 4, together with compiling Lean counterexamples
and amended theorems.

### 1. Small-$\alpha$ Limit of the Noise Contribution (Section 3)

- **Source location**: `Smoothing_arxiv.tex`, Section 3, line 227 (immediately following Theorem 3.3).
- **Note**: After stating inequality (3.3), the text remarks that as
  $\alpha \to 0^+$, *"the first two terms on the right-hand side of inequality (3.3)
  converges to zero, whereas the third term diverges."* Under Assumptions 3.1
  and 3.2 alone, the autocovariance sequence $\gamma : \mathbb{Z} \to \mathbb{R}$
  of the stationary fluctuation process $\{\varepsilon_t\}$ is required only to be even and positive
  definite, without any lag-decay, mixing, or summability assumption. In general, the lag-correlation
  series $\frac{2\alpha}{2 - \alpha} \sum_{k = 1}^{\infty} \gamma(k) (1 - \alpha)^k$ need not vanish
  as $\alpha \to 0^+$.
- **Lean counterexample**: `Papers.arxiv_2403_04345.errata_small_alpha_noise_counterexample` in
  [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) constructs the time-invariant centered Rademacher process
  $X_t(\omega) = t + \varepsilon_0(\omega)$ on $(\mathbb{Z} \to \mathrm{Bool},
  \mu_{\mathrm{fair}})$, which satisfies both `TrendStationaryDecomposition` with constant
  autocovariance $\gamma(h) \equiv 1$ and `IsLipschitzTrend` with Lipschitz constant $K = 1 > 0$.
  For every $\alpha \in (0, 1)$,
  $$\frac{\alpha}{2 - \alpha} \gamma(0) +
  \frac{2\alpha}{2 - \alpha} \sum_{k = 0}^{\infty} \gamma(k + 1)(1 - \alpha)^{k + 1} =
  \frac{\alpha}{2 - \alpha} + \frac{2\alpha}{2 - \alpha} \cdot \frac{1 - \alpha}{\alpha} = 1,$$
  so the combined noise contribution (as well as the correlation series term alone) converges to $1
  \ne 0$ as $\alpha \to 0^+$.
- **Amended formalization**: `Papers.arxiv_2403_04345.tendsto_sesUpperBound_noise_zero` in
  [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) proves convergence of the noise terms to $0$ as
  $\alpha \to 0^+$ under the explicit lag-summability hypothesis
  $\sum_{k = 0}^{\infty} |\gamma(k + 1)| < \infty$.

### 2. Lag Condition in the $\mathrm{MA}(1)$ Autocovariance Formula (Section 4.1)

- **Source location**: `Smoothing_arxiv.tex`, Section 4.1, lines 292–299.
- **Note**: For the normalized $\mathrm{MA}(1)$ process $\varepsilon_t = (\eta_t + a
  \eta_{t - 1}) / \sqrt{1 + a^2}$, the third branch of the displayed piecewise formula writes
  $\gamma(t) = 0$ *"if $|t| \ge 1$"* rather than $|t| \ge 2$, overlapping with the second branch
  $\gamma(t) = \frac{a}{1 + a^2}$ for $|t| = 1$.
- **Lean counterexample**: `Papers.arxiv_2403_04345.errata_ma1_autocovariance_counterexample` in
  [`Simulations.lean`](Papers/arxiv_2403_04345/Simulations.lean) evaluates the lag-$1$ autocovariance of `ma1Process 2` on
  `(ℤ → ℝ, stdGaussianSeqMeasure)` at $t = 1$ (where $|t| = 1 \ge 1$), proving
  $\gamma(1) = 2 / 5 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2403_04345.autocovariance_ma1Process_one`,
  `autocovariance_ma1Process_neg_one`, and `autocovariance_ma1Process_of_two_le` in
  [`Simulations.lean`](Papers/arxiv_2403_04345/Simulations.lean) establish $\gamma(\pm 1) = a / (1 + a^2)$ and
  $\gamma(h) = 0$ for all $|h| \ge 2$.

### 3. Omitted Initial Cross-Covariance Term in the MSE Recurrence (Section 5)

- **Source location**: `Smoothing_arxiv.tex`, Section 5, lines 369–377, Equation (5.5).
- **Note**: In taking expectations of the quadratic expansion (lines 362–368), the term
  $2\alpha \beta^t \hat{m}_1 (X_t - m_t^\star)$ ($\beta = 1 - \alpha$) is omitted, yielding
  $$\mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t^\star)^2\bigr] =
  \beta^2 \mathbb{E}\bigl[(\hat{m}_t - m_t^\star)^2\bigr] +
  2\alpha^2 \sum_{k = 0}^{t - 1} \beta^k \gamma(k) - \alpha^2 \gamma(0).$$
  Because Theorem 3.3 specifies the random initialization $\hat{m}_1 = X_1 = m_1^\star +
  \varepsilon_1$, we have
  $$2\alpha \beta^t \mathbb{E}\bigl[\hat{m}_1 (X_t - m_t^\star)\bigr] =
  2\alpha \beta^t \mathbb{E}\bigl[\varepsilon_1 \varepsilon_t\bigr] =
  2\alpha (1 - \alpha)^t \gamma(t - 1),$$
  which vanishes when $\hat{m}_1$ is deterministic but is generally nonzero for $\hat{m}_1 = X_1$.
  Since $|\gamma(t - 1)| \le \gamma(0)$ and $|1 - \alpha| < 1$, this omitted term decays
  exponentially as $t \to \infty$, so Theorem 3.3 remains unaffected.
- **Lean counterexample**:
  `Papers.arxiv_2403_04345.errata_recursive_missing_initial_cov_counterexample` in
  [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) constructs the two-sided Rademacher white-noise process
  ($\gamma(0) = 1$, $\gamma(h) = 0$ for $h \ne 0$) with $m^\star \equiv 0$, $\hat{m}_1 = X_1$, and
  $\alpha = 1/2$. At $t = 1$, the exact left-hand side $\mathbb{E}[(\hat{m}_2 - m_1^\star)^2]$ equals
  $1$, whereas Equation (5.5) evaluates to $1/2$.
- **Amended formalization**: `Papers.arxiv_2403_04345.integral_sesSeqFromOne_sub_trend_sq_succ`
  proves the exact recurrence with the $+ 2\alpha (1 - \alpha)^t \gamma(t - 1)$ term included, and
  `Papers.arxiv_2403_04345.integral_sesFilter_det_sub_trend_sq_succ` proves the unshifted recurrence
  for any deterministic initialization $S_1 = s_1$.

### 4. Initial Mean-Square Error $D_1$ and Unrolled Summation Index (Section 5)

- **Source location**: `Smoothing_arxiv.tex`, Section 5, lines 422–436, including Equation (5.8).
- **Note**: Two transient-term slips appear in the closed-form unrolling of $D_{t + 1}
  \coloneqq \mathbb{E}[(\hat{m}_{t + 1} - m_t^\star)^2]$:
  1. Setting $m_0^\star = m_1^\star$ gives zero initial mean error $v_1 = \mathbb{E}[\hat{m}_1 -
     m_0^\star] = 0$, but the initial mean-square error under $\hat{m}_1 = X_1$ is
     $D_1 = \mathbb{E}[(X_1 - m_1^\star)^2] = \gamma(0)$ rather than $D_1 = 0$ (line 426).
  2. Unrolling the first-order recurrence from $D_1$ to $D_t$ ($t - 1$ steps, $i \in \{0, \dots,
     t - 2\}$) produces upper summation limit $i = t - 2$ rather than $i = t - 1$ in the final sum
     of Equation (5.8) (line 435), and includes the propagated initial condition $(1 - \alpha)^{2t}
     D_1$.
  Both discrepancies vanish in the limit $t \to \infty$, leaving Theorem 3.3 valid.
- **Lean counterexample**:
  `Papers.arxiv_2403_04345.errata_initial_mse_and_closed_form_counterexample` in
  [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) evaluates both quantities at $t = 1$ on two-sided
  Rademacher white noise ($\gamma(0) = 1$) with $m^\star \equiv 0$, $\hat{m}_1 = X_1$, and
  $\alpha = 1/2$, proving $D_1 = 1 \ne 0$ while the unrolled formula (5.8) with upper index
  $i < t$ evaluates to $-1/4 < 0$.
- **Amended formalization**: [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) proves the exact finite-horizon
  identities (`double_sum_geom_eq_sub`, `tendsto_pow_mul_sum_lag_zero`) and establishes Theorem 3.3
  unconditionally (`ses_trend_tracking_limsup_le`, `ses_trend_tracking_limsup_le_of_nonneg`).

## Source & Attribution

- **Title**: *A Novel Theoretical Framework for Exponential Smoothing*
- **Author(s)**: Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria
- **Copyright**: Copyright © 2024 Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04345 (`arXiv:2403.04345v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2403.04345v1` (`Smoothing_arxiv.tex`),
  exported through [`Papers/arxiv_2403_04345.lean`](Papers/arxiv_2403_04345/) under namespace
  `Papers.arxiv_2403_04345`.
- **Boundary of formalization**: All theoretical results in Sections 1–5 are proved unconditionally
  in Lean 4. For the numerical simulations in Section 4 (Figures 1–3), rather than plotting random
  Monte Carlo sample trajectories, we construct the underlying Gaussian $\mathrm{MA}(1)$ and
  $\mathrm{AR}(1)$ probability spaces `(ℤ → ℝ, stdGaussianSeqMeasure)`, prove their exact
  autocovariance functions and closed-form Simple Exponential Smoothing (SES) asymptotic variances,
  prove the Lipschitz trend increment bounds, and verify the exact asymptotic mean-square tracking
  bounds on all parameter configurations from Figures 1–3. Four minor discrepancies identified in
  the compiled preprint (along with compiling Lean counterexamples and amended statements) are
  documented in `## Formalization Notes`.

## Mathematical Overview & Module Map

The formalization builds on reusable trend-stationary time-series and SES infrastructure in
[`PaperLib/Statistics/TimeSeries/ExponentialSmoothing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/TimeSeries/ExponentialSmoothing.lean)
(`ProbabilityTheory.IsTrendStationary`, `ProbabilityTheory.sesFilter`,
`ProbabilityTheory.sesSeqFromOne`, `ProbabilityTheory.sesAsymptoticVariance`, summation-by-parts
bias estimates, finite-horizon Toeplitz noise variance asymptotics, and $L^2$ tracking theorems)
and organizes the paper into three modules:

| Paper Section | Compiled Numbering | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Equation (1.1) | [`StochasticGradient.lean`](Papers/arxiv_2403_04345/StochasticGradient.lean) | `sesRecursion`, `sesRecursion_eq_sesFilter`, `sesRecursion_eq_sum` |
| Section 2 (SES as Stochastic Gradient Ascent) | Equations (2.1)–(2.6), Remarks 2.1–2.3 | [`StochasticGradient.lean`](Papers/arxiv_2403_04345/StochasticGradient.lean) | `sesDelayed`, `gaussianLogLik`, `sesDelayed_eq_stochasticGradientAscent`, `timeVaryingGaussianObj`, `sum_gaussianLogLik_le_sampleMean`, `nonGaussian_logLik_grad_mvt`, `quadraticCostObj`, `ses_eq_quadraticCost_sgd` |
| Section 3 (Assumptions & Main Result) | Assumptions 3.1–3.2, Theorem 3.3, Equations (3.1)–(3.3), Remark 3.4 | [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) | `TrendStationaryDecomposition`, `IsLipschitzTrend`, `sesUpperBound`, `ses_trend_tracking_limsup_le`, `ses_trend_tracking_eventually_lt`, `tendsto_sesUpperBound_noise_zero`, `tendsto_sesUpperBound_trend_atTop` |
| Section 4 (Simulations: $\mathrm{MA}(1)$ & $\mathrm{AR}(1)$) | Equations (4.1)–(4.2), Figures 1–3 | [`Simulations.lean`](Papers/arxiv_2403_04345/Simulations.lean) | `ma1Process`, `autocovariance_ma1Process_one`, `sesAsymptoticVariance_ma1Process`, `ma1_neg_param_improves_bound`, `ar1Process`, `ar1Process_succ_ae`, `autocovariance_ar1Process_eq`, `linearTrend`, `sinusoidalTrend`, `ma1_ses_limsup_le`, `ar1_ses_limsup_le` |
| Section 5 (Proof of Main Result) | Equations (5.1)–(5.8) | [`MainTheorem.lean`](Papers/arxiv_2403_04345/MainTheorem.lean) | `sesSeqFromOne_closed_form`, `sesSeqFromOne_sub_trend`, `sesSeqFromOne_cross_term_eq`, `integral_sesSeqFromOne_sub_trend_sq_succ`, `integral_sesFilter_det_sub_trend_sq_succ`, `sesMeanError_eq_sum`, `double_sum_geom_eq_sub`, `tendsto_pow_mul_sum_lag_zero` |

## Non-Vacuity & Canonical Witnesses

Every definition and theorem family is instantiated on concrete, non-degenerate probability spaces:

- `stochasticGradient_nonvacuity_witness` ([`StochasticGradient.lean`](Papers/arxiv_2403_04345/StochasticGradient.lean))
  verifies the Gaussian log-likelihood optimality, gradient ascent update, quadratic cost
  minimization, stochastic gradient descent update, and strongly log-concave MVT representation on
  the stationary causal Gaussian $\mathrm{AR}(1)$ linear-trend process $X_t = t + \varepsilon_t$
  ($\rho = 1/2$, $\gamma(0) = 4/3$) over `(ℤ → ℝ, stdGaussianSeqMeasure)`.
- `ma1_sinusoidal_figure_witness`, `ar1_sinusoidal_figure_witness`,
  `ma1_linear_figure_witness`, and `ar1_linear_figure_witness` ([`Simulations.lean`](Papers/arxiv_2403_04345/Simulations.lean))
  jointly inhabit `TrendStationaryDecomposition` and `IsLipschitzTrend` (with strictly positive
  Lipschitz constants) on `(ℤ → ℝ, stdGaussianSeqMeasure)` for all linear and sinusoidal trend
  parameters from Figures 1–3, confirming exact rational SES variances ($11/551$ for $\mathrm{MA}(1)$
  at $a = -0.4, \alpha = 0.1$ and $1475/18696$ for $\mathrm{AR}(1)$ at $\theta = 0.2, \alpha = 0.1$)
  and quantitative mean-square tracking bounds for both delayed ($\hat{m}_1 = X_1$) and fixed-start
  ($S_0 = 8$) recursions.
