# An Analytic Solution for Asset Allocation with a Multivariate Laplace Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Graham L. Giller, *An Analytic Solution for Asset Allocation with a
Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Summary & Scope

This formalization covers all analytical results, derivations, limits, and comparisons in
`arXiv:2411.08967v1` under standard Lean axioms:

- **Elliptically Symmetric Asset Allocation & Multivariate GED (`Section 1`)**:
  - Mahalanobis distances (`mahalanobisDistSq`, `mahalanobisDist`), elliptically symmetric scaling
    function `\Psi_\nu(x)` (`scalingFunction`), critical root condition (`IsCriticalRoot`), and
    optimal holding policy (`ellipsoidalHolding`) for negative exponential utility maximizers.
  - Scale invariance (`scalingFunction_const_mul`) and Gaussian specialization (`\Psi_\nu(x) = 1`,
    recovering the classical Markowitz holding in `scalingFunction_gaussian`,
    `isCriticalRoot_gaussian`, and `ellipsoidalHolding_gaussian`).
  - Multivariate Generalized Error Distribution (`gedPDF`), covariance-to-scale factor
    (`gedCovScale`), normal limit at `\kappa = 1/2` (`gedCovScale_half`, `gedPDF_half`), and
    general-dimension normalization, mean `\alpha`, covariance matrix
    `V = \mathrm{gedCovScale}(n, \kappa) \cdot S`, and radial expectation reduction for all
    `1 \le n` (`gedPDF_integral_eq_one`, `gedPDF_mean`, `gedPDF_covariance`,
    `gedPDF_radial_integral`).
  - Multivariate Laplace distribution (`\kappa = 1`, `multivariateLaplacePDF`), normalization, mean,
    covariance `V = ((n + 1) / 2) \cdot S`, `\mathrm{Gamma}(n, \sqrt{2})` radial density law
    (`multivariateLaplacePDF_radial_integral`), and proof that 1D coordinate marginals are not
    univariate Laplace densities (`multivariateLaplace_dim2_marginal_ne_univariateLaplace`).
- **Univariate Laplace Solution (`Section 2`)**:
  - Univariate Laplace density (`univariateLaplacePDF`), normalization, mean `\alpha`, and
    variance `2\sigma^2` (`univariateLaplacePDF_variance`, `laplaceMeasure_variance`).
  - Exact integrability threshold `|\lambda h \sigma| < 1` (`univariateLaplaceOmega_integrable_iff`),
    closed-form expected negative exponential disutility
    `\omega(h) = e^{-\lambda h \alpha} / (1 - \lambda^2 h^2 \sigma^2)`
    (`univariateLaplaceOmega_eq`), derivative (`hasDerivAt_univariateLaplaceOmega`), critical-point
    classification (`univariateLaplaceOmega_critical_points`), and strict global utility
    maximization (`univariateLaplaceHolding_isStrictMin`).
  - Small-`\alpha` Taylor expansion `h(\alpha, \sigma) = \alpha/(2\lambda\sigma^2) -
    \alpha^3/(8\lambda\sigma^4) + O(\alpha^5)` (`univariateLaplaceHolding_isBigO`) and
    large-`\alpha` limits `\pm (\lambda\sigma)^{-1}` (`tendsto_univariateLaplaceHolding_atTop`,
    `tendsto_univariateLaplaceHolding_atBot`).
- **Prior Conjecture (`Section 3`)**:
  - Properties of the conjectured modulation factor
    `\Omega(Z) = 2(\sqrt{1 + Z^2} - 1)/Z^2` (`conjecturedOmega_pos`, `conjecturedOmega_lt_one`,
    `tendsto_conjecturedOmega_nhdsNE_zero`, `strictAntiOn_conjecturedOmega_Ioi`) and the univariate
    rewrite (`univariateLaplaceHolding_eq_conjecturedOmega`,
    `conjecturedMultivariateHolding_dimOne`).
- **Analytic Multivariate Laplace Solution (`Section 4`)**:
  - Closed-form evaluation of the Bessel-Laplace numerator and denominator integrals for
    `0 < x < \sqrt{2}`, necessity of `x < \sqrt{2}` for integrability, rational scaling function
    `\Psi_\nu(x) = (1 + 2\nu)/(2 - x^2)` and `\Psi_{n/2}(x) = (1 + n)/(2 - x^2)`, strict
    monotonicity, and down-weighting `\Psi_{n/2}(x) > 1` (`BesselLaplaceScaling.lean`).
  - Existence and uniqueness of the critical root `\hat{x} \in (0, \sqrt{2})`
    (`isCriticalRoot_iff_eq_laplaceCriticalRoot`), exact optimal holdings in the `\Sigma` and `V`
    parameterizations (`ellipsoidalHolding_eq_multivariateLaplaceHoldingSigma`,
    `multivariateLaplaceHoldingSigma_eq_cov`), and properties of `\Omega_n(Z)` (`exactOmega_pos`,
    `exactOmega_lt_two`, `exactOmega_strictAntiOn_Ioi`, `tendsto_exactOmega_zero`).
  - Comparison with the prior conjecture (`exactOmega_one`, `conjecturedOmega_lt_exactOmega`,
    `two_mul_conjecturedOmega_lt_exactOmega`, `multivariateLaplacePDF_fin_one`,
    `variance_univariate_laplace_rescaled`, `multivariateLaplaceHoldingCov_ne_conjectured`,
    `multivariateLaplaceHoldingCov_ne_rescaled_conjectured`).
  - Large-portfolio limits `\lim_{n \to \infty} \Omega_n(Z) = 2`,
    `\lim_{n \to \infty} \Omega_n(\sqrt{n}) = \sqrt{5} - 1`,
    `\lim_{n \to \infty} \Omega_n(\sqrt{n})/2 = \varphi^{-1}`, and
    `\lim_{n \to \infty} \Omega_n(\zeta\sqrt{n}) = (\sqrt{1 + 4\zeta^2} - 1)/\zeta^2`
    (`tendsto_exactOmega_atTop_const`, `tendsto_exactOmega_sqrt_nat`,
    `tendsto_exactOmega_sqrt_nat_div_two`, `tendsto_exactOmega_mul_sqrt_nat`), plus large-`Z`
    asymptotic equivalence `\Omega_n(Z) \sim 2 / (|Z| / \sqrt{n + 1})`
    (`exactOmega_isEquivalent_joint`, `exactOmega_isEquivalent_abs`).
  - Lagrange-multiplier elimination under the total net investment constraint `\hat{h}^T 1 = 1`
    (`fullInvestmentHolding_budget`, `fullInvestmentHolding_mvo_strictMax`,
    `multivariateLaplaceHoldingCov_eq_fullInvestmentHolding_of_budget`,
    `existsUnique_lam_budget_multivariateLaplaceHoldingCov`,
    `multivariateLaplaceHoldingCov_lam_budget_eq`).

## Module Map

- `Papers/arxiv_2411_08967.lean`: Root export module importing all formalization components.
- `Papers/arxiv_2411_08967/Defs.lean`: Core definitions and unfolding/evaluation lemmas.
- `Papers/arxiv_2411_08967/EllipsoidalDistribution.lean`: Elliptically symmetric Gaussian
  specialization and multivariate Generalized Error Distribution moments and covariance.
- `Papers/arxiv_2411_08967/MultivariateLaplaceLaw.lean`: Multivariate Laplace normalization,
  moments, covariance scaling, radial `\mathrm{Gamma}(n, \sqrt{2})` law, and non-Laplace 1D
  marginals.
- `Papers/arxiv_2411_08967/UnivariateLaplace.lean`: Univariate Laplace utility optimization,
  Taylor expansion, large-`\alpha` limits, and properties of the prior conjecture.
- `Papers/arxiv_2411_08967/BesselLaplaceScaling.lean`: Exact Bessel-Laplace integral evaluations,
  convergence threshold `x < \sqrt{2}`, and closed-form scaling function `\Psi_\nu(x)`.
- `Papers/arxiv_2411_08967/MultivariateSolution.lean`: Multivariate Laplace critical root, exact
  holding functions, comparison with the prior conjecture, large-portfolio and large-`Z` limits,
  Lagrange-multiplier elimination, formalization notes counterexamples, and non-vacuity witness.
- [Formalization Notes](#formalization-notes): Verified discrepancies in the source preprint with
  compiling Lean 4 counterexamples.

## Formalization Notes

All items below document mathematical statements in Graham L. Giller, *An Analytic Solution for
Asset Allocation with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), that do not
hold literally as written under the paper's standing assumptions, together with compiling Lean 4
counterexamples and amended theorems.

### 1. Inverse covariance matrix in the constrained MVO objective (Section 4.6)

- **Source location**: `main.tex`, lines 312–315 (Eq. (40), preceding Eq. (41)).
- **Source statement**: The constrained mean-variance optimization problem is written as
  $$\hat{\boldsymbol{h}}_t = \argmax_{\boldsymbol{h}_t}\left(\boldsymbol{h}_t^T\boldsymbol{\alpha}_t - \lambda \boldsymbol{h}_t^T V_t^{-1} \boldsymbol{h}_t \;\middle|\; \boldsymbol{h}_t^T \boldsymbol{1} = 1\right),$$
  from which the note deduces $\hat{\boldsymbol{h}}_t = \frac{V_t^{-1}\boldsymbol{\alpha}_t}{\boldsymbol{1}^T V_t^{-1}\boldsymbol{\alpha}_t}$ (Eq. (41)).
- **Note**: In standard mean-variance optimization with covariance matrix $V_t$, the
  quadratic portfolio variance penalty is $\boldsymbol{h}_t^T V_t \boldsymbol{h}_t$, not
  $\boldsymbol{h}_t^T V_t^{-1} \boldsymbol{h}_t$ (whose unconstrained maximizer would be
  proportional to $V_t \boldsymbol{\alpha}_t$ rather than $V_t^{-1} \boldsymbol{\alpha}_t$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2411_08967.erratum_mvoObjective_counterexample_dim2` (`Papers/arxiv_2411_08967/MultivariateSolution.lean`) constructs $V = \mathrm{diag}(1, 2) \succ 0$ and $\boldsymbol{\alpha} = (2, 1)^T$ with $\boldsymbol{1}^T V^{-1}\boldsymbol{\alpha} = 5/2 > 0$, showing that `fullInvestmentHolding V α` $= (4/5, 1/5)^T$ fails to maximize `erroneousMvoObjective` both on the budget hyperplane $\{\boldsymbol{h} : \boldsymbol{h}^T\boldsymbol{1} = 1\}$ at $\lambda = \boldsymbol{1}^T V^{-1}\boldsymbol{\alpha}/2$ and globally on $\mathbb{R}^2$ for every $\lambda \in \mathbb{R}$.
  - `Papers.arxiv_2411_08967.erratum_mvoObjective_counterexample_dim3` constructs $V = \mathrm{diag}(1, 2, 3) \succ 0$ and $\boldsymbol{\alpha} = (2, 1, 1)^T$, showing that for **every** $\lambda \in \mathbb{R}$, `fullInvestmentHolding V α` fails to maximize `erroneousMvoObjective` even when restricted to the budget hyperplane $\{\boldsymbol{h} : \boldsymbol{h}^T\boldsymbol{1} = 1\}$.
  - `Papers.arxiv_2411_08967.fullInvestmentHolding_mvo_strictMax` proves the sharp amended result for the standard objective `mvoObjective` ($\boldsymbol{h}^T\boldsymbol{\alpha} - \lambda \boldsymbol{h}^T V \boldsymbol{h}$).

### 2. Euclidean unit-norm claim for the full-investment portfolio (Section 4.6)

- **Source location**: `main.tex`, lines 323–324.
- **Source statement**: Commenting on $\hat{\boldsymbol{h}}_t = \frac{V_t^{-1}\boldsymbol{\alpha}_t}{\boldsymbol{1}^T V_t^{-1}\boldsymbol{\alpha}_t}$ (Eq. (41)), the text states:
  > The only thing that is affected by the specific values of the alpha and the covariance matrix is the ``direction'' in the solution space, $\mathbb{R}^n$, favoured, since equation (41) is a unit-vector in that space by virtue of the applied constraint.
- **Note**: The constraint $\hat{\boldsymbol{h}}_t^T \boldsymbol{1} = \sum_{i=1}^n \hat{h}_{t,i} = 1$ normalizes the signed coordinate sum ($\ell^1$ sum when non-negative), not the Euclidean $\ell^2$ norm $\|\hat{\boldsymbol{h}}_t\|_2 = \sqrt{\sum_{i=1}^n \hat{h}_{t,i}^2}$. Whenever $n \ge 2$ and $\hat{\boldsymbol{h}}_t$ is not a standard basis vector, $\|\hat{\boldsymbol{h}}_t\|_2 \ne 1$.
- **Counterexample**:
  - `Papers.arxiv_2411_08967.erratum_fullInvestmentHolding_not_unit_norm` (`Papers/arxiv_2411_08967/MultivariateSolution.lean`) takes $V = I_2 \succ 0$ and $\boldsymbol{\alpha} = (2, -1)^T$, giving $\hat{\boldsymbol{h}} = (2, -1)^T$ with $\hat{\boldsymbol{h}}^T \boldsymbol{1} = 1$ yet $\|\hat{\boldsymbol{h}}\|_2 = \sqrt{5} \ne 1$.

### 3. Radial coordinate distribution in dimension $n \ge 2$ (Section 1.3)

- **Source location**: `main.tex`, lines 86–87.
- **Source statement**: Discussing the multivariate Laplace density (Eq. (7)), the text states:
  > With this form, it is only the *radial* coordinate, written $g$ in equation (2), that has a marginal Laplace distribution.
- **Note**: In general dimension $n \ge 1$, the Mahalanobis radius $g = \sqrt{(\boldsymbol{r}_t - \boldsymbol{\alpha}_t)^T \Sigma_t^{-1}(\boldsymbol{r}_t - \boldsymbol{\alpha}_t)} \ge 0$ has radial density $\frac{(\sqrt{2})^n}{\Gamma(n)} g^{n-1} e^{-\sqrt{2} g}$ on $(0, \infty)$, i.e., a $\mathrm{Gamma}(n, \sqrt{2})$ distribution. For $n = 1$ this reduces to the one-sided exponential density $\sqrt{2} e^{-\sqrt{2} g}$ (matching $|X|$ for a zero-mean univariate Laplace variable $X$), whereas for $n \ge 2$ the factor $g^{n-1}$ causes the density to vanish at $g = 0$ rather than matching any univariate Laplace density $(2b)^{-1} e^{-|g-\mu|/b}$.
- **Counterexample & exact formula**:
  - `Papers.arxiv_2411_08967.multivariateLaplacePDF_radial_integral` (`Papers/arxiv_2411_08967/MultivariateLaplaceLaw.lean`) establishes the exact $\mathrm{Gamma}(n, \sqrt{2})$ radial density formula for all $n \ge 1$.
  - `Papers.arxiv_2411_08967.erratum_radial_marginal_not_laplace_dim2` proves that for $n = 2$ the radial density $2g e^{-\sqrt{2}g}$ vanishes at $g = 0$ and therefore cannot coincide with any non-degenerate univariate Laplace density.

## Source & Attribution

- **Title**: *An Analytic Solution for Asset Allocation with a Multivariate Laplace Distribution*
- **Author(s)**: Graham L. Giller
- **Copyright**: Copyright © 2024 Graham L. Giller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08967 (`arXiv:2411.08967v1`); arXiv q-fin.PM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
