# The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming

Formalization in Lean 4 of Gustavo Bramao and Ilia Tarygin, *"The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming"* (`arXiv:2402.14844`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `paper.tex` of Gustavo Bramao and Ilia Tarygin, *"The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming"* (`arXiv:2402.14844`), together with compiling Lean 4 counterexamples on genuine mathematical carriers satisfying all standing assumptions of the paper and the corresponding amended theorems in `Papers.arxiv_2402_14844`.

---

### 1. Product of Two Independent Normal Random Variables (Appendix, "Dealing with uncertainty")

- **Source location**: `paper.tex`, Appendix ("Dealing with uncertainty"), second displayed equation of normal-variable properties.
- **Source statement**: For independent random variables $X \sim \mathcal{N}(\mu_X, \sigma_X^2)$ and $Y \sim \mathcal{N}(\mu_Y, \sigma_Y^2)$, the product $X \cdot Y$ is stated to follow the probability density function
  $$p_Z(z) = \frac{K_0(|z|)}{\pi}, \qquad -\infty < z < +\infty,$$
  where $K_0$ denotes the modified Bessel function of the second kind.
- **Note**: The density $z \mapsto \frac{K_0(|z|)}{\pi}$ characterizes the product of two independent *standard* normal random variables $\mathcal{N}(0, 1)$ ($\mu_X = \mu_Y = 0$ and $\sigma_X^2 = \sigma_Y^2 = 1$). For general means and variances, any integrable random variable admitting an even Lebesgue density $z \mapsto f(|z|)$ has expectation $\mathbb{E}[Z] = 0$, whereas for independent $X \sim \mathcal{N}(\mu_X, \sigma_X^2)$ and $Y \sim \mathcal{N}(\mu_Y, \sigma_Y^2)$,
  $$\mathbb{E}[X \cdot Y] = \mu_X \mu_Y, \qquad \mathrm{Var}(X \cdot Y) = \mu_X^2 \sigma_Y^2 + \mu_Y^2 \sigma_X^2 + \sigma_X^2 \sigma_Y^2.$$
  In particular, whenever $\mu_X \neq 0$ and $\mu_Y \neq 0$ (which holds in the paper's setting where demand $\widehat{D}_{ijk}$ has mean $D_{ijk} > 0$ and elasticity $\widehat{\epsilon}_{ijk}$ has mean $\epsilon_{ijk} < 0$), $\mathbb{E}[X \cdot Y] \neq 0$, so $X \cdot Y$ cannot have density $z \mapsto K_0(|z|) / \pi$. Furthermore, because products of independent normal variables are not normally distributed, daily utilization $\widehat{u}_t$ is not normally distributed when both $\widehat{D}_{ijk}$ and $\widehat{\epsilon}_{jk}$ are random with $\Delta P_{ijk} \neq 1$.
- **Lean counterexample & repair** (`Papers/arxiv_2402_14844/UncertaintyAndRisk.lean`):
  - `Papers.arxiv_2402_14844.integral_eq_zero_of_even_pdf`: proves that any integrable real random variable with an even Lebesgue density has expectation $0$.
  - `Papers.arxiv_2402_14844.erratum_product_normal_not_even_density` and `Papers.arxiv_2402_14844.erratum_product_normal_counterexample`: prove that for any measurable function $K_0 : \mathbb{R} \to \mathbb{R}$ and independent $X \sim \mathcal{N}(1, 1)$, $Y \sim \mathcal{N}(1, 1)$, $\mathbb{E}[X \cdot Y] = 1 \neq 0$ and $\mathrm{Var}(X \cdot Y) = 3$, giving a counterexample to the density $z \mapsto K_0(|z|) / \pi$.
  - `Papers.arxiv_2402_14844.indep_gaussianReal_mul_integral` and `Papers.arxiv_2402_14844.indep_gaussianReal_mul_variance`: prove the exact product expectation $\mu_X \mu_Y$ and variance $\mu_X^2 \sigma_Y^2 + \mu_Y^2 \sigma_X^2 + \sigma_X^2 \sigma_Y^2$.

---

### 2. Daily Utilization Variance Formula (Appendix, "Dealing with uncertainty")

- **Source location**: `paper.tex`, Appendix ("Dealing with uncertainty"), displayed variance equation for $\sigma_{u_t}^2$.
- **Source statement**: For independent demand forecasts $\widehat{D}_{ijk} \sim \mathcal{N}(D_{ijk}, \sigma_{D_{ijk}}^2)$ and deterministic elasticities $\epsilon_{jk}$, the variance of daily utilization
  $$\widehat{u}_t = \frac{1}{F_t} \sum_{i=0}^t \sum_{j=0}^{t-i} \sum_{k=t-i}^L \widehat{D}_{ijk}\bigl(1 - \epsilon_{jk}(1 - \Delta P_{ijk})\bigr)$$
  is written as
  $$\sigma_{u_t}^2 = \frac{1}{F_t} \sum_{i=0}^t \sum_{j=0}^{t-i} \sum_{k=t-i}^L \bigl(1 - \epsilon_{jk}(1 - \Delta P_{ijk})\bigr)\sigma_{D_{ijk}}^2.$$
- **Note**: By quadratic scaling of variance under linear combinations of independent random variables ($\mathrm{Var}(\sum_m c_m X_m) = \sum_m c_m^2 \mathrm{Var}(X_m)$), both the fleet reciprocal $\frac{1}{F_t}$ and each demand-elasticity multiplier $1 - \epsilon_{jk}(1 - \Delta P_{ijk})$ must be squared:
  $$\mathrm{Var}(\widehat{u}_t) = \frac{1}{F_t^2} \sum_{i=0}^t \sum_{j=0}^{t-i} \sum_{k=t-i}^L \bigl(1 - \epsilon_{jk}(1 - \Delta P_{ijk})\bigr)^2 \sigma_{D_{ijk}}^2.$$
  Without squaring these coefficients, the expression fails quadratic scaling and can become strictly negative whenever $1 - \epsilon_{jk}(1 - \Delta P_{ijk}) < 0$.
- **Lean counterexample & repair** (`Papers/arxiv_2402_14844/UncertaintyAndRisk.lean`):
  - `Papers.arxiv_2402_14844.erratum_utilization_variance_formula_false`: constructs a concrete instance satisfying all standing paper assumptions ($F_t = 2 > 0$, $D > 0$, $\epsilon = -1 < 0$, $\Delta P = 3 > 0$, $\sigma_D^2 = 4 > 0$) where `paperUtilVariance` evaluates to $-2 < 0$, whereas `Var[U_t; P] = trueUtilVariance = 1 > 0`.
  - `Papers.arxiv_2402_14844.hasLaw_randomUtilization_gaussianReal` and `Papers.arxiv_2402_14844.variance_randomUtilization_eq`: prove that $\widehat{u}_t$ follows $\mathcal{N}(\mu_{u_t}, \sigma_{u_t}^2)$ with the squared-coefficient variance `trueUtilVariance`.

---

### 3. Utilization Threshold Risk Probability Integral (Appendix, "Dealing with uncertainty")

- **Source location**: `paper.tex`, Appendix ("Dealing with uncertainty"), displayed equation for $r_i = P\{u_i \le c\} + P\{u_i > 100\}$.
- **Source statement**: For normally distributed daily utilization $u_i$ with variance $\sigma_{u_i}^2$, the threshold risk probability $r_i = \mathbb{P}(u_i \le c) + \mathbb{P}(u_i > 100)$ is written as
  $$r_i = 1 - \frac{1}{\sqrt{2\pi}} \int_c^{100} \exp\left(-\frac{u^2}{2\sigma_{u_i}^2}\right) du.$$
- **Note**: For $u_i \sim \mathcal{N}(\mu_{u_i}, \sigma_{u_i}^2)$ with $\sigma_{u_i} > 0$ and $c \le b_{\max}$, the Gaussian probability density is $\frac{1}{\sqrt{2\pi}\,\sigma_{u_i}} \exp\bigl(-\frac{(u - \mu_{u_i})^2}{2\sigma_{u_i}^2}\bigr)$, so the complement probability $\mathbb{P}(u_i \le c) + \mathbb{P}(u_i > b_{\max}) = 1 - \mathbb{P}(c < u_i \le b_{\max})$ is
  $$r_i = 1 - \frac{1}{\sqrt{2\pi}\,\sigma_{u_i}} \int_c^{b_{\max}} \exp\left(-\frac{(u - \mu_{u_i})^2}{2\sigma_{u_i}^2}\right) du = \Phi\left(\frac{c - \mu_{u_i}}{\sigma_{u_i}}\right) + 1 - \Phi\left(\frac{b_{\max} - \mu_{u_i}}{\sigma_{u_i}}\right).$$
  The source expression omits both the normalizing factor $\frac{1}{\sigma_{u_i}}$ in front of the integral and the mean shift $-\mu_{u_i}$ inside the exponent. Omitting $\frac{1}{\sigma_{u_i}}$ allows the integral to exceed $1$ when $\sigma_{u_i} > 1$, producing negative values for $r_i$.
- **Lean counterexample & repair** (`Papers/arxiv_2402_14844/UncertaintyAndRisk.lean`):
  - `Papers.arxiv_2402_14844.erratum_utilization_risk_integral_false` and `Papers.arxiv_2402_14844.erratum_utilization_risk_integral_witness`: prove that at $\mu_{u_i} = 0$, $\sigma_{u_i} = 2$, $c = -2$, $b_{\max} = 100$, the source integral formula `paperUtilRiskIntegral (-2) 100 2` is strictly negative ($< 0$), whereas the true probability $\mathbb{P}(u_i \le -2) + \mathbb{P}(u_i > 100)$ is nonnegative.
  - `Papers.arxiv_2402_14844.utilizationRiskProb_eq_trueUtilRiskIntegral` and `Papers.arxiv_2402_14844.utilizationRiskProb_eq_cdf`: prove the exact normalized Gaussian integral and standard normal CDF formulas.

---

### 4. Logistic Approximation to the Standard Normal CDF (Appendix, "Dealing with uncertainty")

- **Source location**: `paper.tex`, Appendix ("Dealing with uncertainty"), unnumbered displayed equation for $\Phi(z)$.
- **Source statement**: The standard normal cumulative distribution function $\Phi(z)$ is written as
  $$\Phi(z) = \frac{1}{1 + e^{-y}}, \qquad y = 1.526(1 + 0.1034 z).$$
- **Note**: Beyond being an empirical logistic approximation rather than an exact identity, the linear argument $y = 1.526(1 + 0.1034 z)$ introduces a nonzero intercept $1.526$ at $z = 0$, yielding $(1 + e^{-1.526})^{-1} > \frac{1}{2} = \Phi(0)$. Standard logistic approximations $\Phi(z) \approx \frac{1}{1 + e^{-\kappa z}}$ (such as $\kappa \approx 1.702$) are centered at $z = 0$ with value $\frac{1}{2}$ and satisfy reflection symmetry $\tilde{\Phi}(-z) = 1 - \tilde{\Phi}(z)$.
- **Lean counterexample & repair** (`Papers/arxiv_2402_14844/UncertaintyAndRisk.lean`):
  - `Papers.arxiv_2402_14844.one_half_lt_paperLogisticCDF_zero` and `Papers.arxiv_2402_14844.erratum_normal_cdf_logistic_approx_at_zero`: prove $\frac{1}{2} < \mathrm{paperLogisticCDF}(0)$ and hence $\mathrm{paperLogisticCDF}(0) \neq \Phi(0)$.
  - `Papers.arxiv_2402_14844.centeredLogisticCDF_zero`, `Papers.arxiv_2402_14844.centeredLogisticCDF_neg`, and `Papers.arxiv_2402_14844.utilizationChanceConstraint_logistic_iff`: establish the exact midpoint, reflection symmetry, and deterministic linear chance-constraint reformulation for the centered logistic CDF $\tilde{\Phi}_\kappa(z) = (1 + e^{-\kappa z})^{-1}$ ($\kappa > 0$).

---

### Formalization Notes on Index and Unit Conventions

1. **Box-constraint index range in the Appendix QP**: In `paper.tex` (Appendix, "Optimal pricing as a quadratic optimization problem"), the objective sums over $(i, j, k) \in \{0, \dots, N\} \times \{0, \dots, M\} \times \{0, \dots, L\}$, whereas the box constraints $\Delta P_{\min} \le \Delta P_{ijk} \le \Delta P_{\max}$ are written over $\{1, \dots, N\} \times \{1, \dots, M\} \times \{1, \dots, L\}$. Because the diagonal quadratic Hessian entries $-2 D_{ijk} P_{ijk} \epsilon_{jk}$ are strictly positive on *all* indices $(i, j, k) \in \{0, \dots, N\} \times \{0, \dots, M\} \times \{0, \dots, L\}$ whenever $D_{ijk} > 0, P_{ijk} > 0, \epsilon_{jk} < 0$, the quadratic objective is coercive on every coordinate and admits a unique global maximizer under both the full $0$-indexed box (`existsUnique_optimalPricingFull`) and the paper's $1$-indexed box (`existsUnique_optimalPricingInteriorBox`) in `Papers/arxiv_2402_14844/MultiIndexPricingQP.lean`.
2. **Utilization unit scaling**: Across the Appendix, expected utilization $u_0$ is introduced in percent $[0, 100]$ while daily utilization $u_t$ is defined as a dimensionless demand-to-fleet ratio without a factor of $100$. Both conventions are formalized and proven equivalent under rescaling in `Papers.arxiv_2402_14844.isPricingFeasibleFull_percent_iff_fraction`.

## Source & Attribution

- **Title**: *The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming*
- **Author(s)**: Gustavo Bramao, Ilia Tarygin
- **Copyright**: Copyright © 2024 Gustavo Bramao, Ilia Tarygin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14844 (`arXiv:2402.14844`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The source preprint (`arXiv:2402.14844`) is an applied operations-research and statistical-modeling paper that formulates a dynamic pricing pipeline for car-rental operations rather than a theorem-proof pure-mathematics paper. All mathematical definitions, optimization problems, statistical estimators, probabilistic laws, and structural properties in the compiled text (`paper.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_14844`:

- **Section II.1 — Simulation Environment**: Rule-averaged baseline heuristic price $P_b = \frac{1}{N}\sum_{i=1}^N p_i$ (`baselinePrice`), six-component simulation feature vector `PricingFeatures`, and the risk-adjusted margin objective $\alpha \cdot \mathrm{Uncertainty} - \beta \cdot \mathrm{Margin}$ (`riskAdjustedObjective`) with monotonicity, antitonicity, and grouping dominance theorems.
- **Section II.2 — LSTM Demand Forecasting Cell**: Explicit six-equation LSTM recurrence (`LSTMWeights`, `LSTMState`, `lstmForgetGate`, `lstmInputGate`, `lstmCandidateCell`, `lstmNextCell`, `lstmOutputGate`, `lstmNextHidden`, `lstmStep`, `lstmRollout`) using `Real.sigmoid` and `Real.tanh`, establishing strict $(0, 1)$ gate bounds, strict $(-1, 1)$ candidate-cell and hidden-state bounds across arbitrary finite rollouts, cell-state growth bounds, $C^\infty$ smoothness with respect to inputs, and a concrete `Fin 2` hidden / `Fin 3` input witness.
- **Section II.3 — Segment Quadratic Optimization, Risk Aggregation & Opportunity Cost**:
  - Three-segment (`BookingSegment`: `long`, `medium`, `short`) and general finite-segment linear-elasticity demand, revenue, cost, and margin equations.
  - Exact expectation and pairwise-independent variance identities for random baseline demand (`integral_segmentMargin_eq`, `variance_segmentMargin_eq`) and the deterministic mean-variance objective (`meanVarMarginObj`).
  - Exact reduction of deterministic margin maximization to strictly convex quadratic programming (`Optimization.qpObj`), proving positive definiteness of the diagonal Hessian (`segmentMarginHessian_posDef`), global existence and uniqueness of the optimal pricing policy (`existsUnique_segmentQP_primalOpt`), first-order KKT equivalence (`isSegmentQP_primalOpt_iff_exists_kkt`), risk-aversion comparative statics (`variance_le_of_meanVarOpt_le`), and a non-degenerate three-segment witness.
  - Cumulative policy risk $\mathcal{R} = \sum_i \sqrt{\sigma_{BF,i}^2 + \sigma_{E,i}^2}$ (`cumulativePolicyRisk`), bridged to `EuclideanSpace ℝ (Fin 2)` norms with coordinate bounds, monotonicity, and Minkowski subadditivity.
  - Choice opportunity cost $OC(C_k) = \max_i V(C_i) - V(C_k)$ (`opportunityCost`) and fleet reallocation opportunity cost $OC_{\text{vehicle}} = (P_u - P_c)/\Delta N$ (`vehicleOpportunityCost`), proving nonnegativity and zero-regret optimality characterizations.
- **Section III — Supervised Elasticity Estimation & Bayesian Time-Varying Coefficients**:
  - Log-log demand specification $\log Y = \beta_0 + \beta_1 \log X + \varepsilon$ (`LogLogDemandPred`), equivalence with the power-law curve $Y = e^{\beta_0} X^{\beta_1} e^{\varepsilon}$, and derivative proof that $\beta_1$ equals the constant point price elasticity (`pointElasticity_powerLawDemand`).
  - Finite-sample log-log OLS estimation (`logLogSlope`, `logLogIntercept`, `logLogR2`) with global sum-of-squared-residuals optimality, exact noiseless recovery, and finite-sample expectation unbiasedness under zero-mean exogenous errors (`integral_logLogSlope_eq_of_zero_mean_error`).
  - Conjugate Gaussian posterior updating for the Bayesian Time-Varying Coefficient (BTVC) model $\beta_t \sim \mathcal{N}(\mu_{\text{elasticity}}, \sigma_\beta^2)$, $y_t \mid \beta_t \sim \mathcal{N}(X_t \beta_t + \alpha, \sigma^2)$ with Exponential scale prior (`btvcPosteriorMeasure_eq_gaussianReal`), variance shrinkage, and zero-predictor prior collapse.
  - Additive Prophet decomposition $y(t) = g(t) + s(t) + h(t) + \beta R(t) + \varepsilon_t$ (`prophetForecast`) with expectation and variance identities.
- **Appendix — Multi-Index Dynamic Pricing Quadratic Program & Uncertainty Propagation**:
  - Multi-index horizon `PricingIdx N M L` over $(i, j, k) \in \{0,\dots,N\} \times \{0,\dots,M\} \times \{0,\dots,L\}$, slice linear-elasticity demand and quadratic margin (`linearElasticityDemand`, `linearElasticityMargin`), and closed-form unconstrained and box-constrained slice maximizers.
  - Daily fleet utilization `dailyUtilization` with nested `Finset.Icc` and `ContinuousAffineMap` representations, coordinatewise antitonicity, and polyhedral convexity/closedness of utilization bands.
  - Exact reduction of multi-index total margin maximization to strictly convex quadratic programming (`multiIndexTotalMargin_eq_sub_qpObj`), global existence, uniqueness, and KKT optimality under both full-index and interior-box constraints (`existsUnique_optimalPricingFull`, `existsUnique_optimalPricingInteriorBox`), equivalence between fractional $[0, 1]$ and percentage $[0, 100]$ utilization scaling, fleet-expansion upper-bound monotonicity, and a concrete $N = 2, M = 1, L = 1$ witness.
  - Stochastic demand propagation (`hasLaw_randomUtilization_gaussianReal`), two-tailed Gaussian utilization risk probability (`utilizationRiskProb_eq_trueUtilRiskIntegral`), centered logistic CDF chance-constraint linearization (`utilizationChanceConstraint_logistic_iff`), and compiling counterexamples and amended theorems for four mathematical discrepancies in the appendix's uncertainty section (see `## Formalization Notes`).

### Scope & Source Notes

- **Missing figure assets in staged source**: The LaTeX source references `solver_qp.png` and `utilization_risk.png`, which are absent from the staged arXiv LaTeX source bundle; all mathematical equations and probability integrals illustrated by those figures are formalized directly from the compiled LaTeX text.
- **Empirical / numerical benchmarks**: Empirical dataset comparisons (the RMSE comparison table in Section 3.4.1) and external software tooling descriptions (Stan/CmdStanPy, Meta Prophet) are outside the scope of deductive mathematical theorems and are not formalized as numerical datasets.

## Module Overview

| Module | Source Section | Main Formalized Content |
|:--- |:--- |:--- |
| [`Papers.arxiv_2402_14844`](Papers/arxiv_2402_14844/Umbrella.lean) | All sections | Top-level re-export umbrella and deterministic-to-stochastic daily utilization bridge |
| [`SimulationAndLSTM`](Papers/arxiv_2402_14844/SimulationAndLSTM.lean) | Section II.1–II.2 | Rule-averaged baseline price, feature profile, uncertainty-margin objective, LSTM cell equations, bounds, and $C^\infty$ smoothness |
| [`SegmentQPOptimization`](Papers/arxiv_2402_14844/SegmentQPOptimization.lean) | Section II.3 | Segment margin QP, mean-variance formulation, KKT optimality, comparative statics, Euclidean risk norm, and opportunity cost |
| [`ElasticityEstimation`](Papers/arxiv_2402_14844/ElasticityEstimation.lean) | Section III | Log-log demand elasticity, finite-sample OLS unbiasedness, BTVC conjugate Gaussian posterior, and Prophet decomposition |
| [`MultiIndexPricingQP`](Papers/arxiv_2402_14844/MultiIndexPricingQP.lean) | Appendix (QP) | Multi-index linear elasticity margin, affine daily utilization, strictly convex QP existence/uniqueness/KKT, and unit scaling |
| [`UncertaintyAndRisk`](Papers/arxiv_2402_14844/UncertaintyAndRisk.lean) | Appendix (Uncertainty) | Independent Gaussian sums/products, utilization variance law, threshold risk integral, logistic CDF, and formalization notes proofs |
