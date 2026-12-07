# Introduction to Probability and Statistics: A Computational Framework of Randomness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lakshman Mahto, *"Introduction to probability and statistics: a
computational framework of randomness"*, `arXiv:2401.08622v2` (compiled entrypoint
`PS-23-LM.tex`; `v1` is the sole staged arXiv version).

## Source & Attribution

- **Title**: *Introduction to probability and statistics: a computational framework of randomness*
- **Author(s)**: Lakshman Mahto
- **Copyright**: Original paper copyright (c) 2023 Lakshman Mahto
- **Source**: https://arxiv.org/abs/2401.08622 (`arXiv:2401.08622v2`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Contents

This formalization covers all compiled mathematical chapters of `arXiv:2401.08622v2` (`PS-23-LM.tex`,
including mathematical diagrams and figure-defined constructions) with zero `sorry`s, together
with counterexamples and sharp repaired theorems for all local typographical, arithmetic, sign,
prefactor, and support discrepancies documented in `## Formalization Notes` below:

- **Namespace & module directory**: `Papers.arxiv_2401_08622` (`Papers/arxiv_2401_08622/`).
- **Elementary Probability (`elmprob.tex`)**:
  - `Papers/arxiv_2401_08622/ElementaryProbability.lean` — sample spaces, events, Kolmogorov
    probability axioms, discrete and continuous uniform models, counting/urn models, Monty Hall
    problem, and birthday problem.
  - `Papers/arxiv_2401_08622/TotalProbabilityBayes.lean` — conditional probability, chain rule,
    independence, mutually disjoint vs. mutually exclusive events, law of total probability,
    Bayes' rule, and diagnostic screening examples.
- **Probability Distributions (`dist.tex`)**:
  - `Papers/arxiv_2401_08622/DiscreteDistributions.lean` — discrete random variables, PMFs,
    Bernoulli, Binomial, Geometric, Poisson (and Poisson limit), Hypergeometric, Pascal /
    Negative Binomial, Multinomial, discrete Uniform, and discrete derived distributions.
  - `Papers/arxiv_2401_08622/JointDiscreteMoments.lean` — joint, marginal, and conditional PMFs,
    discrete Bayes' rule, independence characterization, two-dice and compound coin models.
  - `Papers/arxiv_2401_08622/DiscreteMomentsAndExpectation.lean` — discrete expectation, LOTUS,
    variance, covariance, independent product expectation, `Unif{-1, 0, 1}` uncorrelated-dependent
    counterexample, conditional expectation, law of iterated expectation, and derived PMFs of
    sums, quotients, and products.
  - `Papers/arxiv_2401_08622/ContinuousDistributions.lean` — continuous random variables, PDFs,
    Uniform, Exponential, Normal, Laplace, Cauchy, Gamma, Rayleigh, multi-valued transformations,
    probability integral transform, and inverse-CDF sampling.
  - `Papers/arxiv_2401_08622/JointContinuousPDFs.lean` — jointly continuous RVs, conditional PDF
    and CDF, chain rule, total probability, Bayes' rule, independence, bivariate Gaussian
    conditioning, and spare-bulb models.
  - `Papers/arxiv_2401_08622/DerivedDistributions.lean` — monotone $C^1$ change-of-variables
    derived distributions, worked transformations ($\sqrt{X}$, $X^2$, $|X|$, $\chi^2_1$,
    $\mathrm{LogNormal}$), and functions of independent continuous RVs ($Y/X$, $XY$, $X + Y$,
    $\mathrm{Unif}(0, 1)$ sum and product).
  - `Papers/arxiv_2401_08622/ContinuousMomentsAndConditioning.lean` — continuous expectation,
    LOTUS, variance, covariance, $2 \times 2$ covariance matrix, conditional expectation, law of
    iterated expectation, law of total variance, and stick-breaking example.
- **Large Sample Theory (`lsample.tex`)**:
  - `Papers/arxiv_2401_08622/ConcentrationInequalities.lean` — sample mean, sample variance,
    sample standard deviation, Markov, Chebyshev, Chernoff, and Chernoff--Hoeffding inequalities
    and confidence bounds.
  - `Papers/arxiv_2401_08622/LimitTheorems.lean` — convergence in probability, mean square,
    distribution, and almost surely (with implication diagram), Weak and Strong Laws of Large
    Numbers, Central Limit Theorem, quantitative Berry--Esseen bounds (`0.7655` and `0.77` deduced
    from Shevtsova's `0.4748` constant), Gaussian tail bounds, polling sample size, and binary KL
    divergence.
- **Statistical Methods (`statm.tex`)**:
  - `Papers/arxiv_2401_08622/PointEstimation.lean` — likelihood function, MLEs (Bernoulli,
    Poisson, Exponential, Uniform), method of moments, Beta and Dirichlet distributions, and MAP
    estimation.
  - `Papers/arxiv_2401_08622/EstimatorQuality.lean` — bias, mean squared error (MSE), and
    estimator consistency.
  - `Papers/arxiv_2401_08622/SufficiencyAndFisher.lean` — Fisher score and information,
    Cramér--Rao lower bound, efficiency, sufficient statistics, Neyman--Fisher factorization
    theorem, and sufficiency for Uniform, Poisson, and Bernoulli families.
  - `Papers/arxiv_2401_08622/IntervalAndHypothesisTesting.lean` — $100(1-\alpha)\%$ normal
    confidence intervals, Bernoulli and Poisson intervals, sample-size determination, and
    hypothesis testing.
- **Statistical Modelling (`statmod.tex`)**:
  - `Papers/arxiv_2401_08622/SimpleLinearRegression.lean` — 1D diffusion PDE second-derivative note,
    conditional expectation as LMS estimator, and population linear models.
  - `Papers/arxiv_2401_08622/GaussMarkov.lean` — vector estimator moments, Gauss--Markov error
    assumptions, generalized least squares, and Aitken's BLUE optimality and uniqueness theorems.
  - `Papers/arxiv_2401_08622/SimpleLinearRegressionInference.lean` — simple univariate OLS, MoM,
    MLE, Ridge, $R^2$ decomposition, Gauss--Markov BLUE theorem, and exact
    normal/$\chi^2$/$t$-inference.
  - `Papers/arxiv_2401_08622/MultivariateLinearRegression.lean` — simple multivariate linear
    model, OLS projection, `[FM79]` dataset, and multivariate Gauss--Markov theorem.
  - `Papers/arxiv_2401_08622/KernelAndLogisticModels.lean` — embedded linear models, kernel ridge
    regression, Kronecker products, multiple multivariate linear models, and Bernoulli/SoftMax
    logistic regression.

## Formalization Notes

Every item below records a local, repairable typographical, arithmetic, sign, prefactor, or
domain/support discrepancy in the compiled source (`arXiv:2401.08622v2`, entrypoint `PS-23-LM.tex`).
In each case, we formalize both a verifying counterexample to the literal printed expression under
standard Lean axioms and a sharp repaired theorem inside `namespace Papers.arxiv_2401_08622`.

### 1. Introduction (`intro.tex`)

- **1D diffusion PDE second-derivative typo (`intro.tex:16`, `arXiv:2401.08622v2`)**:
  For $u(x, t) = x^2 + 2Dt$, the compiled text prints $\partial u / \partial t = D\,\partial^2 u / \partial t^2$
  in place of $\partial u / \partial t = D\,\partial^2 u / \partial x^2$.
  - Counterexample: `Papers.arxiv_2401_08622.diffusion_pde_time_deriv_counterexample`
    ($\partial_t u(x, t) = 2D \neq 0 = D\,\partial_{tt} u(x, t)$ for $D \neq 0$).
  - Sharp repair: `Papers.arxiv_2401_08622.heatSolution_satisfies_diffusion_pde`
    ($\partial_t u(x, t) = 2D = D\,\partial_{xx} u(x, t)$).

### 2. Elementary Probability (`elmprob.tex`)

- **Uniform week-day denominator typo (`elmprob.tex:331–335`, `arXiv:2401.08622v2`)**:
  Picking a single day uniformly from a 7-day week has probability $1/7$, whereas $1/6$ is printed
  at `elmprob.tex:334`.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.swimming_uniform_week_erratum`
    ($1/7 \neq 1/6$).
- **Birthday problem falling-factorial vs. binomial coefficient (`elmprob.tex:541–548`, `arXiv:2401.08622v2`)**:
  The coincidence probability is $1 - 365^{\underline{n}} / 365^n$, whereas $1 - \binom{365}{n} / 365^n$
  is printed (missing the $n!$ ordering factor; already distinct at $n = 2$).
  - Counterexample: `Papers.arxiv_2401_08622.birthday_paper_formula_erratum`.
  - Sharp repair: `Papers.arxiv_2401_08622.birthday_coincidence_prob`.
- **Diagnostic screening predictive values (`elmprob.tex:999–1008`, `arXiv:2401.08622v2`)**:
  With $N = 100{,}000$, prevalence $1\%$, sensitivity $98\%$, and specificity $99\%$, the true
  counts are $(980, 20, 990, 98010)$, giving $\mathrm{PPV} = 980/1970$ (vs. printed $1000/1970$)
  and $\mathrm{NPV} = 98010/98030$ (vs. printed $98030/99000$).
  - Counterexamples and sharp repairs:
    `Papers.arxiv_2401_08622.screening_test_predictiveValues_and_errata` and
    `Papers.arxiv_2401_08622.exists_screening_test_model`.

### 3. Probability Distributions (`dist.tex`)

- **Pascal / Negative Binomial PMF typo (`dist.tex:238`, `arXiv:2401.08622v2`)**:
  The trial-count Pascal PMF prints $\binom{x}{r - 1} p (1 - p)^{x - r}$ instead of
  $\binom{x - 1}{r - 1} p^r (1 - p)^{x - r}$.
  - Counterexample: `Papers.arxiv_2401_08622.pascal_pmf_formula_erratum`.
  - Sharp repair: `Papers.arxiv_2401_08622.pascal_trial_pmf`.
- **Poisson even/odd parity exponent sign slip (`dist.tex:408`, `arXiv:2401.08622v2`)**:
  For $X \sim \mathrm{Poisson}(\lambda)$, `dist.tex:408` prints $p_Y(1) = \frac{1}{2}(1 + e^{2\lambda})$
  (which exceeds $1$ for $\lambda > 0$) instead of $\frac{1}{2}(1 + e^{-2\lambda})$.
  - Counterexample: `Papers.arxiv_2401_08622.poisson_parity_even_erratum`.
  - Sharp repair: `Papers.arxiv_2401_08622.poisson_parity_pmf`.
- **Two-dice joint PMF table marginal entries (`dist.tex:855–867`, `arXiv:2401.08622v2`)**:
  Table `tab:jpmfdice-04` prints incorrect marginal entries for two fair dice.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.twoDice_indep_and_sum_dep` and
    `Papers.arxiv_2401_08622.twoDice_sum_jointPMF_and_marginals`.
- **Conditional PMF of $X$ given $X^2 = 0$ (`dist.tex:1004–1008`, `arXiv:2401.08622v2`)**:
  For $X \sim \mathrm{Unif}\{-1, 0, 1\}$, the formula
  $p_X(\sqrt{t}) / (p_X(-\sqrt{t}) + p_X(\sqrt{t}))$ evaluates to $1/2$ at $t = 0$, whereas
  $p_{X \mid X^2}(0 \mid 0) = 1$ because $-\sqrt{0} = \sqrt{0} = 0$ is a single point.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.unifNegOneZeroOne_cov_zero_dependent`.
- **First-6 fair die roll second moment (`dist.tex:1181`, `arXiv:2401.08622v2`)**:
  The total-expectation expansion $E(X^2 \mid B_1) + E(X^2 \mid B_1^c) P(B_1^c) = 401/6 \neq 66$
  omits the factor $P(B_1) = 1/6$.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.firstSix_die_moments`.
- **Spaghetti bowl loop count and asymptotic scaling (`dist.tex:1200, 1205, 1214`, `arXiv:2401.08622v2`)**:
  On the 1-indexed $i$-th step ($1 \le i \le n$), $n - i + 1$ noodles and $2(n - i + 1)$ ends remain
  (leaving $2(n - i) + 1$ other ends), rather than $n - i$ noodles and $2(n - i) + 1$ ends; and the
  asymptotic normalization is $E(n) / (\frac{1}{2} \ln n) \to 1$, so $E(n) / \ln n \to 1/2 \neq 1$.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.spaghetti_bowl_expected_loops`.
- **Independent discrete quotient and product PMFs (`dist.tex:1228–1254`, `arXiv:2401.08622v2`)**:
  The formulas $p_{Y/X}(z) = \sum_x p_X(x) p_Y(xz)$ and $p_{XY}(z) = \sum_x p_X(x) p_Y(z/x)$ require
  $P(X = 0) = 0$; for independent $X', Y' \sim \mathrm{Ber}(1/2)$, $P'(Y'/X' = 1) = 1/4 \neq 1/2$
  and $P'(X'Y' = 0) = 3/4 \neq 1/2$.
  - Counterexamples and sharp repairs: `Papers.arxiv_2401_08622.derivedPMF_div_indep` and
    `Papers.arxiv_2401_08622.derivedPMF_mul_indep`.
- **Laplace normalizing constant and inverse-CDF branch sign (`dist.tex:1445, 1607, 1640–1652`, `arXiv:2401.08622v2`)**:
  The Laplace PDF is printed with an extraneous $\pi$ inside $\sqrt{2\pi\sigma^2}$, integrating to
  $(\sqrt{\pi})^{-1} \neq 1$ instead of using $\sqrt{2\sigma^2}$, and the inverse-CDF formula prints
  $\sqrt{\sigma^2 / 2} \ln(1 - 2u)$ on $[1/2, 1)$ (giving a negative logarithm argument and
  negative values for $u \in (1/2, 1)$) instead of $-\sqrt{\sigma^2 / 2} \ln(2(1 - u))$.
  - Counterexamples and sharp repairs: `Papers.arxiv_2401_08622.laplace_source_pdf_erratum`,
    `Papers.arxiv_2401_08622.laplace_sharp_properties`,
    `Papers.arxiv_2401_08622.laplace_inverse_cdf_erratum`, and
    `Papers.arxiv_2401_08622.laplace_quantile_sharp`.
- **Gamma shift recurrence (`dist.tex:1504`, `arXiv:2401.08622v2`)**:
  Printed as $\Gamma(\alpha + a) = \alpha \Gamma(\alpha)$ instead of $\Gamma(\alpha + 1) = \alpha \Gamma(\alpha)$
  (at $\alpha = 1, a = 2$, $\Gamma(3) = 2 \neq 1$).
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.gamma_shift_erratum`.
- **Chi-squared normalizing power (`dist.tex:1517–1523`, `arXiv:2401.08622v2`)**:
  The Chi-squared PDF prints $2^n$ instead of $2^{n/2}$ in the denominator, scaling the total
  integral by $2^{-n/2} \neq 1$ ($1/2 \neq 1$ at $n = 2$).
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.chiSquared_gamma_factor_erratum`
    and `Papers.arxiv_2401_08622.chiSquared_sharp_from_gamma`.
- **Jointly continuous PDFs, bivariate Gaussian conditioning, and continuous Bayes (`dist.tex:1758, 1789, 1793, 1815, 1824, 1829, 1887, 1911, 1913`, `arXiv:2401.08622v2`)**:
  - Bivariate Gaussian conditional PDF prefactor: `Papers.arxiv_2401_08622.bivariate_gaussian_cond_prefactor_erratum`.
  - Bivariate Gaussian conditional CDF ($1 - \Phi$ vs. $\Phi$): `Papers.arxiv_2401_08622.bivariate_gaussian_cond_cdf_erratum`.
  - Father–son height numerical slips: `Papers.arxiv_2401_08622.father_son_height_example_and_errata`.
  - Triangle joint density marginals ($4x^3$ and $4y(1 - y^2)$ vs. uniform): `Papers.arxiv_2401_08622.triangle_marginal_uniform_erratum`.
  - Spare-bulb marginal PDF prefactor: `Papers.arxiv_2401_08622.spare_bulb_marginal_erratum`.
  - Continuous Bayes denominator ($\int$ vs. $\sum$): `Papers.arxiv_2401_08622.continuous_bayes_sum_typo_erratum`.
- **Univariate derived-distribution CDF and copy-paste slips (`dist.tex:2003, 2039, 2045, 2082, 2097`, `arXiv:2401.08622v2`)**:
  - $|X|$ for $X \sim \mathrm{Unif}(-1, 1)$: `Papers.arxiv_2401_08622.abs_uniform_cdf_typo_erratum`.
  - $X^2$ for $X \sim \mathcal{N}(0, 1)$: `Papers.arxiv_2401_08622.gaussian_sq_cdf_erratum`.
  - $\exp(X) \sim \mathrm{LogNormal}(0, 1)$ copy-pasted CDF relation and $\chi^2_1$ plot reference:
    `Papers.arxiv_2401_08622.lognormal_copy_paste_erratum`.
- **Simplex triangle conditional PDF support and axis labels (`dist.tex:2329`, `CPDF-CEXP-01.png`, `arXiv:2401.08622v2`)**:
  Missing support indicator $y \in [0, 1 - x]$ and swapped axis labels in the conditional density display.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.simplexTriangle_condPDF_erratum`.

### 4. Large Sample Theory (`lsample.tex`)

- **Sample variance $X_i^2$ expansion, binomial symmetry, and variance-only Chernoff slips (`lsample.tex:40, 257, 283, 306, 310`, `arXiv:2401.08622v2`)**:
  - Printed $\frac{1}{n}\sum (X_i^2 - \bar{X})^2$ sample-variance formula (`lsample.tex:40`):
    counterexample `Papers.arxiv_2401_08622.sampleVariance_sq_formula_counterexample`.
  - Invalid $1/2$ symmetry prefactor for $\mathrm{Bin}(20, 0.2)$ (`lsample.tex:257`):
    counterexample `Papers.arxiv_2401_08622.coin_toss_symmetry_step_counterexample` and sharp
    Chebyshev bound `Papers.arxiv_2401_08622.coin_toss_chebyshev_bound`.
  - Variance-only Chernoff inequality for arbitrary and Bernoulli sample-mean random variables
    without sub-Gaussian hypotheses (`lsample.tex:283, 306, 310`): counterexamples
    `Papers.arxiv_2401_08622.chernoff_bernoulli_counterexample`,
    `Papers.arxiv_2401_08622.not_chernoff_arbitrary_rv`, and
    `Papers.arxiv_2401_08622.not_chernoff_bernoulli_sampleMean`; sharp sub-Gaussian and
    Hoeffding repairs `Papers.arxiv_2401_08622.chernoff_two_sided_of_hasSubgaussianMGF` and
    `Papers.arxiv_2401_08622.chernoff_bernoulli_sampleMean_hoeffding`.
- **Convergence in probability perturbation and Chebyshev slips (`lsample.tex:386`, `arXiv:2401.08622v2`)**:
  - Counterexamples: `Papers.arxiv_2401_08622.erratum_add_perturbation_abs_le_centered_false` and
    `Papers.arxiv_2401_08622.erratum_chebyshev_missing_sq_false`.
  - Sharp $\varepsilon / 2$ Chebyshev repair:
    `Papers.arxiv_2401_08622.add_perturbation_tendstoInMeasure`.
- **CLT omitted $\sqrt{n}$ normalization (`lsample.tex:426`, `arXiv:2401.08622v2`)**:
  $(\bar{X}_n - \mu) / \sigma$ converges to $0$ rather than $\mathcal{N}(0, 1)$; rescaling by $\sqrt{n}$
  gives the CLT.
  - Counterexample: `Papers.arxiv_2401_08622.erratum_sampleMean_unscaled_tendsto_zero`.
- **100-bag uniform sum arithmetic slip (`lsample.tex:555–556`, `arXiv:2401.08622v2`)**:
  $2750 - 2500 = 250$ (vs. printed $275$ with subtracted $3000$) in the 100-bag $\mathrm{Unif}([5, 50])$
  tail calculation, verified with counterexample equivalences and sharp bounds in
  `Papers.arxiv_2401_08622.hundred_bags_uniform_bounds`.

### 5. Statistical Methods (`statm.tex`)

- **Poisson likelihood sign slip (`statm.tex:96`, `arXiv:2401.08622v2`)**:
  Printed $e^{\theta}$ inside the 4-factor product (yielding $e^{4\theta}$) instead of $e^{-\theta}$
  (yielding $e^{-4\theta}$) in the $n = 4$ Poisson likelihood.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.poisson_likelihood_sign_erratum_refutation`.
- **Exponential MLE inversion (`statm.tex:211`, `arXiv:2401.08622v2`)**:
  For rate-parameterized $\mathrm{Exp}(\theta)$, the MLE is $\hat{\theta} = \bar{x}^{-1}$, not $\bar{x}$.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.exponential_mle_erratum_refutation`.
- **Uniform $(0, \theta)$ MLE boundary argument (`statm.tex:234`, `arXiv:2401.08622v2`)**:
  Setting $-n / \theta^{n+1} = 0$ has no positive solution; the likelihood is maximized at the boundary
  $\hat{\theta} = \max_i x_i$ by monotonicity on $[\max_i x_i, \infty)$.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.uniform_mle_deriv_erratum_refutation`.
- **Discrete MAP decimal-place arithmetic typos (`statm.tex:620–668`, `arXiv:2401.08622v2`)**:
  $(1/3) \cdot 0.7 \cdot 0.3^3 = 0.0063 \neq 0.00441$, $0.2 \cdot 0.8^3 = 0.1024 \neq 0.01024$ (making
  $0.2$ the true restricted MLE rather than $0.5$), $0.10 \cdot 0.2 \cdot 0.8^3 = 0.01024 \neq 0.001024$,
  and $0.89 \cdot 0.7 \cdot 0.3^3 = 0.016821 \neq 0.16821$ (with MAP remaining $0.7$), formalized in
  `Papers/arxiv_2401_08622/PointEstimation.lean`.
- **Exponential reciprocal sample mean lower bound (`statm.tex:757`, `arXiv:2401.08622v2`)**:
  For $X_i \sim \mathrm{Exp}(\theta)$, $E[1/\bar{X}] = \frac{n}{n - 1} \theta \ge \theta$, whereas
  the printed lower bound $\theta^{-1}$ fails for $\theta < 1$ (at $n = 2, \theta = 1/2$,
  $E[1/\bar{X}] = 1 < 2 = \theta^{-1}$).
  - Counterexample: `Papers.arxiv_2401_08622.exp_inv_sampleMean_erratum_counterexample`.
  - Sharp repair: `Papers.arxiv_2401_08622.integral_inv_sampleMean_expMeasure`.
- **Uniform $(0, \theta)$ estimator consistency notes (`statm.tex:835, 848`, `arXiv:2401.08622v2`)**:
  - For $X_i \sim \mathrm{Unif}(0, \theta)$, the method-of-moments estimator $2\bar{X}$ can exceed
    $\theta + \varepsilon$ with positive probability (`statm.tex:835`), unlike the sample maximum
    $\hat{\theta}_{\mathrm{MLE}} = \max_i X_i \le \theta$:
    counterexample `Papers.arxiv_2401_08622.uniform_mom_exceeds_theta_plus_eps_pos` and sharp
    tail formula `Papers.arxiv_2401_08622.uniform_sampleMax_tail_formula`.
  - As stated at `statm.tex:848`, the estimator $1 / \bar{X}^2$ is not consistent for $\theta$
    (it converges in probability to $4 / \theta^2$, which differs from $\theta$ whenever
    $\theta^3 \neq 4$): formalized in
    `Papers.arxiv_2401_08622.uniform_inv_sq_sampleMean_not_consistent`.
- **Confidence interval and hypothesis-testing numerical slips (`statm.tex:1057, 1078, 1102, 1172, 1197–1199, 1231–1232, 1424–1425`, `arXiv:2401.08622v2`)**:
  - Normal CI quantile level and complement notation (`statm.tex:1057, 1078, 1102, 1172`):
    counterexamples `Papers.arxiv_2401_08622.ci_quantile_level_typo_iff` and
    `Papers.arxiv_2401_08622.ci_complement_inequality_typo_counterexample`; sharp repair
    `Papers.arxiv_2401_08622.thm_ci_01_normal_pivot_iff`.
  - $n = 400$ Bernoulli $99\%$ CI factor-of-4 slip ($\varepsilon \ge 0.0644$ vs. $0.032$,
    `statm.tex:1197–1199`): counterexample
    `Papers.arxiv_2401_08622.erratum_bernoulli_400_worst_case_ci` and sharp repair
    `Papers.arxiv_2401_08622.bernoulli_400_worst_case_sharp_ci`.
  - Polling sample size omitted $\sqrt{1/4}$ ($n \ge 9604$ vs. $2401$, `statm.tex:1231–1232`):
    counterexample `Papers.arxiv_2401_08622.erratum_polling_sample_size_formula` and sharp repair
    `Papers.arxiv_2401_08622.polling_sample_size_sharp_iff`.
  - 2024 poll $z$-statistic denominator typo ($\sqrt{411 / 137^3}$ vs. $\sqrt{0.37^2}$,
    `statm.tex:1424–1425`): counterexample
    `Papers.arxiv_2401_08622.erratum_poll_2024_denominator_and_z` and sharp repair
    `Papers.arxiv_2401_08622.poll_2024_sample_and_null_stats`.

### 6. Statistical Modelling (`statmod.tex`)

- **Uniform-noise `[BT08]` conditional expectation support (`statmod.tex:132`, `arXiv:2401.08622v2`)**:
  Printed support $\theta \in [4, 6]$ integrates to $1/3 \neq 1$; the true support is $\theta \in [4, 10]$.
  - Counterexample and sharp repair: `Papers.arxiv_2401_08622.btUniformNoise_support_erratum`.
- **Simple linear regression $n = 18$ arithmetic and $t$-critical slips (`statmod.tex:335, 345, 421, 423`, `arXiv:2401.08622v2`)**:
  - Normal-equation RHS `8195` vs. `81195`: `Papers.arxiv_2401_08622.sulmExam_transpose_mulVec_erratum`.
  - Intercept `10.75` vs. `198480 / 18503`: `Papers.arxiv_2401_08622.sulmExam_intercept_erratum`.
  - Upper confidence bound $t$-critical value `2.210` vs. `2.120`: `Papers.arxiv_2401_08622.sulmExam_test_and_ci_erratum`.
- **Multivariate linear regression `[FM79]` dataset and degrees-of-freedom slips (`statmod.tex:540–633`, `arXiv:2401.08622v2`)**:
  - Gram matrix $(1, 1)$ entry `395` vs. `296` (`statmod.tex:596`):
    `Papers.arxiv_2401_08622.fm79_gramMatrix_entry_erratum`.
  - Copy-pasted univariate parameter summary `(10.73, 0.8726)^T` (`statmod.tex:566`):
    `Papers.arxiv_2401_08622.fm79_copy_paste_ols_erratum`.
  - Omitted $\sigma^2$ scale factor in `Cov(θ̂₁, θ̂₂) = -0.111` (`statmod.tex:622`):
    `Papers.arxiv_2401_08622.fm79_estimatorCov_and_negative_cov`.
  - Residual variance denominator $\mathrm{SSE} / (n - 2)$ vs. $\mathrm{SSE} / (n - d - 1)$
    (`statmod.tex:633`): `Papers.arxiv_2401_08622.smlm_sse_div_sub_two_biased_erratum`.
- **Embedded linear models, KRR, MMLM, and logistic regression slips (`statmod.tex:660–661, 694, 769–770, 916, 1016, 1025–1028, 1032`, `arXiv:2401.08622v2`)**:
  - Uncentered/untransformed $X$ in ELM covariance: `Papers.arxiv_2401_08622.popElm_untransformed_cov_erratum`.
  - Salary polynomial parameter copy-paste: `Papers.arxiv_2401_08622.salary_copy_paste_and_caption_erratum`.
  - KRR gradient grouping: `Papers.arxiv_2401_08622.krr_gradient_grouping_erratum`.
  - MMLM row-picture Kronecker dimension: `Papers.arxiv_2401_08622.mmlm_row_kronecker_dimension_erratum`.
  - Omitted square on RKHS norm $\|f\|_{\mathcal{H}}^2$: `Papers.arxiv_2401_08622.klr_missing_norm_sq_erratum`.
  - Missing factor of $2$ in KLR/IRLS gradient and Hessian: `Papers.arxiv_2401_08622.klr_grad_hess_factor_two_and_irls_erratum`.
