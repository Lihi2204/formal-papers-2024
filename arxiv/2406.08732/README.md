# Relative Belief Inferences from Decision Theory (`arXiv:2406.08732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Relative belief inferences from decision theory* by Michael Evans and Gun Ho Jang (`arXiv:2406.08732v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and formula discrepancies encountered while formalizing *Relative belief inferences from decision theory* by Michael Evans and Gun Ho Jang (`arXiv:2406.08732v1`). For each item, the codebase includes both a compiling counterexample on genuine probability models satisfying the paper's standing assumptions and a proof of the amended statement.

---

### 1. Pointwise vs. Global Truncation Threshold in Corollaries 3, 4, and 7

- **Source location**: `arXiv:2406.08732v1`, Section 3, Corollary 3 (p. 11, TeX lines 552–553), Corollary 4 (p. 11, TeX lines 558–561), Appendix proof of Theorem 2 and Corollary 3 (Eq. `(6b)`, p. 23, TeX lines 1118–1120), and Section 4, Corollary 7 (p. 17, TeX lines 836–838).
- **Note**: On a countable parameter space $\Psi(\Theta)$ with counting measure $\nu_\Psi$ and strictly positive prior $\pi_\Psi > 0$, the Appendix proof (TeX lines 1118–1120) shows that for each fixed observation $x$, a Bayes action at $x$ under the truncated loss $L_{RB,\eta}$ equals $\psi_{RB}(x)$ whenever $0 < \eta \le \pi_\Psi(\psi_{RB}(x))$. This establishes the pointwise convergence $\delta_\eta(x) \to \psi_{RB}(x)$ as $\eta \to 0^+$ for every $x \in \mathcal{X}$ in Theorem 2. However, Corollary 3 and Corollary 4 treat $\psi_{RB}$ as a single global Bayes rule for $L_{RB,\eta}$ for sufficiently small $\eta > 0$ and deduce admissibility of $\psi_{RB}$ under $L_{RB,\eta}$. When $\Psi(\Theta)$ is countably infinite and $\inf_{x \in \mathcal{X}} \pi_\Psi(\psi_{RB}(x)) = 0$, no single $\eta > 0$ satisfies $\eta \le \pi_\Psi(\psi_{RB}(x))$ across all $x \in \mathcal{X}$, and $\psi_{RB}$ can fail to be admissible under $L_{RB,\eta}$ for every $\eta > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_08732.exists_countable_not_isBayesEstimator_rbEstimator` (`DiscreteEstimation.lean`): constructs a countable probability model on $\mathbb{N}$ with strictly positive prior and sampling densities, unique relative belief estimator $\psi_{RB}(x)$ for every $x$, and $\inf_x \pi_\Psi(\psi_{RB}(x)) = 0$, for which $\psi_{RB}$ is not a Bayes estimator for $L_{RB,\eta}$ at any $\eta > 0$.
  - `Papers.arxiv_2406_08732.exists_countable_not_isAdmissibleEstimator_rbEstimator` (`AdmissibilityCounterexample.lean`): constructs a strictly positive model on $\mathbb{N}$ with $\pi_\Psi(n) = 2^{-(n+1)}$ where $\psi_{RB}(x) = x + 1$ is the unique relative belief estimator for every $x \in \mathbb{N}$, yet for every $\eta > 0$ the estimator $\delta(x) = x$ has strictly smaller risk than $\psi_{RB}$ at every parameter $n \in \mathbb{N}$ under $L_{RB,\eta}$.
- **Amended Lean theorems**:
  - Pointwise stabilization and Theorem 2 convergence: `bayesRule_rbTruncLoss_eq_of_le` and `tendsto_bayesRule_rbTruncLoss_eq_rbEstimator` (`DiscreteEstimation.lean`).
  - Global Bayes optimality and admissibility under a positive uniform lower bound $0 < \eta \le \inf_x \pi_\Psi(\psi_{RB}(x))$ (automatic when $\Psi(\Theta)$ is finite): `isBayesEstimator_rbTruncLoss_of_le`, `isAdmissibleEstimator_rbEstimator_of_finite`, and `isAdmissibleEstimator_rbEstimator_of_countable` (`DiscreteEstimation.lean`), together with `isBayesEstimator_rbTruncLoss_of_marginal_le` (`MarginalInference.lean`) and `isAdmissibleEstimator_discretizedRBEstimator_of_finite` and `isAdmissibleEstimator_discretizedRBEstimator_of_le` for Corollary 7 (`ContinuousEstimation.lean`).

---

### 2. Diagnostic Prevalence Threshold and Eq. (7) Inequality Direction in Example 1

- **Source location**: `arXiv:2406.08732v1`, Section 3, Example 1 (p. 13, TeX line 656, diagnostic prevalence cutoff) and Eq. (7) (p. 14, TeX lines 706–713).
- **Note**:
  1. On TeX line 656, for false-positive rate $\psi_0 = 0.05$ and sensitivity $\psi_1 = 0.80$, the text illustrates MAP degeneration to the non-diseased class by writing $\epsilon < 0.0625$. Because $\psi_0 / \psi_1 = 0.05 / 0.80 = 0.0625$, the MAP positive-test cutoff $\psi_0 / \psi_1 > \epsilon / (1 - \epsilon)$ is $\epsilon / (1 - \epsilon) < 1 / 16$, i.e., $\epsilon < 1 / 17 \approx 0.05882$.
  2. In Eq. (7) (TeX line 710), the Beta–Bernoulli relative belief predictive classifier $c_{RB}$ is printed with `< 1` instead of `> 1`. Because the left-hand side $\frac{f_1(x_{n+1})}{f_0(x_{n+1})} \frac{\beta(\alpha + n\bar{c})}{\alpha(\beta + n(1 - \bar{c}))}$ equals the ratio $RB(1 \mid \text{data}, x_{n+1}) / RB(0 \mid \text{data}, x_{n+1})$, maximizing the predictive relative belief ratio requires `> 1`, which also matches the prose on TeX lines 715–724 ($c_{RB} = c_{MAP}$ when $\alpha = \beta$, and $c_{MAP} \le c_{RB}$ when $\alpha \le \beta$).
- **Lean counterexamples**:
  - `Papers.arxiv_2406_08732.exists_diagBenchmark_boundary_pos_class` (`ClassificationExample.lean`): at $\psi_0 = 0.05$, $\psi_1 = 0.80$, and $\epsilon = 0.06 < 0.0625$, `diagMAPClassifier` classifies $x = 1$ to `true` and achieves error sum $0.25$ rather than $1$.
  - `Papers.arxiv_2406_08732.exists_printed_predclass_not_rb_and_ne_map` (`ClassificationExample.lean`): exhibits valid Beta–Bernoulli parameters with $\alpha = \beta = 1$ where `rbPredClassifierPrinted` fails to maximize the predictive relative belief ratio and disagrees with `mapPredClassifier`.
- **Amended Lean theorems**:
  - `Papers.arxiv_2406_08732.diagBenchmark_sharp` (`ClassificationExample.lean`, for $0 < \epsilon < 1 / 17$).
  - `Papers.arxiv_2406_08732.isUniqueRelativeBeliefEstimate_rbPredClassifierRepaired`, `rbPredClassifierRepaired_eq_map_of_eq`, `mapPredClassifier_le_rbPredClassifierRepaired_of_le`, and `betaBernoulliPredErrorRisk_rb_le_map` (`ClassificationExample.lean`).

---

### 3. Omitted Set-Complement Superscript in Eq. (8)

- **Source location**: `arXiv:2406.08732v1`, Section 4, Eq. (8) (p. 17, TeX lines 804–806) and Appendix proof of Theorem 6 (p. 24, TeX lines 1153–1156).
- **Note**: Section 4 (TeX line 802) introduces $L_{RB,\lambda,\eta}$ as "defined as in Theorem 2", and the Appendix proof (TeX lines 1153–1156) states that a Bayes rule maximizes $\pi_{\Psi,\lambda}(\delta(x) \mid x) / \max(\eta, \pi_{\Psi,\lambda}(\delta(x)))$. However, Eq. (8) prints $I_{\{\psi_\lambda(\psi)\}}(\psi_\lambda(\Psi(\theta)))$ in the numerator without the complement superscript ${}^c$ present in Eq. (6). Without the complement superscript, the posterior risk equals $\pi_{\Psi,\lambda}(\delta(x) \mid x) / \max(\eta, \pi_{\Psi,\lambda}(\delta(x)))$ itself rather than a constant minus that score, so Bayes actions minimize rather than maximize the truncated relative belief score.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_08732.exists_smooth_pos_no_bayesRule_printed_eq8` (`ContinuousEstimation.lean`): on $\mathbb{R}$ with smooth positive Gaussian densities and equal-width grid discretization satisfying all hypotheses of Theorem 6, the printed loss `discretizedRBTruncLossPrinted` admits no Bayes action at any $\lambda, \eta > 0$ because the score approaches $0$ at infinity without attaining $0$.
  - `Papers.arxiv_2406_08732.exists_printed_eq8_not_converging_to_rb` (`ContinuousEstimation.lean`): exhibits a continuous probability model satisfying Theorem 6's hypotheses for which `discretizedRBTruncLossPrinted` admits exact Bayes actions at every $\lambda, \eta > 0$, yet those Bayes actions stay bounded away from $\psi_{RB}(x)$ along every positive schedule $\eta(\lambda) \to 0^+$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2406_08732.discretizedRBTruncLoss`, `exists_bayesAction_discretizedRBTruncLoss`, `tendsto_bayesRule_discretizedRBTruncLoss`, `exists_uniform_schedule_tendsto_bayesRule`, and `tendsto_bayesRule_euclideanGridDiscretization` (`ContinuousEstimation.lean`), together with `exists_bayesAction_discretizedRBTruncLoss_of_map` and `tendsto_bayesRule_discretizedRBTruncLoss_of_map` (`MarginalInference.lean`).

---

### 4. Covariate-Norm Factor and Dispersion Comparison in Example 2

- **Source location**: `arXiv:2406.08732v1`, Section 4, Example 2 (p. 20, TeX lines 944–950).
- **Note**: Comparing the mean-response relative belief estimate $\psi_{RB}(y)$ at covariate vector $w \in \mathbb{R}^k \setminus \{0\}$ (Eq. (9)) with the predictive relative belief estimate $z_{RB}(y)$ at $w$ (Eq. (10)), TeX lines 945–950 write
  $$z_{RB}(y) = (\sigma_{\mathrm{prior}}^2(z) / \sigma_{\mathrm{post}}^2(\psi))\,w'\,\psi_{RB}(y) = (1 + \sigma^2 / \tau^2)\,\psi_{RB}(y)$$
  and state that "$\psi_{RB}(y)$ at $w$ is more dispersed than the $z_{RB}(y)$ estimate of the mean at $w$". Because $\sigma_{\mathrm{prior}}^2(z) = \sigma^2 + \tau^2 w^\top w$, $\sigma_\psi^2 = \tau^2 w^\top w$, and $\sigma_{\mathrm{prior}}^2(z) - \sigma_{\mathrm{post}}^2(z) = \sigma_\psi^2 - \sigma_{\psi,\mathrm{post}}^2$, the exact ratio of Eqs. (9) and (10) is
  $$z_{RB}(y) = \frac{\sigma_{\mathrm{prior}}^2(z)}{\sigma_\psi^2}\,\psi_{RB}(y) = \left(1 + \frac{\sigma^2}{\tau^2 w^\top w}\right)\psi_{RB}(y),$$
  which reduces to $(1 + \sigma^2 / \tau^2)\psi_{RB}(y)$ when $w^\top w = 1$ and strictly satisfies $|\psi_{RB}(y)| < |z_{RB}(y)|$ whenever $\psi_{RB}(y) \ne 0$, meaning that the predictive estimate $z_{RB}(y)$ is more dispersed than the mean-response estimate $\psi_{RB}(y)$.
- **Lean counterexample**:
  - `Papers.arxiv_2406_08732.exists_regPredRB_ne_printed_dispersion` (`RegressionExample.lean`): exhibits a full-column-rank Gaussian regression model with $w^\top w \ne 1$ and $\psi_{RB}(y) \ne 0$ for which $z_{RB}(y) \ne (1 + \sigma^2 / \tau^2)\psi_{RB}(y)$ and $|z_{RB}(y)| > |\psi_{RB}(y)|$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2406_08732.regPredRB_eq_varRatio_mul_regMeanRB`, `regPredRB_eq_one_add_div_mul_regMeanRB`, `regPredRB_of_dotProduct_eq_one`, and `abs_regMeanRB_lt_abs_regPredRB` (`RegressionExample.lean`).

---

### 5. Strict-Quantile Inequality and Bayes Factor Conditioning in Section 5

- **Source location**: `arXiv:2406.08732v1`, Section 5 opening paragraph (p. 20, TeX lines 961–964) and Section 5 optimality summary (p. 22, TeX lines 1072–1076).
- **Note**:
  1. On TeX lines 962–963, the threshold for the strict-inequality region $C_{\Psi,\gamma}(x) = \{\psi : RB_\Psi(\psi \mid x) > c_\gamma(x)\}$ is printed as $\inf\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c \mid x) \le 1 - \gamma\}$, whereas TeX lines 963–964 identify $c_\gamma(x)$ as the $(1 - \gamma)$-th posterior quantile of $RB_\Psi(\psi \mid x)$, namely $\inf\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c \mid x) \ge 1 - \gamma\}$. Because $RB_\Psi \ge 0$, every $c < 0$ satisfies $\Pi_\Psi(RB_\Psi \le c \mid x) = 0 \le 1 - \gamma$ when $\gamma < 1$, and even restricting $c \ge 0$ yields infimum $0$ on strictly positive models.
  2. On TeX lines 1072–1076, maximization of both $RB_\Psi(B \mid x)$ and the Bayes factor $\frac{\Pi_\Psi(B \mid x)\Pi_\Psi(B^c)}{\Pi_\Psi(B^c \mid x)\Pi_\Psi(B)}$ is stated over regions $B$ satisfying $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$ rather than equal prior size $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x))$ (as in Evans and Shakhatreh, 2008). Because $\Pi_\Psi(C_{\Psi,\gamma}(x)) \le \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$, maximization of $RB_\Psi(B \mid x)$ holds for all $B$ with $\Pi_\Psi(B) \ge \Pi_\Psi(C_{\Psi,\gamma}(x))$ and hence also under $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$, whereas Bayes factor maximization fails under $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$ and holds under $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x))$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_08732.not_bddBelow_printed_strictQuantileSet` and `exists_printed_strictQuantile_ne_plausibleRegion` (`CredibleRegions.lean`).
  - `Papers.arxiv_2406_08732.exists_printed_bayesFactor_gt_rbCredibleRegion` (`CredibleRegions.lean`): on `Fin 4` with uniform prior $\pi_\Psi \equiv 1/4$ and a strictly positive Bernoulli likelihood, $C_{\Psi,3/4}(x) = \{0\}$ has $\Pi_\Psi(C_{\Psi,3/4}(x) \mid x) = 3/4$, and $B = \{3\}^c$ satisfies $\Pi_\Psi(B) = 3/4 = \Pi_\Psi(C_{\Psi,3/4}(x) \mid x)$ with Bayes factor $95/3 > 9 = BF(C_{\Psi,3/4}(x))$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2406_08732.rbStrictThreshold`, `plausibleRegion_ae_eq_rbStrictCredibleRegion`, `plausibleRegion_eq_rbStrictCredibleRegion_of_strict`, and `rbStrength_eq_one_sub_measureReal_rbStrictCredibleRegion` (`RelativeBelief.lean`).
  - `Papers.arxiv_2406_08732.bayesFactor_le_rbCredibleRegion`, `setRelativeBeliefRatio_le_rbCredibleRegion`, `setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le`, and `setRelativeBeliefRatio_le_rbCredibleRegion_of_eq_posterior` (`CredibleRegions.lean`).

## Source & Attribution

- **Title**: *Relative belief inferences from decision theory*
- **Author(s)**: Michael Evans, Gun Ho Jang
- **Copyright**: Copyright © 2024 Michael Evans, Gun Ho Jang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08732 (`arXiv:2406.08732v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, theorems, corollaries, analytical examples, and appendix proofs of `arXiv:2406.08732v1` under standard Lean axioms, with paper-specific declarations placed inside `namespace Papers.arxiv_2406_08732` (the empirical Monte Carlo simulation numbers in Table 1 of Section 3, Example 1 are outside formal scope, while the underlying analytical predictive error risk dominance is proved in `betaBernoulliPredErrorRisk_rb_le_map`):

1. **Bayesian foundations, HPD/MAP, and decision theory (Sections 1, 2.1, 2.2)**: Measure-theoretic Bayesian density models, marginal parameter models along $\Psi : \Theta \to E$, HPD credible regions and volume minimization among $\gamma$-credible sets, non-invariance of MAP estimators under smooth bijective reparameterizations, posterior vs. prior risk minimization, and $\gamma$-lowest posterior loss credible regions.
2. **Relative belief inferences and invariance (Section 2.3 & Section 5 opening)**: Pointwise and set relative belief ratios, the Principle of Evidence, shrinking-neighborhood ratio convergence, relative belief point estimates, plausible regions, inclusive and strict-quantile relative belief credible regions, evidence strength, and exact reparameterization invariance/equivariance.
3. **Discrete estimation, admissibility, unbiasedness, and prediction (Section 3, Theorems 1, 2, 5, Corollaries 3, 4, & Example 1)**: Finite-space Bayes optimality of $\psi_{RB}$ under $L_{RB}$ and comparison with $L_{MAP}$; countable-space truncated loss $L_{RB,\eta}$, existence of Bayes actions, pointwise limiting-Bayes convergence, uniform-threshold Bayes optimality and admissibility, and Bayesian unbiasedness under general positive weights (both on marginal models and lifted along general parameter maps $\Psi : \Theta \to E$); three-level joint discrete predictive relative belief optimality; and analytical formalizations of known-prevalence diagnostic testing and unknown-prevalence Beta–Bernoulli predictive classification (including exact predictive error risk dominance corresponding to the empirical Monte Carlo comparison in Table 1).
4. **Regular discretizations, continuous estimation, and Gaussian regression (Section 4, Theorem 6, Corollary 7, & Example 2)**: Regular discretizations with canonical cubic-grid instantiations on $\mathbb{R}$ and $\mathbb{R}^k$; discretized truncated relative belief loss, limiting-Bayes convergence to $\psi_{RB}(x)$ (both pointwise, under data-independent schedules on locally finite grids, and lifted along $\Psi : \Theta \to E$), properties of the discretized relative belief estimator $\hat{\psi}_\lambda$, and the equal-volume cube limit for $\psi_{MAP}$; and full-rank Gaussian linear regression comparing OLS/RB with conjugate ridge/MAP estimation, marginal mean-response estimation, and response prediction.
5. **Credible regions, optimality, and continuous convergence (Section 5, Theorems 8–11)**: Exact agreement of lowest posterior loss regions with $C_{\Psi,\gamma}(x)$ on finite spaces (Theorem 8), set-theoretic `liminf`/`limsup` sandwich on countable spaces as $\eta \to 0^+$ (Theorem 9), symmetric-difference measure convergence of undiscretized relative belief credible regions (Theorem 10) and iterated `liminf`/`limsup` lowest-loss regions (Theorem 11) as $\lambda \to 0^+$, prior-size minimization, false-value coverage unbiasedness and optimality, set relative belief ratio and Bayes factor maximization, and a joint hypothesis verification on the conjugate Gaussian location model.

Several minor statement and typographical discrepancies identified during formalization are documented alongside compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Guide

| Module | Source Coverage (`arXiv:2406.08732v1`) | Key Contents |
|:--- |:--- |:--- |
| `Basic.lean` | Sections 1, 2.1, 2.2 (lines 62–301, Eqs. (1)–(2)) | Bayesian density models, HPD regions & MAP non-invariance, Bayes rules, lowest posterior loss regions |
| `RelativeBelief.lean` | Section 2.3, Section 5 opening (lines 302–444, 956–975, Eq. (3)) | Relative belief ratios, Principle of Evidence, $\psi_{RB}$, $Pl_\Psi$, $C_{\Psi,\gamma}$, $Str_\Psi$, reparameterization invariance |
| `DiscreteEstimation.lean` | Section 3, Appendix (lines 445–588, 1092–1151, Eqs. (5)–(6d)) | Theorems 1, 2, 5, Corollaries 3, 4 (repaired), existence of Bayes actions under $L_{RB,\eta}$ |
| `AdmissibilityCounterexample.lean` | Section 3 (lines 507, 520–527, 555–561) | Uniform-prior MAP/RB equivalence, binary testing equivalence, countable Corollary 4 counterexample |
| `ClassificationExample.lean` | Section 3, Example 1 (lines 607–767, Eq. (7)) | Diagnostic classification benchmark & Beta–Bernoulli predictive classification (excluding empirical Table 1 simulations) |
| `Discretization.lean` | Sections 4, 5, Appendix (lines 771–801, 1024–1035, 1172–1181, 1233–1265) | `RegularDiscretization`, `DiscretizedSpace`, `undiscretize`, cubic grids on $\mathbb{R}$ and $\mathbb{R}^k$ |
| `ContinuousEstimation.lean` | Section 4, Appendix (lines 802–864, 1153–1211, Eqs. (7a)–(8)) | Theorem 6, Corollary 7, equal-volume MAP limit, untruncated continuous risk divergence |
| `MarginalInference.lean` | Sections 1, 3, 4 (lines 73–82, 453–604, 802–822) | Full-parameter marginal risk reductions along $\Psi : \Theta \to E$ (Theorems 1, 2, 5, 6) & connected three-level discrete prediction |
| `RegressionExample.lean` | Section 4, Example 2 (lines 867–952, Eqs. (9)–(10)) | Full-rank Gaussian linear regression: OLS vs. ridge MAP, mean response $\psi_{RB}$, prediction $z_{RB}$ |
| `CredibleRegions.lean` | Section 5, Appendix (lines 956–1022, 1057–1080, 1213–1231) | Theorems 8, 9, Section 5 prior-size, false-coverage, set relative belief, and Bayes factor optimality |
| `CredibleConvergence.lean` | Section 5, Appendix (lines 1024–1056, 1233–1331) | Theorems 10, 11: symmetric-difference convergence of undiscretized credible and lowest-loss regions, Gaussian location joint witness |
