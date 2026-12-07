# Classification and Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ghurumuruhan Ganesan, *Classification and Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks* (`arXiv:2404.02262v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing
Ghurumuruhan Ganesan, *Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks* (`arXiv:2404.02262v1`, `main.tex`).

### 1. Boundedness / Moment Hypothesis on $h$ in Theorem 2.1 (`main.tex:101–107`)

- **Source statement (`arXiv:2404.02262v1`, `main.tex:101–107`)**: Theorem 2.1 states that if
  $h : \mathbb{R}^d \to \mathbb{R}$ is uniformly continuous and
  $\sup_x \lvert \frac{1}{n}\sum_{i=1}^n f_i(x) - f(x) \rvert \to 0$ where $f$ is a uniformly
  continuous probability density, then there exists a universally consistent regressor satisfying
  $\frac{1}{n}\sum_{i=1}^n \mathbb{E}(Y_i - Z_i)^2 \to \sigma_N^2$.
- **Proof discrepancy (`main.tex:111`, `141`, `176–179`)**: In `main.tex:141`, the proof uses
  boundedness of $h$ ("The function $h(.)$ and the noise $N_i$ are both bounded and therefore each
  $\lvert Y_i \rvert \le B$ for some constant $B > 0$"). When relaxing the temporary positive bounds
  $\eta_1 \le h(x) \le \eta_2$ in `main.tex:176–179`, the proof bounds
  $\mathbb{E}\lvert Y_{k\mathrm{NN}} - Y_{n+1}\rvert^2$ on $A_{\mathrm{good}}^c$ by
  $\int_{A_{\mathrm{good}}^c} f_{n+1}(x)\,dx$, which implicitly treats $\lvert Y_{k\mathrm{NN}} - h(x)\rvert^2$
  as uniformly bounded on $A_{\mathrm{good}}^c$. Without a boundedness (or uniform second-moment)
  assumption on $h$, a uniformly continuous function $h$ on $\mathbb{R}^d$ can grow linearly at
  infinity while $f$ has heavy tails so that $\int_{\mathbb{R}^d} h(x)^2 f(x)\,dx = \infty$.
- **Machine-checked counterexample (`RegressionCounterexamples.lean`)**:
  `Papers.arxiv_2404_02262.exists_unbounded_regression_infinite_mse`, its Cesàro-averaged variant
  `Papers.arxiv_2404_02262.exists_unbounded_regression_infinite_avg_mse`,
  `Papers.arxiv_2404_02262.exists_unbounded_regression_not_isConsistentRegressor`, and its
  specialization `Papers.arxiv_2404_02262.knnUniversalRegressor_unbounded_infinite_mse` construct
  on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) the uniformly continuous probability density
  $f(x) = \frac{1}{2}(1 + \lVert x \rVert)^{-2}$ (`cauchyLikeDensity`), stationary covariates
  $f_i = f$, noiseless observations $N_i = 0$ ($\sigma_N^2 = 0$), and the two $1$-Lipschitz
  (hence uniformly continuous) functions $h_\pm(x) = \pm \max(0, \lVert x \rVert - 1)$, which both
  vanish on the unit ball $\overline{B}_1(0)$. Because the training sample lies in
  $\overline{B}_1(0)^n$ with strictly positive probability under both $h_+$ and $h_-$ with
  identical joint law there, for **every** measurable universal regressor $g$ and **every** sample
  size $n$, at least one of $h_+$ or $h_-$ has infinite $\mathbb{R}_{\ge 0}^\infty$ expected
  squared prediction error (both stepwise and Cesàro-averaged over steps $1, \dots, n$), and
  consequently no `g : UniversalRegressor 1` satisfies `IsConsistentRegressor` across all uniformly
  continuous $h$:
  $$\int_{\mathbb{R}^1} \int_{(\mathbb{R}^1 \times \mathbb{R})^n}
    (h(x) - g_n(\mathrm{smp}, x))^2 \, d\mathbb{P}_n(\mathrm{smp}) \, f(x)\,dx = \infty.$$
- **Formalized statement (`RegressionTheorem.lean`)**: In
  `Papers.arxiv_2404_02262.tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto`,
  `Papers.arxiv_2404_02262.tendsto_regAvgMSE_knnUniversalRegressor`,
  `Papers.arxiv_2404_02262.isConsistentRegressor_knnUniversalRegressor`, and
  `Papers.arxiv_2404_02262.exists_universalRegressor_tendsto_regAvgMSE`, we include the explicit
  uniform amplitude bound `(hM : ∀ x, |h x| ≤ M)` used in `main.tex:141` and `178` (with $M$
  universally quantified inside `exists_universalRegressor_tendsto_regAvgMSE`, so the universal
  $k$-NN regressor itself does not depend on $M$).

### 2. Ball-Volume Normalization Factor in Eq. (2.3) (`main.tex:116–118`)

- **Source equation (`arXiv:2404.02262v1`, `main.tex:116–118`)**: Eq. (2.3) writes
  $$\sup_x \left\lvert \frac{\mathbb{E}N_X(x)}{n \pi_d r^d} - \int_{B_r(x)} f(y)\,dy \right\rvert \longrightarrow 0.$$
- **Discrepancy and counterexample (`RegressionCounterexamples.lean`)**: Because
  $\mathbb{E}N_X(x) = \sum_{i=1}^n \int_{B_r(x)} f_i(y)\,dy$, dividing the first term by
  $n \pi_d r^d$ compares the ball-averaged density against the unnormalized integral
  $\int_{B_r(x)} f(y)\,dy$. As the immediately following display (`main.tex:120`,
  $\sup_x \lvert \frac{1}{\pi_d r^d}\int_{B_r(x)} f(y)\,dy - f(x)\rvert \to 0$) makes clear, the
  second term in Eq. (2.3) is intended to carry the normalization $(\pi_d r^d)^{-1}$.
  `Papers.arxiv_2404_02262.eq_kat_tits_unnormalized_counterexample` proves that for
  $f_i = f = \mathrm{tentProbDensity}\ 1$ and $r_n \to 0^+$, the unnormalized expression in
  `main.tex:117` converges at $x = 0$ to $f(0) > 0$ rather than $0$.
- **Formalized statement (`RegressionBounds.lean`)**:
  `Papers.arxiv_2404_02262.tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral` includes
  the $(\pi_d r^d)^{-1}$ factor on $\int_{B_r(x)} f(y)\,dy$.

### 3. Formalization Notes (Non-Blocking Proof & Model Conventions)

- **Two-sided Chernoff prefactor in Section 2 (Eq. (2.5), `main.tex:127–131`)**: Eq. (3.11)
  (`main.tex:270–272`, citing Alon & Spencer Corollary A.1.14) carries the two-sided factor $2$ in
  $2\exp(-\frac{\gamma^2}{4}\theta_r)$, whereas `main.tex:127` and Eq. (2.5) omit the factor $2$. In
  `RegressionConcentration.lean`, we retain the exact factor $2$ in
  `measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`, establish the downstream exponential
  concentration bounds (`eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp`,
  `eventually_measureReal_knnTotalGoodEvent_ge`,
  `eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp`, and
  `eventually_regPointwiseMSE_knnUniversalRegressor_le_exp` corresponding to Eqs. (2.7),
  (2.8), (2.10), and (2.11)), and also provide the direct finite-sample $L^2$ consistency bound
  (`regPointwiseMSE_knnUniversalRegressor_le`).
- **Universal classifier infimum $U^*$ in Eq. (3.5) (`main.tex:219–222`)**:
  `universalClassErrorInf μ h` (`ClassificationModel.lean`) takes the infimum over all
  `ClassifierRule d` at fixed $(\mu, h)$, while distribution-independence of universal rules is
  captured via quantifier order in `exists_universal_classifier_limsup_le` and
  `exists_universallyConsistentClassifier` and over arbitrary universal classifier families $U$
  containing the margin classifiers in `universalClassErrorInf_eq_bayesClassError_of_subset`
  (`ClassificationTheorem.lean`).
- **Deterministic tie-breaking in Eq. (3.10) (`main.tex:258–266`)**:
  Section 3 defines classifiers as deterministic measurable maps (`main.tex:198`), whereas the
  proof of Lemma 3.1 (`main.tex:258–267`) introduces auxiliary coin flips $Z_n$ on the intermediate
  band $\lvert N_1 - N_0 \rvert \le 2\zeta^2 N_{\mathrm{tot}}$. Because on $\{x: h(x) \notin
  [\frac{1}{2}-\zeta, \frac{1}{2}) \cup (\frac{1}{2}, \frac{1}{2}+\zeta]\}$ either $h(x) >
  \frac{1}{2}+\zeta$, $h(x) < \frac{1}{2}-\zeta$, or $h(x) = \frac{1}{2}$ (where every prediction in
  $\{0, 1\}$ has conditional error $\frac{1}{2} = \min(h(x), 1-h(x))$), the deterministic threshold
  rule `marginBallClassifier` ($1$ if $N_1 - N_0 > \zeta N_{\mathrm{tot}}$, else $0$) is strictly a
  deterministic `ClassifierRule` and achieves the exact bound $\limsup_{n\to\infty} T_n \le L^* +
  b(\zeta)$ of Lemma 3.1 (`limsup_classAvgError_marginBallClassifier_le`).
- **Near-field regularization of the Section 4 path-loss example (`main.tex:432`)**: Section 4
  illustrates noiseless wireless transmission power estimation with $h(x) = x^{-\delta}$ ($\delta >
  2$), which has a singularity at $x = 0$ on $\mathbb{R}^d$. In `RegressionApplication.lean`
  (`wirelessPathLossProfile`), we formalize the standard near-field regularized path-loss profile
  $h(x) = (\lVert x \rVert^2 + r_0^2)^{-\delta/2}$ ($r_0 > 0$, $\delta > 2$), which is bounded and
  uniformly continuous on all of $\mathbb{R}^d$ and satisfies Theorem 2.1 verbatim.

## Source & Attribution

- **Title**: *Classification and Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks*
- **Author(s)**: Ghurumuruhan Ganesan (IISER Bhopal)
- **Copyright**: Copyright © 2024 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02262 (`arXiv:2404.02262v1`, submitted 2024-04-02; arXiv `cs.IT` / `math.IT` / `math.PR`, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_02262/`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2404.02262v1`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All compiled sections (Sections 1–4) of `arXiv:2404.02262v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2404_02262` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture hypotheses (see `## Formalization Notes` for the explicit boundedness hypothesis on $h$ in Theorem 2.1 and its machine-checked counterexample):

- **Section 2 (Regression of Inhomogeneous Data)**: Inhomogeneous nonparametric regression on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with time-varying covariate densities $f_j$ whose Cesàro means converge uniformly to a uniformly continuous probability density $f$ (Eq. (2.2)), bounded uniformly continuous regression function $h : \mathbb{R}^d \to \mathbb{R}$, and independent bounded zero-mean noise $N_j$ of variance $\sigma_N^2$. We formalize the tie-broken $k$-nearest neighbour ($k$-NN) universal regressor (Eq. (2.9)), all intermediate local-ball expectation, exponential concentration, and $L^2$ error bounds (Eqs. (2.3)–(2.8), (2.10), (2.11)), Theorem 2.1 (achieving Eq. (2.1)), and compiling counterexamples (`RegressionCounterexamples.lean`) documenting the necessity of boundedness/moment control on $h$ (both stepwise and Cesàro-averaged MSE) and the $(\pi_d r^d)^{-1}$ factor in Eq. (2.3).
- **Section 3 (Classification of Inhomogeneous Data)**: Inhomogeneous binary classification on $\mathbb{R}^d \times \{0, 1\}$ (`EuclideanSpace ℝ (Fin d) × Fin 2`) with i.i.d. covariates $X_i \sim \mu$ for an arbitrary Borel probability measure $\mu$ on $\mathbb{R}^d$ and time-varying conditional label probabilities $\mathbb{P}(Y_i = 1, X_i \in A) = \int_A h_i(x) \, \mu(dx)$ (Eq. (3.1)). We formalize the $k$-NN classifier rule (Eq. (3.2)), the Bayes classifier rule and Bayes error $L^*$ (Eq. (3.3)), and—using Mathlib's Besicovitch differentiation theory (`Besicovitch.vitaliFamily`, `VitaliFamily.ae_tendsto_average`, `Besicovitch.ae_tendsto_rnDeriv`), multiplicative Chernoff bounds (Eq. (3.11)), and the first Borel–Cantelli lemma—the almost-sure convergence $N_1 / N_{\mathrm{tot}} \to h(x)$ for $\mu$-almost every $x \in \mathbb{R}^d$ (Eqs. (3.12)–(3.15), (3.17)–(3.19)), the integral decomposition of step and Cesàro average classification errors (Eqs. (3.20)–(3.23)), Lemma 3.1, and Theorem 3.1, establishing $E^* = U^* = L^*$ under uniform Cesàro $L^1$ convergence (Eq. (3.6)) and universal consistency of the local majority classifier (Eq. (3.29)) under $\mu(\{x : h(x) = 1/2\}) = 0$ (Eq. (3.7)).
- **Section 4 (Applications and Future Directions)**: Wireless network transmission power estimation under regularized path-loss profiles $h(x) = (\lVert x \rVert^2 + r_0^2)^{-\delta / 2}$ ($\delta > 2$, $r_0 > 0$) and cognitive radio primary-user interference detection (both general $[0, 1]$-valued conditional probabilities and $\{0, 1\}$-valued interference indicators), together with explicit non-degenerate inhomogeneous witnesses on $\mathbb{R}^d$ (including noisy Rademacher regression and non-atomic interior-Bayes-error classification).

## Module Structure

| Source Section / Item | Lean Module | Key Declarations (in `namespace Papers.arxiv_2404_02262`) |
|:--- |:--- |:--- |
| Cesàro calculus, uniform Cesàro predicates & Scheffé's $L^1$ density theorem (Eq. (2.2), Eq. (3.6), Eq. (3.8), Eq. (3.27)) | `Papers/arxiv_2404_02262/Defs.lean` | `inhomCesaroMean`, `tendsto_inhomCesaroMean_mul_of_tendsto`, `HasUniformCesaroConvergence`, `HasUniformCesaroAbsConvergence`, `IsProbDensityOn`, `tendsto_integral_abs_inhomCesaroMean_sub_of_isProbDensityOn` |
| Multiplicative Chernoff bounds, Euclidean ball volumes, Besicovitch differentiation & admissible radii (Eq. (3.9), Eq. (3.11), Eq. (3.13)) | `Papers/arxiv_2404_02262/Concentration.lean` | `measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun`, `measureReal_sum_ge_two_mul_le_exp_neg_of_iIndepFun`, `unitBallVolume`, `ae_besicovitch_closedBall_differentiation`, `IsAdmissibleRadiusSeq`, `canonicalRadiusSeq` |
| Section 2 data model, bias-noise MSE decomposition & tie-broken $k$-NN regressor (Section 2, Eq. (2.1), Eq. (2.9)) | `Papers/arxiv_2404_02262/RegressionModel.lean` | `UniversalRegressor`, `IsBoundedZeroMeanNoise`, `regStepMSE`, `regAvgMSE`, `IsConsistentRegressor`, `regStepMSE_eq_integral_add_sigmaSq`, `knnIndexSet`, `knnUniversalRegressor`, `abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le` |
| Section 2 local-ball expectations, variances & Eqs. (2.3)–(2.4) | `Papers/arxiv_2404_02262/RegressionBounds.lean` | `knnTheoreticalRadius`, `regGoodSet`, `knnExpectedBallCount`, `knnExpectedBallObsSum`, `tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral`, `tendstoUniformlyOn_knnExpectedBallCount_div_sub_one` |
| Section 2 Chernoff bounds, Eqs. (2.5)–(2.11) & uniform $L^2$ error bounds | `Papers/arxiv_2404_02262/RegressionConcentration.lean` | `measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`, `tendstoUniformlyOn_knnExpectedBallObsSum_div_sub`, `eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp`, `knnTotalGoodEvent`, `eventually_measureReal_knnTotalGoodEvent_ge`, `eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp`, `eventually_regPointwiseMSE_knnUniversalRegressor_le_exp`, `regPointwiseMSE_knnUniversalRegressor_le`, `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet` |
| Section 2 Theorem 2.1 | `Papers/arxiv_2404_02262/RegressionTheorem.lean` | `canonicalKnnCount`, `tendsto_regAvgMSE_knnUniversalRegressor_of_tendsto`, `tendsto_regAvgMSE_knnUniversalRegressor`, `isConsistentRegressor_knnUniversalRegressor`, `exists_universalRegressor_tendsto_regAvgMSE` |
| Section 4 wireless path-loss regression & inhomogeneous witnesses | `Papers/arxiv_2404_02262/RegressionApplication.lean` | `wirelessPathLossProfile`, `tendsto_regAvgMSE_wirelessPathLossProfile`, `inhomTentDensitySeq`, `rademacherNoise`, `exists_inhomogeneous_wireless_regression_witness`, `exists_inhomogeneous_noisy_regression_witness` |
| Section 2 statement discrepancy counterexamples (`## Formalization Notes`) | `Papers/arxiv_2404_02262/RegressionCounterexamples.lean` | `cauchyLikeDensity`, `unboundedRegressionFn`, `exists_unbounded_regression_infinite_mse`, `exists_unbounded_regression_infinite_avg_mse`, `exists_unbounded_regression_not_isConsistentRegressor`, `knnUniversalRegressor_unbounded_infinite_mse`, `eq_kat_tits_unnormalized_counterexample` |
| Section 3 classification stream model, $k$-NN & Bayes rules, Bayes error & Step 2 error integrals (Eqs. (3.1)–(3.5), Eqs. (3.20)–(3.23)) | `Papers/arxiv_2404_02262/ClassificationModel.lean` | `inhomLabelJointMeasure`, `inhomDataStreamMeasure`, `ClassifierRule`, `knnDecision`, `knnClassifierRule`, `bayesClassifierRule`, `classStepError_bayesClassifierRule_eq_bayesClassError`, `classStepError`, `classAvgError`, `optimalClassErrorInf`, `universalClassErrorInf`, `bayesClassError`, `classAvgError_eq_integral_inhomCesaroMean` |
| Section 3 Step 1 local ball ratio convergence (Eqs. (3.12)–(3.15), Eqs. (3.17)–(3.19)) | `Papers/arxiv_2404_02262/ClassificationRatios.lean` | `ballTotalCount`, `ballLabelCount`, `IsBesicovitchRegularPoint`, `ae_tendsto_ballTotalCount_div`, `ae_ae_tendsto_ballLabelCount_one_div_ballTotalCount` |
| Section 3 Lemma 3.1 & Theorem 3.1 (Eq. (3.10), Eq. (3.29)) | `Papers/arxiv_2404_02262/ClassificationTheorem.lean` | `marginBallClassifier`, `limsup_classAvgError_marginBallClassifier_le`, `exists_universal_classifier_limsup_le`, `optimalClassErrorInf_eq_bayesClassError`, `universalClassErrorInf_eq_bayesClassError`, `universalInhomClassifier`, `isUniversallyConsistentClassifier_universalInhomClassifier`, `exists_universallyConsistentClassifier` |
| Section 4 cognitive radio interference classification & witnesses | `Papers/arxiv_2404_02262/ClassificationApplication.lean` | `cognitiveRadioInterference_optimal_and_universal_consistency`, `cognitiveRadioInterference_of_indicator`, `exists_inhomogeneous_cognitive_radio_witness`, `exists_inhomogeneous_nontrivial_bayes_classification_witness` |
