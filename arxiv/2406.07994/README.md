# Formalization of *Quantifying the Uncertainty of Uncertainty - Extending Greenwood's Formula to Variances* (`arXiv:2406.07994`)

## Formalization Notes

The notes below record mathematical statement discrepancies discovered while formalizing Jürgen Rodenkirchen and Annika Hoyer, *Quantifying the Uncertainty of Uncertainty - Extending Greenwood's Formula to Variances* (short title *An Extension of Greenwood's Formula to Variances*), `arXiv:2406.07994` (v1, submitted `2024-06-12`; source archive `KM_Var.tex`, 601 compiled lines up to `\end{document}`).

Each discrepancy below is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using explicit finite-sample and asymptotic counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_07994/ErrataCounterexamples.lean) and [`ErrataConfidenceAndFisher.lean`](Papers/arxiv_2406_07994/ErrataConfidenceAndFisher.lean), alongside amended definitions and theorems in [`Estimators.lean`](Papers/arxiv_2406_07994/Estimators.lean), [`HazardAndGreenwood.lean`](Papers/arxiv_2406_07994/HazardAndGreenwood.lean), [`MainResults.lean`](Papers/arxiv_2406_07994/MainResults.lean), and [`UncensoredAsymptotics.lean`](Papers/arxiv_2406_07994/UncensoredAsymptotics.lean).

---

### 1. Nonzero Covariance Between Distinct Greenwood Summands (Lemma 1(ii), Eq. (26), and Section 4.3 Unnumbered Display for $\Gamma_{\hat{B}}$)

- **Source reference (`KM_Var.tex`)**: Appendix 2, Lemma 1(ii) (Eq. (26), lines 527–533 and 563–597) states that for all $i \neq j$ with $n_i - d_i \neq 0$,
  $$\operatorname{cov}\!\left(\frac{d_i}{n_i (n_i - d_i)},\, \frac{d_j}{n_j (n_j - d_j)}\right) = 0,$$
  and Section 4.3 (unnumbered display for $\Gamma_{\hat{B}}$, line 245) accordingly drops the cross-covariance term $\Gamma_{\hat{B}} = 0$. (Typographically, that unnumbered display in Section 4.3 also leaves $i$ unbound while summing only over $j$, and Eq. (30) at line 590 prints $n_j$ in the denominator of the $(i, i)$ diagonal entry.)
- **Note**: For distinct event times $t_i < t_j$, the number at risk $n_j$ at time $t_j$ depends on the survival and censoring history at and before $t_i$ (specifically $n_j = n_i - d_i - c_i$, where $c_i$ is the number censored on $[t_i, t_j)$). The proof in Appendix 2 introduces $m_j = n_j(n_j - d_j)$ and treats $\hat{\mu}_j = d_j / m_j$ as independent binomial hazard rates of a fictitious sample, which overlooks both the random dependence between $(d_i, n_i)$ and $(d_j, n_j)$ in finite samples and their joint multivariate normal correlation at scale $N \cdot D_j = d_j / (N \cdot (n_j/N)(n_j/N - d_j/N))$.
- **Lean counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_cov2_finite_tsiatis`: On $N = 2$ i.i.d. censored draws from `tsiatisIndepLaw` over `twoGrid = ![1, 2]` conditioned via `ProbabilityTheory.cond` on the positive-probability ($32 / 81$) event $S = \{0 < n_0 - d_0 \land 0 < n_1 - d_1\}$ (so $0 < n_j$ and $n_j - d_j \neq 0$ hold on every atom in the support, with zero totalized divisions), the exact conditional finite-sample covariance is $\operatorname{cov}[D_0, D_1; P_0[\cdot \mid S]] = -3 / 128 \neq 0$.
  - `erratum_cov2_finite_uncensored`: On $N = 2$ i.i.d. uniform uncensored draws on $\{1, 2, 3\}$ conditioned via `ProbabilityTheory.cond` on the positive-probability ($5 / 9$) event $S = \{0 < n_0 - d_0 \land 0 < n_1 - d_1\}$, the exact conditional finite-sample covariance is $\operatorname{cov}[D_0, D_1; P_0[\cdot \mid S]] = -1 / 25 \neq 0$.
  - `erratum_cov2_asymptotic`: For the scaled vector $D^{(N)}_j = N \cdot \frac{d_j}{n_j(n_j - d_j)}$ (`greenwoodSummandVec`), $\sqrt{N}(D^{(N)} - D_{\mathrm{true}}) \xrightarrow{\mathcal{D}} \mathcal{N}(0, \Sigma_D)$ (`greenwoodSummandCovMatrix`), where on `tsiatisIndepLaw` the $(0, 1)$ off-diagonal asymptotic covariance equals $(\Sigma_D)_{0,1} = 27 / 16 \neq 0$.

---

### 2. Omitted Covariance and Random At-Risk Variability in $\hat{R}(t)$ (Theorem 2, Eq. (5), Section 4.2 $\Gamma_{\hat{A}}$, and Eq. (16))

- **Source reference (`KM_Var.tex`)**: Section 3, Theorem 2 (Eq. (5), lines 115–122) proposes the variance estimator
  $$\hat{R}(t) = \hat{S}(t)^4 \left\{ 4\left(\sum_{j : t_j \le t} \frac{d_j}{n_j(n_j - d_j)}\right)^3 + \sum_{j : t_j \le t} \frac{d_j}{n_j(n_j - d_j)^3} \right\},$$
  derived in Sections 4.1–4.5 by:
  1. Setting $\Gamma_{\hat{A}} = 2\operatorname{cov}(2\log \hat{S}(t), \log \hat{W}(t)) = 0$ asymptotically in Section 4.2 (lines 179–192), treating $A.\operatorname{Var}(\log \hat{S}(t))$ inside the covariance as a constant while treating it as the random estimator $\hat{W}(t)$ elsewhere;
  2. Setting $\Gamma_{\hat{B}} = 0$ in Section 4.3 (unnumbered display for $\Gamma_{\hat{B}}$);
  3. Treating random at-risk counts $n_j$ as deterministic constants when applying the delta method to $\hat{D}_j = \hat{\lambda}_j / (n_j(1 - \hat{\lambda}_j))$ in Section 4.4 (Eq. (16), lines 271–287), giving $\hat{C}_j(t) = \frac{d_j}{n_j(n_j - d_j)^3}$. (Section 4.1 also treats $\hat{G}(t)$ and $\hat{W}(t)$ as i.i.d. sample means for CLT scaling, whereas $\hat{G}(t) = O_p(N^{-1})$ has $\sqrt{N}(N \hat{G}(t) - \sigma_S^2) \xrightarrow{\mathcal{D}} \mathcal{N}(0, v)$ so $\operatorname{Var}(\hat{G}(t))$ scales as $N^{-3}$.)
- **Note**: In the discrete survival model, $\hat{G}(t) = N^{-1} \sigma_S^2(\hat{y}, \hat{\pi})$ where $\sigma_S^2(y, \pi) = S(y, \pi)^2 W(y, \pi)$ (`trueGreenwoodScale`). By the multivariate delta method applied to the $2k$-dimensional empirical count vector $(\hat{y}, \hat{\pi})$,
  $$N\sqrt{N}\left(\hat{G}(t) - \frac{\sigma_S^2(y, \pi)}{N}\right) \xrightarrow{\mathcal{D}} \mathcal{N}\!\left(0,\, (\nabla \sigma_S^2)^\top \Sigma (\nabla \sigma_S^2)\right)$$
  with exact asymptotic variance `trueGreenwoodAsympVar y π`, whereas $N^3 \cdot \texttt{paperGreenwoodVarEst}$ converges in probability to `paperGreenwoodVarLimit y π`, which disagrees generically under both right censoring and complete observation. Moreover, neither $\Gamma_{\hat{A}}$ vanishes asymptotically nor does $\pi_j / (y_j(y_j - \pi_j)^3)$ equal the asymptotic variance $(\Sigma_D)_{jj}$ of $\sqrt{N}(N D_j - D_{j,\mathrm{true}})$.
- **Lean counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_hatR_tsiatis`: On `tsiatisIndepLaw` over `twoGrid = ![1, 2]`, $N^3 \cdot \texttt{paperGreenwoodVarEst} \to 1039 / 648$ in probability, whereas `trueGreenwoodAsympVar y π = 485 / 5184` ($1039 / 648 \neq 485 / 5184$).
  - `erratum_hatR_uncensored_half`: Under complete observation on $\{1, 2\}$ at horizon $x = 1$ (where $S = 1/2$), the true leading $N^{-3}$ asymptotic variance $S(1-S)(1-2S)^2$ vanishes (`0`), while $N^3 \cdot \texttt{paperGreenwoodVarEst} \to 1 / 2 \neq 0$ in probability.
  - `erratum_hatR_uncensored_finite`: In a finite uncensored sample of $N = 2$ subjects at `t = ![1, 2]`, `x = 1`, `trueGreenwoodVarEst t δ 1 = 0` while `paperGreenwoodVarEst t δ 1 = 1 / 16 ≠ 0`.
  - `erratum_hatCj_variance`: On `tsiatisIndepLaw` at grid index $j = 1$, the source formula $\pi_1 / (y_1 (y_1 - \pi_1)^3)$ evaluates to $729 / 16$, whereas the exact asymptotic variance `greenwoodSummandCovMatrix y π 1 1` is $3321 / 64 \neq 729 / 16$.
  - `erratum_gammaA_nonzero`: On `tsiatisIndepLaw`, the exact multivariate-delta asymptotic covariance `gammaAAsymp y π` corresponding to $\Gamma_{\hat{A}}$ equals $-192 / 11 \neq 0$.
- **Amended formalization (`Estimators.lean`, `MainResults.lean`, `UncensoredAsymptotics.lean`)**:
  - `trueGreenwoodAsympVar`, `greenwoodScaleGrad`, `hasFDerivAt_greenwoodScaleOfVec`, `tendstoInDistribution_mul_greenwoodVar`, and `tendstoInDistribution_greenwoodVar` establish the exact multivariate-delta limit for `greenwoodVar`.
  - `trueGreenwoodVarEst` (influence-function plug-in estimator), `trueGreenwoodVarEst_mul_cube_eq_grid`, and `tendsto_prob_mul_cube_trueGreenwoodVarEst` establish exact finite-sample equality with `trueGreenwoodAsympVar yHat piHat` and consistency toward `trueGreenwoodAsympVar y π`.
  - `trueGreenwoodVarEst_true_eq`, `trueGreenwoodAsympVar_uncensored_eq`, and `tendstoInDistribution_greenwoodVar_uncensored` verify that under complete observation both the estimator and its asymptotic limit reduce to $S(1 - S)(1 - 2S)^2$ (matching the exact variance scale of the binomial variance estimator $\hat{S}(1-\hat{S})/N$).

---

### 3. One-Sided Normal Quantile in Symmetric Two-Sided Wald Confidence Intervals (Corollary 1, Eq. (6))

- **Source reference (`KM_Var.tex`)**: Section 3, Corollary 1 (Eq. (6), lines 124–130) writes the pointwise $(1 - \alpha)$ Wald confidence interval as
  $$CI_{1-\alpha}(t) = \hat{G}(t) \pm \Phi^{-1}(1 - \alpha)\,\hat{R}^{1/2}(t)$$
  (where the prose at line 130 describes $\Phi$ as the quantile function and line 132 trails off mid-sentence `"and equation"`).
- **Note**: For a symmetric two-sided confidence interval of level $1 - \alpha$ around an asymptotically normal estimator, the critical value must be the two-sided quantile $\Phi^{-1}(1 - \alpha / 2)$ (together with a consistent standard error), not the one-sided quantile $\Phi^{-1}(1 - \alpha)$. Using $\Phi^{-1}(1 - \alpha)$ in $\hat{\theta} \pm \Phi^{-1}(1 - \alpha)\,\hat{\mathrm{se}}$ yields asymptotic coverage $\mathbf{1}_{\alpha < 1/2}(1 - 2\alpha) \neq 1 - \alpha$ for every $\alpha \in (0, 1)$, and even collapses to $0$ when $\alpha \ge 1/2$. Combining the one-sided quantile with the overestimating variance formula Eq. (5) also distorts coverage at standard levels such as $\alpha = 0.05$.
- **Lean counterexamples (`ErrataConfidenceAndFisher.lean`)**:
  - `erratum_oneSidedQuantile_coverage`: General refutation showing that whenever a Studentized estimator converges in distribution to `gaussianReal 0 1` and `seSq ≤ 0` vanishes in probability, symmetric Wald intervals with `q₁ = Φ⁻¹(1 - α)` have asymptotic coverage `if α < 1 / 2 then 1 - 2 * α else 0`, which is strictly different from `1 - α` for every `α ∈ (0, 1)`.
  - `erratum_paperWaldCI_tsiatis_three_quarters`: On `tsiatisIndepLaw` at $\alpha = 3/4$, `paperWaldCI` is empty whenever `0 < paperGreenwoodVarEst` because $\Phi^{-1}(1/4) < 0$, so its asymptotic coverage converges to $0 \neq 1/4$.
  - `erratum_paperWaldCI_tsiatis_level05`: On `tsiatisIndepLaw` at $\alpha = 1/20$ (nominal 95%), `paperWaldCI` has exact asymptotic coverage `2 * cdf (gaussianReal 0 1) (q1 * √(8312 / 485)) - 1 > 19 / 20` (`≠ 19 / 20`, where `q1 = Φ⁻¹(19 / 20)`).
  - `erratum_oneSidedRepairedCI_tsiatis`: On `tsiatisIndepLaw` at $\alpha = 1/4$, replacing $\hat{R}$ by the consistent estimator `trueGreenwoodVarEst` while retaining the one-sided quantile $\Phi^{-1}(1 - 1/4)$ gives asymptotic coverage $1 / 2 \neq 3 / 4$.
- **Amended formalization (`Estimators.lean`, `MainResults.lean`)**:
  - `waldConfidenceInterval` and `repairedGreenwoodWaldCI` use `Φ⁻¹(1 - α / 2)` and `√(trueGreenwoodVarEst)`.
  - `tendstoInDistribution_studentized_greenwoodVar`, `tendsto_prob_mem_repairedGreenwoodWaldCI`, and `tendsto_measure_mem_repairedGreenwoodWaldCI` prove exact asymptotic $(1 - \alpha)$ coverage for every $\alpha \in (0, 1)$ whenever $0 < \texttt{trueGreenwoodAsympVar y π}$.

---

### 4. Sign Discrepancy in the Observed Fisher Information Matrix (Proof of Corollary 2(ii), Eq. (23))

- **Source reference (`KM_Var.tex`)**: Appendix 2, proof of Corollary 2(ii), Eqs. (22)–(24) (lines 477–507) defines $I(\hat{\lambda}) = (-\partial^2 l / (\partial \lambda_i \partial \lambda_j)|_{\lambda = \hat{\lambda}})$ (Eq. (22)) and states
  $$I(\hat{\lambda})_{ii} = -\frac{n_i}{\hat{\lambda}_i(1 - \hat{\lambda}_i)} \qquad (\text{Eq. (23)}),$$
  followed by $I^{-1}(\hat{\lambda})_{ii} = \frac{\hat{\lambda}_i(1 - \hat{\lambda}_i)}{n_i}$ (Eq. (24)). (Line 496 also prints the typo `$I(\hat{\lambda}^{-1})$` for `$I^{-1}(\hat{\lambda})$`.)
- **Note**: For the binomial log-likelihood $l(\lambda) = \sum_j [d_j \log \lambda_j + (n_j - d_j)\log(1 - \lambda_j)]$, the first partial derivative is $\partial l / \partial \lambda_i = d_i / \lambda_i - (n_i - d_i) / (1 - \lambda_i)$ and the second derivative is $\partial^2 l / \partial \lambda_i^2 = -d_i / \lambda_i^2 - (n_i - d_i) / (1 - \lambda_i)^2 < 0$. Negating the Hessian gives a positive-definite observed information matrix with diagonal entries $+n_i / (\hat{\lambda}_i(1 - \hat{\lambda}_i))$ at $\hat{\lambda}_i = d_i / n_i$. The minus sign printed in Eq. (23) produces `-1` instead of the identity matrix when multiplied by `fisherVarCovMatrix` (Eq. (24)).
- **Lean counterexamples (`ErrataConfidenceAndFisher.lean`)**:
  - `erratum_EFisher2_mul_eq_neg_one`: Proves `paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat = -1`.
  - `erratum_EFisher2_ne_inv`: Concrete `k = 1` witness (`n = ![2]`, `lamHat = ![1/2]`) showing `(paperObservedFisherMatrix) 0 0 = -8`, `(fisherVarCovMatrix) 0 0 = 1 / 8`, and `paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat ≠ 1`.
- **Amended formalization (`HazardAndGreenwood.lean`)**:
  - `observedFisherMatrix` defines the positive diagonal matrix `+n_i / (λHat_i * (1 - λHat_i))`.
  - `neg_deriv_binomialScore_eq_observedFisherMatrix`, `observedFisherMatrix_mul_fisherVarCovMatrix`, and `fisherVarCovMatrix_mul_observedFisherMatrix` prove exact equality with `-∂²l / ∂λ²` at $\hat{\lambda}_i = d_i / n_i$ and exact two-sided inverse identity with `fisherVarCovMatrix`.

## Source & Attribution

- **Title**: *Quantifying the Uncertainty of Uncertainty - Extending Greenwood's Formula to Variances* (short title: *An Extension of Greenwood's Formula to Variances*)
- **Author(s)**: Jürgen Rodenkirchen, Annika Hoyer
- **Copyright**: Copyright © 2024 Jürgen Rodenkirchen, Annika Hoyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07994 (`arXiv:2406.07994`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

### Source Version & Provenance Record

- **Full Title**: *Quantifying the Uncertainty of Uncertainty - Extending Greenwood's Formula to Variances* (short title: *An Extension of Greenwood's Formula to Variances*)
- **Submission / Version Record**: Version `v1`, submitted `2024-06-12` (source archive `KM_Var.tex`).
- **Compiled TeX Extent**: `601` compiled lines up to `\end{document}` in `KM_Var.tex` (followed by a single trailing `\typeout` comment line 602). Zero external figure images accompany the TeX source.

## Scope

- **Standard Lean Axioms Only**: Every definition, theorem, lemma, corollary, and counterexample in `Papers/arxiv_2406_07994/` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.
- **Complete Compiled Mathematical Coverage**: All formalizable mathematical definitions, lemmas, theorems, and corollaries in Sections 2–4 and Appendices 1–2 of `KM_Var.tex` are formalized inside `namespace Papers.arxiv_2406_07994`.
- **Empirical Demonstration Section**: Section 5 (Application, Table 1 and Figures 2–6) presents an empirical numerical illustration on the 9,344-patient LEADER trial placebo dataset and contains no mathematical definitions, theorems, or proofs.
- **Discrete Finite-Grid Survival Setting & Statement Discrepancies**: All asymptotic survival results (Corollary 2, Lemma 1(i), Theorem 1, repaired Theorem 2, repaired Corollary 1 / Eq. (6)) are proved rigorously in the discrete finite-grid right-censored i.i.d. survival model (ordered grid `t : Fin k → ℝ` supporting all uncensored event times up to horizon `x`, with positive residual at-risk probability `0 < atRiskProb t Z₀ P j - eventProb t Z₀ Δ₀ P j`, linked to `ProbabilityTheory.survivalFun` under independent censoring via `trueSurvival_censoredObs_eq_survivalFun`), and shown jointly satisfiable on a nondegenerate independent censoring model in `exists_main_theorems_witness`. Four statement discrepancy families in the source preprint are shown not to hold as stated via counterexample and replaced by amended formulas (`trueGreenwoodVarEst`, `trueGreenwoodAsympVar`, `repairedGreenwoodWaldCI`, `observedFisherMatrix`); see `## Formalization Notes` for details.

## Architecture & Module Structure

All paper-specific code resides under [`Papers/arxiv_2406_07994.lean`](Papers/arxiv_2406_07994/) and the seven modules in `Papers/arxiv_2406_07994/`, built directly on canonical upstream survival, CLT, Gaussian, quantile, and convergence-in-distribution carriers (`ProbabilityTheory.atRiskCount`, `ProbabilityTheory.eventCountAt`, `ProbabilityTheory.kaplanMeier`, `ProbabilityTheory.greenwoodVar`, `ProbabilityTheory.tsiatisIndepLaw`, `TauCeti.MeasureTheory.Function.TendstoInDistribution`, `TauCeti.Probability.Quantile`, `PaperLib.Probability.CentralLimitTheorem.{MultivariateDelta,PolyaSlutsky,RandomWeightLyapunov}`):

| Module | Mathematical Role |
|:--- |:--- |
| [`Estimators.lean`](Papers/arxiv_2406_07994/Estimators.lean) | Empirical hazards, Greenwood sums, candidate `paperGreenwoodVarEst`, repaired influence-function estimator `trueGreenwoodVarEst` (+ uncensored reduction), Wald CIs (`paperWaldCI`, `repairedGreenwoodWaldCI`). |
| [`AsymptoticFoundations.lean`](Papers/arxiv_2406_07994/AsymptoticFoundations.lean) | Appendix 1 CLT (Theorem 3) & delta method (Theorem 4), discrete right-censored survival model, `survCovMatrix`, multivariate CLT, consistency laws, independent-censoring marginal bridge. |
| [`HazardAndGreenwood.lean`](Papers/arxiv_2406_07994/HazardAndGreenwood.lean) | Appendix 2 binomial likelihood/score/observed Fisher info (Eqs. (20)–(24)), hazard CLT & independence (Corollary 2), log-survival variance (Lemma 1(i), Eq. (25)), Greenwood's formula (Theorem 1, Eq. (3)), KM Wald CI coverage. |
| [`MainResults.lean`](Papers/arxiv_2406_07994/MainResults.lean) | Amended Theorem 2 (Eq. (5)), finite-sample plug-in covariance identity & consistency of `N^3 * trueGreenwoodVarEst`, Studentized CLT, repaired `(1 - α)` Wald coverage (Corollary 1, Eq. (6)), and non-vacuity witness `exists_main_theorems_witness`. |
| [`UncensoredAsymptotics.lean`](Papers/arxiv_2406_07994/UncensoredAsymptotics.lean) | Complete-observation specialization reducing `trueGreenwoodAsympVar y π` to `S * (1 - S) * (1 - 2 * S)^2` and proving uncensored asymptotic normality and plug-in consistency. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2406_07994/ErrataCounterexamples.lean) | Exact finite-sample and asymptotic counterexamples to Lemma 1(ii) (Eq. (26)), Section 4.3 ($\Gamma_{\hat{B}} = 0$, unnumbered display), Theorem 2 (Eq. (5)), Section 4.2 ($\Gamma_{\hat{A}} = 0$), and Eq. (16). |
| [`ErrataConfidenceAndFisher.lean`](Papers/arxiv_2406_07994/ErrataConfidenceAndFisher.lean) | Exact asymptotic coverage counterexamples to the one-sided quantile in Corollary 1 (Eq. (6)) and matrix counterexamples to the sign in Eq. (23). |

## Source-to-Lean Correspondence

| Source Location (`KM_Var.tex`) | Lean Declaration(s) (`Papers.arxiv_2406_07994`) | Notes |
|:--- |:--- |:--- |
| §2 Definition 1 (Eqs. (1)–(2)) | `ProbabilityTheory.kaplanMeier`, `hazardEst`, `kaplanMeier_eq_grid_prod` | Uses canonical PaperLib Kaplan–Meier carrier; discrete-grid product identity proven in `Estimators.lean`. |
| §2 Theorem 1 (Eq. (3)) | `ProbabilityTheory.greenwoodVar`, `greenwoodInnerSum`, `greenwoodVar_eq_kaplanMeier_sq_mul`, `tendstoInDistribution_kaplanMeier`, `tendsto_prob_mul_greenwoodVar`, `tendstoInDistribution_studentized_kaplanMeier`, `tendsto_prob_mem_kaplanMeierWaldCI` | Establishes `√N(Ŝ - S) → N(0, σ_S²)`, consistency of `N · greenwoodVar` to `σ_S²`, Studentized limit, and Wald CI coverage. |
| §3 Theorem 2 (Eqs. (4)–(5)) & §§4.1–4.5 | Candidate: `paperGreenwoodVarEst`, `paperGreenwoodVarLimit`; Repaired: `trueGreenwoodAsympVar`, `trueGreenwoodVarEst`, `tendstoInDistribution_greenwoodVar`, `tendsto_prob_mul_cube_trueGreenwoodVarEst`, `trueGreenwoodAsympVar_uncensored_eq`, `tendstoInDistribution_greenwoodVar_uncensored` | Source formula Eq. (5) omits cross-covariances and at-risk count variability (refuted in `ErrataCounterexamples.lean`); `MainResults.lean` proves the exact multivariate-delta limit and consistent influence-function estimator. |
| §3 Corollary 1 (Eq. (6)) | Candidate: `paperWaldCI`; Repaired: `waldConfidenceInterval`, `repairedGreenwoodWaldCI`, `tendstoInDistribution_studentized_greenwoodVar`, `tendsto_prob_mem_repairedGreenwoodWaldCI`, `tendsto_measure_mem_repairedGreenwoodWaldCI` | Source uses one-sided quantile `Φ⁻¹(1 - α)` and `\hat{R}` (refuted in `ErrataConfidenceAndFisher.lean`); repaired interval uses two-sided `Φ⁻¹(1 - α / 2)` and `√trueGreenwoodVarEst`. |
| §3 Non-vacuity | `exists_main_theorems_witness` | Verifies joint satisfiability of all hypotheses of amended Theorem 2 and Corollary 1 on `tsiatisIndepLaw` (`S = 1/3`, `trueGreenwoodScale = 11/36`, `trueGreenwoodAsympVar = 485/5184`). |
| §5 Application (Table 1, Figs. 2–6) | Empirical clinical dataset demonstration | Numerical illustration on the LEADER placebo group (9,344 patients); contains no formal mathematical definitions or theorems. |
| Appendix 1 Theorem 3 | `central_limit_theorem`, `central_limit_theorem_cdf` | Standardized i.i.d. CLT in distribution and pointwise CDF form. |
| Appendix 1 Theorem 4 | `delta_method`, `delta_method_sqrt` | Proved without requiring `f'(μ) ≠ 0` (`gaussianReal 0 0` is the Dirac mass at `0`). |
| Appendix 2 Corollary 2 (Eqs. (20)–(24)) | `binomialLik`, `binomialLogLik`, `binomialScore`, `observedFisherMatrix`, `paperObservedFisherMatrix`, `fisherVarCovMatrix`, `tendstoInDistribution_hazardEst`, `iIndepFun_hazardLim_coord`, `tendstoInDistribution_hazardEst_coord`, `tendstoInDistribution_sqrt_atRisk_hazardEst_coord` | Proves asymptotic normality, independence, and variance of hazard estimates; `observedFisherMatrix` corrects the negative sign in Eq. (23). |
| Appendix 2 Lemma 1(i) (Eq. (25)) | `logSurvOfHazards`, `tendstoInDistribution_log_kaplanMeier` | Asymptotic normality of `√N(log Ŝ - log S)` with variance `trueGreenwoodSum y π`. |
| Appendix 2 Lemma 1(ii) (Eq. (26)) & §4.3 ($\Gamma_{\hat{B}}$, unnumbered display) | `erratum_cov2_finite_tsiatis`, `erratum_cov2_finite_uncensored`, `erratum_cov2_asymptotic` | Refuted in both finite samples and asymptotic distribution; see `## Formalization Notes`. |
