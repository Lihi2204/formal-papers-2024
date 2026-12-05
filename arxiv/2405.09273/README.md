# Fair Generalized Linear Mixed Models

Lean 4 formalization of the mathematical definitions, optimization problems, penalized
quasi-likelihood (PQL) boosting equations, posterior curvature formulas, Karush–Kuhn–Tucker (KKT)
sensitivity analysis, evaluation metrics, and simulation configurations in Jan Pablo Burgard and
João Vitor Pamplona, *Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`).

## Formalization Notes

The following minor typographical and scaling discrepancies in the compiled source of Jan Pablo
Burgard and João Vitor Pamplona, *Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`),
were identified during formalization and resolved as documented below.

### 1. Transpose in the Componentwise Pseudo-Fisher Matrix (`chapter1.tex`, Section 2.4, Eq. (10), line 185)

- **Source statement**: Equation (10) writes
  $$FP_r(\delta^{(l)}) = A_r W_l A_r + K \in \mathbb{R}^{(n+2)\times(n+2)}$$
  where $A_r = [X_r, Z] \in \mathbb{R}^{N \times (n+2)}$ and $W_l \in \mathbb{R}^{N \times N}$.
- **Note**: For $N \neq n + 2$, the product $A_r W_l A_r$ is dimensionally incompatible;
  the left factor must be $A_r^{\top} \in \mathbb{R}^{(n+2) \times N}$ (matching $M_0$ in
  `chapter1.tex`, line 276, which writes $A_1^{\top} W_1 A_1 + K_1$, and the score vector
  $s_r(\delta^{(l)})$ in `chapter1.tex`, Section 2.4, line 245, which writes
  $A_r^{\top} W_l D_l^{-1}(y - \mu^{(l)})$). Even when $N = n + 2$, $A_r W_l A_r$ is
  generally asymmetric and differs from the Hessian $A_r^{\top} W_l A_r + K$: for example, when
  $n = 1$, $T_1 = 3$ ($N = 3 = n + 2$), $W_l = I_3$, $K = 0$, and
  $A_r = \begin{pmatrix} 1 & 0 & 1 \\ 1 & 1 & 1 \\ 1 & 2 & 1 \end{pmatrix}$, we have
  $(A_r I_3 A_r)_{0,1} = 2 \neq 3 = (A_r I_3 A_r)_{1,0}$, whereas
  $A_r^{\top} W_l A_r = \begin{pmatrix} 3 & 3 & 3 \\ 3 & 5 & 3 \\ 3 & 3 & 3 \end{pmatrix}$ is
  symmetric positive semidefinite.
- **Formalization**: `StratifiedSample.compPseudoFisher` (`Papers/arxiv_2405_09273/Boosting.lean`)
  uses the symmetric quadratic form $(A_r)^{\top} W_l A_r + K$.

### 2. Bernoulli Log-Likelihood Term in the BIC Quasi-Log-Likelihood (`chapter1.tex`, Section 2.4, line 263)

- **Source statement**: The display for $\Omega(\mu_r^{(l)})$ writes
  $$\Omega(\mu_r^{(l)}) = \sum_{i=1}^n \sum_{j=1}^{T_i} y_{ij}\log(\mu_{ij}) + (1 - y_{ij})(1 - \log(\mu_{ij})) - \rho \|a^{\top} \delta_r^{(l)}\|_2^2.$$
- **Note**: The second Bernoulli log-likelihood term is printed as
  $(1 - y_{ij})(1 - \log(\mu_{ij}))$ rather than $(1 - y_{ij})\log(1 - \mu_{ij})$ (compare
  Eq. (2) in Section 2.3 and Eq. (6) in Section 2.4, which both use
  $(1 - y)\log(1 - m)$). At $y_{ij} = 0$ and $\mu_{ij} = 1/2 \in (0, 1)$,
  $(1 - 0)(1 - \log(1/2)) = 1 + \log 2 > 0$, whereas the true Bernoulli log-likelihood is
  $(1 - 0)\log(1 - 1/2) = -\log 2 < 0$.
- **Formalization**: `StratifiedSample.quasiLogLik` (`Papers/arxiv_2405_09273/Boosting.lean`) uses
  the standard Bernoulli quasi-log-likelihood
  $\sum_{i,j} (y_{ij} \log \mu_{ij} + (1 - y_{ij})\log(1 - \mu_{ij})) - \rho \langle a, \delta \rangle^2$.

### 3. Fairness Penalty Term in the Generalized Ridge Hat Matrix (`chapter1.tex`, Section 2.4, line 280)

- **Source statement**: The display for $\tilde{H}_r^{(l)}$ writes
  $$\tilde{H}_r^{(l)} = W_l^{1/2} A_r (A_r W_l A_r + K + \rho \|a^{\top} \delta_r^{(l)}\|_2^2)^{-1} A_r^{\top} W_l^{1/2}.$$
- **Note**: In the inverse factor $(\mathcal{FH}_r^{(l)})^{-1}$, the rank-one fairness
  Hessian matrix $\rho a_r a_r^{\top} \in \mathbb{R}^{(n+2)\times(n+2)}$ from the final Hessian
  $\mathcal{FH}_r^{(l)}$ (`chapter1.tex`, Section 2.4, line 201) is printed as the scalar penalty
  value $\rho \|a^{\top} \delta_r^{(l)}\|_2^2$, alongside $A_r W_l A_r$ in place of
  $A_r^{\top} W_l A_r$.
- **Formalization**: `StratifiedSample.compFinalHessian` and `transformedHatMatrix`
  (`Papers/arxiv_2405_09273/Boosting.lean`) use the rank-one matrix
  $\mathcal{FH}_r = A_r^{\top} W_l A_r + K + \rho a_r a_r^{\top}$.

### 4. $1/N$ Scaling in the Fair Logistic Regression KKT Stationarity Equation (`appendix.tex`, Section A, lines 37 and 45)

- **Source statement**: The Lagrangian for the Fair Logistic Regression KKT system (`appendix.tex`,
  Section A, line 29) includes the $1/N$ normalization in the constraint term
  $\zeta_k \bigl(\frac{1}{N} \sum_{\ell=1}^N (s_\ell^k - \bar{s}^k)(\beta^{\top} x^{\ell})\bigr)$,
  whereas its $\beta$-gradient in line 37 and the resulting stationarity equation in line 45 omit
  the $1/N$ prefactor:
  $$-\sum_{\ell=1}^N \left(\frac{1}{1 + e^{-(\beta^{\top} x^{\ell})}} - y_\ell\right) x^{\ell} + \zeta_k \left(\sum_{\ell=1}^N (s_\ell^k - \bar{s}^k) x^{\ell}\right) = 0.$$
  By contrast, the Fair CRLR KKT equations in `appendix.tex` (lines 99 and 105) retain the $1/N$
  factor.
- **Formalization**: `multiFairLogitLagrangianGrad` (`Papers/arxiv_2405_09273/Sensitivity.lean`)
  preserves the exact $1/N$ factor, and `multiFairLogitLagrangianGrad_eq_rescaled` proves exact
  equivalence with the unscaled stationarity equation under the multiplier rescaling
  $\tilde{\zeta}_k = \zeta_k / N$ for $N \ge 1$.

### 5. Cluster Summation Upper Bound in the Fairness Penalty Vector (`chapter1.tex`, Section 2.4, line 152)

- **Source statement**: In the display for $a^{\top}$, the cluster random-effect entries are
  typeset with upper summation limit $T_i$ instead of the cluster-specific size $T_k$.
- **Formalization**: `fairnessPenaltyVec` (`Papers/arxiv_2405_09273/Defs.lean`) sums over
  `j : Fin (S.clusterSize k)`.

## Source & Attribution

- **Title**: *Fair Generalized Linear Mixed Models*
- **Author(s)**: Jan Pablo Burgard, João Vitor Pamplona
- **Copyright**: Copyright © 2024 Jan Pablo Burgard, João Vitor Pamplona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09273 (`arXiv:2405.09273v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**:
  - Formalizes all mathematical models, objectives, constraints, PQL matrix and score derivations,
    BIC model selection and hat-matrix trace invariance, Schur-complement posterior curvatures,
    variance-component updates, Algorithm 1 single-step updates, multi-feature KKT sensitivity
    equations, classification metrics (accuracy and symmetrized disparate impact), synthetic
    simulation scenario specifications, and non-degenerate two-stratum witnesses in Sections 2–4
    and Appendix A of `arXiv:2405.09273v1`.
  - The empirical Julia Monte Carlo simulation runs in Section 3 (Tables 1–8) and the empirical
    Bank Marketing dataset run in Section 4 (Tables 9–11) are numerical experiments rather than
    mathematical theorems and are not executed in Lean; their exact evaluation metrics and
    parameter configurations (`scenario31`–`scenario34`) are formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.09273v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (`chapter1.tex`, Fair Classifications & GLMMs) | `Papers/arxiv_2405_09273/Defs.lean` | `FlatSample`, `StratifiedSample`, `sensitiveMean`, `centeredSensitive`, `fixedDesignMatrix`, `interceptFixedMatrix`, `randomInterceptMatrix`, `compDesignMatrix`, `fullDesignMatrix`, `compFullDesignMatrix` |
| Section 2.3 (`chapter1.tex`, Fair Logistic Regression) | `Papers/arxiv_2405_09273/Objectives.lean` | `fairLogitObj`, `fairLogitCovariance`, `fairLogitConstraintVec`, `fairLogitFeasibleSet`, `convexOn_univ_fairLogitObj`, `hasGradientAt_fairLogitObj`, `fairLogitOptimalValue_antitone` |
| Section 2.4 (`chapter1.tex`, CRLR & Fair CRLR) | `Papers/arxiv_2405_09273/CRLR.lean` | `crlrObj`, `fairCRLRCovariance`, `fairCRLRConstraintVec`, `fairCRLRFeasibleSet`, `convexOn_univ_crlrObj`, `crlrGrad`, `hasGradientAt_crlrObj`, `isMinOn_univ_crlrObj_iff`, `existsUnique_isMinOn_crlrObj_randomEffects`, `fairCRLROptimalValue_antitone` |
| Section 2.4 (`chapter1.tex`, Penalized Fair GLMM Objective) | `Papers/arxiv_2405_09273/Objectives.lean`, `Papers/arxiv_2405_09273/CRLR.lean` | `penalizedFairGLMMObj`, `inner_fairnessPenaltyVec_packCombinedParam_eq_mul_covariance`, `penalizedFairGLMMObj_eq_add_covariance_sq`, `convexOn_univ_penalizedFairGLMMObj` |
| Section 2.4 (`chapter1.tex`, PQL Boosting, BIC, Posterior Curvature & Algorithm 1) | `Papers/arxiv_2405_09273/Boosting.lean`, `Papers/arxiv_2405_09273/Metrics.lean` | `pqlWeight`, `compPseudoFisher`, `compFinalHessian`, `compScore`, `compFinalScore`, `quasiLogLik`, `fairGLMMBIC`, `transformedHatMatrix`, `posteriorCurvatureScalar`, `varianceComponentUpdate`, `compNewtonStep`, `applyCompUpdate`, `BoostingState`, `initialBoostingState` |
| Section 3 (`chapter4.tex`, Metrics & Simulation Scenarios) | `Papers/arxiv_2405_09273/Metrics.lean` | `thresholdPredict`, `ConfusionCounts`, `ConfusionCounts.accuracy`, `groupSelectionRate`, `rawDisparateImpact`, `disparateImpact`, `SimulationScenario`, `scenario31`–`scenario34`, `sampleTwoStrata` |
| Section 4.1 & Appendix A (`chapter5.tex`, `appendix.tex`, KKT Sensitivity Analysis) | `Papers/arxiv_2405_09273/Sensitivity.lean` | `multiFairLogitConstraintVec`, `multiFairLogitLagrangian`, `multiFairLogitLagrangianGrad_eq_rescaled`, `isMinOn_multiFairLogitFeasibleSet_iff_exists_kkt`, `scalar_multiFairLogit_multiplier_eq`, `multiFairLogitOptimalValue_subgradient_bound`, `multiFairCRLRLagrangian`, `exp_form_grad_beta_eq`, `exp_form_grad_b_eq`, `isMinOn_multiFairCRLRFeasibleSet_iff_exists_kkt` |
