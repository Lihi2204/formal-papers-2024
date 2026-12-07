# Out-of-distribution Robust Optimization (`arXiv:2410.14899v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *"Out-of-distribution Robust Optimization"* by
Zhongze Cai, Hansheng Jiang, and Xiaocheng Li (`arXiv:2410.14899v3`, `math.OC`, 2025).

## Formalization Notes

This section records a closed-form constant discrepancy encountered while formalizing
*"Out-of-distribution Robust Optimization"* by Zhongze Cai, Hansheng Jiang, and Xiaocheng Li
(`arXiv:2410.14899v3`, `main.tex`).

### Missing $\sqrt{2}$ Euclidean Projection Factor in Worst-Case Ball Conservative Probabilities

- **Source locations (`arXiv:2410.14899v3`)**:
  - Section 4, unnumbered display following Eq. (14) (`main.tex:536-539`).
  - Appendix C, covariate-shift worst-case conservative probability display (`main.tex:842-845`).
  - Appendix C, label-shift worst-case conservative probability display (`main.tex:849-852`).

- **Mathematical details**:
  In Section 4 (`main.tex:503-510`) and Appendix C (`main.tex:823-829`), the worst-case Gaussian
  distribution ball is defined as
  $$\mathcal{B}(R) \coloneqq \left\{\mathcal{N}\!\left(r, \begin{pmatrix} \sigma_1^2 + \sigma_2^2 & \sigma_1^2 \\ \sigma_1^2 & \sigma_1^2 \end{pmatrix}\right) : \|r\| \le R\right\},$$
  where $\|\cdot\|$ is the Euclidean $\ell_2$ norm on $\mathbb{R}^2$, as confirmed by the minimal
  covering radii $R = \sqrt{2}\,s$ for $r = (s, s)^\top$ (`main.tex:516, 839`) and
  $R = \sqrt{1 + \frac{\sigma_1^4}{(\sigma_1^2 + \sigma_2^2)^2}}\,s$ for
  $r = \left(s, \frac{\sigma_1^2 s}{\sigma_1^2 + \sigma_2^2}\right)^\top$ (`main.tex:839`).

  For any joint mean vector $r = (r_0, r_1)^\top \in \mathbb{R}^2$ and $(c, z) \sim
  \mathcal{N}(r, \Sigma)$, the conditional distribution of $c$ given $z$ is
  $$c \mid z \sim \mathcal{N}\big(z + (r_0 - r_1),\ \sigma_2^2\big),$$
  so $\mathrm{VaR}_\alpha^{\mathcal{Q}}(c \mid z) = z + (r_0 - r_1) + \sigma_2 \Phi^{-1}(\alpha)$.
  By Cauchy–Schwarz on $r_0 - r_1 = \langle (1, -1)^\top, r \rangle$,
  $$\sup_{\|r\|_2 \le R} (r_0 - r_1) = \|(1, -1)^\top\|_2 R = \sqrt{2}\,R, \qquad
    \inf_{\|r\|_2 \le R} (r_0 - r_1) = -\sqrt{2}\,R,$$
  attained at $r = \pm \left(\frac{R}{\sqrt{2}}, -\frac{R}{\sqrt{2}}\right)^\top$. Hence
  $$\overline{\mathrm{VaR}}_\alpha(c \mid z) = z + \sqrt{2}\,R + \sigma_2 \Phi^{-1}(\alpha), \qquad
    \underline{\mathrm{VaR}}_{1-\alpha}(c \mid z) = z - \sqrt{2}\,R - \sigma_2 \Phi^{-1}(\alpha).$$

  Substituting into $\mathbb{P}_{z \sim \mathcal{Q}_z}\big(\underline{\mathrm{VaR}}_{1-\alpha}(c \mid z) \le 0 \le \overline{\mathrm{VaR}}_\alpha(c \mid z)\big)$ yields $\pm \frac{\sqrt{2}\,R}{\sigma_1}$ inside $\Phi(\cdot)$ rather than the unscaled $\pm \frac{R}{\sigma_1}$ written in `main.tex:537-538`:
  1. **General radius $R \ge 0$ under $z \sim \mathcal{N}(s, \sigma_1^2)$** (`main.tex:536-539`):
     $$\mathbb{P}(x^* = 0) = \Phi\!\left(\frac{\sigma_2}{\sigma_1}\Phi^{-1}(\alpha) + \frac{\sqrt{2}\,R}{\sigma_1} - \frac{s}{\sigma_1}\right) - \Phi\!\left(-\frac{\sigma_2}{\sigma_1}\Phi^{-1}(\alpha) - \frac{\sqrt{2}\,R}{\sigma_1} - \frac{s}{\sigma_1}\right).$$
  2. **Covariate-shift covering radius $R = \sqrt{2}\,s$ ($s \ge 0$)** (`main.tex:842-845`):
     $\frac{\sqrt{2}\,R}{\sigma_1} = \frac{2s}{\sigma_1}$ (rather than $\frac{\sqrt{2}\,s}{\sigma_1}$).
  3. **Label-shift covering radius $R = \sqrt{1 + \frac{\sigma_1^4}{(\sigma_1^2 + \sigma_2^2)^2}}\,s$ ($s \ge 0$)** (`main.tex:849-852`):
     the radius term inside $\Phi(\cdot)$ is $\pm \sqrt{2}\sqrt{\frac{1}{\sigma_1^2} + \frac{\sigma_1^2}{(\sigma_1^2 + \sigma_2^2)^2}}\,s$ (rather than $\pm \sqrt{\frac{1}{\sigma_1^2} + \frac{\sigma_1^2}{(\sigma_1^2 + \sigma_2^2)^2}}\,s$).

  Because $\Phi$ is strictly increasing, for every $\alpha \in (1/2, 1)$, $\sigma_1 > 0$,
  $\sigma_2 > 0$, and $R > 0$ (respectively $s > 0$), the true conservative probability strictly
  exceeds the unscaled expression. Consequently, all qualitative conclusions in Section 4 and
  Appendix C—that worst-case ball DRO has strictly larger conservative probability than
  shift-structure-aware OOD-RO for every $s > 0$ and converges to $1$ as $s \to +\infty$—hold
  *a fortiori*.

- **Formalized disproof, witness, and repaired theorems (`ShiftStructureExample.lean`, under standard Lean axioms)**:
  - Disproofs of the literal unscaled formulas:
    - `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_general`
    - `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_covShift`
    - `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_labShift`
  - Concrete counterexample witness ($\alpha = 4/5$, $\sigma_1 = 1$, $\sigma_2 = 1$, $s = 1$):
    - `Papers.arxiv_2410_14899.exists_worstCaseProb_paper_counterexample`
  - Sharp repaired conditional-VaR extrema and conservative-probability closed forms:
    - `Papers.arxiv_2410_14899.upperBallVaR_eq`
    - `Papers.arxiv_2410_14899.lowerBallVaR_one_sub_eq`
    - `Papers.arxiv_2410_14899.worstCaseProb_general_eq`
    - `Papers.arxiv_2410_14899.worstCaseProb_covShift_eq`
    - `Papers.arxiv_2410_14899.worstCaseProb_covShift_at_radius`
    - `Papers.arxiv_2410_14899.worstCaseProb_labShift_at_radius`
  - Downstream qualitative comparison and asymptotic theorems:
    - `Papers.arxiv_2410_14899.oodConservativeProb_lt_worstCase_covShift`
    - `Papers.arxiv_2410_14899.oodConservativeProb_lt_worstCase_labShift`
    - `Papers.arxiv_2410_14899.tendsto_worstCaseProb_covShift_atTop`
    - `Papers.arxiv_2410_14899.tendsto_worstCaseProb_labShift_atTop`

## Source & Attribution

- **Title**: *Out-of-distribution Robust Optimization*
- **Author(s)**: Zhongze Cai, Hansheng Jiang, Xiaocheng Li
- **Copyright**: Copyright © 2025 Zhongze Cai, Hansheng Jiang, Xiaocheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14899 (`arXiv:2410.14899`, formalized version `arXiv:2410.14899v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, propositions, theorems, corollaries, non-vacuity witnesses, and
closed-form discrepancy disproofs/repairs live in `namespace Papers.arxiv_2410_14899` and compile
in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 2–4 and Appendices B, C, E)**:
  - **Section 2 (`main.tex:157-269`)**: standard-form LP, risk-neutral conditional-expectation LP,
    risk-sensitive conditional Value-at-Risk (`VaR`) LP, exact `EReal` equivalence with the
    coverage-constrained worst-case uncertainty-set LP, tractable fixed-uncertainty-set upper
    bounds, closed-form box inner maximization, measure-theoretic covariate shift and label shift,
    and marginal factorizations of the joint density ratio.
  - **Section 3.1 (`main.tex:299-346`)**: Algorithm 1 (`BUQ-OOD`) residual vectors, coordinatewise
    pinball-loss quantile regression objective, parameterized box uncertainty sets, minimal scaling
    score $\tilde{\eta}$, weighted empirical calibration threshold $\hat{\eta}$, and calibrated
    out-of-distribution box uncertainty sets $\mathcal{U}_\alpha(z)$.
  - **Section 3.2 & Appendix E (`main.tex:352-402, 978-1080`)**: Assumption 1 (uniform positive
    lower/upper density-ratio bounds), induced estimated test distribution $\hat{\mathcal{Q}}$,
    finite-sample marginal coverage guarantee under an exact density ratio (Theorem 1), normalized
    total-variation probability inequalities, finite-sample marginal coverage guarantee under
    density-ratio estimation error (Corollary 1), exact-ratio and unit-weight specializations, and
    concrete 4-dimensional continuous joint-hypothesis witnesses.
  - **Section 3.3 & Appendix B (`main.tex:405-448, 664-726`)**: equal-prior domain-classification
    Bayes posterior and odds-ratio density-ratio recovery under covariate shift, together with
    RKHS feature maps, kernel mean embeddings, characteristic kernels, cross-covariance operators,
    conditional embedding operator identities, centering-matrix representations, Gram-inverse
    feature interpolation, and empirical Kernel Mean Matching (KMM) loss under label shift.
  - **Section 4 & Appendix C (`main.tex:454-560, 736-857`)**: bivariate Gaussian shift-structure
    example (`P`, `Q^cov`, `Q^lab`), univariate Gaussian marginals and Cholesky conditional-kernel
    disintegrations, verification of `IsCovariateShift` and `IsLabelShift`, oracle conditional-VaR
    decision rule and identical conservative probabilities under covariate and label shift, limit
    `0` as $s \to +\infty$, worst-case Euclidean ball $\mathcal{B}(R)$, covering radii, disproofs
    and repaired closed forms for the worst-case conservative probabilities (incorporating the
    $\sqrt{2}$ Euclidean projection factor; see [Formalization Notes](#formalization-notes)), strict
    conservatism gap for all $s > 0$, and limit `1` as $s \to +\infty$.
- **Empirical and qualitative sections not containing formal theorems**:
  - **Section 5 (`main.tex:564-640`) & Appendix D (`main.tex:872-970`)**: simulated numerical
    experiments comparing regression/quantile predictors (Lasso, random forest, gradient boosting,
    feed-forward neural networks) and density-ratio estimators, plus empirical shortest-path and
    fractional-knapsack LP benchmarks.
  - **Appendix A (`main.tex:651-662`)**: qualitative discussion of per-iteration training complexity
    and dimensionality-reduction heuristics (PCA and random projections).

## Module Architecture

| File | Lines | Contents |
| :--- | ---: | :--- |
| `Papers/arxiv_2410_14899.lean` | 103 | Root barrel re-exporting all submodules |
| `Papers/arxiv_2410_14899/Defs.lean` | 716 | §2 LP formulations & VaR equivalence, §2.2 shift structures, §3.1 Algorithm 1 (`BUQ-OOD`), §3.2 Assumption 1 & $\hat{\mathcal{Q}}$ |
| `Papers/arxiv_2410_14899/WeightedConformal.lean` | 930 | Appendix E weighted conformal invariance, measurability, leave-one-out discrete rank bounds, product-measure symmetrization, atomlessness of $\tilde{\eta}$ |
| `Papers/arxiv_2410_14899/CoverageGuarantee.lean` | 729 | §3.2 & Appendix E Theorem 1 (`thm_cvg_alpha`), normalized TV bounds, Corollary 1 (`coro_guarantee`), special cases, and 4D Gaussian-mixture witnesses |
| `Papers/arxiv_2410_14899/DensityRatioEstimation.lean` | 707 | §3.3 & Appendix B probabilistic classification odds identity and RKHS cross-covariance, conditional embedding, and empirical KMM theory |
| `Papers/arxiv_2410_14899/ShiftStructureExample.lean` | 1,328 | §4 & Appendix C bivariate Gaussian shift example vs. worst-case Euclidean ball DRO, disproofs of unscaled formulas, sharp repaired formulas, dominance, and asymptotics |

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2410.14899v3`) | Lean 4 declaration(s) in `Papers.arxiv_2410_14899` | Notes |
| :--- | :--- | :--- |
| Standard LP, Eq. (1) (`main.tex:161-165`) | `stdLPFeasibleSet`, `stdLPVal` | Feasible polytope $\{x \ge 0 : A x = b\}$ and infimum value |
| Conditional expectation LP, Eq. (2) (`main.tex:174-178`) | `condMeanCost`, `condExpLPVal` | Risk-neutral contextual LP under conditional kernel $P_{c\mid z}$ |
| Conditional VaR LP, Eq. (3) (`main.tex:187-193`) | `condVaRObj`, `condVaRLPVal` | Built on `ProbabilityTheory.valueAtRisk` |
| Coverage-constrained uncertainty-set LP, Eq. (4) (`main.tex:198-201`) | `erealWorstCaseObj`, `condVaR_le_erealWorstCaseObj`, `isLeast_erealWorstCaseObj_condVaR`, `intractableLPVal_eq_condVaRLPVal` | Exact equality in `EReal` with half-ray optimal uncertainty set |
| Fixed-uncertainty-set robust LP, Eqs. (5) and (6) (`main.tex:205-208, 260-263`) | `tractableWorstCaseObj`, `tractableLPVal`, `condVaRObj_le_tractableWorstCaseObj`, `condVaRLPVal_le_tractableLPVal`, `boxWorstCase_eq_dotProduct` | Upper bound under coverage $\ge \alpha$ and closed-form box inner maximization |
| Covariate shift, label shift, density ratio (`main.tex:231-234, 266-268`) | `IsCovariateShift`, `IsLabelShift`, `densityRatio`, `densityRatio_eq_marginal_of_covariateShift`, `densityRatio_eq_marginal_of_labelShift` | Kernel-level shift predicates and marginal density-ratio reductions |
| Algorithm 1 (`BUQ-OOD`) & calibration condition, Eq. (8) (`main.tex:301-345, 980-993`) | `residualVec`, `empiricalPinballObj`, `pinballLoss_eq_posPart_add_negPart`, `lowerCostBound`, `upperCostBound`, `boxUncertaintySet`, `tildeEta`, `tildeEta_eq_sup'`, `mem_boxUncertaintySet_iff_tildeEta_le`, `weightedScoreQuantile`, `conformalScale`, `conformalScale_eq_weightedScoreQuantile`, `calibration_ratio_ge_iff`, `oodBoxUncertaintySet` | Built on `ProbabilityTheory.pinballLoss`; exact equivalence between box membership and $\tilde{\eta} \le \eta$ |
| Assumption 1 (`main.tex:354-360`) | `IsUniformlyBoundedRatio`, `isUniformlyBoundedRatio_max_min` | Uniform positive lower/upper bounds $0 < \underline{w} \le \hat{w}(c, z) \le \bar{w}$ |
| Theorem 1 (`main.tex:368-373, 979-1061`) | `thm_cvg_alpha`, `weighted_conformal_coverage_bound`, `weighted_discrete_rank_coverage_bound`, `score_le_leaveOneOut_iff`, `volume_tildeEta_eq_zero` | Finite-sample bound $\lvert \mathbb{P}(c_{\mathrm{new}} \in \mathcal{U}_\alpha(z_{\mathrm{new}})) - \alpha \rvert \le \frac{1}{N+1}\frac{\bar{w}}{\underline{w}}$ |
| Estimated test distribution, Eq. (9) (`main.tex:378-380, 1064-1067`) | `approxTestDensity`, `approxTestMeasure`, `isProbabilityMeasure_approxTestMeasure`, `approxTestMeasure_withDensity_eq` | Normalized measure $\hat{\mathcal{Q}}$ with density proportional to $\hat{w} \cdot p$ |
| Normalized TV distance (`main.tex:382-386, 1072-1075`) | `abs_measureReal_sub_le_tvDist_div_two`, `tvDist_div_two_eq_iSup_abs_measureReal_sub`, `abs_prod_measureReal_sub_le_tvDist_div_two` | Connects `MeasureTheory.tvDist Q Q̂ / 2` to $\sup_A \lvert \mathcal{Q}(A) - \hat{\mathcal{Q}}(A) \rvert$ |
| Corollary 1 & remarks (`main.tex:389-399, 1063-1079`) | `coro_guarantee`, `coro_guarantee_exact_ratio`, `coro_guarantee_trivial_ratio` | Finite-sample OOD coverage bound with additive TV estimation error |
| §3.3 Covariate-shift classification odds (`main.tex:411-420`) | `oracleClassProb`, `oracleClassProb_odds_eq_ratio`, `equalPriorPool_posterior_eq`, `classifierOddsEst`, `classifierOddsEst_oracle_eq_densityRatio`, `isUniformlyBoundedRatio_classifierOddsEst` | Equal-prior pooled mixture posterior and odds-ratio recovery $q_z / p_z$ |
| §3.3 & Appendix B.1–B.2 RKHS operators (conditional embedding identity, `main.tex:422-435, 666-713`) | `rkhsFeature`, `rkhsScalarKernel`, `inner_rkhsFeature`, `rkhsMeanEmbed`, `inner_rkhsMeanEmbed`, `IsCharacteristicRKHS`, `rkhsCrossCov`, `inner_rkhsCrossCov`, `rkhsCrossCov_adjoint_symm`, `rkhsCrossCov_diag_condExp_eq`, `rkhsCondEmbed`, `rkhsCondEmbed_apply_feature`, `condEmbed_rkhsMeanEmbed_compProd` | Grounded on `Mathlib`'s `RKHS` typeclass; proves $\mathcal{U}_{Z\mid C}[\psi(c)] = \mu_{\mathcal{F}}[\mathcal{P}_{z\mid c}]$ and $\mathcal{U}_{Z\mid C}[\mu_{\mathcal{G}}[\mathcal{Q}_c]] = \mu_{\mathcal{F}}[\mathcal{Q}_z]$ |
| §3.3 & Appendix B.3 Empirical KMM (`main.tex:436-441, 714-725`) | `empMeanEmbed`, `kernelGramMatrix`, `posSemidef_kernelGramMatrix`, `centeringMatrix`, `centeringMatrix_mul_self`, `empCrossCov`, `empCrossCov_eq_centeringMatrix`, `empCondEmbed`, `empCondEmbed_feature_interp`, `empKMMLoss`, `empKMMLoss_nonneg_and_eq_zero_iff` | Centering-matrix identity, $\hat{\mathcal{U}}_{Z\mid C}[\psi(c_k)] = \phi(z_k)$ for invertible Gram $H$, and empirical KMM objective |
| §4 & Appendix C Gaussian setup (`main.tex:457-482, 738-783`) | `toyCovMatrix`, `posSemidef_toyCovMatrix`, `toyTrainDist`, `toyCovShiftDist`, `toyLabShiftDist`, `multivariateGaussian_toyCov_marginals`, `toyCGivenZKernel`, `toyZGivenCKernel`, `multivariateGaussian_toyCov_disintegrate_z`, `multivariateGaussian_toyCov_disintegrate_c`, `isCovariateShift_toyCovShift`, `isLabelShift_toyLabShift` | Exact marginals, Cholesky conditional-kernel disintegrations, and shift-structure verifications |
| §4 & Appendix C Oracle OOD-RO (`main.tex:483-499, 785-819`) | `toyCondVaR`, `toyCondVaR_eq`, `toyOracleRule`, `isMinOn_toyOracleRule`, `oodConservativeProb_covShift_eq`, `oodConservativeProb_labShift_eq`, `tendsto_oodConservativeProb_atTop` | Piecewise minimizer $x^*(z) \in \{-1, 0, 1\}$, identical conservative probability under covariate & label shift, and $s \to +\infty$ limit `0` |
| §4 & Appendix C Worst-case ball DRO (`main.tex:501-559, 821-857`) | `worstCaseMeanBall`, `worstCaseDistBall`, `mem_worstCaseMeanBall_covShift_iff`, `mem_worstCaseMeanBall_labShift_iff`, `upperBallVaR`, `upperBallVaR_eq`, `lowerBallVaR`, `lowerBallVaR_one_sub_eq`, `worstCaseDROObj`, `worstCaseDROObj_eq`, `toyWorstCaseRule`, `isMinOn_toyWorstCaseRule`, `worstCaseProb_general_eq`, `worstCaseProb_covShift_eq`, `worstCaseProb_covShift_at_radius`, `worstCaseProb_labShift_at_radius`, `oodConservativeProb_lt_worstCase_covShift`, `oodConservativeProb_lt_worstCase_labShift`, `tendsto_worstCaseProb_covShift_atTop`, `tendsto_worstCaseProb_labShift_atTop` | Repaired with the exact $\sqrt{2}\,R / \sigma_1$ Euclidean projection factor; disproofs of unscaled formulas in `worstCaseProb_ne_paperUnscaled_*` (see [Formalization Notes](#formalization-notes)) |

## Joint-Hypothesis Non-Vacuity Witnesses

- `Papers.arxiv_2410_14899.exists_thm_cvg_alpha_witness`: constructs distinct 4-dimensional
  continuous distributions ($\dim c = 2$, $\dim z = 2$) with strictly positive smooth Gaussian and
  shifted two-component Gaussian-mixture densities ($p \ne q$), non-constant predictors $\hat{f}$
  and $\hat{h} > 0$, exact non-constant density ratio $\hat{w} = q / p$ uniformly bounded on
  $[1/2, 2]$, $\alpha = 4/5$, and $N = 10$ jointly satisfying all hypotheses of `thm_cvg_alpha`.
- `Papers.arxiv_2410_14899.exists_coro_guarantee_witness`: constructs distinct 4-dimensional
  continuous training, true test, and imperfectly estimated test distributions ($P \ne Q$ and
  $\hat{Q} \ne Q$, using an asymmetric tilted density-ratio estimator $\hat{w}$ bounded on
  $[1/2, 3/2]$) jointly satisfying all hypotheses of `coro_guarantee`.
- `Papers.arxiv_2410_14899.exists_worstCaseProb_paper_counterexample`: exhibits explicit
  parameters ($\alpha = 4/5$, $\sigma_1 = 1$, $\sigma_2 = 1$, $s = 1$) refuting both unscaled
  covering-radius formulas in Section 4 / Appendix C.
