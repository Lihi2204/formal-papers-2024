# `arxiv-2402.10936` — Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms) formalization of:

> J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías,
> *Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging*,
> `arXiv:2402.10936v1` (pinned to the staged `v1` e-print in `aa_R_manuscript_clean.tex`).

## Scope

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms. The mathematical formulations, optimality theorems, statistical unbiasedness/BLP/BLUP/conditioning derivations, validation metrics, and analytical benchmark properties of Sections 2–4 are formalized in full, including an end-to-end 2D four-corner LAR-PCE Stochastic Kriging instantiation. Empirical simulation figures, macro-replication tables (`Tables 1–3`), Latin Hypercube experimental draws, and Genetic Algorithm optimization trajectories reported numerically in Section 4 are outside the scope of deductive proof.

## Modules

| Module | Coverage (`aa_R_manuscript_clean.tex`) | Highlights |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_10936.GaussianCorrelation` | Section 2 (`lines 114–161`) | Isotropic/anisotropic Gaussian correlation kernels, decay to `0`, strict positive definiteness via Bochner characteristic functions, deterministic UK likelihood maximization & concentrated MLE equivalence, predictor/MSE bridges, interpolation, and `M = 2` affine witnesses. |
| `Papers.arxiv_2402_10936.PolynomialChaos` | Section 3.1 (`lines 202–217`) | Multi-index total-degree set $\mathcal{A}^{M, p}$ and exact stars-and-bars cardinality $\binom{M+p}{p}$, hyperbolic $q$-quasi-norm truncation $\mathcal{A}^{M, p, q}$ and univariate collapse for $p^q < 2$, orthonormal Hermite $L^2(\gamma^M)$ and Legendre $L^2([-1, 1]^M)$ PCE bases, and multidimensional witnesses. |
| `Papers.arxiv_2402_10936.LeastSquaresHat` | Section 3.1 (`lines 218–239`) | PCE information matrix, constant-mode Ordinary Kriging bridge (`pceInfoMatrix_singleton_zero`), empirical OLS optimality, hat matrix symmetry/idempotence/PSD, leverage bounds $0 \le h_i \le 1$, unit-leverage characterization, and trace $\mathrm{tr}(H) = |\kappa|$. |
| `Papers.arxiv_2402_10936.LeaveOneOut` | Section 3.1 (`lines 233–240`) | Sherman–Morrison rank-one Gram downdate, invertibility criterion $\det(X_{-i}^{\mathsf{T}} X_{-i}) \ne 0 \iff h_i \ne 1$, Allen's PRESS identity $y_i - x_i^\top \hat{\beta}_{-i} = e_i / (1 - h_i)$, closed-form LOO equivalence with refitted surrogates, and $M = 2, k = 4$ Legendre witness. |
| `Papers.arxiv_2402_10936.LassoOptimality` | Section 3.2 (`lines 243–252`) | Standardized design predicate, squared-error LASSO objective & variable-splitting convex QP equivalence, exact KKT characterization, and full-rank standardized Note 1 counterexample separating `lassoLiteralObj` from `lassoSqObj`. |
| `Papers.arxiv_2402_10936.LeastAngleRegression` | Section 3.2 (`lines 251–262`) | LAR active Gram matrix, equiangular direction and least-angle optimality, OLS alignment, exact join step size $\zeta_i$, rank bound $|A| \le \min(\mathcal{P}, k - 1)$, complexity bounds, Note 2 sign-crossing counterexample, and positive $4 \times 2$ LAR witness. |
| `Papers.arxiv_2402_10936.StochasticKriging` | Sections 2 & 3.3 (`lines 162–194`, `317–338`) | Replication means and Bessel sample variance unbiasedness (Eq. (22)), intrinsic/total covariance PSD/PD, SK likelihood & log-likelihood monotonicity (Eq. (23)), GLS estimator, Universal SK/PCE-SK predictor & MSE, and deterministic limit as $\Sigma_\varepsilon \to 0$. |
| `Papers.arxiv_2402_10936.StochasticKrigingOptimality` | Section 3.3 (`lines 283–354`) | Known-trend BLP optimality & unbiasedness (Eqs. (19)–(20)), Universal Gauss–Markov BLUP optimality, multivariate Gaussian conditional distribution via `condDistrib_multivariateGaussian`, Note 3 & 4 counterexamples, and $M = 2, k = 3$ joint `HasLaw` witness. |
| `Papers.arxiv_2402_10936.BenchmarkMetrics` | Section 4 (`lines 358–520`) | Validation metrics `ERMSE`, $\sigma_{VS}$, and `NMAE` with Cauchy–Schwarz comparisons; M/M/1 response and intrinsic variance monotonicity plus Neyman replication optimality; and 2D Eggbox mean/variance bounds and exact hyperbolic basis cardinality `17`. |
| `Papers.arxiv_2402_10936.IshigamiBenchmark` | Section 4.3 (`lines 521–574`) | 3D stochastic Ishigami surface, uniform $[-\pi, \pi]^3$ probability measure, exact expectation $\int_{[-\pi, \pi]^3} f\, d\mu_{\mathrm{unif}} = 7 / 2$, exact 3D hyperbolic basis counts `23` and `68`, and integrated end-to-end LAR-PCE SK witness. |

## Source Correspondence Table

All formalizable declarations reside in `namespace Papers.arxiv_2402_10936`.

| Source item (`aa_R_manuscript_clean.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2) (`lines 118–128`) | `gaussianCorrelation`, `anisotropicGaussianCorrelation`, `gaussianCorrelationMatrix`, `extrinsicCovMatrix`, `tendsto_gaussianCorrelation_atTop_zero`, `tendsto_gaussianCorrelation_cocompact_zero`, `isStrictlyPosDef_gaussianCorrelation`, `posDef_gaussianCorrelationMatrix`, `posDef_extrinsicCovMatrix`, `isStrictlyPosDef_anisotropicGaussianCorrelation`, `posDef_anisotropicGaussianCorrelationMatrix`, `not_posSemidef_gaussianCorrelation_of_neg` | Isotropic and anisotropic Gaussian RBF kernels, decay, strict PD on `EuclideanSpace ℝ (Fin M)`, and parameter sharpness. |
| Section 2, Eqs. (3)–(4) (`lines 132–141`) | `detKrigingLikelihood`, `detKrigingLikelihood_pos`, `log_detKrigingLikelihood`, `detKrigingLikelihood_le_at_gls`, `detKrigingLikelihood_eq_at_gls_iff`, `glsResidualSq_glsEstimator_pos_iff` | Joint MLE optimality of `(glsVarianceMLE, glsEstimator)` for positive definite `R`, full-rank `F`, and non-collinear response `y`. |
| Section 2, Eq. (5) (`lines 145–147`) | `concentratedKrigingObj`, `concentratedKrigingObj_pos`, `detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj`, `detKrigingLikelihood_at_gls_le_iff_concentratedKrigingObj_le`, `detKrigingLikelihood_gaussianCorrelation_le_iff` | Exact equivalence between profile likelihood maximization and concentrated objective minimization. |
| Section 2, Eq. (6) (`lines 151–160`) | `gaussianCrossCorrVec`, `detKrigingU`, `detKrigingPred`, `detKrigingMSE`, `detKrigingPred_eq_krigingMean`, `detKrigingMSE_eq_krigingVariance`, `detKrigingPred_at_site`, `detKrigingMSE_at_site`, `detKrigingMSE_gaussianCorrelation_nonneg`, `exists_pos_concentratedKrigingObj_affine_witness` | Deterministic Universal Kriging predictor/MSE bridges, exact training-site interpolation, zero site MSE, and global nonnegativity. |
| Section 2, Eqs. (7)–(8) (`lines 163–169`) | `skReplicationMean`, `variance_skReplicationMean_eq`, `skIntrinsicCov`, `posSemidef_skIntrinsicCov`, `skDiagNoiseCov` | Replication average, $V / n$ variance reduction, and PSD/diagonal intrinsic noise covariance. |
| Section 2, Eq. (9) (`lines 171–177`) | `skTotalCov`, `posDef_skTotalCov_of_posDef_left`, `skLikelihood`, `skLikelihood_pos`, `skLikelihood_le_glsEstimator`, `skLikelihood_eq_glsEstimator_iff` | Stochastic Kriging likelihood and unique GLS trend optimality in $\beta$. |
| Section 2, Eq. (11) & deterministic limit (`lines 180–194`) | `skDiscrepancy`, `skPred`, `skMSE`, `skPred_eq_krigingMean`, `skMSE_eq_krigingVariance`, `skMSE_nonneg`, `skPred_zero_noise`, `skMSE_zero_noise`, `tendsto_skPred_zero_noise`, `tendsto_skMSE_zero_noise` | SK predictor/MSE, Universal Kriging bridge, and exact algebraic and continuous convergence as $\Sigma_\varepsilon \to 0$. |
| Section 3.1, Eq. (12) (`lines 205–208`) | `hermitePCEBasis`, `legendrePCEBasis`, `integral_hermitePCEBasis_mul`, `hasSum_hermitePCE_expansion`, `tsum_hermitePCE_norm_sq`, `tendsto_totalDegree_hermitePCE`, `integral_legendrePCEBasis_mul` | Orthonormal Hermite chaos basis in $L^2(\gamma^M)$ and orthonormal Legendre chaos basis on $[-1, 1]^M$. |
| Section 3.1, Eq. (13) & hyperbolic truncation (`lines 209–217`) | `multiDeg`, `totalDegreeIndexSet`, `card_totalDegreeIndexSet`, `qQuasiNorm`, `hyperbolicIndexSet`, `qQuasiNorm_antitone`, `hyperbolicIndexSet_mono_q`, `hyperbolicIndexSet_subset_totalDegreeIndexSet`, `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet`, `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet_of_lt_log` | Exact $\binom{M+p}{p}$ basis count, exponent monotonicity, and univariate collapse when $p^q < 2$. |
| Section 3.1, Eqs. (14)–(16) (`lines 220–232`) | `pceInfoMatrix`, `pceInfoMatrix_singleton_zero`, `pceEmpiricalObjective`, `isMinOn_pceEmpiricalObjective_iff_normalEq`, `isMinOn_pceEmpiricalObjective_iff_eq_multipleOlsEstimate`, `pceOlsSurrogate`, `pceOlsSurrogate_eq_pceExpansion` | Empirical least-squares PCE formulation, constant-mode Ordinary Kriging bridge, normal equations, and OLS estimator uniqueness. |
| Section 3.1, Eq. (17) (`lines 235–240`) | `hatMatrix`, `leverage`, `hatMatrix_isSymm`, `hatMatrix_mul_self`, `leverage_nonneg`, `leverage_le_one`, `trace_hatMatrix`, `gramMatrix_leaveOneOutDesign`, `isUnit_det_gramMatrix_leaveOneOutDesign_iff`, `multipleOlsEstimate_leaveOneOutDesign`, `looResidual_eq_div`, `looError`, `naiveLooError_eq_looError`, `pceLooError`, `pceLooError_eq_surrogate_loo`, `pceLoo_two_four_legendre_witness` | Full hat/leverage calculus, Sherman–Morrison downdate, Allen's PRESS identity, and closed-form equivalence with refitted LOO error. |
| Section 3.2, Eq. (18) & KKT (`lines 247–252`) | `IsStandardizedDesign`, `lassoSqObj`, `lassoLiteralObj`, `lassoQpObj`, `isMinOn_lassoSqObj_iff_isLassoMinimizer`, `isMinOn_lassoSqObj_iff_isMinOn_lassoQpObj`, `isMinOn_lassoSqObj_iff_kkt`, `not_isMinOn_lassoLiteralObj_eq_lassoSqObj` | Split-variable QP equivalence, exact KKT conditions, and Note 1 unsquared-norm counterexample. |
| Section 3.2, LAR Steps 1–5 (`lines 251–262`) | `signedActiveMatrix`, `larActiveGram`, `larEquiangularScale`, `larWeightVec`, `larEquiangularDir`, `larActiveCoeffDir`, `larStepSize`, `sum_sq_larEquiangularDir_eq_one`, `mul_transpose_mulVec_larEquiangularDir`, `le_larEquiangularScale_of_unit_corr`, `multipleOlsEstimate_signedActiveMatrix_eq`, `isLeast_larStepSize`, `card_le_min_sub_one_of_isStandardizedDesign`, `lar_complexity_lt_two_mul_quad`, `lar_complexity_lt_two_mul_cube`, `not_isMinOn_lassoSqObj_signCross_step3`, `posLar_witness` | LAR equiangular geometry, OLS alignment, join step size, rank bound $\min(\mathcal{P}, k - 1)$, complexity bounds, Note 2 sign-crossing counterexample, and positive $4 \times 2$ witness. |
| Section 3.3, Eqs. (19)–(20) (`lines 283–316`) | `knownTrendSkPred`, `knownTrendSkMSE`, `knownTrendSk_linear_mse_eq`, `knownTrendSk_blp_mse_le`, `knownTrendSk_blp_mse_eq_iff`, `knownTrendSk_unbiased`, `skPred_blup_mse_le`, `skPred_blup_mse_eq_iff` | MSE expansion, known-trend BLP optimality & unbiasedness, and Universal Gauss–Markov BLUP optimality. |
| Section 3.3, Eqs. (22)–(23) (`lines 317–324`) | `skSiteSampleVar`, `integral_skSiteSampleVar_eq`, `posSemidef_skDiagNoiseCov`, `posDef_skDiagNoiseCov`, `log_skLikelihood`, `skLikelihood_le_iff_log_le` | Unbiasedness of Bessel-corrected site sample variances, positive definiteness of $\hat{\Sigma}_\varepsilon$, and log-likelihood monotonicity. |
| Section 3.3, Eqs. (24)–(26) (`lines 326–338`) | `skBetaHat`, `skPred`, `skMSE`, `erratum_larpce_mse_pred_f_vs_psi_ne` | Universal LAR-PCE SK predictor, repaired MSE discrepancy vector (Note 3 counterexample). |
| Section 3.3, Eq. (27) (joint Gaussian conditioning, `lines 341–354`) | `skJointMean`, `skJointCov`, `posSemidef_skJointCov`, `posDef_skJointCov`, `condDistrib_sk_eq`, `erratum_jointMean_scalar_vs_design_ne`, `exists_sk_gaussian_conditional_witness` | Regular conditional distribution via `condDistrib_multivariateGaussian`, Note 4 counterexample, and $M = 2, k = 3$ `HasLaw` witness. |
| Section 4, Eqs. (28)–(29) (`lines 362–372`) | `validationERMSE`, `validationNoiseStd`, `validationNMAE`, `abs_sub_div_le_validationNMAE`, `validationNMAE_le_validationERMSE`, `validationERMSE_le_mul_validationNMAE`, `validationNMAE_eq_zero_iff` | Global and local validation error metrics and sharp norm comparisons. |
| Section 4.1, Eq. (30), Section 4.1.2 (`lines 375–467`) | `mm1Response`, `mm1Response_eq_mm1SojournTime`, `mm1IntrinsicVar`, `mm1IntrinsicVar_strictMonoOn`, `mm1_scenario_budgets`, `neymanAlloc`, `sum_div_neymanAlloc_le`, `sum_div_eq_neymanAlloc_iff` | M/M/1 waiting time & variance formula, scenario budgets, and Cauchy–Schwarz Neyman replication optimality. |
| Section 4.2, Eq. (31) (`lines 468–520`) | `eggboxMean`, `abs_eggboxMean_le_two`, `eggboxNoiseVar`, `eggboxNoiseVar_mem_Icc`, `eggbox_truncation_card_witness`, `card_hyperbolicIndexSet_two_five_four_fifths` | 2D Eggbox surface, noise variance bounds $[1, 3]$, and hyperbolic vs. total-degree counts. |
| Section 4.3, Eq. (32) (`lines 521–574`) | `ishigamiMean`, `abs_ishigamiMean_le_of_mem_Icc`, `ishigamiNoiseStd`, `ishigamiUniformMeasure`, `integral_ishigamiMean_eq`, `card_hyperbolicIndexSet_three_four_four_fifths`, `card_hyperbolicIndexSet_three_seven_four_fifths`, `larPceSk_end_to_end_witness` | 3D stochastic Ishigami surface, uniform $[-\pi, \pi]^3$ measure, exact mean $7 / 2$, exact 3D hyperbolic basis counts, and integrated end-to-end LAR-PCE SK witness. |

## Formalization Notes

Source manuscript: J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging* (`aa_R_manuscript_clean.tex`, `arXiv:2402.10936v1`, pinned to the staged `v1` e-print).

Routine formalization hypotheses (such as $\theta > 0$, pairwise distinct design sites, full column rank of the regression matrix, $k > 0$, positive GLS residual quadratic form when concentrating out $\sigma^2$, and $L^2(\gamma^M)$ square-integrability for infinite Hermite chaos series) and minor typographical index conventions are treated quietly as standard standing assumptions rather than formalization notes. The four compiled-source statement discrepancies below affect mathematical conclusions under the paper's own standing assumptions; each is paired with a compiling counterexample on genuine carriers and a sharp amended theorem.

---

### Discrepancy 1: Unsquared Euclidean Residual Norm in Eq. (18) vs. Quadratic Programming LASSO Objective

1. **Compiled source location (`aa_R_manuscript_clean.tex`, Section 3.2, lines 247–252)**:
   - Eq. (18) (line 248) and line 251 state:
     $$\min_{\boldsymbol{\beta} \in \mathbb{R}^{\mathcal{P}}} \left(\|\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta} - \mathcal{M}(\boldsymbol{x})\|_2 + \eta \|\boldsymbol{\beta}\|_1\right), \quad \eta \in \mathbb{R}, \quad \eta \ge 0,$$
     followed by: *"The computation of the solution of the optimisation problem in Eq. (18) is a convex quadratic programming problem with linear inequality constraints..."*

2. **Mathematical explanation**:
   - Because $\|\boldsymbol{\Psi}\boldsymbol{\beta} - \boldsymbol{y}\|_2 = \sqrt{\sum_{i=1}^k (y_i - (\boldsymbol{\Psi}\boldsymbol{\beta})_i)^2}$ is an unsquared Euclidean norm (the square-root LASSO objective), the printed objective in Eq. (18) is a second-order cone program rather than a quadratic program and does not share the minimizers or soft-thresholding KKT conditions of Tibshirani's (1996) squared-error LASSO $\sum_{i=1}^k (y_i - (\boldsymbol{\Psi}\boldsymbol{\beta})_i)^2 + \eta \|\boldsymbol{\beta}\|_1$.
   - Even for $k = 1$, $\mathcal{P} = 1$, unit-norm predictor $\boldsymbol{\Psi} = (1)$, observation $y = (2)$, and penalty $\eta = 1/2 > 0$, the unsquared objective $|2 - \beta_0| + \frac{1}{2}|\beta_0|$ attains its unique global minimum at the unshrunk value $\beta_0 = 2$, whereas the squared-error LASSO objective $(2 - \beta_0)^2 + \frac{1}{2}|\beta_0|$ attains its unique global minimum at the soft-thresholded value $\beta_0 = 7/4$.

3. **Compiling Lean counterexample (`Papers/arxiv_2402_10936/LassoOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.not_isMinOn_lassoLiteralObj_eq_lassoSqObj` (together with `isMinOn_lassoLiteralObj_one_iff` and `isMinOn_lassoSqObj_one_iff`): proves on `Matrix (Fin 1) (Fin 1) ℝ` with $\boldsymbol{\Psi} = (1)$, $y = ![2]$, and $\eta = 1/2$ that `![2]` uniquely minimizes `lassoLiteralObj` while failing to minimize `lassoSqObj`, whereas `![7 / 4]` uniquely minimizes `lassoSqObj` while failing to minimize `lassoLiteralObj`, and also constructs a full-column-rank $4 \times 1$ standardized counterexample.

4. **Sharp amended formulation (`Papers/arxiv_2402_10936/LassoOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.lassoSqObj` and `Papers.arxiv_2402_10936.lassoQpObj`: formalize the squared-error LASSO objective and its split-variable $(\boldsymbol{\beta}^+, \boldsymbol{\beta}^-) \ge 0$ convex quadratic program.
   - `Papers.arxiv_2402_10936.isMinOn_lassoSqObj_iff_isLassoMinimizer`, `Papers.arxiv_2402_10936.isMinOn_lassoSqObj_iff_isMinOn_lassoQpObj`, and `Papers.arxiv_2402_10936.isMinOn_lassoSqObj_iff_kkt`: establish exact equivalence with `Matrix.IsLassoMinimizer`, exact equivalence with the nonnegative quadratic program, and the necessary and sufficient subdifferential KKT characterization.

---

### Discrepancy 2: Unmodified LAR Active-Set Updates vs. LASSO Solutions Under Sign Crossings

1. **Compiled source location (`aa_R_manuscript_clean.tex`, Section 3.2, lines 251–260)**:
   - Line 251 states that the LASSO optimization problem *"can be solved very efficiently by means of the LAR algorithm [Efron-2004]"*, and lines 253–259 specify Steps 1–5 as monotone active-set expansion ${\mathcal{A}}_{i+1} = {\mathcal{A}}_i \cup \{j\}$ up to $m = \min(\mathcal{P}, k - 1)$ predictors without the LASSO sign-restriction / variable-dropping rule.

2. **Mathematical explanation**:
   - As established by Efron, Hastie, Johnstone, and Tibshirani (*Ann. Statist.* **32**(2), 2004, Theorem 1 and Section 3.1), unmodified LAR Steps 1–5 compute the LASSO path only so long as no active coefficient crosses zero; whenever an active coordinate $\beta_j$ hits zero along the equiangular direction (which occurs when the active Gram inverse weight $w_{\mathcal{A}, j}$ has sign opposite to the current correlation sign $s_j$), LASSO requires stopping at the zero-crossing and dropping $j$ from the active set, whereas unmodified LAR continues across zero and violates the LASSO KKT sign condition $(\boldsymbol{\Psi}^\top r)_j = (\eta / 2)\,\mathrm{sgn}(\beta_j)$.
   - Concretely, on the $4 \times 3$ standardized design matrix `signCrossDesign` (mean-zero, unit-$\ell_2$-norm columns, full column rank) with response $y = (25, 1, -17, -9)^\top$, the second-step vector $\boldsymbol{\beta}_2 = (12, 6, 0)^\top$ is a genuine LASSO minimizer at $\eta = 24$ with equal residual correlations $(12, 12, 12)^\top$. At Step 3 on $\mathcal{A}_3 = \{0, 1, 2\}$, the active LAR weight vector has a strictly negative middle coordinate ($w_{\mathcal{A}_3, 1} < 0$), so advancing along $u_{\mathcal{A}_3}$ drives $\beta_{3, 1}$ across zero to $\boldsymbol{\beta}_3 = (51/2, -3, 27/2)^\top$, where residual correlations are $(3, 3, 3)^\top > 0$ while $\mathrm{sgn}(\beta_{3, 1}) = -1 \ne +1 = \mathrm{sgn}(\beta_{3, 0})$ — impossible for a LASSO minimizer at any $\eta \ge 0$.

3. **Compiling Lean counterexample (`Papers/arxiv_2402_10936/LeastAngleRegression.lean`)**:
   - `Papers.arxiv_2402_10936.not_isMinOn_lassoSqObj_signCross_step3`: proves `IsStandardizedDesign signCrossDesign`, `IsMinOn (lassoSqObj signCrossDesign signCrossResponse 24) Set.univ ![12, 6, 0]`, `larWeightVec signCrossDesign Finset.univ (fun _ ↦ 1) ⟨1, ...⟩ < 0`, and `∀ η ≥ 0, ¬ IsMinOn (lassoSqObj signCrossDesign signCrossResponse η) Set.univ β₃` for the unmodified third-step iterate $\boldsymbol{\beta}_3 = (51/2, -3, 27/2)^\top$.

4. **Sharp amended formulation (`Papers/arxiv_2402_10936/LeastAngleRegression.lean`)**:
   - `Papers.arxiv_2402_10936.isMinOn_lassoSqObj_iff_kkt` characterizes exact LASSO optimality via sign-consistent active correlations, while `Papers.arxiv_2402_10936.sum_sq_larEquiangularDir_eq_one`, `Papers.arxiv_2402_10936.mul_transpose_mulVec_larEquiangularDir`, `Papers.arxiv_2402_10936.le_larEquiangularScale_of_unit_corr`, `Papers.arxiv_2402_10936.multipleOlsEstimate_signedActiveMatrix_eq`, `Papers.arxiv_2402_10936.isLeast_larStepSize`, `Papers.arxiv_2402_10936.card_le_min_sub_one_of_isStandardizedDesign`, and `Papers.arxiv_2402_10936.posLar_witness` formalize the exact LAR equiangular geometry, step size, rank bound $\min(\mathcal{P}, k - 1)$, and a standardized $4 \times 2$ trajectory where LAR and LASSO coincide.

---

### Discrepancy 3: Generic Regression Symbol $\boldsymbol{f}(\boldsymbol{x})$ in Place of $\boldsymbol{\Psi}(\boldsymbol{x})^\top$ in Eq. (26)

1. **Compiled source location (`aa_R_manuscript_clean.tex`, Section 3.3, lines 334–338)**:
   - Eq. (26) writes the Universal LAR-PCE SK mean-squared error with
     $$\boldsymbol{\gamma} = \boldsymbol{f}(\boldsymbol{x}) - \boldsymbol{\Psi}^\top \left[\hat{\boldsymbol{\Sigma}}_{\mathcal{Z}} + \hat{\boldsymbol{\Sigma}}_\varepsilon\right]^{-1} \hat{\boldsymbol{\Sigma}}_{\mathcal{Z}}(\boldsymbol{x}, \cdot),$$
     retaining $\boldsymbol{f}(\boldsymbol{x})$ from Eq. (11) even though the design matrix in Eqs. (24)–(26) has been specialized to the selected PCE basis $\boldsymbol{\Psi}$ (see line 317: *"where the information matrix $\mathbf{F}$ is simply replaced by the optimal trend matrix $\boldsymbol{\Psi}$"*).

2. **Mathematical explanation**:
   - In Universal Stochastic Kriging with trend design matrix $\boldsymbol{\Psi}_{i, j} = \Psi_{\boldsymbol{\alpha}_j}(\boldsymbol{x}^{(i)})$ and predictor $\hat{\mathcal{M}}^{PCE\,SK}(\boldsymbol{x}) = \boldsymbol{\Psi}(\boldsymbol{x})\hat{\boldsymbol{\beta}} + \hat{\boldsymbol{\Sigma}}_{\mathcal{Z}}(\boldsymbol{x}, \cdot)^\top [\hat{\boldsymbol{\Sigma}}_{\mathcal{Z}} + \hat{\boldsymbol{\Sigma}}_\varepsilon]^{-1}(\overline{\mathcal{M}} - \boldsymbol{\Psi}\hat{\boldsymbol{\beta}})$, the unbiasedness constraint for linear weights $\boldsymbol{\lambda}^\top \overline{\mathcal{M}}$ is $\boldsymbol{\Psi}^\top \boldsymbol{\lambda} = \boldsymbol{\Psi}(\boldsymbol{x})^\top$. Consequently, the variance-inflation discrepancy vector must use $\boldsymbol{\Psi}(\boldsymbol{x})^\top$; substituting a distinct vector $\boldsymbol{f}(\boldsymbol{x}) \ne \boldsymbol{\Psi}(\boldsymbol{x})^\top$ produces the wrong predictive MSE whenever $\hat{\boldsymbol{\Sigma}}_{\mathcal{Z}} + \hat{\boldsymbol{\Sigma}}_\varepsilon$ is positive definite and $\boldsymbol{\Psi}$ has full column rank.

3. **Compiling Lean counterexample (`Papers/arxiv_2402_10936/StochasticKrigingOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.erratum_larpce_mse_pred_f_vs_psi_ne`: proves on $M = 2, k = 3$ with non-collinear sites `triPts`, full-rank design `Psi = affineDesign triPts`, positive-definite Gaussian correlation `Sigma_Z = gaussianCorrelationMatrix triPts 1`, and positive-definite diagonal intrinsic noise covariance `Sigma_eps = skDiagNoiseCov (fun _ ↦ 2) (fun _ ↦ 1)` that evaluating `skLiteralMSE` with `f = ![2, 0, 0] ≠ Psi.row 0` disagrees with the Universal Kriging variance `krigingVariance (skTotalCov Sigma_Z Sigma_eps) Psi 1 1 (Psi.row 0) c`.

4. **Sharp amended formulation (`Papers/arxiv_2402_10936/StochasticKriging.lean` & `StochasticKrigingOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.skDiscrepancy` and `Papers.arxiv_2402_10936.skMSE` define the discrepancy vector $\boldsymbol{\zeta}(\boldsymbol{x}) = \boldsymbol{\psi} - \boldsymbol{\Psi}^\top (\boldsymbol{\Sigma}_{\mathcal{Z}} + \boldsymbol{\Sigma}_\varepsilon)^{-1}\boldsymbol{c}$ consistently with the evaluated PCE basis vector $\boldsymbol{\psi} = \boldsymbol{\Psi}(\boldsymbol{x})^\top$, and `Papers.arxiv_2402_10936.skMSE_eq_krigingVariance`, `Papers.arxiv_2402_10936.skPred_blup_mse_le`, and `Papers.arxiv_2402_10936.skPred_blup_mse_eq_iff` prove exact Gauss–Markov BLUP optimality and uniqueness.

---

### Discrepancy 4: Joint Multivariate Gaussian Mean Vector in Section 3.3 (Eq. (27))

1. **Compiled source location (`aa_R_manuscript_clean.tex`, Section 3.3, lines 341–354)**:
   - Lines 341–345 (Eq. (27)) state that $(\mathcal{M}(\boldsymbol{x}), \overline{\mathcal{M}}(\boldsymbol{x}^{(1)}), \ldots, \overline{\mathcal{M}}(\boldsymbol{x}^{(k)})) \sim \mathcal{N}_{k+1}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with mean vector
     $$\boldsymbol{\mu} = \left(\mathcal{M}(\boldsymbol{x}),\, \boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta}\right) \in \mathbb{R}^{k+1},$$
     and conclude on line 353 that Eq. (19) coincides with the conditional expectation $\mathbb{E}[\mathcal{M}(\boldsymbol{x}) \mid \overline{\mathcal{M}}]$.

2. **Mathematical explanation**:
   - Under the stochastic Kriging model $\mathcal{M}(\boldsymbol{x}) = \boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta} + \mathcal{Z}(\boldsymbol{x})$ and $\overline{\mathcal{M}}(\boldsymbol{x}^{(i)}) = (\boldsymbol{\Psi}\boldsymbol{\beta})_i + \mathcal{Z}(\boldsymbol{x}^{(i)}) + \bar{\varepsilon}(\boldsymbol{x}^{(i)})$ with zero-mean $\mathcal{Z}$ and $\bar{\varepsilon}$, the deterministic mean of the first coordinate $\mathcal{M}(\boldsymbol{x})$ is the scalar $\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta} \in \mathbb{R}$ (not the random variable $\mathcal{M}(\boldsymbol{x})$ itself), and the mean of the $k$ site averages $\overline{\mathcal{M}}$ is the design trend vector $\boldsymbol{\Psi}\boldsymbol{\beta} \in \mathbb{R}^k$ evaluated at the experimental design points $\boldsymbol{x}^{(1)}, \ldots, \boldsymbol{x}^{(k)}$ (not the scalar $\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta} \in \mathbb{R}$ evaluated at the query point $\boldsymbol{x}$). Using a constant broadcast of $\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta}$ across the $k$ observed coordinates yields $\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta} + \boldsymbol{\Sigma}_{\mathcal{Z}}(\boldsymbol{x}, \cdot)^\top [\boldsymbol{\Sigma}_{\mathcal{Z}} + \boldsymbol{\Sigma}_\varepsilon]^{-1}(\overline{\mathcal{M}} - (\boldsymbol{\Psi}(\boldsymbol{x})\boldsymbol{\beta})\mathbf{1}_k)$ instead of Eq. (19).

3. **Compiling Lean counterexample (`Papers/arxiv_2402_10936/StochasticKrigingOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.erratum_jointMean_scalar_vs_design_ne`: proves on $M = 2, k = 3$ with `triPts`, `Psi = affineDesign triPts`, `Sigma_Z = gaussianCorrelationMatrix triPts 1`, and unit diagonal intrinsic noise `Sigma_eps = skDiagNoiseCov (fun _ ↦ 1) (fun _ ↦ 1)` that replacing the site mean vector `Psi *ᵥ beta` in `skJointMean` by the query-trend broadcast `fun _ ↦ psi ⬝ᵥ beta` produces a conditional Gaussian mean strictly unequal to `knownTrendSkPred` (Eq. (19)).

4. **Sharp amended formulation (`Papers/arxiv_2402_10936/StochasticKrigingOptimality.lean`)**:
   - `Papers.arxiv_2402_10936.skJointMean` pairs $\mu_x = \boldsymbol{\psi}^\top \boldsymbol{\beta} \in \mathbb{R}$ with $\boldsymbol{\mu}_{\mathrm{sites}} = \boldsymbol{\Psi}\boldsymbol{\beta} \in \mathbb{R}^k$, and `Papers.arxiv_2402_10936.condDistrib_sk_eq` (instantiated in `Papers.arxiv_2402_10936.exists_sk_gaussian_conditional_witness`) proves via `TauCeti.Probability.condDistrib_multivariateGaussian` that the regular conditional distribution of $\mathcal{M}(\boldsymbol{x})$ given $\overline{\mathcal{M}}$ is almost everywhere univariate Gaussian with mean `knownTrendSkPred` (Eq. (19)) and variance `knownTrendSkMSE` (Eq. (20)).

## Source & Attribution

- **Title**: *Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging*
- **Author(s)**: José Carlos García-Merino, Carmen Calvo-Jurado, Enrique García-Macías
- **Copyright**: Copyright © 2024 José Carlos García-Merino, Carmen Calvo-Jurado, Enrique García-Macías (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10936 (`arXiv:2402.10936v1`); DOI: https://doi.org/10.1016/j.cam.2024.115794; Journal of Computational and Applied Mathematics (2024), 115794
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
