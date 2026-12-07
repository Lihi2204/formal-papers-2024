# Formalization of `arXiv:2401.16250`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Efficient solution of ill-posed integral equations through averaging* by Michael Griebel and Tim Jahn.

## Source & Attribution

- **Title**: *Efficient solution of ill-posed integral equations through averaging*
- **Author(s)**: Michael Griebel, Tim Jahn
- **Copyright**: `\copyrightyear{31th March 2025}` (Original paper copyright © 2025 the author(s))
- **Source**: https://arxiv.org/abs/2401.16250v5 (`arXiv:2401.16250v5`, originally posted January 2024; `v2` accepted manuscript 2025); DOI: https://doi.org/10.1093/imanum/draf038; *IMA Journal of Numerical Analysis* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Namespace**: Every declaration lives in `namespace Papers.arxiv_2401_16250`, re-exported via `Papers/arxiv-2401.16250.lean`.
- **Canonical carriers**: Built directly on `Lp ℝ 2 unitIccMeasure` and `hilbertSchmidtIntegralCLM` (`PaperLib.Analysis.IntegralEquation.Compact`), `Quadrature.compositeMidpointSum` (`PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint`), `ContinuousLinearMap.singularValue` (`TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic`), `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero` (`TauCeti.Analysis.Fourier.SineSeries`), `EuclideanSpace ℝ (Fin m)`, and Mathlib measure-theoretic expectation.
- **Formalized coverage**: All mathematical definitions, assumptions, lemmas, propositions, theorems, regularity/discretization remarks, and Algorithm 1 from Sections 1–3, Section 4 (Algorithm 1), and the Appendix of `coarse.tex` are formalized with zero `sorry`s. Empirical simulation plots/tables in Section 4 (Numerical Experiments) and qualitative outlook prose in Section 5 (Concluding Remarks) contain no mathematical theorems and are outside the formalization scope.

## Formalization Notes

- **Missing $f \in (\ker K)^\perp$ (or injectivity of $K$) condition in Theorems 7 and 8 (`arXiv:2401.16250v5`)**:
  - **Locations**: Theorem 7 (`coarse.tex:405-412`, together with the expansion $f = \sum_{j=1}^{\infty} (f, v_j) v_j$ at `coarse.tex:1078`) and Theorem 8 (`coarse.tex:426-433`, inheriting the deterministic tail bound at `coarse.tex:1182`).
  - **Issue**: Both theorems state only Assumption 1 (`coarse.tex:313-318`), requiring $K_m$ to have full rank and $\kappa \in C^2([0, 1]^2)$, without assuming that the continuous Fredholm operator $K : L^2([0, 1]) \to L^2([0, 1])$ is injective or that $f \in (\ker K)^\perp$. When $\ker K \neq \{0\}$, the right singular functions $(v_j)_{j \ge 1}$ span only $(\ker K)^\perp$, whereas every discrete quadrature estimator $\tilde{f}^\delta_{k, m}$ (respectively $\overline{\tilde{f}}^\delta_{k, m_o}$) lies in $\operatorname{span}\{\kappa(\xi_{lm}, \cdot)\} \subset (\ker K)^\perp$. For any $f \in \ker K \setminus \{0\}$, the root-mean-square error is at least $\|f\| > 0$, while all $(f, v_j)$ vanish and the right-hand side vanishes as $m \to \infty$ (respectively $m_o \to \infty$).
  - **Counterexamples (standard Lean axioms)**:
    - `Papers.arxiv_2401_16250.counterexample_literal_theorem4` (`ErrataCounterexamples.lean`): constructs the infinite-rank $C^\infty([0, 1]^2)$ kernel `nonInjectiveC2Kernel` ($\kappa(x, y) = \sum_{n=0}^{\infty} 100^{-n} u_n(x) v_{2n+1}(y)$), verifies full Assumption 1 (`IsFullRankC2Kernel`) at $m = 10^6$, $1 \le J_m$, noise level $\delta = 1 > 0$, and standard Rademacher white noise, and proves that for $f = \text{sinBasisL2 } 0 \in \ker K$ ($\|f\| = 1$), the literal right-hand side of Theorem 7 is strictly less than $1 \le \sqrt{\mathbb{E}\|\tilde{f}^\delta_{1, m} - f\|^2}$.
    - `Papers.arxiv_2401_16250.counterexample_literal_theorem6` (`ErrataCounterexamples.lean`): proves the analogous strict violation for Theorem 8 on `nonInjectiveC2Kernel` at $m = 2 \cdot 10^6$, $o = 2$, $m_o = 10^6$, $1 \le J_{m_o}$, $\delta = 1 > 0$, and $f = \text{sinBasisL2 } 0 \in \ker K$.
  - **Repairs and intended-domain non-vacuity witnesses**:
    - Exact paper bounds on $(\ker K)^\perp$: `Papers.arxiv_2401_16250.general_estimator_error_bound_mem_ker_orthogonal` (`GeneralTheorem4.lean`) and `Papers.arxiv_2401_16250.general_averaged_estimator_error_bound_mem_ker_orthogonal` (`GeneralTheorem6.lean`), along with injective corollaries (`general_estimator_error_bound_of_injective`, `general_averaged_estimator_error_bound_of_injective`) and spectral-gap specializations (`general_estimator_error_bound_of_spectral_gap`, `general_averaged_estimator_error_bound_of_spectral_gap`).
    - Unconditional bounds for arbitrary $f \in L^2([0, 1])$: `Papers.arxiv_2401_16250.general_estimator_error_bound_unconditional` (`GeneralTheorem4.lean`) and `Papers.arxiv_2401_16250.general_averaged_estimator_error_bound_unconditional` (`GeneralTheorem6.lean`), adding the kernel projection term $\|P_{\ker K} f\|$.
    - Joint intended-domain non-vacuity witnesses: `Papers.arxiv_2401_16250.theorem4_injective_nonvacuity_witness` and `Papers.arxiv_2401_16250.theorem6_injective_nonvacuity_witness` (`ErrataCounterexamples.lean`), instantiated on the injective $C^\infty$ full-rank kernel `injectiveC2Kernel` with $f = v_0 + \frac{1}{2} v_1 \neq 0$.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2401.16250.lean` | Umbrella re-export of all 18 submodules |
| `NoiseModel.lean` | Discrete white-noise model ((2.4)), Rademacher product-measure witness, block averaging, and second-moment identities ((3.26)) |
| `ApproxEigenvector.lean` | Compact positive semi-definite approximate eigenvector bounds (Lemma 5, (3.17), (3.18)) and infinite-dimensional witness |
| `Deriv2Operator.lean` | `deriv2` kernel `\kappa(x, y) = \min(x(1-y), y(1-x))`, continuous sine SVD (Lemma 2), and general semi-discrete SVD (Proposition 1, (2.11)) |
| `Deriv2DiscreteSVD.lean` | Uniform interior grid, piecewise linear hat basis, exact discrete SVD of `K_m` for `deriv2` (Lemma 2), and Fourier-discrete inner products |
| `Deriv2Regularity.lean` | Source sets `\mathcal{X}_{s,\rho}`, $C^1$/$C^2$ regularity, projection `deriv2Proj` onto `\mathcal{N}(K_m)^\perp`, and discretization bounds ((A.1), Remark 1) |
| `Deriv2Estimators.lean` | Spectral cut-off and block-averaged estimators for `deriv2`, exact variance-bias-discretization decomposition ((3.3)), and explicit bounds ((3.4)) |
| `Deriv2Minimax.lean` | Admissible averaging set `O_{m,\delta,\rho}` ((3.5)), minimax averaging equivalence (Theorem 3, (3.6)), and concrete Rademacher witness |
| `FredholmQuadrature.lean` | Assumption 1 ((3.10)), midpoint grid, Fredholm operator `K`, quadrature matrix `A_m`, normalized design matrix `S_m`, and semi-discrete operators `K_m`, `Q_m` |
| `QuadratureSVD.lean` | Proposition 9, Courant–Fischer perturbation bounds, and singular value approximation (Lemma 4) |
| `SpectralMultiplicity.lean` | Spectral multiplicity intervals `\psi_\pm`, spectral gaps `c_j`, maximal multiplicities `M_i`, cutoff count `J_m` ((3.21)), and `IsRightSingularFamily` |
| `ApproxSingularFunctions.lean` | Approximate singular functions `\tilde{v}_{jm}` ((3.12)), membership in `(\ker K)^\perp`, approximate orthonormality ((3.22)), and approximate eigenfunction residual bound |
| `SingularBasis.lean` | Unconditional `IsRightSingularFamily` existence on `(\ker K)^\perp` and eigenprojection bounds ((3.23)) |
| `GramianProjection.lean` | Projected approximate singular functions `P\tilde{v}_{jm}`, Gershgorin Gramian bound, and subspace projection comparison |
| `GeneralTheorem4.lean` | Quadrature spectral cut-off estimator `\tilde{f}^\delta_{k,m}` ((3.13)), error decomposition ((3.24)), and Theorem 7 (unconditional, on `(\ker K)^\perp`, injective, and spectral-gap forms) |
| `GeneralTheorem6.lean` | Block-averaged quadrature estimator `\overline{\tilde{f}}^\delta_{k,m_o}` ((3.25)), $C^2$ averaging bias, and Theorem 8 |
| `SmoothKernelExamples.lean` | Explicit $C^\infty([0, 1]^2)$ full-rank cosine–sine Fredholm kernels (`injectiveC2Kernel` and `nonInjectiveC2Kernel`) |
| `ErrataCounterexamples.lean` | Formalized counterexamples to literal Theorems 7 and 8 without `f \in (\ker K)^\perp`, plus joint non-vacuity witnesses on `injectiveC2Kernel` |
| `AdaptiveDiscrepancy.lean` | Adaptive discrepancy principle (Section 3.3: (3.26), exact `deriv2` residual, (3.28), (3.29)) and multiscale Algorithm 1 |

## Paper-to-Lean Correspondence

| Paper Item (`coarse.tex`) | Primary Lean Declarations (`Papers.arxiv_2401_16250.*`) |
| --- | --- |
| White-noise model ((2.4), L124) | `IsStandardWhiteNoise`, `noisyData`, `isStandardWhiteNoise_rademacherWhiteNoise` |
| Proposition 1 (L168–176) & (2.11) | `semiDiscrete_svd_of_designMatrix_eig`, `semiDiscrete_estimator_eq_sum_kernelSliceL2` |
| Lemma 2 (L184–198) | `sinBasisL2`, `deriv2Op_sinBasisL2`, `singularValue_deriv2Op`, `deriv2SemiDiscreteOp_apply_v`, `deriv2DiscreteV_eq_sum_kernelSliceL2` |
| Remark 1 (L244–250) | `norm_sub_deriv2Proj_sq_le`, `norm_sub_deriv2Proj_sq_le_secondDeriv`, `norm_sub_deriv2Proj_sq_le_of_gt_five_fourths` |
| Theorem 3 (L276–290, (3.5), (3.6)) | `deriv2AdmissibleAvgSet`, `deriv2_averaging_minimax_equiv`, `deriv2_averaging_minimax_equiv_witness` |
| Assumption 1 (L313–318, (3.10)) | `IsC2KernelBound`, `kernelC2Const`, `IsFullRankC2Kernel` |
| Proposition 9 (L859–861) | `singularValue_normSemiDiscreteAdjOp_eq_sqrt_eigenvalues₀` |
| Lemma 4 (L352–358) | `abs_sq_singularValue_sub_quadSingVal_sq_le` |
| Lemma 5 (L360–369, (3.17), (3.18)) | `sInf_abs_eigenvalue_sub_le_div`, `norm_mul_sInf_abs_eigenvalue_sub_le`, `approx_eigenvector_proj_bound` |
| Spectral multiplicity & $J_m$ (L370–384, (3.21)) | `specGroupMin`, `specGroupMax`, `specGap`, `specMaxMult`, `BelowSpectralCutoff`, `approxCutoffCount` |
| Lemma 6 (L390–399, (3.22), (3.23)) | `abs_inner_approxSingFun_sub_ite_le`, `norm_fredholmOp_sq_approxSingFun_sub_le`, `inner_approxSingFun_proj_bounds` |
| Theorem 7 (L405–412) | `general_estimator_error_bound_unconditional`, `general_estimator_error_bound_mem_ker_orthogonal`, `general_estimator_error_bound_of_injective`, `general_estimator_error_bound_of_spectral_gap`, `counterexample_literal_theorem4`, `theorem4_injective_nonvacuity_witness` |
| Theorem 8 (L426–433) | `general_averaged_estimator_error_bound_unconditional`, `general_averaged_estimator_error_bound_mem_ker_orthogonal`, `general_averaged_estimator_error_bound_of_injective`, `general_averaged_estimator_error_bound_of_spectral_gap`, `counterexample_literal_theorem6`, `theorem6_injective_nonvacuity_witness` |
| Section 3.3 (L445–500, (3.26), (3.28), (3.29)) | `integral_norm_sq_blockAverage_noisyData_sub`, `integral_norm_sq_fineGridBlockAverage_noisyData_sub`, `deriv2_residual_sq_eq_spectralTailResidualSq`, `deriv2AveragedEstimator_residual_sq_eq`, `general_quadrature_residual_norm_le`, `discrepancyCutoff` |
| Algorithm 1 (L576–594) | `multiscaleDiscrepancyStep`, `multiscaleDeriv2Estimator`, `multiscaleGeneralEstimator`, `multiscaleDiscrepancyStep_is_first_local_max` |
