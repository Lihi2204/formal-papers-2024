# Finite Sample Analysis and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression (`arXiv:2405.02462v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karthik Duraisamy, *Finite Sample Analysis and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression* (`arXiv:2405.02462v2`, 2024-05-03; active LaTeX source: `ex_article.tex`).

## Formalization Notes

This note records verified mathematical discrepancies found while formalizing Karthik Duraisamy, *Finite Sample Analysis and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression* (`arXiv:2405.02462v2`, compiled source `ex_article.tex`). Each item is repairable, has both a formal counterexample (in [`Errata.lean`](Papers/arxiv_2405_02462/Errata.lean) or [`GeneralizationBounds.lean`](Papers/arxiv_2405_02462/GeneralizationBounds.lean)) and a sharp repaired formal theorem proved under standard Lean axioms.

### 1. Missing Factor `m` on the Multi-Output Training Noise Term (Theorem 2.1)

- **Location**: `ex_article.tex:66` (Theorem 2.1) and proof line `88`.
- **Printed statement**:
  `𝔼[ℓ] = ‖W₁ - W₀‖_F² ((1 - η)² + η² (n + 1) / N) + σ² (m + η² n / N)`.
- **Issue**: Line 88 evaluates `𝔼[Zᵀ Z]` as `I_N` instead of `m I_N` for `Z ∈ ℝ^{m × N}` with i.i.d. standard normal entries, dropping the output dimension factor `m` on `σ² η² n / N`. The scalar specialization (`m = 1`, Equation (2.1) at line 100) is unaffected.
- **Counterexample**: `Papers.arxiv_2405_02462.counterexample_thm_ee_multiOutput_noise` (`Errata.lean`) proves on `gdCanonicalMeasure 2 1 1` (`m = 2, n = 1, N = 1, W₀ = W₁ = 0, η = 1, σ = 1`) that `∫ ω, gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂P = 4 ≠ 3`.
- **Formalization**: `Papers.arxiv_2405_02462.expected_gdPointwiseLoss` (`ExpectedError.lean`) proves for all `m n : ℕ` and `0 < N`:
  `𝔼[ℓ] = ‖W₁ - W₀‖_F² ((1 - η)² + η² (n + 1) / N) + m σ² (1 + η² n / N)`.

### 2. Prose Noise-Scale Typo `σ² z_i` vs. `σ z_i` (Theorem 2.1, Theorem 3.1, Theorem 4.1)

- **Location**: `ex_article.tex:65` (Theorem 2.1), `ex_article.tex:163` (Theorem 3.1), and `ex_article.tex:333` (Theorem 4.1).
- **Printed statement**: Theorem hypotheses state `y_i = W₁ x_i + σ² z_i` (or `w₁ᵀ x_i + σ² z_i`) with `z_i ∼ 𝒩(0, I)` (and write `z_i ∈ ℝ^m` even when `m = 1` in Theorems 3.1 and 4.1).
- **Issue**: Section 1 (`ex_article.tex:52`) specifies `p(y_i | x_i) = 𝒩(y_i; W₁ x_i, σ² I)`, and all proofs (`ex_article.tex:74–78, 84, 280, 373, 426, 433`) use `y_i = W₁ x_i + σ z_i`. Literal `σ² z_i` scales every `σ²` term to `σ⁴` and every `σ⁴` term to `σ⁸`.
- **Counterexamples**:
  - `Papers.arxiv_2405_02462.counterexample_thm_ee_sigma_sq_noise` (`Errata.lean`, at `σ = 2, m = n = N = 1`, `W₀ = W₁ = 0, η = 1`): true expectation under `σ² z_i` training noise is `20 ≠ 8` (with `σ ẑ` test noise) and `32 ≠ 8` (with `σ² ẑ` test noise), whereas `σ² (1 + η² n / N) = 8`.
  - `Papers.arxiv_2405_02462.counterexample_thm_bb_sigma_sq_variance` (`Errata.lean`, at `σ = 2, n = N = 1, w₀ = w₁ = 0, η = 1`): true variance under `σ² z_i` training noise is `6944` (with `σ ẑ`) and `8192` (with `σ² ẑ`), both strictly exceeding `gdVarianceBound 0 0 2 1 = 512`.
  - `Papers.arxiv_2405_02462.counterexample_thm_lsq_sigma_sq_noise` (`Errata.lean`, at `σ = 2, n = 1, N = 3, w₀ = w₁ = 0`): true expectation under `σ² z_i` training noise is `20 ≠ 8` (with `σ ẑ`) and `32 ≠ 8` (with `σ² ẑ`), whereas `σ² (1 + n / (N - n - 1)) = 8`.
- **Formalization**: `linearResponse` and `scalarLinearResponse` (`Defs.lean`) formalize `W₁ x_i + σ z_i` (`y_i = w₁ᵀ x_i + σ z_i` with scalar `z_i` when `m = 1`), matching Section 1 and all proofs.

### 3. Wishart Distribution Notation for Rectangular `ΔW` (Proof of Theorem 2.1)

- **Location**: `ex_article.tex:79–80`.
- **Printed statement**: `ΔW ∼ 𝒲(η(W₁ - W₀), (η²/N)(n + 1)(W₁ - W₀)ᵀ(W₁ - W₀))`.
- **Issue**: `ΔW ∈ ℝ^{m × n}` is in general a rectangular (non-symmetric) matrix, includes noise `σ (η / N) Z Xᵀ`, and even for `m = n = N = 1` does not concentrate on symmetric positive semidefinite matrices (`TauCeti.Probability.ae_posSemidef_wishartGramMeasure`). The actual Wishart random matrix appearing in lines 88–92 is `Q = X Xᵀ ∼ 𝒲_n(N, I_n)`.
- **Counterexamples**: `Papers.arxiv_2405_02462.counterexample_gdWeightUpdate_not_ae_posSemidef` (for `(m, n, N) = (1, 1, 1), σ = 1`, `ΔW` fails `PosSemidef` with positive probability) and `counterexample_gdWeightUpdate_zero_noise_not_ae_posSemidef` (`σ = 0`, `W₀ = 1, W₁ = 0`, `ΔW` fails `PosSemidef` with probability `1`) in `Errata.lean`.
- **Formalization**: `ExpectedError.lean` works directly with `sampleGramMatrix X = X * Xᵀ` and proves `hasLaw_wishartGram_sampleGramMatrix` (`wishartGramMeasure N 1`).

### 4. Fixed-`N` Large-`n` Asymptotic Constant in Equation (3.3)

- **Location**: `ex_article.tex:183–186` (Equation (3.3)).
- **Printed statement**: "For large `n`, we have `ℓ ≤ (n / N) (1 + √(2 / δ)) ‖w₁ - w₀‖²`."
- **Issue**: From Equation (3.2) (`ex_article.tex:176–179`), the exact Chebyshev upper-bound factor is `noiselessBoundFactor n N δ = (n + 1) / N + √(((90 + 48 n + 6 n²) / N³ + (20 + 10 n + 2 n²) / N²) / δ)`. For any fixed finite sample count `N > 0` and `δ > 0`, `noiselessBoundFactor n N δ / (n / N)` converges as `n → ∞` to `1 + √((2 + 6 / N) / δ)`, which strictly exceeds `1 + √(2 / δ)`. The coefficient `1 + √(2 / δ)` emerges only after taking the iterated limit `N → ∞` (or a joint `n, N → ∞` limit).
- **Formal results**: `Papers.arxiv_2405_02462.tendsto_noiselessBoundFactor_div_ratio`, `lt_noiselessBoundFactor_fixed_N_limit`, and `tendsto_noiselessBoundFactor_iterated_limit` (`GeneralizationBounds.lean`).

### 5. Boundary Endpoints in Theorem 4.1 and Section 2 Preview

- **Location**: `ex_article.tex:108, 111` (Section 2 preview) and `ex_article.tex:336, 337, 340` (Theorem 4.1).
- **Printed statements**:
  - `1 ≤ N ≤ n - 1` (line 336) and `2 ≤ N ≤ n - 1` (line 108) for under-parametrized `𝔼[ℓ]`.
  - `n + 1 ≤ N` (lines 111, 337) for over-parametrized `𝔼[ℓ]`.
  - `n ≥ N + 3` (line 340) for under-parametrized `𝔼[ℓ²]`.
- **Issue**: When `σ ≠ 0`, the Inverse-Wishart factors `1 / (n - N - 1)`, `1 / (N - n - 1)`, and `1 / (n - N - 3)` diverge on the endpoints `N = n - 1`, `N = n + 1`, and `n = N + 3`, and the loss (or squared loss) fails Lebesgue integrability (`InverseWishartMoments.lean`). Note that line 338 already correctly states the strict inequality `N > n + 3`.
- **Counterexamples**:
  - `Papers.arxiv_2405_02462.counterexample_thm_lsq_under_first_boundary` (`Errata.lean`): `¬ Integrable` for `lsqScalarPointwiseLoss` at `(n, N) = (2, 1)`, `σ = 1`.
  - `Papers.arxiv_2405_02462.counterexample_thm_lsq_over_first_boundary` (`Errata.lean`): `¬ Integrable` for `lsqScalarPointwiseLoss` at `(n, N) = (1, 2)`, `σ = 1`.
  - `Papers.arxiv_2405_02462.counterexample_thm_lsq_under_second_boundary` (`Errata.lean`): `¬ Integrable` for `lsqScalarPointwiseLoss ^ 2` at `(n, N) = (4, 1)`, `σ = 1`.
- **Repairs**: `LeastSquares.lean` and `LeastSquaresOver.lean` prove the exact noisy expectations and second moments under the sharp strict inequalities `N + 1 < n`, `n + 1 < N`, `N + 3 < n`, and `n + 3 < N`, as well as the noiseless (`σ = 0`) extensions on `N ≤ n` (`0 < n`) and `n ≤ N`.

## Source & Attribution

- **Title**: *Finite Sample Analysis and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression*
- **Author(s)**: Karthik Duraisamy
- **Copyright**: Copyright © 2024 Karthik Duraisamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02462 (`arXiv:2405.02462v2`, math.ST)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

All formal statements use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Weight matrices `Matrix (Fin m) (Fin n) ℝ` with real Frobenius norm `TauCeti.Analysis.Matrix.Frobenius` and scalar weights `EuclideanSpace ℝ (Fin n)`.
- Matrix-normal design and noise `TauCeti.Probability.matrixNormalMeasure 0 1 1`, Gaussian covariates `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`, scalar noise `ProbabilityTheory.gaussianReal 0 1`.
- Wishart and Inverse-Wishart distributions `TauCeti.Probability.wishartGramMeasure`, `nonsingularWishartMeasure`, `inverseWishartMeasure`, and `PaperLib/Probability/Distributions/InverseWishartMoments.lean`.
- Moore–Penrose pseudoinverse `Matrix.pinv` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), Haar orthogonal and Stiefel measures `Matrix.stiefelHaarProb` (`PaperLib.Optimization.MatrixCompletion.Basic`), `orthogonalHaarProbMeasure`, and `grassmannianMeasure` (`PaperLib.MeasureTheory.Geometric.GrassmannianMeasure`), plus `TauCeti.Probability.uniformSphereMeasure`.

## Module Map

### Supporting Reusable Infrastructure

- [`PaperLib/Probability/Distributions/InverseWishartMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/InverseWishartMoments.lean): General Inverse-Wishart first and second entrywise and trace moments, sharp integrability thresholds (`p + 1 < ν` and `p + 3 < ν`), non-integrability counterexamples on the boundary, and `matrixNormalMeasure 0 1 1` sample-Gram corollaries.

### Paper Formalization (`namespace Papers.arxiv_2405_02462`)

- [`Papers/arxiv-2405.02462.lean`](Papers/arxiv_2405_02462/): Root export module re-exporting all 11 paper modules below.
- [`Defs.lean`](Papers/arxiv_2405_02462/Defs.lean): Linear regression data model (`linearResponse`, `scalarLinearResponse`), `sampleGramMatrix`, `empiricalMseLoss` and exact quadratic gradient expansion, single-step update `gdWeightUpdate`/`gdUpdatedWeights`, pointwise and systematic losses (`gdPointwiseLoss`, `gdScalarPointwiseLoss`, `gdSystematicLoss`), optimal step sizes (`optimalStepSize`, `scalarOptimalStepSize`, `noiselessOptimalStepSize`), `gdVarianceBound`, centered Moore–Penrose least squares (`lsqWeights`, `lsqScalarWeights`, `lsqPointwiseLoss`, `lsqScalarPointwiseLoss`) with minimum-Frobenius-norm optimality (`norm_sq_lsqWeights_sub_le`, `norm_sq_lsqWeights_sub_eq_iff`), and product-law / i.i.d. characterizations (`hasLaw_four_prod`, `hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun`, `hasLaw_stdGaussian_iff_iIndepFun`).
- [`GaussianMoments.lean`](Papers/arxiv_2405_02462/GaussianMoments.lean): Univariate standard-Gaussian moments (`integral_pow_{one,two,three,four,six,eight}_gaussianReal_zero_one`), polynomial monomial integrability, `outerProd` API, and second-/fourth-order Gaussian moments (`integral_outerProd_sq_stdGaussian`, `integral_outerProd_mul_outerProd_stdGaussian`, `integral_sq_quadForm_stdGaussian`, `integral_norm_pow_four_stdGaussian`, `integral_quadForm_mul_inner_smul_stdGaussian`).
- [`GaussianHigherMoments.lean`](Papers/arxiv_2405_02462/GaussianHigherMoments.lean): Affine quartic norm expectation (`integral_norm_pow_four_affine_stdGaussian` in full rectangular generality), spectral diagonalization for sextic/octic symmetric quadratic forms (`integral_sq_quadForm_mul_norm_sq_stdGaussian`, `integral_sq_quadForm_mul_norm_pow_four_stdGaussian`), cubic outer-product expectation (`integral_outerProd_cube_stdGaussian`, `integral_norm_pow_four_mul_sq_inner_stdGaussian`), and Inverse-Wishart sample-Gram trace moments (`integral_{trace,trace_sq,sq_trace}_inv_{mul_transpose,transpose_mul}_matrixNormal`).
- [`OrthonormalMoments.lean`](Papers/arxiv_2405_02462/OrthonormalMoments.lean): Stiefel Haar column moments (`integral_{sq_inner,pow_four_inner,sq_inner_mul_sq_inner}_stiefelHaarProb`), uniform sphere moments, and full orthogonal group `O(n)` Haar identification, right-invariance, and column moments (`orthogonalHaarProb_eq_orthogonalHaarProbMeasure`, `integral_{sq_inner,pow_four_inner,sq_inner_mul_sq_inner}_orthogonalHaarProb`).
- [`Errata.lean`](Papers/arxiv_2405_02462/Errata.lean): Canonical product probability spaces (`gdCanonicalSpace`/`gdCanonicalMeasure`, `scalarCanonicalSpace`/`scalarCanonicalMeasure`), intended-domain joint non-vacuity witnesses (`witness_multiOutput_gd_intended_domain`, `witness_lsq_underparametrized_intended_domain`, `witness_lsq_overparametrized_intended_domain`, `witness_gd_bound_intended_domain`), and all 9 counterexamples for repaired formalization notes.
- [`ExpectedError.lean`](Papers/arxiv_2405_02462/ExpectedError.lean): Section 2 quadratic sample-Gram identities (`integral_trace_mul_sampleGramMatrix`, `integral_sq_trace_sampleGramMatrix`, `integral_trace_sampleGramMatrix_sq`, `integral_trace_mul_sampleGramMatrix_sq`), Wishart law of `sampleGramMatrix` (`hasLaw_wishartGram_sampleGramMatrix`), Theorem 2.1 repaired multi-output expectation (`expected_gdPointwiseLoss`), scalar Equation (2.1) (`expected_gdScalarPointwiseLoss`), noiseless systematic error (`expected_gdSystematicLoss`), and global optimal step-size minimization (`gdExpectedErrorFormula_ge_optimalStepSize`, `gdScalarExpectedErrorFormula_ge_scalarOptimalStepSize`, `gdExpectedErrorFormula_zero_noise_noiselessOptimalStepSize`).
- [`SampleGramCubic.lean`](Papers/arxiv_2405_02462/SampleGramCubic.lean): Cubic and mixed sample-Gram expectations (`integral_sampleGramMatrix_cube`, `integral_trace_mul_sampleGramMatrix_cube`, `integral_trace_sampleGramMatrix_mul_quadForm`, `integral_trace_sampleGramMatrix_mul_sq_quadForm`, `integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix`, `integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix_sq`, `integral_sq_trace_mul_sampleGramMatrix`, `integral_trace_mul_sampleGramMatrix_mul_trace_mul_sampleGramMatrix_sq`).
- [`SampleGramQuartic.lean`](Papers/arxiv_2405_02462/SampleGramQuartic.lean): Quartic sample-Gram expectations (`integral_trace_mul_sampleGramMatrix_sq_mul_mul_sampleGramMatrix_sq`, `integral_sq_trace_mul_sampleGramMatrix_sq`) matching Appendix 6.2.2 and 6.2.4.
- [`GeneralizationBounds.lean`](Papers/arxiv_2405_02462/GeneralizationBounds.lean): Section 3 multi-output and scalar second moments (`expected_sq_gdPointwiseLoss_zero_noise`, `expected_sq_gdSystematicLoss`, `expected_sq_gdScalarPointwiseLoss`, `expected_sq_gdScalarPointwiseLoss_one`), exact variances (`variance_gdSystematicLoss_one`, `variance_gdScalarPointwiseLoss_one`), Chebyshev bounds (`chebyshev_gdSystematicLoss_one_upper`, `chebyshev_gdScalarPointwiseLoss_one`, `thm_BB_generalization_bound`), and large-`n` vs. iterated asymptotics (`noiselessBoundFactor`, `tendsto_noiselessBoundFactor_div_ratio`, `lt_noiselessBoundFactor_fixed_N_limit`, `tendsto_noiselessBoundFactor_iterated_limit`).
- [`LeastSquaresOver.lean`](Papers/arxiv_2405_02462/LeastSquaresOver.lean): Conditional `(z, x̂, ẑ)` first and second moments for arbitrary `X`, Gaussian full-rank and Inverse-Wishart integrability bridges, and over-parametrized least-squares results: noiseless interpolation (`ae_eq_zero_lsqScalarPointwiseLoss_zero_noise`), sharp first moment (`expected_lsqScalarPointwiseLoss_over`, `expected_lsqPointwiseLoss_over`, `n + 1 < N`), second moment (`expected_sq_lsqScalarPointwiseLoss_over`, `n + 3 < N`), exact variance, and Chebyshev concentration (`chebyshev_lsqScalarPointwiseLoss_over`, `chebyshev_one_sub_delta_lsqScalarPointwiseLoss_over`).
- [`LeastSquares.lean`](Papers/arxiv_2405_02462/LeastSquares.lean): Under-parametrized Grassmannian and `O(n)`-invariance cross-term moments (`integral_norm_sq_orthComplProj_matrixNormal`, `integral_norm_pow_four_orthComplProj_matrixNormal`, `integral_trace_inv_transpose_mul_mul_norm_sq_orthComplProj`), noiseless under-parametrized moments/variance/Chebyshev (`N ≤ n`, `0 < n`), sharp noisy first moments (`expected_lsqScalarPointwiseLoss_under`, `expected_lsqPointwiseLoss_under`, `N + 1 < n`), second moment (`expected_sq_lsqScalarPointwiseLoss_under`, `N + 3 < n`), exact variance, and Chebyshev concentration (`chebyshev_lsqScalarPointwiseLoss_under`, `chebyshev_one_sub_delta_lsqScalarPointwiseLoss_under`).

## Correspondence to `ex_article.tex`

| Paper Item | Location (`ex_article.tex`) | Formal Declarations (`Papers.arxiv_2405_02462`) |
|---|---|---|
| Problem setup & one-step GD | §1–2 (`L52, 69–78`) | `linearResponse`, `empiricalMseLoss`, `gdWeightUpdate`, `gdPointwiseLoss` (`Defs`) |
| Theorem 2.1 | §2 (`L64–94`) | `expected_gdPointwiseLoss` (`ExpectedError`, repaired noise `m σ²`); `counterexample_*` (`Errata`) |
| Equation (2.1) | §2 (`L98–101`) | `expected_gdScalarPointwiseLoss`, `gdScalarExpectedErrorFormula` (`ExpectedError`) |
| LSQ previews & optimal step size | §2 (`L107–112, 138–144`) | `expected_lsqScalarPointwiseLoss_under`, `expected_lsqScalarPointwiseLoss_over`, `gdExpectedErrorFormula_ge_optimalStepSize` |
| Theorem 3.1 & noiseless bound | §3 (`L162–180, 201–326`) | `thm_BB_generalization_bound`, `variance_gdScalarPointwiseLoss_one`, `chebyshev_gdSystematicLoss_one_upper` (`GeneralizationBounds`) |
| Equation (3.3) large-`n` asymptotics | §3 (`L183–186`) | `tendsto_noiselessBoundFactor_div_ratio`, `lt_noiselessBoundFactor_fixed_N_limit`, `tendsto_noiselessBoundFactor_iterated_limit` |
| Theorem 4.1 & Lagrangian min-norm | §4 (`L332–498`) | `norm_sq_lsqWeights_sub_le` (`Defs`); `LeastSquaresOver`; `LeastSquares`; boundary `counterexample_*` (`Errata`) |
| Appendix 6.1 Identities 1, 4, 5, 19 | §6.1 (`L558, 566, 568, 608`) | `integral_outerProd_sq_stdGaussian`, `integral_outerProd_mul_outerProd_stdGaussian`, `integral_sq_quadForm_stdGaussian`, `integral_quadForm_mul_inner_smul_stdGaussian` (`GaussianMoments`) |
| Appendix 6.1 Identities 2, 6, 7, 16 | §6.1 (`L562, 572, 574, 603`) | `ExpectedError` (`integral_*sampleGram*`) |
| Appendix 6.1 Identities 3, 11, 12, 20, 21 | §6.1 (`L564, 587, 592, 614, 616`) | `GaussianHigherMoments` |
| Appendix 6.1 Identities 8, 9, 10 | §6.1 (`L577, 579, 581`) | `GaussianHigherMoments` & `InverseWishartMoments` |
| Appendix 6.1 Identities 13–15, 17–18, 22–23, 25–26 & §6.2.1, 6.2.3, 6.2.5 | §6.1–6.2 (`L595–627, 642–651, 734–752, 808–816`) | `SampleGramCubic` |
| Appendix 6.1 Identities 24, 27 & §6.2.2, 6.2.4 | §6.1–6.2 (`L622, 628, 653–731, 754–806`) | `SampleGramQuartic` |
| Appendix 6.1 Identities 28, 29, 30 | §6.1 (`L632, 634, 636`) | `OrthonormalMoments` |

All empirical Monte-Carlo simulation plots (Figures 1–7 in `ex_article.tex`) visualize the analytical expressions and probabilistic bounds established above and are not separately formalized as numerical plot data.

## Formalization Context

Five minor mathematical discrepancies in `arXiv:2405.02462v2` (`ex_article.tex`) have formal counterexamples (`Errata.lean`, `GeneralizationBounds.lean`) and sharp amended theorems:
1. Missing factor `m` on the training-noise term in multi-output Theorem 2.1 (`ex_article.tex:66, 88`: `m σ² (1 + η² n / N)` vs. `σ² (m + η² n / N)`).
2. Theorem prose typo `σ² z_i` (and `z_i ∈ ℝ^m` when `m = 1`) instead of `σ z_i` (`ex_article.tex:65, 163, 333`).
3. Wishart notation slip for rectangular `ΔW` in Proof 2.1 (`ex_article.tex:79–80`).
4. Fixed-`N` large-`n` limit in Equation (3.3) (`ex_article.tex:183–186`): `noiselessBoundFactor n N δ / (n / N) → 1 + √((2 + 6/N)/δ) > 1 + √(2/δ)` as `n → ∞`; `1 + √(2/δ)` arises in the iterated limit `N → ∞`.
5. Inclusive boundary inequalities in Theorem 4.1 (`ex_article.tex:336, 337, 340`) and Section 2 (`ex_article.tex:108`): noisy expectations and second moments fail integrability at `N = n - 1`, `N = n + 1`, and `n = N + 3`, requiring strict `N + 1 < n`, `n + 1 < N`, and `N + 3 < n`.

See [Formalization Notes](#formalization-notes) for exact line citations, counterexample theorems, and amended bounds.
