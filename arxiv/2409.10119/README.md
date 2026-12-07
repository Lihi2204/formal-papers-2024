# Extending the Gini Index to Higher Dimensions via Whitening Processes (`arXiv:2409.10119v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`arXiv:2409.10119v1`) during formalization, together with compiling Lean 4 counterexamples on genuine probability measures satisfying the paper's standing assumptions and sharp amended theorems.

### 1. Orthant Preservation Under Correlation Whitening (Section 3, Theorem 3)

- **Source location**: `arXiv:2409.10119v1`, Section 3, Theorem 3, Equation (13).
- **Summary of discrepancy**:
  1. **Eigenvalue convention**: The statement of Theorem 3 writes $P^{-1} = O \Lambda O^T$ with $\Lambda$ containing the eigenvalues of $P^{-1}$, under which $O \Lambda^{-1/2} O^T = P^{1/2}$, whereas the proof and Equation (14) take $\lambda_i$ to be the eigenvalues of $P$, giving the correlation whitening factor $O \Lambda^{-1/2} O^T = P^{-1/2}$.
  2. **Non-preservation of the non-negative orthant**: Step 3 of the proof states that diagonal scaling by $\Lambda^{-1/2}$ maps the rotated cone $O^T(\mathbb{R}_+^n)$ into itself. Because non-uniform positive diagonal scaling does not preserve rotated orthants in general, $W_\mu^{\mathrm{ZCA\text{-}cor}} \mathbf{X} = P^{-1/2} V^{-1/2} \mathbf{X}$ need not be non-negative when $\mathbf{X}$ is non-negative, nor does $W_\mu^{\mathrm{ZCA\text{-}cor}} \mathbf{X} \ge 0$ imply $\mathbf{X} \ge 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_10119.posCorrFourPointLaw` (`not_ae_zcaCorrWhiten_nonneg_posCorrFourPointLaw`) and `Papers.arxiv_2409_10119.giniExceedsOneLaw` (`not_ae_zcaCorrWhiten_nonneg_giniExceedsOneLaw`) in [`OrthantPreservation.lean`](Papers/arxiv_2409_10119/OrthantPreservation.lean) are discrete Borel probability measures on $\mathbb{R}^2$ supported in $\mathbb{R}_+^2$ with strictly positive means and positive-definite covariance matrices (`corr2425`, correlation $24/25$) whose ZCA-cor whitened pushforwards assign positive mass to negative coordinates.
  - `Papers.arxiv_2409_10119.negCorrFourPointLaw` (`not_ae_covSqrt_covToCorr_mul_varDiagInvSqrt_nonneg_negCorrFourPointLaw`) refutes almost-sure non-negativity of $P^{1/2} V^{-1/2} \mathbf{X}$ under the literal eigenvalue convention in the statement of Theorem 3.
  - `Papers.arxiv_2409_10119.signedSupportNegCorrLaw` (`ae_nonneg_linearWhitenLaw_and_not_ae_nonneg_signedSupportNegCorrLaw`) has strictly positive mean $(2/5, 2/5)$ and entrywise strictly positive $P^{-1/2}$, with almost-surely non-negative ZCA-cor whitened law, while assigning mass $1/2$ outside $\mathbb{R}_+^2$.
- **Amended theorems**:
  - `Papers.arxiv_2409_10119.zcaCorrWhiten_maps_nonneg_iff` characterizes forward orthant invariance: $W_\mu^{\mathrm{ZCA\text{-}cor}}(\mathbb{R}_+^\iota) \subseteq \mathbb{R}_+^\iota$ if and only if $(P^{-1/2})_{ij} \ge 0$ for all $i, j$.
  - `Papers.arxiv_2409_10119.posDefInvSqrt_nonneg_of_nonpos_offDiag` and `ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_nonpos_offDiag` prove that every positive-definite correlation matrix $P$ with non-positive off-diagonal entries ($P_{ij} \le 0$ for $i \ne j$) satisfies $(P^{-1/2})_{ij} \ge 0$ for all $i, j$ in arbitrary finite dimension, ensuring $\mathbf{X} \ge 0$ a.s. implies $W_\mu^{\mathrm{ZCA\text{-}cor}} \mathbf{X} \ge 0$ a.s.
  - `Papers.arxiv_2409_10119.zcaCorrWhiten_nonneg_iff_nonneg_iff_covToCorr_eq_one` proves that the two-sided equivalence $W_\mu^{\mathrm{ZCA\text{-}cor}} \mathbf{x} \ge 0 \iff \mathbf{x} \ge 0$ holds on $\mathbb{R}^\iota$ if and only if $P = I$.

### 2. Convex-Combination Decomposition and $[0, 1]$ Range of $G_1$ (Section 3, Theorem 4, Equation (15))

- **Source location**: `arXiv:2409.10119v1`, Section 3, Theorem 4, Equation (15).
- **Summary of discrepancy**:
  1. **Vanishing whitened mean coordinates**: Equation (15) and the proof of Theorem 4 divide coordinatewise by $2 |m_i^*|$ for $m_i^* = (W_\mu^{\mathrm{ZCA}} \mathbf{m})_i$. Because $W_\mu^{\mathrm{ZCA}}$ can have negative off-diagonal entries, strictly positive support and mean $\mathbf{m} > 0$ do not rule out $m_i^* = 0$ on a unit-variance whitened coordinate with strictly positive pairwise dispersion.
  2. **Upper bound $G_1(\mathbf{X}) \le 1$**: Theorem 4 deduces $0 \le G_1(\mathbf{X}) \le 1$ for non-negative $\mathbf{X}$ from Theorem 3 by assuming $W_\mu^{\mathrm{ZCA}} \mathbf{X} \ge 0$. When $W_\mu^{\mathrm{ZCA}} \mathbf{X}$ takes negative values, whitened marginal Gini indices $G(X_i^*)$ can exceed $1$, and $G_1(\mathbf{X})$ can exceed $1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_10119.decompZeroWhitenedMeanLaw` (`convex_combination_decompZeroWhitenedMeanLaw_eq_and_ne`) in [`MultivariateGini.lean`](Papers/arxiv_2409_10119/MultivariateGini.lean) is supported strictly in $(0, \infty)^2$ with mean $(3/4, 1)$, positive-definite covariance, and whitened mean $(0, 5/2)$; $G_1(\mu) = 221/625$, whereas the right-hand side of Equation (15) equals $221/1250$ under every real convention assigned to the $i = 0$ term.
  - `Papers.arxiv_2409_10119.giniExceedsOneLaw` (`giniExceedsOneLaw_counterexample`) in [`MultivariateGini.lean`](Papers/arxiv_2409_10119/MultivariateGini.lean) is supported in $\mathbb{R}_+^2$ with mean $(5/12, 2/5)$, positive-definite covariance `corr2425`, and strictly positive whitened mean $(1/3, 1/4)$, and satisfies $G_1(\mu) = 16704/15379 > 1$.
- **Amended theorems**:
  - `Papers.arxiv_2409_10119.exists_convex_combination_eq_multivariateGiniOne_iff` proves that under positive-definite covariance and $\mathbf{m} \ne \mathbf{0}$, Equation (15) holds (for any real assignment at vanishing coordinates) if and only if $m_i^* \ne 0$ for all $i$.
  - `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw`, `multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg`, and `multivariateGiniOne_mem_Icc_of_covToCorr_offDiag_nonpos` (and their random-vector counterparts) prove that when $W_\mu^{\mathrm{ZCA}} \mathbf{X} \ge 0$ a.s.—and in particular whenever $\mathbf{X} \ge 0$ a.s. and $(P^{-1/2})_{ij} \ge 0$ (such as when $P_{ij} \le 0$ for all $i \ne j$)—every $m_i^* > 0$, Equation (15) holds, and $0 \le G_1(\mathbf{X}) \le 1$.

### 3. Two-Point Constants and Rising Tide Property (Section 3, Corollary 1, Points 1–3)

- **Source location**: `arXiv:2409.10119v1`, Section 3, Corollary 1, Points 1–3.
- **Summary of discrepancy**:
  1. **Two-point constants in Points 1–2**: For independent $X_i \in \{0, 2\}$ with probability $1/2$ each, $\mathbb{E}[X_i] = 1$ and $\mathbb{E}[|X_i - X_i'|] = 1$, so $G_1(\mathbf{X}) = G(X_1) = 1/2$ (rather than $1$) and $G_1(\mathbf{X}_M) = 1/(2(1 + M))$ (rather than $1/(1 + M)$), which still satisfies $G_1(\mathbf{X}_M) \le \varepsilon$ for $M > 1/(2\varepsilon)$. In Point 2, for $X_i \in \{0, (\sqrt{p}(1 - p))^{-1}\}$ with probabilities $(1 - p, p)$, $\mathrm{Var}(X_i) = (1 - p)^{-1}$ rather than $1$, so $\Sigma = (1 - p)^{-1} I_n$ and $W_\mu^{\mathrm{ZCA}} = \sqrt{1 - p}\, I_n$; by scale invariance of $G_1$, the conclusion $G_1(\mathbf{X}) = 1 - p$ still holds.
  2. **Rising Tide inequality in Point 3**: The proof invokes Theorem 3 to conclude $W_\mu^{\mathrm{ZCA}} \mathbf{c} \ge 0$ for $\mathbf{c} \ge 0$, ensuring $|(\mathbf{m}^* + W_\mu^{\mathrm{ZCA}} \mathbf{c})_i| \ge |\mathbf{m}_i^*|$. When $W_\mu^{\mathrm{ZCA}} \mathbf{c}$ has negative entries, $\|\mathbf{m}^* + W_\mu^{\mathrm{ZCA}} \mathbf{c}\|_1$ can strictly decrease, causing $G_1(\mathbf{X} + \mathbf{c}) > G_1(\mathbf{X})$.
- **Lean counterexample & amended theorems**:
  - `Papers.arxiv_2409_10119.risingTideCounterLaw` (`risingTide_counterexample`) in [`PropertiesAndGaussian.lean`](Papers/arxiv_2409_10119/PropertiesAndGaussian.lean) is supported strictly in $(0, \infty)^4$ with positive-definite covariance $(1/4) P$ (`risingTideCorrMatrix`) and strictly positive whitened mean $(16, 10, 10, 10)$, yet shifting by $\mathbf{c} = (1, 1/100, 1/100, 1/100) \in (0, \infty)^4$ gives $G_1(\mathbf{X}) < G_1(\mathbf{X} + \mathbf{c})$.
  - `Papers.arxiv_2409_10119.multivariateGiniOne_twoPointProductLaw`, `exists_multivariateGiniOne_le`, and `exists_one_sub_le_multivariateGiniOne` formalize the exact Point 1 and Point 2 witnesses.
  - `Papers.arxiv_2409_10119.multivariateGiniOne_map_add_const_le_of_zcaCorrWhiten_nonneg`, `multivariateGiniOne_map_add_const_le_of_posDefInvSqrt_nonneg`, and `multivariateGiniOne_map_add_const_le_of_covToCorr_offDiag_nonpos` establish $G_1(\mathbf{X} + \mathbf{c}) \le G_1(\mathbf{X})$ whenever $W_\mu^{\mathrm{ZCA}} \mathbf{m} \ge 0$ and $W_\mu^{\mathrm{ZCA}} \mathbf{c} \ge 0$ (and in particular whenever $\mathbf{X} \ge 0$ a.s., $\mathbf{c} \ge 0$, and $(P^{-1/2})_{ij} \ge 0$ or $P_{ij} \le 0$ for all $i \ne j$).

## Source & Attribution

- **Title**: *Extending the Gini Index to Higher Dimensions via Whitening Processes*
- **Author(s)**: Gennaro Auricchio, Paolo Giudici, Giuseppe Toscani
- **Copyright**: Copyright © 2024–2025 Gennaro Auricchio, Paolo Giudici, Giuseppe Toscani (preprint 2024; journal publication 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10119 (`arXiv:2409.10119v1`); DOI: https://doi.org/10.4171/rlm/1050; *Rendiconti Lincei - Matematica e Applicazioni*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical definitions, propositions, theorems, examples, and corollaries in Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani, *Extending the Gini Index to Higher Dimensions via Whitening Processes* (`arXiv:2409.10119v1`).

All probability laws, random vectors, covariance and correlation matrices, and whitening transformations are formalized directly on canonical measure-theoretic and matrix carriers (`MeasureTheory.Measure (EuclideanSpace ℝ ι)`, `TauCeti.covMatrix`, `Matrix.covToCorr`, `Matrix.choleskyWhiten`, `Matrix.zcaWhiten`, `Matrix.zcaCorrWhiten`, `Matrix.pcaWhiten`, and `ProbabilityTheory.multivariateGaussian`).

Where statements in `arXiv:2409.10119v1` require sharper hypotheses (specifically Theorem 3 on orthant preservation under correlation whitening, Theorem 4 on the convex-combination decomposition and $[0, 1]$ range of $G_1$, and Corollary 1 on exact two-point constants and the Rising Tide inequality), the formalization provides both compiling rational counterexamples on genuine probability measures satisfying the paper's standing assumptions and sharp amended theorems; full details are recorded in `## Formalization Notes`. For Section 4 (empirical market inequality application), the formalization proves positive definiteness of the Table 2 correlation matrix and verifies the global weighted convex combination reported in Table 3; raw firm-level market data from `companiesmarketcap.com` are external to the preprint and not included.

## Module Structure

- [`Papers/arxiv_2409_10119.lean`](Papers/arxiv_2409_10119/): Public entry point re-exporting all five paper modules under `Papers.arxiv_2409_10119`.
- [`Papers/arxiv_2409_10119/ScaleStableWhitening.lean`](Papers/arxiv_2409_10119/ScaleStableWhitening.lean) (Sections 1–2, Equation (1)–Theorem 2):
  - Pushforward moment and covariance identities under linear maps and translations, and positive diagonal congruence invariance of correlation matrices (`PosDef.covToCorr_conj_diagonal`).
  - Coordinate standardization (`standardizeLaw`, `standardizeVec`), unit marginal variances, and persistence of off-diagonal correlations (`exists_gaussian_covMatrix_standardizeLaw_ne_one`).
  - General and linear whitening processes (`IsWhiteningProcess`, `linearWhitenLaw`, `linearWhitenVec`), precision factorization $W^T W = \Sigma^{-1}$, orthogonal rotational freedom, and ZCA whitening.
  - Multivariate Gaussian whitening density factorization and mutual independence of whitened coordinates (Example 1: `map_whiteningMatrix_multivariateGaussian`, `multivariateGaussianPDFReal_whitened_eq_prod`, `iIndepFun_eval_whitened_multivariateGaussian`).
  - Scale stability on laws and random vectors (Definition 1: `IsScaleStableProcess`, `IsScaleStableWhitenMap`), scale stability of upper- and lower-triangular Cholesky whitening (Theorem 1: `isScaleStableProcess_choleskyWhitenMap`, `isScaleStableProcess_lowerCholeskyWhitenMap`), and scale stability of ZCA-cor whitening for every matrix square root of $P^{-1}$ (Theorem 2: `isScaleStableProcess_zcaCorrWhitenWith`, `isScaleStableProcess_zcaCorrWhiten`).
- [`Papers/arxiv_2409_10119/MahalanobisAndPCA.lean`](Papers/arxiv_2409_10119/MahalanobisAndPCA.lean) (Section 2, Equations (9)–(11), Definition 2):
  - Column-sign-normalized PCA whitening (`pcaWhitenMap`), uniqueness under simple spectrum (`IsSortedEigenDecomp.pcaWhiten_unique_of_pos_whitenCrossCov_diag`), and sign-independent verification of the bivariate Gaussian counterexample showing PCA whitening is not scale stable (`pcaWhiten_pcaCounterexampleMean_ne`, `not_isScaleStableProcess_pcaWhitenMap`).
  - Euclidean Mahalanobis norm $m_2(\mu) = \sqrt{m^T \Sigma_\mu^{-1} m}$ (`mahalanobisTwo`), invariance of $\|W_\mu m\|_2$ across all whitening matrices, and non-invariance of $\|W_\mu m\|_1$ across whitening rotations.
  - $\ell_p$-Mahalanobis norms $M_p$ induced by scale-stable whitening processes (Definition 2: `lpMahalanobis`, `lpMahalanobisVec`) and scale invariance for Cholesky and ZCA-cor whitening (`IsScaleStableProcess.lpMahalanobis_map_diagonal`, `lpMahalanobis_choleskyWhitenMap_scale`, `lpMahalanobis_zcaCorrWhiten_scale`).
- [`Papers/arxiv_2409_10119/OrthantPreservation.lean`](Papers/arxiv_2409_10119/OrthantPreservation.lean) (Section 3, Theorem 3, Equations (13)–(14)):
  - Identity-covariance reduction $W^{\mathrm{ZCA\text{-}cor}}(I) = I$ (`zcaCorrWhiten_one`, `linearWhitenLaw_zcaCorrWhiten_of_covMatrix_eq_one`).
  - Exact rational square roots and inverse square roots for $2 \times 2$ correlation matrices with off-diagonal entries $\pm 24/25$ (`corr2425`, `negCorr2425`), and discrete bivariate probability laws (`posCorrFourPointLaw`, `negCorrFourPointLaw`, `signedSupportNegCorrLaw`, `giniExceedsOneLaw`) refuting universal forward and converse orthant preservation (Theorem 3).
  - Sharp forward orthant-preservation characterization $(P^{-1/2})_{ij} \ge 0$ (`zcaCorrWhiten_maps_nonneg_iff`), sufficiency of non-positive off-diagonal correlations in arbitrary finite dimension (`posDefInvSqrt_nonneg_of_nonpos_offDiag`, `ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_nonpos_offDiag`), and two-sided equivalence $W^{\mathrm{ZCA\text{-}cor}} x \ge 0 \iff x \ge 0$ iff $P = I$ (`zcaCorrWhiten_nonneg_iff_nonneg_iff_covToCorr_eq_one`).
- [`Papers/arxiv_2409_10119/MultivariateGini.lean`](Papers/arxiv_2409_10119/MultivariateGini.lean) (Section 3, Definitions 3–4, Equation (12), Theorem 4, Equation (15)):
  - Univariate Gini index (`univariateGini`, `univariateGiniVec`), $[0, 1]$ bounds on $\mathbb{R}_+$, scale invariance, variance/Cauchy–Schwarz bounds, and Gaussian evaluation (`univariateGini_gaussianReal`).
  - Parametric and canonical ZCA-cor $\ell_p$ and $\ell_1$ Gini indices $G_p$ and $G_1$ (Definitions 3 and 4: `multivariateGiniLpWith`, `multivariateGiniLp`, `multivariateGiniOne`, `multivariateGiniOneVec`).
  - Convex-combination decomposition of $G_1$ into univariate Gini indices of whitened coordinates (Theorem 4: `multivariateGiniOne_eq_convex_combination`, `multivariateGiniOneVec_eq_convex_combination`) and sharp characterization $\forall i,\, m_i^* \ne 0$ (`exists_convex_combination_eq_multivariateGiniOne_iff`).
  - Counterexamples for vanishing whitened mean (`decompZeroWhitenedMeanLaw`) and positive correlation (`giniExceedsOneLaw`, where $G_1 = 16704/15379 > 1$), together with sharp $[0, 1]$ range theorems (`multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw`, `multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg`, `multivariateGiniOne_mem_Icc_of_covToCorr_offDiag_nonpos`).
- [`Papers/arxiv_2409_10119/PropertiesAndGaussian.lean`](Papers/arxiv_2409_10119/PropertiesAndGaussian.lean) (Sections 3–4, Corollary 1, Theorem 5, Tables 2–3):
  - Extreme-value realizations $G_1(\mu_\varepsilon) \le \varepsilon$ and $G_1(\mu_\varepsilon) \ge 1 - \varepsilon$ via independent two-point product laws (Corollary 1 Points 1 and 2: `exists_multivariateGiniOne_le`, `exists_one_sub_le_multivariateGiniOne`).
  - Scale invariance (`multivariateGiniOne_scale`), repaired Rising Tide theorems (`multivariateGiniOne_map_add_const_le_of_zcaCorrWhiten_nonneg`, `multivariateGiniOne_map_add_const_le_of_covToCorr_offDiag_nonpos`), and a four-dimensional strictly positive counterexample (`risingTide_counterexample`).
  - Finite-sample single-coordinate dominance bound and asymptotic convergence $G_1(\mathbf{X} + t\mathbf{v}) - G(X_{i_0}^* + t) \to 0$ (Corollary 1 Point 4: `abs_multivariateGiniOne_sub_univariateGini_le`, `tendsto_multivariateGiniOne_sub_univariateGini_add_smul`).
  - Closed-form Gaussian index $G_1(\mathcal{N}(\mathbf{m}, \Sigma)) = n / (\sqrt{\pi} \|W^{\mathrm{ZCA\text{-}cor}} \mathbf{m}\|_1)$ (Theorem 5: `multivariateGiniOne_multivariateGaussian`).
  - Positive definiteness of the Table 2 empirical market correlation matrix (`posDef_empiricalMarketCorrMatrix`) and verification of the Table 3 global convex combination (`empiricalAllGiniConvexComb_eq`).
