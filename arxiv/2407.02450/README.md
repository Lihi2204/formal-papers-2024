# Message-Relevant Dimension Reduction of Neural Populations (`arXiv:2407.02450v1`)

Formalization in Lean 4 of the mathematical definitions, algorithms, and theorems of Amanda Merkley, Alice Y. Nam, Y. Kate Hong, and Pulkit Grover, *Message-Relevant Dimension Reduction of Neural Populations* (`arXiv:2407.02450v1`).

## Formalization Notes

1. **Singularity of $(X_0 X_0^{\mathsf{T}})^{-1}$ in Algorithm 1 after deflation (`arXiv:2407.02450v1`, Section 2.2, Algorithm 1 `\label{algo:ir}`, line 10 / `arxiv.tex` line 296)**:
   - **Note**: In the compiled Algorithm 1 (`\label{algo:ir}`, Section 2.2), for $1 \le j < i$ the inner loop updates the $n \times Q$ matrix $X_0$ by subtracting the rank-one trial-space projection onto $s_j = v_j(t)^{\mathsf{T}} X_0$ (`X_0 \gets X_0 - X_0 \hat{s}_j \hat{s}_j^{\mathsf{T}}`, lines 6–8) while keeping $X_0$ of full row dimension $n$, and line 10 then computes $v_q \gets (X_0 X_0^{\mathsf{T}})^{-1} X_0 M$ using the unreduced $n \times n$ matrix $X_0 X_0^{\mathsf{T}}$. However, for every $i \ge 2$ with $v_1(t) \ne 0$, the deflated matrix $X_0$ satisfies $v_1(t)^{\mathsf{T}} X_0 = 0$ (both under trial-space rank-one deflation $X - X \hat{s}_1 \hat{s}_1^{\mathsf{T}}$ and under neuron-space orthogonal deflation $P_{W^\perp} X$), so $\operatorname{rank}(X_0) \le n - 1$ and $\det(X_0 X_0^{\mathsf{T}}) = 0$. Consequently, $(X_0 X_0^{\mathsf{T}})^{-1}$ does not exist for $i \ge 2$ without restricting to the orthogonal complement of $\operatorname{span}\{v_1(t), \dots, v_{i-1}(t)\}$ (or using a pseudoinverse).
   - **Lean counterexample**: `Papers.arxiv_2407_02450.deflateRows_gram_det_eq_zero`, `Papers.arxiv_2407_02450.trialDeflate_rowSpace_gram_det_eq_zero`, and the concrete $2 \times 3$ non-degenerate witness `Papers.arxiv_2407_02450.algo1_deflation_singularity_witness` in `Papers/arxiv_2407_02450/IterativeRegression.lean`.
   - **Amended formalization**: `Papers.arxiv_2407_02450.subspaceRegressionVec` and `Papers.arxiv_2407_02450.rawIRVectors` in `Papers/arxiv_2407_02450/IterativeRegression.lean` solve the deflated normal equations restricted to the orthogonal complement $W_{i-1}^\perp = (\operatorname{span}\{v_0, \dots, v_{i-1}\})^\perp$ (pulling back via an isometric linear equivalence from $\mathbb{R}^{n - \dim W_{i-1}}$), avoiding singular $n \times n$ matrix inversion while extracting the exact same orthonormal basis via Gram–Schmidt (`irVectors` / `irOrthonormalBasis`).

## Source & Attribution

- **Title**: *Message-Relevant Dimension Reduction of Neural Populations*
- **Author(s)**: Amanda Merkley, Alice Y. Nam, Y. Kate Hong, Pulkit Grover
- **Copyright**: Copyright © 2024 Amanda Merkley, Alice Y. Nam, Y. Kate Hong, Pulkit Grover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02450 (`arXiv:2407.02450v1`); arXiv q-bio.QM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2407_02450` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical core**: Section 2.1 (sample regression and correlation maximization), Section 2.2 & Algorithm 1 (Iterative Regression orthonormal basis extraction and subspace-restricted deflation), Section 2.3 & Theorem 1 (relation to PCA, CCA, and PLS, and equivalence of top PC and first IR vector under eigenvector alignment), Section 3 & Definition 1 ($M$-forwarding Markov chains, bijection invariance, data processing inequality, and Gaussian conditional mutual information characterization), Section 4.3 (conditional-independence direct-pathway inference criterion), and Appendix A & Theorem 2 (LMMSE and correlation optimality of regression, and sufficiency $M - v^{\mathsf{T}} X - X$ for jointly Gaussian $(M, X)$).
- **Out of scope**: Empirical mouse whisker-detection electrophysiology recordings, p-value tables, and experimental figures (Sections 4.1–4.2 and Appendices B–C).

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.1, Sec. 2.3 (eqs. (1)–(6)), App. A (eqs. (8)–(11)) | `Papers/arxiv_2407_02450/Regression.lean` | `centerRows`, `sampleCovMatrix`, `regressionVec`, `firstIRVec`, `regressionVec_isMinOn_empiricalLMMSE`, `populationLMMSE_isMin`, `empiricalCorrelation_proj_le_regressionVec`, `irObjective`, `pcaObjective`, `ccaObjective`, `plsObjective`, `ccaObjective_pos_eq_irObjective`, `plsObjective_le_norm`, `regressionVec_fin_two_three_witness` |
| Sec. 2.2, Algorithm 1 | `Papers/arxiv_2407_02450/IterativeRegression.lean` | `deflateRows`, `trialDeflate`, `subspaceRegressionVec`, `rawIRVectors`, `irVectors`, `irOrthonormalBasis`, `irTensorOrthonormalBasis`, `irVectors_zero_eq_firstIRVec`, `orthonormal_irVectors`, `deflateRows_gram_det_eq_zero`, `trialDeflate_rowSpace_gram_det_eq_zero`, `algo1_deflation_singularity_witness` |
| Sec. 2.3 Theorem 1, App. A | `Papers/arxiv_2407_02450/SpectralPCA.lean` | `unbiasedSampleStdDev`, `pca_ir_eigenvalue_pos`, `pca_ir_correlation_eq`, `pca_ir_correlation_eigenvectorBasis`, `spectral_pca_fin_two_three_witness` |
| Sec. 3 Definition 1, Sec. 4.3 | `Papers/arxiv_2407_02450/MForwarding.lean` | `MForwards`, `GaussianMForwards`, `gaussianMForwards_iff_schur_offdiag_zero`, `mForwards_symm_iff`, `MForwards.of_comp_measurable`, `mForwards_measurableEquiv_both`, `MForwards.mutualInfoRV_le`, `mForwards_const_iff_indepFun`, `not_mForwards_direct_pathway` |
| App. A (`\label{eq:suff_condition}`, eq. (13)) | `Papers/arxiv_2407_02450/GaussianCovariance.lean` | `msgCovBlock`, `crossCovVec`, `dataCovBlock`, `augmentedCovMatrix`, `schur_cross_cov_cleared_eq`, `schur_cross_cov_eq_zero`, `gaussianCondMutualInfo_augmented_eq_zero`, `msgRV`, `dataRV`, `projRV`, `residualTransformMatrix`, `residual_cov_block_diagonal`, `condIndepFun_affine_of_prod_law` |
| App. A Theorem 2 (`\label{thm:sufficiency}`, eqs. (12)–(13)) | `Papers/arxiv_2407_02450/GaussianSufficiency.lean` | `gaussian_regression_sufficiency`, `gaussian_sufficiency_fin_two_witness` |
| Umbrella export | `Papers/arxiv_2407_02450.lean` | Publicly re-exports all six modules above |
