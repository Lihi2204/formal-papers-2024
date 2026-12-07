# Formalization of `arXiv:2408.05827`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Biao Chen and Joshua Kortje, *Divergence Maximizing Linear Projection for Supervised
Dimension Reduction* (`arXiv:2408.05827`, DOI `10.1109/tit.2025.3528340`).

None.

## Source & Attribution

- **Title**: *Divergence Maximizing Linear Projection for Supervised Dimension Reduction*
- **Author(s)**: Biao Chen, Joshua Kortje
- **Copyright**: Copyright © 2025 Biao Chen, Joshua Kortje (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05827 (`arXiv:2408.05827v1`); DOI: https://doi.org/10.1109/tit.2025.3528340; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, constructions, lemmas, theorems,
corollaries, and algorithms in Sections 2–6 and Section 7.1 of `arxiv.tex`
(`arXiv:2408.05827`), verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero extra axioms. All declarations live inside
`namespace Papers.arxiv_2408_05827`.

Empirical plots, synthetic density/scatter visualizations, gradient-descent experiments, and SVC
classification accuracy tables in Section 7.2 (`Tables 1–3` and `Figs. 2–5`) are empirical
evaluations outside the scope of formal mathematical theorem proving.

## Module Map

| Module | Source Scope | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2408_05827`](Papers/arxiv_2408_05827/) | Umbrella | Re-exports all five formalization modules |
| [`Defs.lean`](Papers/arxiv_2408_05827/Defs.lean) | Secs. 2–6 | `projectedGaussian`, `kldMeanTerm`, `kldCovTerm`, `gFun`, `chernoffInfo`, `gaussianChernoffObj`, `whitenedCov`, `alg1Matrix`, `alg2Matrix`, `alg2CompScore`, `scatterBetween`, `multiclassKldSubspace`, `multiclassLdaSubspace` |
| [`LinearProjection.lean`](Papers/arxiv_2408_05827/LinearProjection.lean) | Secs. 2–3 | Closed-form Gaussian KLD, rank-`r` positive definiteness, unitary row reduction (`lem:matrix`), equal-cov / equal-mean KLD formulas, `gFun` monotonicity, Poincaré separation optimality |
| [`SpecialCases.lean`](Papers/arxiv_2408_05827/SpecialCases.lean) | Secs. 3.1, 4 | General Gaussian Chernoff information (`eq:CI`), rank-1 LDA optimality (`lem:LDA`), generalized eigenpairs (`lem:generalized`), order invariance (`thm:order`), signal-plus-noise (`cor:signalplusnoise`) |
| [`GeneralRegimes.lean`](Papers/arxiv_2408_05827/GeneralRegimes.lean) | Secs. 5, 7.1 | Large-`μ` Algorithm 1 `D_μ` retention and LQ orthonormalization, additivity (`thm:additivity`), small-`μ` Algorithm 2 and equal-mean reduction, rule of thumb, channel DPI `D_y ≤ D_x ≤ D_s` |
| [`MulticlassLDA.lean`](Papers/arxiv_2408_05827/MulticlassLDA.lean) | Sec. 6 | `S_KLD = S_LDA` (`eq:LDAKLD`), `dim S_LDA = rank S_μ`, pairwise KLD and Chernoff preservation (`thm:K`), generalized Rayleigh quotient characterization (`eq:Kclass`) |

## Main Source-to-Lean Correspondence

- **Problem Formulation & Unitary Reduction (`Sec. 2`, `eq:kld`, `eq:reducedkld`, `lem:matrix`)**:
  `klDiv_multivariateGaussian_eq_kldMeanTerm_add_kldCovTerm`, `posDef_congr_of_rank_eq`,
  `toReal_klDiv_projectedGaussian`, `klDiv_projectedGaussian_le`,
  `exists_isUnitaryRows_klDiv_map_eq`, `exists_isUnitaryRows_klDiv_projectedGaussian_eq`.
- **Chernoff Information & Special Cases (`Sec. 3`, `eq:CI`, `eq:g`, `fig:g`)**:
  `chernoffInfo_multivariateGaussian_eq_iSup_gaussianChernoffObj`,
  `chernoffInfo_same_cov_eq_ofReal`, `toReal_chernoffInfo_same_cov_eq_quarter_klDiv`,
  `toReal_klDiv_same_cov`, `toReal_klDiv_same_mean`, `kldCovTerm_eq_whitened`,
  `kldCovTerm_eq_sum_gFun`, `strictAntiOn_gFun`, `strictMonoOn_gFun`,
  `toReal_klDiv_projectedGaussian_same_mean_le_topG`,
  `toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix`.
- **Lemma 2 (`lem:LDA`)**:
  `ldaProjMatrix`, `posDef_ldaProjMatrix_mul_cov_mul_transpose`, `ldaProjMatrix_rank_eq_one`,
  `klDiv_projectedGaussian_ldaProjMatrix_same_cov`,
  `chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov`,
  `klDiv_projectedGaussian_le_ldaProjMatrix`, `chernoffInfo_projectedGaussian_le_ldaProjMatrix`,
  `exists_rank_one_proj_preserving_klDiv_chernoffInfo_same_cov`.
- **Lemma 3 (`lem:generalized`)**:
  `isPencilEigenpair_iff_whitenedCov_right`, `finrank_range_transpose_topGProjMatrix`,
  `lem_generalized_optimal_subspace`.
- **Theorem 1 (`thm:order`) & Corollary 1 (`cor:signalplusnoise`)**:
  `isPencilEigenpair_swap_iff`, `toReal_klDiv_projectedGaussian_same_mean_swap`,
  `order_invariance_same_mean_iff`, `topGProjMatrix_maximizes_both_orders`,
  `one_le_eigenvalues_whitenedCov_add`, `one_le_of_isPencilEigenpair_add`,
  `signalPlusNoise_optimal_subspace_invariant`.
- **Large-`μ` & Small-`μ` General Regimes (`Sec. 5`, `Alg. 1`, `thm:additivity`, `Alg. 2`, `Sec. 5.3`)**:
  `toReal_klDiv_split`, `alg1Matrix_kldMeanTerm_eq`, `alg1Matrix_rank1_kldMeanTerm_eq`,
  `alg1Matrix_row_succ_isPencilEigenpair`, `alg1Matrix_exists_isUnitaryRows_of_rank_eq`,
  `toReal_klDiv_eq_sum_univariate`, `toReal_klDiv_whitened_proj_eigenvectorBasis`,
  `toReal_klDiv_projectedGaussian_alg2Matrix`,
  `toReal_klDiv_projectedGaussian_alg2Matrix_mono`,
  `toReal_klDiv_projectedGaussian_alg2Matrix_full`,
  `toReal_klDiv_whitened_proj_normalized_mean_same_cov`,
  `toReal_klDiv_projectedGaussian_alg2Matrix_same_mean`,
  `kldMeanTerm_ge_inv_card_toReal_klDiv_iff`.
- **Multiclass LDA (`Sec. 6`, `eq:Smu`, `eq:Kclass`, `eq:SLDA`, `thm:K`)**:
  `inv_mulVec_sub_mem_multiclassKldSubspace`, `multiclassKldSubspace_eq_multiclassLdaSubspace`,
  `finrank_multiclassLdaSubspace_eq_rank`, `rank_scatterBetween_le_sub_one`,
  `finrank_multiclassLdaSubspace_eq_sub_one`,
  `pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose`,
  `exists_projection_multiclassLda_preserving_pairwise_klDiv_chernoffInfo`,
  `exists_pencilEigenProjection_preserving_pairwise_klDiv_chernoffInfo`,
  `exists_sub_one_pencilEigenProjection_of_rank_eq`,
  `hasFDerivAt_rayleigh_scatterBetween_zero_iff_isPencilEigenpair`,
  `exists_isPencilEigenpair_max_rayleigh_on_orthogonal`.
- **Linear Gaussian Channel Data Processing (`Sec. 7.1`, `eq:x`, `eq:KLDs`, `eq:KLDx`, `eq:KLDy`)**:
  `posDef_channelCov`, `HasLaw.linearGaussianChannel`, `HasLaw.projectedLinearGaussianChannel`,
  `klDiv_channel_dpi`, `toReal_klDiv_channel_dpi`.
- **Non-Vacuity Witnesses**:
  `alg1Matrix_d3_r2_nonvacuous_witness`, `specialCases_nonvacuous_witness`,
  `exists_multiclassLda_nonvacuous_witness`.
