# Facilitating Heterogeneous Effect Estimation via Statistically Efficient Categorical Modifiers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2408.00618v1` by Daniel R. Kowal.

## Source & Attribution

- **Title**: *Facilitating heterogeneous effect estimation via statistically efficient categorical modifiers*
- **Author(s)**: Daniel R. Kowal
- **Copyright**: Copyright © 2024 Daniel R. Kowal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00618 (`arXiv:2408.00618v1`); DOI: https://doi.org/10.1080/01621459.2026.2635078; arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, theorems, proofs, and analytical remarks in Sections 1–3,
Appendix A (`Proofs`), and Appendix B (`Generalized linear models with ABCs`) of
`arXiv:2408.00618v1` (plus the balanced two-level categorical symmetry property noted in Section 5)
are formalized inside `namespace Papers.arxiv_2408_00618` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or open-conjecture
hypotheses. Sections 4 (`Simulations`), 5 (`Application`, empirical North Carolina educational
regressions), Appendix C (`Additional simulation results`), and Appendix D (`Additional application
details`) report numerical simulation benchmarks and administrative dataset analyses rather than
additional mathematical theorems.

## Formalization Notes

- **Within-Group vs. Global-Mean Centering in the Group Sample Covariance for Theorem 4 (`main.tex:1013`–`1024` vs. `main.tex:1744`–`1747`, `arXiv:2408.00618v1`)**:
  Directly preceding Theorem 4 (`main.tex:1013`),
  the group-$r$ sample covariance between continuous covariates $\bm x_j$ and $\bm x_h$ is written as
  $$\widehat{\mathrm{Cov}}_r(\bm x_j, \bm x_h) \coloneqq n_r^{-1} \sum_{r_i = r} (x_{ij} - \bar x_j)(x_{ih} - \bar x_h),$$
  omitting the group subscript $r$ on the sample means $\bar x_j$ and $\bar x_h$. By contrast, the
  proof of Theorem 4 in Appendix A (`main.tex:1746`) evaluates the
  residualized cross-product
  $$(\bm x_h^\top \bm D_{x_j} \bm Z - \bm x_h^\top \bm H_Z \bm D_{x_j} \bm Z)_r = \sum_{r_i = r} x_{ij} x_{ih} - n_r \bar x_r(j) \bar x_r(h)$$
  using the **within-group** sample means $\bar x_r(j) = n_r^{-1} \sum_{r_i = r} x_{ij}$, matching
  the univariate within-group variance $\hat\sigma_{x[r]}^2 = n_r^{-1} s_{x[r]}^2 - \bar x_r^2$ in
  Theorem 3 (`main.tex:1001`). Centering by global sample means
  $\bar x_j, \bar x_h$ (`Papers.arxiv_2408_00618.globalMeanGroupCov`) rather than within-group
  sample means $\bar x_r(j), \bar x_r(h)$ (`Papers.arxiv_2408_00618.groupSampleCov`) adds the
  between-group mean-shift product $(\bar x_r(j) - \bar x_j)(\bar x_r(h) - \bar x_h)$
  (`Papers.arxiv_2408_00618.globalMeanGroupCov_eq_groupSampleCov_add` in
  `Papers/arxiv_2408_00618/ContinuousInvariance.lean`). When covariate means differ across groups
  of unequal size, equality of $n_r^{-1} \sum_{r_i = r} (x_{ij} - \bar x_j)(x_{ih} - \bar x_h)$
  across groups $r$ does not imply main-slope estimation invariance $\bm{\hat\alpha} = \bm{\hat\alpha}^M$:
  `Papers.arxiv_2408_00618.globalMeanGroupCov_not_invariant_counterexample` constructs a
  $6$-observation two-group dataset (`ι = Fin 6`, `r = ![0, 0, 1, 1, 1, 1]` with group sizes
  $n_0 = 2, n_1 = 4$, globally centered continuous covariate `X · 0 = ![1, 3, -3, -3, 1, 1]`
  having positive within-group variances $\hat\sigma_{x[0]}^2 = 1 > 0$ and
  $\hat\sigma_{x[1]}^2 = 4 > 0$, full-rank constrained identifiability for both the cat-modified
  and main-only models, and outcome `y = ![0, 2, 0, 0, 0, 0]`) where every group satisfies
  `globalMeanGroupCov r (X · 0) (X · 0) ℓ = 5`, yet the ABC-constrained OLS main slope differs
  between the cat-modified model ($\hat\alpha_1 = 1/3$) and the main-only model
  ($\hat\alpha_1^M = 1/9$). In `Papers/arxiv_2408_00618/ContinuousInvariance.lean` and
  `Papers/arxiv_2408_00618/ContinuousInference.lean`, `Papers.arxiv_2408_00618.thm_int_full_slopes_invariant`
  and its inference dependents (`multivar_full_abc_covFactor_slopes_eq`, `thm_int_full_se_le`,
  `thm_int_full_se_mle_le`, and `thm_int_full_se_unbiased_le`) formalize Theorem 4 and its
  corollaries under equality across groups of the within-group sample covariances `groupSampleCov`,
  matching the Appendix A proof (`main.tex:1746`) and specializing to Theorem 3
  (`thm_cts_slope_invariant`) when $p = 1$. (In Theorem 5, `main.tex:1029`–`1040`, the auxiliary
  OLS residuals $\bm{\hat e}_1$ from regressing $x_1$ on $x_2, \ldots, x_p$ and the categorical
  indicators satisfy $\sum_{r_i = r} \hat e_{i1} = 0$ for every group $r$, so both centering
  conventions coincide identically; see
  `Papers.arxiv_2408_00618.groupSampleCov_auxResidual_eq_globalMeanGroupCov`.)

## Section-to-Module Mapping

| Source section (`arXiv:2408.00618v1`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Section 1, Section 2.1, Appendix B | `Papers/arxiv_2408_00618/Identification.lean` | Main-only and cat-modified models (`mainOnlyReg`, `catModifiedReg`, ANCOVA and two-way ANOVA specializations), group-specific slopes (`catModifiedSlope`), RGE/STZ/ABC constraint predicates (`IsAbcMain`, `IsAbcCtsInt`, `IsAbcCatCatPair`, `IsAbcCatCat`), group-averaged slope and partial-dependence identifications, **Lemma 1** (`abc_intercept_eq_expectation`, `sample_abc_intercept_eq_expectation`), **Lemma 2** (`abc_cat_cat_omitted_constraint`, `sample_abc_cat_cat_omitted_constraint`), and GLM / logistic / Poisson ABC link-slope and weighted geometric-mean theorems (`logistic_abc_exp_main_slope_eq_geom_mean`, `poisson_abc_exp_main_slope_eq_geom_mean`) |
| Section 2.2, Section 3.1 (Theorem 1), Appendix A | `Papers/arxiv_2408_00618/ConstrainedEstimation.lean` | QR and orthonormal nullspace reparametrization (`IsQrConstraintDecomp`, `IsNullspaceBasis`, `nullspaceBasisMatrix`), penalized constrained optimization equivalence (`isMinOn_penalizedObjective_iff_reparam`), canonical constrained OLS estimator, homoskedastic covariance factor, and standard error (`constrainedOlsEstimate`, `constrainedOlsCovFactor`, `constrainedOlsSE`), constrained partial-orthogonality invariance, **Theorem 1** (`thm_intercept_variational`, `thm_intercept_constrainedOls`), and non-vacuity witness (`thm_intercept_nonvacuity_witness`) |
| Section 3.1 (Theorem 2), Section 3.2 (Theorem 6) | `Papers/arxiv_2408_00618/CategoricalInvariance.lean` | Constrained RSS, MLE and unbiased residual variances, adjusted-$R^2$ equivalences (`unbiasedResidualVar_twoBlock_le_iff_rel_rss_reduction`, `unbiasedResidualVar_le_iff_adjustedR2_le`), two-way ANOVA identifiability and orthogonality, **Theorem 2** (`thm_cat_cat_main_effects_invariant`), **Theorem 6** (`thm_cat_cat_se_le`, `thm_cat_cat_se_mle_le`, `thm_cat_cat_se_unbiased_le`), and unbalanced two-way ANOVA non-vacuity and RGE contrast (`twoWay_abc_nonvacuity_and_rge_contrast`) |
| Section 3.1 (Equation (13), Theorems 3–5) | `Papers/arxiv_2408_00618/ContinuousInvariance.lean` | Within-group sample variance and covariance (`groupSampleVar`, `groupSampleCov`), indicator-matrix FWL projections, **Theorem 3** (`thm_cts_slope_invariant`), **Theorem 4** (`thm_int_full_slopes_invariant`) and counterexample (`globalMeanGroupCov_not_invariant_counterexample`), auxiliary residual covariance identities, **Theorem 5** (`thm_int_local_slope_invariant`), and multivariable non-vacuity witness (`multivar_abc_nonvacuity_witness`) |
| Section 3.2 (Theorem 7), Section 5 | `Papers/arxiv_2408_00618/ContinuousInference.lean` | Nested three-block RSS and MLE variance dominance, closed-form FWL slope standard-error formulas and ratio identity (`ancova_slope_se_ratio_eq`), **Theorem 7** (`thm_se_ancova_slope_le`, `thm_se_ancova_slope_mle_le`, `thm_se_ancova_slope_unbiased_le`), multivariable SE dominance extensions (`thm_int_full_se_le`, `thm_int_full_se_mle_le`, `thm_int_full_se_unbiased_le`, `thm_int_local_se_le`, `thm_int_local_se_mle_le`, `thm_int_local_se_unbiased_le`), balanced two-level categorical symmetry (`ancovaCatMod_balanced_symmetry`), and unbalanced ANCOVA non-vacuity and RGE/STZ contrast (`ancova_abc_nonvacuity_and_rge_stz_contrast`) |
| Appendix A (classical prerequisite) | `PaperLib/Statistics/LinearModel/FrischWaughLovell.lean` | Reusable hat matrix (`ProbabilityTheory.olsHatMatrix`), residual-maker matrix (`ProbabilityTheory.residualMaker`), partitioned Frisch–Waugh–Lovell estimator, residual, and inverse-Gram block theorems, and partial-orthogonality invariance |
