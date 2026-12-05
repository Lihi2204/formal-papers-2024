# On the Minimum Strength of (Unobserved) Covariates to Overturn an Insignificant Result (`arXiv:2408.13901`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Danielle Tsao, Ronan Perry, and
Carlos Cinelli, *On the minimum strength of (unobserved) covariates to overturn an insignificant
result* (`arXiv:2408.13901`, `2025-09-22`).

## Source & Attribution

- **Title**: *On the minimum strength of (unobserved) covariates to overturn an insignificant result*
- **Author(s)**: Danielle Tsao, Ronan Perry, Carlos Cinelli
- **Copyright**: Copyright © 2025 Danielle Tsao, Ronan Perry, Carlos Cinelli (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2408.13901> (`arXiv:2408.13901`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- Every formalizable definition, theorem, corollary, remark, numerical example (Examples 1–5),
  empirical sensitivity calculation (Section 4, Table 1), and discussion theorem (Section 5,
  Table 2) in the compiled manuscript `main.tex` (`arXiv:2408.13901`,
  `2025-09-22`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero extra axioms.
- The separate unincluded online supplement described in the manuscript's `{supplement}` block
  (comparisons with `RV`/`XRV` and asymptotic sampling distributions) is not part of
  `main.tex` and is outside the scope of this formalization.
- General finite-sample partitioned ordinary least squares, Frisch–Waugh–Lovell identities,
  omitted-variable-bias formulas, and Student-$t$ / standard-normal critical quantiles are provided
  as reusable library modules in `PaperLib.Statistics.LinearModel.PartitionedOLS` and
  `PaperLib.Statistics.LinearModel.StudentTCritical`.

## Module Structure & Source Mapping

- Top-level export module: [`Papers/arxiv_2408_13901.lean`](Papers/arxiv_2408_13901/)
  (`'Papers.arxiv_2408_13901'`, all paper declarations in `namespace Papers.arxiv_2408_13901`).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`MaxAdjustedTStat.lean`](Papers/arxiv_2408_13901/MaxAdjustedTStat.lean) | Sections 2 & 3.1; Appendix (lines 164–341, 593–667) | `bonferroni_threshold_gt`, `relTStat_eq_relBias_mul_relSE`, `biasFactor`, `seFactor`, `ovb_bias_eq`, `ovb_se_eq`, `ovb_se_eq_samplePartialR2`, `signedAdjTStat`, `absAdjTStat`, `abs_multipleOlsTStat_long_eq`, `tendsto_relBias_atTop`, `tendsto_relSE_atTop`, `normObsTStat`, `normCritTStat`, `adjTStatObj`, `maxAdjTStat`, `optRy`, `optRd`, `maxAdjTStat_eq`, `abs_multipleOlsTStat_long_le_maxAdjTStat`, `tendsto_adjTStatObj_nhdsWithin_one_ry`, `tendsto_adjTStatObj_nhdsWithin_one_rd`, `abs_multipleOlsTStat_multi_le`, `adversarialLinearCombo`, `olsPartialR2_adversarialLinearCombo_y`, `olsPartialR2_adversarialLinearCombo_d_le`, `subset_covariate_tstat_le`, `example_one_maxAdjTStat_Ioo` |
| [`RobustnessValues.lean`](Papers/arxiv_2408_13901/RobustnessValues.lean) | Section 3.2 & Appendix (lines 347–534, 669–787) | `xrvi`, `xrvi_zero_eq`, `xrvi_zero_empty_of_fr_eq_zero`, `tendsto_xrvi_zero_nat_atTop`, `xrvi_one_eq`, `tendsto_xrvi_one_nat_atTop`, `rvi`, `rvi_eq`, `seFactor_rvi_eq_one`, `rvi_interior_cond_iff`, `tendsto_rvi_nat_atTop`, `xrvi_antiOn`, `xrvi_one_le_rvi_and_rvi_le_xrvi_zero`, `xrvi_rvi_eq_rvi`, `xrviQuadA`, `xrviQuadB`, `xrviQuadC`, `xrviThresholdQ`, `xrvi_eq` |
| [`ExamplesAndDiscussion.lean`](Papers/arxiv_2408_13901/ExamplesAndDiscussion.lean) | Sections 3.1, 3.2, 4 & 5 (lines 295–341, 400–584) | `no_reversal_of_maxAdjTStat_lt`, `no_reversal_multi_of_maxAdjTStat_lt`, `nonlinear_feature_count`, `maxAdjTStat_subset_mono`, `example_two_xrvi_zero`, `example_three_xrvi_one_df100`, `example_four_xrvi_one_df1000`, `example_five_rvi`, `empirical_example_table_one`, `reversal_driven_by_bias_of_ry_le_half`, `reversal_driven_by_bias_standard_threshold`, `table_two_xrvi_zero_bounds`, `concrete_insignificant_to_significant_reversal_witness` |
