# Differentially Private Fair Binary Classifications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in:

- **Hrad Ghoukasian and Shahab Asoodeh**, *Differentially Private Fair Binary Classifications*,
  `arXiv:2402.15603v2` (2024), https://arxiv.org/abs/2402.15603.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Differentially Private Fair Binary Classifications*
- **Author(s)**: Hrad Ghoukasian, Shahab Asoodeh
- **Copyright**: Copyright © 2024 Hrad Ghoukasian, Shahab Asoodeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15603 (`arXiv:2402.15603v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, intermediate lemmas, propositions, and theorems from Section II,
Section III, and Appendix A (together with the empirical statistical parity gap definition in
Appendix B) of `arXiv:2402.15603v2` (`second_version_arXiv_new_template.tex`) are formalized inside
`namespace Papers.arxiv_2402_15603`.

Section IV and Appendix B present empirical benchmark evaluations of Algorithm 2 against DP-FERMI
on the UCI Adult and Credit Card datasets using PyTorch/Opacus DP-SGD runs and PRV/moments/GDP
numerical privacy accountants; those empirical experiments and benchmark tables are non-theorem
material outside the scope of the formal proofs.

## Module Map

- `Papers/arxiv_2402_15603.lean` (`Papers.arxiv_2402_15603`): top-level umbrella module exporting
  the formalization.
- `Papers/arxiv_2402_15603/Defs.lean`:
  - Section II: joint and conditional subgroup distributions
    (`subgroupEvent`, `marginalY`, `marginalX`, `condSubgroup`, `condFeatureMarginal`,
    `marginalX_eq_add_condFeatureMarginal`), group restrictions and decoupled combinations
    (`restrictGroup`, `combineDecoupled`, `ofDetClassifierOf`, `ofDetClassifier`), probabilistic
    ordering $\le_\eta$ (`ProbLe`), deterministic, general-probability-space, and $U(0, 1)$
    statistical parity gaps (`statParityGap`, `IsStatParity`, `randStatParityGapOf`,
    `IsRandStatParityOf`, `randStatParityGap`, `IsRandStatParity`), prediction-change metrics
    (`subDisagreeProb`, `totalDisagreeProb`, `randSubDisagreeProbOf`, `randTotalDisagreeProbOf`,
    `randSubDisagreeProb`, `randTotalDisagreeProb`), and conditioning bridges
    (`cond_posPred_eq_groupPosProb`, `cond_rand_posPred_eq_randGroupPosProbOf`).
- `Papers/arxiv_2402_15603/AlgorithmDefs.lean`:
  - Section III & Appendix B: empirical positive-prediction rates and empirical statistical parity
    gap (`empiricalPosRate`, `empiricalStatParityGap`, `subPosProb_empiricalMeasureOfFintype`,
    `statParityGap_empiricalMeasureOfFintype`), unit-interval projection $[\cdot]_0^1$ (`projUnit`,
    `abs_projUnit_add_sub_le`), randomized post-processing (`postProcessFair`), Algorithm 1
    (`optimalFairClassifier`), Algorithm 2 (`noisyPosRate`, `privateFairClassifier`),
    `laplacePairMeasure`, the minimum prediction-change benchmark $\mathrm{err}^*$ (Equation (1)
    `\label{Def:err}`; `errStar`, `alg2ErrStar`), and Laplace quantile/moment helpers
    (`laplaceNoiseQuantile`, `laplaceNoiseMean`).
- `Papers/arxiv_2402_15603/Algorithm2Mechanism.lean`:
  - Section III-B, Algorithm 2: subgroup extraction (`subdatasetOfEmb`),
    projected Laplace empirical-rate kernels (`noisyPosRateMeasure`, `noisyPosRateKernel`,
    `ratePairKernel`), single-$M$ sequential-composition mechanisms (`algorithm2ParamMeasure`,
    `algorithm2ClassifierMeasure`, `algorithm2EvalMeasure`), pushforward/`bind` structural
    equivalences (`algorithm2ParamMeasure_eq_map_prod`, `algorithm2ClassifierMeasure_eq_map_prod`,
    `algorithm2ClassifierMeasure_eq_bind`), and the attribute-filtered Line 1 formulation
    (`empiricalPosRateByAttr`, `noisyPosRateByAttrMeasure`, `ratePairByAttrKernel`,
    `algorithm2ByAttrClassifierMeasure`) with subgroup-bijection bridges
    (`empiricalPosRateByAttr_eq_empiricalPosRate_of_emb`,
    `algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure`).
- `Papers/arxiv_2402_15603/Proposition1.lean`:
  - Proposition 1 (`\label{proposition1}`, `proposition1_det`, `proposition1_of_measure`,
    `proposition1`, `proposition1_joint_of_measure`, `proposition1_joint`) and Appendix A
    Equations (2)–(3) (`\label{eq:tv_bound}`,
    `abs_subPosProb_sub_le_subDisagreeProb`, `abs_subPosProb_sub_randGroupPosProbOf_le`,
    `abs_subPosProb_sub_randGroupPosProb_le`, `abs_subPosProb_sub_le_add_gamma`,
    `abs_subPosProb_sub_le_add_gamma_randOf`, `abs_subPosProb_sub_le_add_gamma_rand`).
- `Papers/arxiv_2402_15603/PostProcessRates.lean`:
  - Appendix A threshold probabilities (`measureReal_Iic_uniformMeasure_zero_one`,
    `measureReal_Ioi_uniformMeasure_zero_one`), unit-interval threshold containment, two-threshold
    fair post-processing (`gammaFairOfGe`, `measurable_gammaFairOfGe`), and exact closed-form
    acceptance and disagreement rates for `postProcessFair` across both regimes
    (`randGroupPosProb_postProcessFair_*`, `randSubDisagreeProb_postProcessFair_*`).
- `Papers/arxiv_2402_15603/NonPrivateFairness.lean`:
  - Theorem 2 (`\label{algorithm1guarantees}`, `measurable_optimalFairClassifier`,
    `randStatParityGap_optimalFairClassifier`, `randTotalDisagreeProb_optimalFairClassifier`,
    `algorithm1_guarantees_of_measure`, `algorithm1_guarantees`, `algorithm1_guarantees_of_ge`,
    `algorithm1_guarantees_joint`), and exact characterization of $\mathrm{err}^*$ (`sub_le_errStar`,
    `errStar_eq_max_zero_sub`, `exists_measurable_isRandStatParity_eq_errStar`,
    `exists_isRandStatParity_eq_errStar`, `errStar_eq_sInf_measurable`,
    `errStar_le_of_isRandStatParityOf`, `errStar_zero_eq`).
- `Papers/arxiv_2402_15603/PrivacyComposition.lean`:
  - Global $\ell_1$-sensitivity and $(\varepsilon, 0)$-DP of projected Laplace empirical-rate
    estimation (`abs_empiricalPosRate_sub_le`, `isDifferentiallyPrivate_noisyPosRateMeasure`,
    `adjacentDatasets_subdatasetOfEmb`, `isDifferentiallyPrivate_noisyPosRateMeasure_emb`,
    `abs_empiricalPosRateByAttr_sub_le`, `isDifferentiallyPrivate_noisyPosRateByAttrMeasure`).
  - Measure-theoretic adaptive sequential composition derived from
    `PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition`
    (`isApproxIndistinguishable_compProd`, `isDifferentiallyPrivate_compProd`), Definition-1
    exact-one-record DP equivalence (`isDifferentiallyPrivate_iff_hammingDistOne`), and Theorem 3
    Part 1 (`isDifferentiallyPrivate_algorithm2ParamMeasure`, `isDifferentiallyPrivate_algorithm2`,
    `isDifferentiallyPrivate_algorithm2_of_hammingDistOne`,
    `isDifferentiallyPrivate_algorithm2_eval`, `isDifferentiallyPrivate_algorithm2ByAttr`,
    `isDifferentiallyPrivate_algorithm2ByAttr_of_hammingDistOne`).
- `Papers/arxiv_2402_15603/PointwiseBounds.lean`:
  - Appendix A Equation (4) and pointwise fairness and
    utility gap bounds (`randStatParityGap_postProcessFair_le`,
    `randTotalDisagreeProb_postProcessFair_le`,
    `randTotalDisagreeProb_sub_errStar_postProcessFair_le`,
    `randStatParityGap_privateFairClassifier_le_abs_err_add_shift`,
    `randStatParityGap_privateFairClassifier_le_abs_err_add_noise`,
    `randTotalDisagreeProb_sub_alg2ErrStar_le_shift`,
    `randTotalDisagreeProb_sub_alg2ErrStar_le_noise`).
  - Noise and joint parameter-noise measurability (`measurable_subPosProb_of_joint`,
    `measurable_estErrSum`, `measurable_randStatParityGap_privateFairClassifier_joint`,
    `measurable_randTotalDisagreeProb_privateFairClassifier_joint`, `measurable_alg2ErrStar_joint`).
- `Papers/arxiv_2402_15603/LaplaceBounds.lean`:
  - Coordinatewise Laplace tail bounds (lines 1096–1104;
    `measureReal_abs_gt_laplaceMeasure_le`, `one_sub_exp_le_measureReal_abs_le_laplaceMeasure`,
    `probLe_abs_laplaceMeasure`, `probLe_abs_add_abs_laplacePairMeasure`), first absolute moments
    and Appendix A Equation (10) (`\label{eq: Expected Laplace}`, `integral_abs_laplaceMeasure`,
    `integral_abs_add_abs_laplacePairMeasure`), and product lifting helpers
    (`probLe_prod_of_forall`, `integral_prod_le_of_forall`).
- `Papers/arxiv_2402_15603/EmpiricalConcentration.lean`:
  - Finite-sample Hoeffding concentration bounds (Equations (5)–(6),
    `measureReal_abs_empiricalPosRate_sub_ge_le`, `probLe_abs_empiricalPosRate_sub_subPosProb`),
    Appendix A Equation (7) (`\label{eq:laplace_upper_bound}`,
    `probLe_sample_and_laplace_error_sum`), variance and $L^1$ empirical-rate bounds including
    Equation (11) (`\label{eq: expected approx error}`,
    `integrable_abs_empiricalPosRate_sub_subPosProb`,
    `integral_abs_empiricalPosRate_sub_subPosProb_le`, `integral_sample_and_laplace_error_sum_le`),
    `sampleMeasure`, `v2FairnessQuantile`, `v2FairnessMean`, and joint parameter-sample-noise
    measurability (`measurable_randStatParityGap_privateFairClassifier_jointSample`,
    `measurable_randTotalDisagreeProb_privateFairClassifier_jointSample`,
    `measurable_alg2ErrStar_jointSample`).
- `Papers/arxiv_2402_15603/Theorem3Guarantees.lean`:
  - Section III-B Theorem 3 Parts 1–3 in fixed-dataset, sample-and-noise,
    joint parameter-sample-noise, proportional-split, attribute-filtered, conditional-marginal, and
    `HammingDistOne` forms (`theorem3_guarantees`, `theorem3_guarantees_prop`,
    `theorem3_guarantees_byAttr`, `theorem3_guarantees_joint`, `theorem3_guarantees_joint_prop`,
    `theorem3_guarantees_of_hammingDistOne`, `theorem3_guarantees_byAttr_of_hammingDistOne`).
- `Papers/arxiv_2402_15603/Proposition4Guarantees.lean`:
  - Section III-B Proposition 4 integrability lemmas and expectation bounds in
    fixed-dataset, sample-and-noise, joint parameter-sample-noise, proportional-split,
    fixed-classifier, and conditional-marginal forms (`proposition4_guarantees`,
    `proposition4_guarantees_prop`, `proposition4_guarantees_fixed`,
    `proposition4_guarantees_joint`, `proposition4_guarantees_joint_prop`).
- `Papers/arxiv_2402_15603/EuclideanWitnesses.lean`:
  - Joint non-degenerate Euclidean witnesses on `EuclideanSpace ℝ (Fin 2)` for Algorithms 1 and 2
    (`exists_euclidean_optimalFairClassifier_witness`, `exists_euclidean_algorithm2_witness`).
