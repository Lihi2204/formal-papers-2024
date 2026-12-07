# Roughness Regularization for Functional Data Analysis with Free Knots Spline Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Roughness regularization for functional data analysis with free knots spline estimation*
- **Author(s)**: Anna De Magistris, Valentina De Simone, Elvira Romano, Gerardo Toraldo
- **Copyright**: Copyright © 2024 Anna De Magistris, Valentina De Simone, Elvira Romano, Gerardo Toraldo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05159 (`arXiv:2407.05159v1`); DOI: https://doi.org/10.1007/s11222-024-10474-w; arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, equations, and Proposition 1 of `arXiv:2407.05159v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `megatheorem` dependencies.

The formalization covers the analytical and linear-algebraic theory of Sections 2 and 3 (Equations 1–12, the Jupp knot transformation and its explicit inverse bijection, Proposition 1, and the gradual node addition algorithm) together with the evaluation metrics, synthetic benchmark mean curves, and time-series standardization formulas of Sections 4 and 5. The empirical R simulation tables and COVID-19 country clustering output tables in Sections 4 and 5 are numerical case studies rather than mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 2.1 (Equations 1–9) | `Papers/arxiv_2407_05159/RoughnessPenalty.lean` | `l2InnerProduct`, `basisExpansion`, `sampleBasisExpansion`, `basisEvalMatrix`, `leastSquaresObjective`, `lsCoeffEstimator`, `lsFittedMatrix`, `leastSquaresObjective_le_iff_eq_lsCoeffEstimator`, `roughnessPenaltyOrder`, `linearDiffOp`, `roughnessPenaltyL`, `roughnessMatrix`, `roughnessMatrix_posSemidef`, `doublePenalizedObjective`, `doublePenalizedSystemMatrix`, `doublePenalizedEstimator`, `doublePenalizedFitted`, `doublePenalizedObjective_le_iff_eq_estimator` |
| Section 3 (Jupp transformation, Equation 10, Proposition 1, Equations 11–12, Gradual Node Addition) | `Papers/arxiv_2407_05159/FreeKnotsSpline.lean` | `IsStrictlyAscendingKnots`, `extendedKnot`, `knotSpacing`, `juppTransform`, `juppInverse`, `juppTransform_juppInverse`, `juppInverse_juppTransform`, `juppEquiv`, `clampedFreeKnotSeq`, `freeKnotBSplineBasis`, `sum_freeKnotBSplineBasis_eq_one`, `freeKnotJointObjective`, `freeKnotSystemMatrix`, `minEigenvalue`, `maxEigenvalue`, `eigenvalueSpectrum`, `weyl_min_max_add_chain`, `sigmaMinus`, `sigmaPlus`, `proposition_one_posDef_and_spectrum_subset`, `sigmaMinus_pos`, `reducedKnotObjective`, `insertKnot`, `gradualNodeCandidates`, `GradualNodeStage`, `runGradualNodeStage_ascending_and_objective_le` |
| Sections 4 & 5 (Regimes *FS0*/*FS1*/*FS2*, synthetic curves, $\mathrm{ISSE}$, $df$, $\mathrm{GCV}$, $\mathrm{RI}$, $\mathrm{ARI}$, country standardization, and joint non-vacuity witnesses) | `Papers/arxiv_2407_05159/EvaluationAndWitnesses.lean` | `fs0SystemMatrix`, `fs1SystemMatrix`, `fs2SystemMatrix`, `minEigenvalue_fs0_le_fs1_le_fs2`, `syntheticCurve₁`, `syntheticCurve₂`, `syntheticCurve₃`, `syntheticCurve₄`, `intervalISSE`, `intervalISSE_split_tails`, `smootherMatrix`, `effectiveDegreesOfFreedom`, `effectiveDegreesOfFreedom_zero_penalties`, `gcvScore`, `randIndex`, `randIndex_mem_Icc`, `adjustedRandIndex`, `countryStandardize`, `sampleMean_countryStandardize`, `sum_sq_countryStandardize`, `exists_joint_intended_domain_proposition_one_witness` |
