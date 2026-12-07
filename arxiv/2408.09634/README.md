# Branch and Bound to Assess Stability of Regression Coefficients in Uncertain Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson, and
Daniel Razo, *"Branch and Bound to Assess Stability of Regression Coefficients in Uncertain
Models"* (`arXiv:2408.09634v1`, https://arxiv.org/abs/2408.09634).

## Source & Attribution

- **Title**: *Branch and Bound to Assess Stability of Regression Coefficients in Uncertain Models*
- **Author(s)**: Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson, Daniel Razo
- **Copyright**: Copyright © 2024 Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson, Daniel Razo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09634 (`arXiv:2408.09634v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, propositions, and algorithmic correctness results from
`arXiv:2408.09634v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), built on shared `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory` linear-model projections, partitioned-OLS identities, and confounding interval
machinery from `PaperLib/Statistics/LinearModel/ConfoundingInterval.lean`, and Pearl's
back-door criterion `Digraph.IsBackDoorSet` from `PaperLib/Statistics/Causal/DSeparation.lean`):

1. **Least-Squares Projection Operators and Residual Matrices (Section 2)**:
   - Mean-zero vectors (`IsMeanZero`), indexed covariate column submatrices $s[, I]$
     (`submatrixCols`), disjoint index cardinality bound $p_w + p_z \le p$
     (`card_add_card_le_of_disjoint`), augmented design matrices $[x \;\; U]$ (`augDesign`), and
     two-block covariate concatenations $[w \;\; z]$ (`blockCovariates`).
   - Least-squares fitted vectors $\hat{v}_w = w(w^{\mathsf{T}} w)^{-1} w^{\mathsf{T}} v$
     (`fittedVec`), residual vectors $v - \hat{v}_w$ (`residualVec`), fitted matrices $\hat{z}_w$
     (`fittedMat`), and residual matrices $z - \hat{z}_w$ (`residualMat`), together with
     idempotence, normal-equation orthogonality, Pythagorean norm decomposition, and mean-zero
     invariance.
   - Variance $\sigma^2$ (`vecVar`), standard deviation $\sigma$ (`vecStdDev`), correlation $\rho$
     (`vecCorr`), coefficient of determination $R^2_{U, v}$ (`coeffDet`), multiple correlation
     $R_{U, v}$ (`multCorr`), correlation of fitted projections $\hat{\rho}_{u, v}(U)$
     (`fittedCorr`), simple slope $\beta_{x, y; \emptyset}$ (`simpleSlope`), and adjusted slope
     $\beta_{x, y; U}$ (`adjSlope`), with equivalences to `ProbabilityTheory.sampleVariance`,
     `ProbabilityTheory.sampleStdDev`, `ProbabilityTheory.empiricalCorrelation`, and
     `ProbabilityTheory.olsSlope` on mean-zero vectors.
2. **Partial Regression Slope and Fitted-Value Identities (Section 3, Proposition 3.1)**:
   - Two-block orthogonal projection decomposition $\hat{v}_{w, z} = \hat{v}_w +
     \hat{v}_{z - \hat{z}_w}$ (`fittedVec_blockCovariates_eq_add`) and iterated residual identity
     (`residualVec_blockCovariates_eq_residualVec_residualMat`).
   - Equations (8a)--(8e) (`fittedVec_augDesign_blockCovariates_decomp`,
     `fittedVec_augDesign_blockCovariates_eq_split`,
     `fittedVec_augDesign_blockCovariates_eq_regroup`,
     `fittedVec_augDesign_blockCovariates_eq_next`,
     `fittedVec_augDesign_blockCovariates_eq_residual_design`,
     `fittedVec_augDesign_blockCovariates_eq_add_fittedVec`) and Proposition 3.1
     (`adjSlope_blockCovariates_eq_adjSlope_residual_left`,
     `adjSlope_residual_left_eq_adjSlope_residual_both`,
     `adjSlope_blockCovariates_eq_adjSlope_residual_both`, `adjSlope_submatrixCols_union`):
     $$\beta_{x, y; w, z} = \beta_{x - \hat{x}_w, y; z - \hat{z}_w} =
       \beta_{x - \hat{x}_w, y - \hat{y}_w; z - \hat{z}_w}.$$
3. **Confounding Interval Bounds and Branch-and-Bound Search (Section 2, Equations (1)--(6) and Algorithm 1)**:
   - Equation (1) (`adjSlope_eq_vecStdDev_div_mul`, `adjSlope_residual_eq_formula`) expressing
     $\beta_{x - \hat{x}_w, y - \hat{y}_w; \tilde{z} - \hat{\tilde{z}}_w}$ in terms of residual
     standard deviations, residual correlation, residual multiple correlations, and fitted
     correlation.
   - Equations (2a)--(2c) (`coeffDet_blockCovariates_eq_add`, `coeffDet_submatrixCols_le`,
     `multCorr_submatrixCols_le`, `residual_parameter_bounds`) proving $-1 \le \hat{\rho} \le 1$
     and monotonicity of $R^2$ when covariates are added.
   - Equation (3) (`lowerFactor`, `upperFactor`, `lowerFactor_le_and_le_upperFactor`, `lowerBound`,
     `upperBound`, `lowerBound_le_adjSlope_residual`, `adjSlope_residual_le_upperBound`,
     `lowerBound_le_adjSlope_submatrixCols`, `adjSlope_submatrixCols_le_upperBound`) constructing
     the closed-form constant-time confounding interval bounds $l(w, z) \le
     \beta_{x - \hat{x}_w, y - \hat{y}_w; \tilde{z} - \hat{\tilde{z}}_w} \le u(w, z)$ over the
     parameter box of Equations (2a)--(2c) and proving their sharpness on the box
     (`exists_mem_box_eq_upperFactor`, `exists_mem_box_eq_lowerFactor`).
   - Equations (4)--(6) and Algorithm 1 (`updateLower`, `updateUpper`, `HasPotential`,
     `mem_Icc_of_not_hasPotential`, `not_hasPotential_after_update_of_isEmpty`, `branchScore`,
     `selectBranchCovariate`, `boundsQueueLoop`, `bounds`) formalizing the FIFO branch-and-bound
     algorithm and proving termination, global lower/upper bound soundness across all $2^p$
     covariate subsets (`bounds_lower_le_adjSlope`, `adjSlope_le_bounds_upper`), achievability
     (`exists_adjSlope_eq_bounds_lower`, `exists_adjSlope_eq_bounds_upper`), exact agreement with
     brute-force search (`bounds_fst_eq_bruteForceMin`, `bounds_snd_eq_bruteForceMax`), and
     partial identification under existence of a back-door admissible covariate subset
     (`causal_effect_mem_bounds_of_exists_admissible`).
4. **Trial Model Space Counts and Non-Vacuity Witnesses (Sections 3 and 4)**:
   - Model space cardinality $2^p$ (`card_covariate_models_eq_two_pow`), Table 3 brute-force queue
     counts for $p \in \{10, 21, 27, 30\}$ (`table3_bruteForce_queue_counts`), Section 4
     interaction covariate count $\left(\binom{7}{2} - 1\right) + 7 = 27$
     (`nhanes2_covariate_count`), and concrete full-rank mean-zero and causal-DAG witnesses on
     `Fin 4` (`proposition_danny_fin_four_witness`, `branch_and_bound_fin_four_witness`,
     `causal_partial_identification_fin_four_witness`).

## Formalization Notes

Three minor typographical slips in `main.tex` (`arXiv:2408.09634v1`) are recorded with their exact
mathematical meaning:
- Line 172, Equation (2a): the first subscript in $\hat{\rho}$ is written $\tilde{z}$ where
  $\tilde{z} - \hat{\tilde{z}}_w$ is intended (`residual_parameter_bounds`).
- Lines 292--293, Equations (8c)--(8d): the coefficient multiplying $(z - \hat{z}_w)$ is printed as
  $\beta_{w, y; x, z}$ where $\beta_{z, y; x, w}$ is intended
  (`fittedVec_augDesign_blockCovariates_eq_regroup`,
  `fittedVec_augDesign_blockCovariates_eq_next`).
- Line 360 (Section 4): $2^{27} = 134{,}217{,}728$ is printed with a missing digit grouping as
  `1,342,17,728` (`nhanes2_covariate_count`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: $2^p$ model space & back-door partial identification) | `Papers/arxiv_2408_09634/BranchAndBound.lean` | `card_covariate_models_eq_two_pow`, `causal_effect_mem_bounds_of_exists_admissible`, `causal_partial_identification_fin_four_witness` |
| Section 2 (Methods: fitted projections, residuals, $\sigma^2, \rho, R^2, \hat{\rho}, \beta$) | `Papers/arxiv_2408_09634/Projection.lean` | `IsMeanZero`, `submatrixCols`, `augDesign`, `blockCovariates`, `fittedVec`, `residualVec`, `fittedMat`, `residualMat`, `vecVar`, `vecStdDev`, `vecCorr`, `coeffDet`, `multCorr`, `fittedCorr`, `simpleSlope`, `adjSlope`, `covSlopes` |
| Section 3, Proposition 3.1 & Equations (8a)--(8e) | `Papers/arxiv_2408_09634/PartialRegression.lean` | `adjSlope_blockCovariates_eq_adjSlope_residual_left`, `adjSlope_residual_left_eq_adjSlope_residual_both`, `adjSlope_blockCovariates_eq_adjSlope_residual_both`, `adjSlope_submatrixCols_union`, `fittedVec_augDesign_blockCovariates_decomp`, `fittedVec_augDesign_blockCovariates_eq_split`, `fittedVec_augDesign_blockCovariates_eq_regroup`, `fittedVec_augDesign_blockCovariates_eq_next`, `fittedVec_augDesign_blockCovariates_eq_residual_design`, `fittedVec_augDesign_blockCovariates_eq_add_fittedVec`, `proposition_danny_fin_four_witness` |
| Section 2, Equations (1)--(3) (Sensitivity formula, $R^2$ monotonicity, bounds $l(w, z), u(w, z)$, box sharpness) | `Papers/arxiv_2408_09634/SensitivityInterval.lean` | `adjSlope_eq_vecStdDev_div_mul`, `adjSlope_residual_eq_formula`, `coeffDet_submatrixCols_le`, `residual_parameter_bounds`, `lowerFactor`, `upperFactor`, `exists_mem_box_eq_upperFactor`, `exists_mem_box_eq_lowerFactor`, `lowerBound`, `upperBound`, `lowerBound_le_adjSlope_residual`, `adjSlope_residual_le_upperBound`, `lowerBound_le_adjSlope_submatrixCols`, `adjSlope_submatrixCols_le_upperBound` |
| Section 2, Equations (4)--(6) & Algorithm 1 (`Bounds`) | `Papers/arxiv_2408_09634/BranchAndBound.lean` | `updateLower`, `updateUpper`, `HasPotential`, `mem_Icc_of_not_hasPotential`, `branchScore`, `selectBranchCovariate`, `boundsQueueLoop`, `bounds`, `bounds_lower_le_adjSlope`, `adjSlope_le_bounds_upper`, `exists_adjSlope_eq_bounds_lower`, `exists_adjSlope_eq_bounds_upper`, `bounds_fst_eq_bruteForceMin`, `bounds_snd_eq_bruteForceMax` |
| Section 3, Table 3 & Section 4 (`NHANES_2` covariate count) | `Papers/arxiv_2408_09634/BranchAndBound.lean` | `table3_bruteForce_queue_counts`, `nhanes2_covariate_count`, `branch_and_bound_fin_four_witness` |
