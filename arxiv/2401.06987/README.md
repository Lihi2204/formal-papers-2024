# Cramér–Rao Bound and Absolute Sensitivity in Chemical Reaction Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitri Loutchko, Yuki Sughiyama, and Tetsuya J. Kobayashi,
*Cramer-Rao bound and absolute sensitivity in chemical reaction networks* (`arXiv:2401.06987v2`).

## Source & Attribution

- **Title**: *Cramer-Rao bound and absolute sensitivity in chemical reaction networks*
- **Author(s)**: Dimitri Loutchko, Yuki Sughiyama, Tetsuya J. Kobayashi
- **Copyright**: Copyright © 2025 Dimitri Loutchko, Yuki Sughiyama, Tetsuya J. Kobayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06987 (`arXiv:2401.06987v2`); arXiv q-bio.MN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and analytical
derivations in `article_arxiv_2.tex` (Sections 1–5 and Supplementary
Sections S1–S3) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Section 5.3 and Supplementary Section S3 also report Monte Carlo sampling histograms
over $10^6$ random concentration vectors and numerical ODE integration of a degree-5 steady-state
polynomial; the exact algebraic identities, symmetry involutions, complex-balancing conditions, and
pointwise asymmetry witnesses underlying those experiments are proved formally.

## Module Structure

- [`Papers/arxiv_2401_06987.lean`](Papers/arxiv_2401_06987/): Top-level umbrella importing all modules in `namespace Papers.arxiv_2401_06987`.
- [`Papers/arxiv_2401_06987/AbsoluteSensitivity.lean`](Papers/arxiv_2401_06987/AbsoluteSensitivity.lean): Section 1 notation (`vecExp`, `vecLog`, `hadamard`, `diagX`, `diagInvX`, `stdInner`, `weightedInner`, `invXInner`, `jacobianMatrix`), Section 2 CRN dynamics (`ReactionNetwork`, `concentrationSpace`, `crnVectorField`, `steadyStateManifold`, `kerST`, `imS`, `conservedQuantities`, `stoichiometricPolytope`, `conservedParameterSpace`, `sensitivityMatrix`), Section 3 absolute sensitivities (`absCrossSensitivity`, `absSensitivity`, `absSensitivityMatrix`), basis independence and trace identity (`absSensitivityMatrix_basis_independent`, `absSensitivityMatrixAt_basis_independent`, `trace_absSensitivityMatrix_eq_dim`, `sum_absSensitivity_eq_finrank_kerST`), orthogonal decomposition (`kerST_inf_imS_eq_bot`, `kerST_sup_imS_eq_top`), and core quasi-thermostatic definitions.
- [`Papers/arxiv_2401_06987/QuasiThermostatic.lean`](Papers/arxiv_2401_06987/QuasiThermostatic.lean): Section 4.1 quasi-thermostatic steady state manifolds (`quasiThermostaticManifold_eq_of_mem`), exponential-family parametrization (`range_expParam_eq_quasiThermostaticManifold`, `expParam_injective`), Birch's theorem (`eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq`, `existsUnique_expParam_conservedQuantities_eq`, `existsUnique_mem_quasiThermostaticManifold_inter_posStoichiometricPolytope`, `birchSection`), and Section 4.2 differential geometry (`jacobianMatrix_expParam`, `fisherInverseMatrix_posDef`, `gEta_posDef`, `jacobianMatrix_coordChange_eq_gEta`, `sensitivityMatrix_comp_expParam_eq_quasiThermostaticSensitivityMatrix`, `absSensitivityMatrixAt_comp_expParam_eq_quasiThermostaticAbsSensitivityMatrix`).
- [`Papers/arxiv_2401_06987/CramerRaoBound.lean`](Papers/arxiv_2401_06987/CramerRaoBound.lean): Section 4.3 and Supplementary Section S1 multivariate Cramér–Rao bound (`cramerRao_cauchy_schwarz`, `cramerRao_bound`, `cramerRao_bound_absSensitivityMatrix`, `cramerRao_bound_id`), Section 4.4 tightening via orthogonal projection (`quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent`, `quasiThermostaticAbsSensitivityMatrix_eq_diagX_mul_optimalCovId`, `quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent`), general Riemannian metric formula (`absCrossSensitivity_eq_weightedInner_of_posDef`), interval bound (`quasiThermostaticAbsSensitivity_mem_Icc`), and detailed balance (`quasiThermostaticAbsCrossSensitivity_detailed_balance`).
- [`Papers/arxiv_2401_06987/GlyoxylateExample.lean`](Papers/arxiv_2401_06987/GlyoxylateExample.lean): Section 5 and Supplementary Sections S2–S3 analysis of the 5-species, 4-reaction IDHKP-IDH glyoxylate bypass regulation system (`idhStoichMatrix`, `isConservationBasisMatrix_idhBasisU`, `projTangent_idhBasisU_single_three_eq_smul_idhW3`, `idh_absSensitivity_four_eq_inv_one_add_ratio`, `idh_absSensitivity_one_eq` through `idh_absSensitivity_five_eq`, `idh_absSensitivity_pos_and_lt_one`, `idh_sum_absSensitivity_eq_two`, `idhComplexBalanceCondition_of_flux_eq_zero`, `exists_positive_rates_complexBalanced_at`, `exists_concentrationSpace_absSensitivity_ne`, `idh_absSensitivity_comp_rev`, `idh_absSensitivity_comp_swap_one_three`).
