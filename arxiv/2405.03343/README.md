# An Efficient Hierarchical Bayesian Method for the Kuopio Tomography Challenge 2023 (`arXiv:2405.03343`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, variational problems, optimization identities, and two-phase hybrid Iterative Alternating Sequential (IAS) algorithm in Monica Pragliola, Daniela Calvetti, and Erkki Somersalo, *An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023* (`arXiv:2405.03343v1`, `paper_arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023*
- **Author(s)**: Monica Pragliola, Daniela Calvetti, Erkki Somersalo
- **Copyright**: Copyright © 2024 Monica Pragliola, Daniela Calvetti, Erkki Somersalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03343 (`arXiv:2405.03343v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations are scoped inside `namespace Papers.arxiv_2405_03343` and exported through [`Papers/arxiv_2405_03343.lean`](Papers/arxiv_2405_03343/) (from `Papers/arxiv_2405_03343/`). The formalization covers every mathematical model, variational equivalence, convexity regime, coordinate-update characterization, linear-system duality, algorithmic invariant, and benchmark geometry/parameter consistency theorem in Sections 2–5 of `paper_arxiv.tex` (the empirical MATLAB runtimes, reconstructed images, and KTC23 dataset SSIM scores in Section 5 / Table 1 are experimental measurements and are outside the scope of formal mathematical proof).

| Module | Source section (`paper_arxiv.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`CompleteElectrodeModel.lean`](Papers/arxiv_2405_03343/CompleteElectrodeModel.lean) | Section 2 (sec:eit, eq:CEM1–eq:inpb1) | `zeroSumSpace`, `finrank_zeroSumSpace`, `CEMState`, `cemBilinForm`, `isCoercive_cemBilinForm`, `existsUnique_cemWeakSol`, `cemResistanceOp_symm`, `cemResistanceOp_inner_pos`, `cemGalerkinSolOp`, `cemGalerkin_cea_bound`, `cemResistanceMatrix`, `cemResistanceMatrix_mulVec_eq`, `isSymm_cemResistanceMatrix`, `posSemidef_cemResistanceMatrix`, `cemResistanceMatrix_dotProduct_mulVec_pos`, `cemNoisyVoltageObs`, `exists_cem_unitDisc_witness` |
| [`MeshIncidence.lean`](Papers/arxiv_2405_03343/MeshIncidence.lean) | Sections 2–5 (eq:inpb2, eq:zeta, eq:subzeta, eq:subalpha) | `nodalConductivity`, `nodalConductivity_at_node`, `nodalConductivity_on_boundary`, `nodalConductivity_bounds_of_partition`, `meshIncidenceMatrix`, `card_support_meshIncidenceMatrix_row_le_two`, `injective_mulVec_meshIncidenceMatrix_iff`, `rank_meshIncidenceMatrix_eq_card_iff`, `pinv_eq_inv_transpose_mul_self_mul_transpose`, `weightedIncidence`, `mem_range_weightedIncidence_of_isMin`, `diamondIncidence`, `pinv_diamondIncidence`, `ktc23_geometry_arithmetic` |
| [`BayesianModel.lean`](Papers/arxiv_2405_03343/BayesianModel.lean) | Section 3 (sec:bayes, eq:lik–eq:map), Section 4.2c | `covInvSqrt`, `covInvSqrt_whiteNoise`, `gaussianLikelihoodKernel`, `condGaussianPriorKernel`, `genGammaHyperpriorPDF`, `genGammaHyperpriorMeasure`, `gibbsEnergy`, `posteriorKernel_eq_jointPriorNormConst_mul_exp`, `IsGibbsMAPEstimate`, `strictConvexOn_gibbsEnergy_linear`, `existsUnique_isGibbsMAPEstimate_linear`, `convexOn_hyperpriorPenalty_Ioc`, `strictConcaveOn_hyperpriorPenalty_Ici`, `not_convexOn_gibbsEnergy_of_lt_one` |
| [`ThetaUpdate.lean`](Papers/arxiv_2405_03343/ThetaUpdate.lean) | Section 4 (sec:ias, eq:conpar1, eq:conpar2, update_theta), Section 5 | `focalityParam`, `thetaSubObj`, `thetaFirstOrderRes`, `existsUnique_thetaSubObj_minimizer`, `thetaUpdateSol`, `thetaUpdateGamma`, `thetaUpdateInvGamma`, `sqrt_thetaUpdateSol_half_cubic`, `SatisfiesHybridConsistency`, `existsUnique_hybridConsistency_half`, `existsUnique_hybridConsistency_invGamma`, `satisfiesHybridConsistency_ktc23_half`, `satisfiesHybridConsistency_ktc23_invGamma` |
| [`HybridIAS.lean`](Papers/arxiv_2405_03343/HybridIAS.lean) | Section 4 (eq:par_hyb, eq:thstar, eq:rcth, eq:step3a1–eq:linsys2, Figure 1), Section 5 | `sensitivityScale`, `zetaSubObj`, `alphaSubObj`, `isMin_alphaSubObj_iff_isMin_zetaSubObj_on_range`, `tikhonovNormalSol_eq_tikhonovAdjointSol`, `isUniqueMin_tikhonovSubObj`, `gibbsEnergy_linearIasStep_le`, `isGibbsMAPEstimate_of_linearIasStep_fixed`, `hybridIAS`, `hybridIAS_invariants`, `exists_hybridIAS_eit_pipeline_witness` |
