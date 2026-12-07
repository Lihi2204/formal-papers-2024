# Data Collaboration Analysis with Orthonormal Basis Selection and Alignment (`arXiv:2403.02780v9`)

> This formalization is of v9 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, privacy guarantees, communication
analysis, basis-alignment concordance theorems, and complexity bounds in Keiyu Nosaka, Yamato
Suetake, Yuichi Takano, and Akiko Yoshise, *"Data Collaboration Analysis with Orthonormal Basis
Selection and Alignment"* (`arXiv:2403.02780v9`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Data Collaboration Analysis with Orthonormal Basis Selection and Alignment*
- **Author(s)**: Keiyu Nosaka, Yamato Suetake, Yuichi Takano, Akiko Yoshise
- **Copyright**: Copyright © 2026 Keiyu Nosaka, Yamato Suetake, Yuichi Takano, Akiko Yoshise (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02780 (`arXiv:2403.02780v9`); DOI: https://doi.org/10.1016/j.compeleceng.2026.111192; Computers and Electrical Engineering, Volume 135, 2026, 111192
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, protocols, propositions, and theorems in Sections 1–5 together
with the theoretical complexity inequality in Section 6 (the complexity summary table) of
`arXiv:2403.02780v9` (`arxiv.tex`) are formalized inside `namespace Papers.arxiv_2403_02780`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero external `megatheorem` axioms, and zero assumed open conjectures.

The empirical benchmark evaluations in Sections 6–9 (runtime scaling experiments in Section 6,
relaxed-assumption accuracy/AUC/RMSE/visual privacy evaluations in Section 7, concordance
experiments in Section 8, and anchor construction experiments with ANOVA tables in Section 9) and
the prose conclusion and deployment checklist in Section 10 report numerical experiments and
practical deployment guidelines rather than mathematical theorems and are outside the formalization
scope; the theoretical asymptotic dominance inequality $a c \ell^2 < \min\{a(c\ell)^2, a^2 c \ell\}$
stated in Section 6 is proved in `Papers.arxiv_2403_02780.odcScale_lt_baselineScale`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_02780.lean` | Root export module re-exporting all formalization submodules. |
| `Papers/arxiv_2403_02780/Defs.lean` | Core Data Collaboration carriers (`intermediateRep`, `anchorRep`, `alignedData`, `stackUserMatrices`, `dcAlignedConcat`, `dcTestPred`, `runDCProtocol`), typical SVD basis selection (`typicalBasisSelection`, `isOrthonormalCols_typicalBasisSelection`), Assumptions 1–2 (`DCAssumption`, `ODCAssumption`), `IsWeaklyConcordant`, `IsOrthogonallyConcordant`, transition-matrix orthogonality (`ODCAssumption.transition_mem_orthogonalGroup`), Euclidean inner-product and distance invariance (`alignedRow_inner_eq_of_orthogonal`, `alignedRow_norm_sub_eq_of_orthogonal`), and non-vacuity witness `exists_odcAssumption_witness`. |
| `Papers/arxiv_2403_02780/PrivacyAndCommunication.lean` | Semi-honest user privacy (`userObservation`, `userGaugeTransform_preserves`, `privacy_semi_honest_users_indistinguishable`, `privacy_semi_honest_users_kernel_of_lt`), semi-honest analyst privacy (`analystObservation`, `analystObservation_gauge_isUnit`, `analystObservation_gauge_orthogonal`, `privacy_semi_honest_analyst_indistinguishable`, `privacy_semi_honest_analyst_anchor_indistinguishable`, `privacy_semi_honest_analyst_kernel_of_lt`), collusion pseudoinverse recovery (`collusion_secretBasis_recovery`, `collusion_privateData_still_ambiguous`), communication byte formulas (`dcUplinkBytes`, `dcDownlinkBytes`, `anchorTrafficBytes`, `dcTotalBytes`, `flTotalBytes`, `breakEvenRounds`, `dcTransferTime`, `flTransferTime`), break-even threshold equivalences (`dcTotalBytes_le_flTotalBytes_iff`), scaling laws, and the healthcare benchmark (`healthcare_communication_example`). |
| `Papers/arxiv_2403_02780/BaselineAlignment.lean` | Anchor concatenation (`concatAnchor`, `DCAssumption.rank_concatAnchor`), non-compactness vanishing degeneracy along invertible scalings (`tendsto_smul_one_nhdsNE_zero`, `tendsto_pairwiseAnchorObj_smul_one_nhdsNE_zero`), Imakura-DC least-squares optimality (`imakuraLeastSquares_pythagorean`, `imakuraLeastSquares_unique_minimizer`), Algorithm 2 and weak concordance (`imakuraAlign`, `imakura_concordance`, `imakuraAlign_weaklyConcordant`, `imakura_concordance_arbitrary_scaling`), Kawakami-DC normalization constraints (`kawakamiConstraint`, `kawakami_rescaling_admissible`), Algorithm 3 (`kawakamiAlign`, `kawakamiAlign_R_isUnit`), and rank-deficient non-invertible global minimizer construction (`kawakami_minimizer_not_necessarily_invertible`). |
| `Papers/arxiv_2403_02780/OrthonormalAlignment.lean` | Generalized and standard Orthogonal Procrustes objectives (`goppObjective`, `oppObjective`), global optimality (`gopp_global_min`), equivalence with per-user trace maximization (`opp_term_eq_trace`, `isMinOn_oppObjective_iff_forall_isMaxOn_trace`), Gramian positive definiteness (`posDef_anchorRep_transpose_mul_self`), closed-form ODC alignment (`odcAlign`, `odc_svd_eq_transpose_transition_mul`, `opp_unique_minimizer_eq`), orthogonal concordance (`orthogonal_concordance_of_svd`, `odcAlign_isOrthogonallyConcordant`, `odcAlign_isLeast_oppObjective`), target-basis invariance (`odc_target_basis_invariance`), and concrete Givens-rotated witness (`exists_odc_orthogonalConcordance_witness`). |
| `Papers/arxiv_2403_02780/Complexity.lean` | Standard BLAS/LAPACK FLOP primitives (`gemmFlops`, `qrFlops`, `svdFlops`, `triInvFlops`, `matVecColsFlops`), exact FLOP identities and two-sided asymptotic bounds (`imakuraFlops_eq`, `imakuraFlops_bounds`, `kawakamiFlops_eq`, `kawakamiFlops_bounds`, `odcFlops_eq`, `odcFlops_bounds`), peak scalar memory bounds (`imakuraPeakMemory_bounds`, `kawakamiPeakMemory_bounds`, `odcPeakMemory_bounds`), strict asymptotic complexity separation (`odcScale_lt_baselineScale`), and concrete FLOP dominance (`odcFlops_lt_baseline`). |
