# Formalization of `arXiv:2408.10068`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Haoran Li, *"Analysis of The Limiting Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type"* (`arXiv:2408.10068v2`, source `draft_minor_revision.tex`, DOI `10.1142/S2010326325500078`).

All definitions, lemmas, propositions, theorems, and proofs from Sections 1–5 and Appendices A–C of the paper are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Analysis of The Limiting Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type*
- **Author(s)**: Haoran Li
- **Copyright**: Copyright © 2024 Haoran Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10068 (`arXiv:2408.10068v2`); DOI: https://doi.org/10.1142/S2010326325500078; Published (math.PR, DOI 10.1142/S2010326325500078)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Shared mathematical foundation (`PaperLib/Probability/RandomMatrix/DeformedMarchenkoPastur.lean`)**: Constructs the unique upper-half-plane fixed point `ProbabilityTheory.deformedMarchenkoPasturStieltjes` and corresponding probability measure `ProbabilityTheory.deformedMarchenkoPasturMeasure` via the Herglotz/Nevanlinna representation on `MeasureTheory.resolventTransform`, together with complex vertical atom recovery and Silverstein–Choi boundary differentiability of `ProbabilityTheory.cdf`.
- **Paper formalization (`Papers/arxiv_2408_10068/*.lean`)**: Every paper-specific declaration lives in `namespace Papers.arxiv_2408_10068` and is re-exported by [`Papers/arxiv_2408_10068.lean`](Papers/arxiv_2408_10068/). Figures 1–2 (`example2.png`, `example3.png`) are empirical eigenvalue illustrations of the support algorithm whose underlying analytical results (Theorem 4.1, Algorithm 4.1, and Propositions 4.1–4.4) are formalized in full.

## Formalization Notes

- **Theorem 5.1 (`behavior_near_boundary`)**: In the `v2` manuscript (`draft_minor_revision.tex`, Section 5), the square-root density asymptotics are stated under the condition that `x₀` is away from `Dᶜ` (`x₀ ∈ D`). The formalization strictly generalizes this statement by proving both the local-maximum and local-minimum branches directly via the upper-half-plane fixed-point identification without requiring any side condition on `D`, and allowing any open interval `I ⊆ H`.
- **Lemma A.3 (`weyl_tauEigenvalue_bounds`)**: The formalization provides Weyl's additive eigenvalue inequalities in both 0-based and 1-based indexing (`tauEigenvalue`), making explicit the index range bounds (`1 ≤ i`, `1 ≤ j`, `i + j - 1 ≤ n` and `n < i + j`, or `i + j = n + 1`) left implicit in the paper's 1-based notation.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_10068/TechnicalLemmas.lean`](Papers/arxiv_2408_10068/TechnicalLemmas.lean) | Appendices A, C | `hasDerivAt_cdf_of_tendsto_im_stieltjes`, `continuousOn_closure_of_tendsto_frontier`, `norm_stieltjes_le_inv_im`, `tendsto_neg_I_mul_stieltjes_singleton_mass`, `weyl_tauEigenvalue_bounds`, `spectralMeasure_real_Ioc_add_posSemidef_ge` |
| [`Papers/arxiv_2408_10068/Defs.lean`](Papers/arxiv_2408_10068/Defs.lean) | Sections 1–4 | `upperHalfNhd`, `nonsigSet`, `isOpen_nonsigSet`, `limitingMeasure`, `stieltjesM`, `shiftedArg`, `alphaAux`, `betaAux`, `alphaDiag`, `betaDiag`, `one_sub_alphaDiag_mul_betaDiag_eq`, `underlineM`, `limitingDensity`, `extDomainA`, `realStieltjesB`, `supportDomainH`, `xMap`, `xMapDerivExpr` |
| [`Papers/arxiv_2408_10068/Preliminary.lean`](Papers/arxiv_2408_10068/Preliminary.lean) | Section 2 | `mem_nonsigSet_of_analyticAt_cdf`, `mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn`, `nonsigSet_finset_sum_dirac`, `nonsigSet_semicircleReal`, `not_analyticAt_cdf_semicircleReal_zero_one_two`, `nonsigSet_marchenkoPasturMeasure_of_one_lt`, `analyticAt_marchenkoPasturDensity_of_pos` |
| [`Papers/arxiv_2408_10068/Density.lean`](Papers/arxiv_2408_10068/Density.lean) | Section 3, Appendix B | `exists_bounded_stieltjesM_on_upperHalfNhd`, `exists_bounded_alphaDiag_on_upperHalfNhd`, `exists_bounded_betaDiag_on_upperHalfNhd`, `eq_of_tendsto_stieltjesM_of_mem_nonsigSet`, `tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet`, `analyticAt_limitingDensity_of_pos`, `main_density_theorem` |
| [`Papers/arxiv_2408_10068/PointMasses.lean`](Papers/arxiv_2408_10068/PointMasses.lean) | Section 3, Appendix C | `limitingMeasure_real_singleton_eq_of_pos`, `limitingMeasure_real_singleton_pos_iff`, `limitingMeasure_real_singleton_eq_max`, `limitingMeasure_singleton_pos_iff_and_eq` |
| [`Papers/arxiv_2408_10068/SupportCharacterization.lean`](Papers/arxiv_2408_10068/SupportCharacterization.lean) | Sections 4–5 | `lemma_existence_extension_calA`, `IsRealMasterSolution`, `setOf_isRealMasterSolution_eq_image_supportDomainH`, `existsUnique_mem_supportDomainH_of_notMem_support`, `deriv_xMap_pos_of_notMem_support`, `notMem_support_and_underlineM_eq_of_deriv_xMap_pos`, `support_compl_characterization`, `exists_local_inverse_realStieltjesB_and_deriv_x_wrt_m`, `determinedSupport`, `support_limitingMeasure_eq_determinedSupport`, `iteratedDeriv_three_xMap_neg_of_deriv_eq_zero` |
| [`Papers/arxiv_2408_10068/SupportProperties.lean`](Papers/arxiv_2408_10068/SupportProperties.lean) | Section 4 | `xMap_lt_xMap_of_deriv_pos`, `deriv_xMap_pos_on_Icc`, `exists_Iio_union_Ioi_subset_supportDomainH_and_tendsto`, `tendsto_xMap_and_deriv_of_isolated_support` |
| [`Papers/arxiv_2408_10068/BoundaryBehavior.lean`](Papers/arxiv_2408_10068/BoundaryBehavior.lean) | Section 5 | `behavior_near_boundary_localMax`, `behavior_near_boundary_localMin`, `behavior_near_boundary`, `nonvacuity_standing_and_support_witness`, `nonvacuity_boundary_behavior_witness` |

## Source Correspondence

- **Master equation (Section 1, Eq. (1.1))**: `Papers.arxiv_2408_10068.limitingMeasure`, `stieltjesM`, `shiftedArg`, `stieltjesM_master_eq`, `eq_stieltjesM_of_fixedPoint` (backed by `ProbabilityTheory.deformedMarchenkoPasturMeasure` and `deformedMarchenkoPasturStieltjes`).
- **Non-singular set `D` and auxiliary identities (Section 2, Eqs. (2.1)–(2.2))**: `upperHalfNhd`, `nonsigSet`, `isOpen_nonsigSet`, `alphaAux`, `betaAux`, `alphaDiag`, `betaDiag`, `one_sub_alphaDiag_mul_betaDiag_eq`, `one_sub_alphaDiag_mul_betaDiag_pos`, `stieltjesM_sub_stieltjesM_eq`.
- **Lemma 2.1 and Examples (i)–(iii) (Section 2)**: `mem_nonsigSet_of_analyticAt_cdf`, `mem_nonsigSet_of_notMem_support`, `mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn`, `notMem_nonsigSet_of_tendsto_density_atTop`, `notMem_nonsigSet_of_singleton_pos`, `notMem_nonsigSet_of_not_continuousAt_cdf`, `nonsigSet_finset_sum_dirac`, `nonsigSet_semicircleReal`, `not_analyticAt_cdf_semicircleReal_zero_one_two`, `not_analyticAt_semicircleDensity_edges`, `nonsigSet_marchenkoPasturMeasure_of_one_lt`, `analyticAt_marchenkoPasturDensity_of_pos`.
- **Theorem 3.1 and Lemmas 3.1–3.4 (Section 3 & Appendix B)**: `exists_bounded_stieltjesM_on_upperHalfNhd`, `exists_bounded_alphaDiag_on_upperHalfNhd`, `exists_bounded_betaDiag_on_upperHalfNhd`, `eq_of_tendsto_stieltjesM_of_mem_nonsigSet`, `tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet`, `continuousOn_underlineM_nonsigSet`, `hasDerivAt_cdf_limitingMeasure_of_mem_nonsigSet`, `continuousOn_limitingDensity_nonsigSet`, `analyticAt_limitingDensity_of_pos`, `main_density_theorem`.
- **Theorem 3.2 (Section 3 & Appendix C)**: `limitingMeasure_real_singleton_eq_of_pos`, `limitingMeasure_real_singleton_pos_iff`, `limitingMeasure_real_singleton_eq_max`, `limitingMeasure_singleton_pos_iff_and_eq`.
- **Lemma 4.1, Theorem 4.1, Remark 4.1, and Algorithm 4.1 (Section 4)**: `lemma_existence_extension_calA`, `IsRealMasterSolution`, `setOf_isRealMasterSolution_eq_image_supportDomainH`, `existsUnique_mem_supportDomainH_of_notMem_support`, `deriv_xMap_pos_of_notMem_support`, `notMem_support_and_underlineM_eq_of_deriv_xMap_pos`, `support_compl_characterization`, `exists_local_inverse_realStieltjesB_and_deriv_x_wrt_m`, `determinedSupport`, `support_limitingMeasure_eq_determinedSupport`, `support_limitingMeasure_eq_univ_of_supportDomainH_eq_empty`, `support_limitingMeasure_eq_univ_of_support_eq_univ`.
- **Propositions 4.1–4.4 (Section 4)**: `xMap_lt_xMap_of_deriv_pos`, `deriv_xMap_pos_on_Icc`, `exists_Iio_union_Ioi_subset_supportDomainH_and_tendsto`, `tendsto_xMap_and_deriv_of_isolated_support`.
- **Theorem 5.1 (Section 5)**: `iteratedDeriv_two_xMap`, `iteratedDeriv_three_xMap`, `iteratedDeriv_three_xMap_neg_of_deriv_eq_zero`, `behavior_near_boundary_localMax`, `behavior_near_boundary_localMin`, `behavior_near_boundary`.
- **Appendices A & C (Theorems A.1–A.2, Lemmas A.1–A.3, and Appendix C)**: `hasDerivAt_cdf_of_tendsto_im_stieltjes`, `continuousOn_closure_of_tendsto_frontier`, `norm_stieltjes_le_inv_im`, `tendsto_neg_I_mul_stieltjes_singleton_mass`, `weyl_tauEigenvalue_bounds`, `card_eigenvalues_mem_Ioc_add_posSemidef_ge`, `spectralMeasure_real_Ioc_add_posSemidef_ge`.
- **Joint intended-domain non-vacuity**: `nonvacuity_standing_and_support_witness`, `nonvacuity_boundary_behavior_witness`.
