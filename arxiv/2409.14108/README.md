# $(L^p, L^q)$ Hyers–Ulam Stability

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Davor Dragičević and Masakazu Onitsuka, *"$(L^p, L^q)$ Hyers-Ulam stability"*, `arXiv:2409.14108v2`.

## Source & Attribution

- **Title**: *$(L^p, L^q)$ Hyers-Ulam stability*
- **Author(s)**: Davor Dragičević, Masakazu Onitsuka
- **Copyright**: Copyright © 2024 Davor Dragičević, Masakazu Onitsuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14108v2 (`arXiv:2409.14108v2`); arXiv math.CA (2024, revised 2025-02-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, remarks, and examples in `arXiv:2409.14108v2` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2409_14108`.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries: Definition 1 — exponential dichotomy; Definition 2 — $(L^p, L^q)$ Hyers–Ulam stability; Remark 1) | `Papers/arxiv_2409_14108/Defs.lean` | `halfLineVol`, `evolFamily`, `IsLinearSol`, `IsSemilinearSol`, `IsC1OnHalfLine`, `HasLinearExpDichotomyWith`, `HasLinearExpDichotomy`, `HasExpContractionWith`, `HasExpExpansionWith`, `IsHUSConstant`, `IsHUSConstantDiff`, `HasLpqHyersUlamStability`, `youngExp`, `expKernelNorm` |
| Section 3 (Main results: Young's convolution inequality) | `Papers/arxiv_2409_14108/YoungConvolution.lean` | `lintegral_conv_eLpNorm_le`, `eLpNorm_real_conv_le`, `fwdExpConv`, `bwdExpConv`, `eLpNorm_fwdExpConv_le`, `eLpNorm_bwdExpConv_le` |
| Section 3 (Theorem 1, Corollary 1, Remarks 2–4) | `Papers/arxiv_2409_14108/MainTheorem.lean` | `main_theorem_husConstant`, `main_theorem_husConstant_c1`, `main_theorem`, `linear_husConstant`, `linear_lpq_hyersUlamStability`, `unbounded_perturbation_example`, `contraction_husConstant`, `expansion_husConstant`, `uniqueness_of_expExpansion_solution` |
| Section 3 (Examples 1–3) | `Papers/arxiv_2409_14108/Examples.lean` | `youngExp_cases`, `example1_sin_husConstant`, `example1_sin_hus`, `example2_pertsin_bound`, `example2_sharpness`, `example2_minimal_hus_constant`, `example3_counterexample_p_lt_q` |
| Section 3 (Theorem 2 operator & projection setup) | `Papers/arxiv_2409_14108/ConverseOperators.lean` | `HasBoundedGrowthWith`, `HasBoundedGrowth`, `stableSubspace`, `exists_stableSubspace_eLpNorm_le`, `bumpScalar`, `bumpForcing`, `bumpResponse`, `dichotomyProj`, `exists_dichotomyProj_opNorm_le` |
| Section 3 (Theorem 2 & Remark 5) | `Papers/arxiv_2409_14108/ConverseTheorem.lean` | `exp_decay_stable_range`, `exp_decay_unstable_ker`, `hasLinearExpDichotomyWith_dichotomyProj`, `converse_expDichotomy`, `converse_allows_p_lt_q` |
| Section 4 (2×2 complex Jordan normal form & fundamental matrices) | `Papers/arxiv_2409_14108/TwoDimJordan.lean` | `Vec2C`, `Mat2C`, `matInfNorm`, `opNorm_toRealCLM2_eq`, `exists_conj_eq_diag_or_jordan`, `fundMatDiag`, `fundMatJordan`, `one_add_mul_exp_le`, `hasExpExpansionWith_of_conj_diagMat2`, `hasExpExpansionWith_of_conj_jordanMat2` |
| Section 4 (Theorem 3 & Example 4 lower bound) | `Papers/arxiv_2409_14108/TwoDimLowerBound.lean` | `lpGammaFactor`, `norm_gamma_inv_add_one_mulVec_pos`, `eq_zero_of_isLinearSol_sub_exp_memLp`, `lowerBound_hus_constant`, `lowerBound_hus_constant_cases`, `example4_hus_constant_ge` |
| Section 4 (Corollary 2, Example 4, Remark 6) | `Papers/arxiv_2409_14108/TwoDimSystems.lean` | `cor2_diag`, `cor2_jordan`, `cor2_twoDim_linear`, `example4_upper_hus_constant`, `example4_minimal_hus_constant`, `example4_eq_opNorm_inv` |
