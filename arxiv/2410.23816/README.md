# Lean 4 Formalization of `arXiv:2410.23816v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A theoretical analysis of mass scaling techniques*
- **Author(s)**: Yannis Voet, Espen Sande, Annalisa Buffa
- **Copyright**: Copyright © 2024 Yannis Voet, Espen Sande, Annalisa Buffa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23816 (`arXiv:2410.23816v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the theoretical results of Voet, Sande, and Buffa, *A theoretical
analysis of mass scaling techniques* (`arXiv:2410.23816v2`), in Lean 4 strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven
hypotheses.

All definitions, lemmas, theorems, corollaries, and analytical remarks in Section 2 (global and
local mass scaling) and the exact analytical formulas in Section 3 (element mode-by-mode Rayleigh
quotient scaling, single-element Olovsson critical time step ratio, `v2` average-connectivity
sum identity, Olovsson asymptotic conditioning bound, assembled constant-mode mass conservation,
local deflation Strategy 1 maximum eigenvalue / gap condition, and local deflation condition number
bounds) are formalized inside `namespace Papers.arxiv_2410_23816`. The empirical 3D elasticity
finite element benchmark simulations and plots in Section 3 (`Figures/*.pdf`) are numerical
validations and are not formalized. One minor statement refinement in Theorem 2.10
(preservation of the $B$-orthonormal eigenbasis vs. literal equality of full eigenvector sets when
eigenvalues merge) is documented with a formalized counterexample and sharp characterization under
[Formalization Notes](#formalization-notes) below.

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_23816.Defs` | Sec. 2.1.1, Eq. (1.1), Def. 2.2, Eq. (2.1) | `spsdMatrices`, `spdMatrices`, `loewnerGE`, `loewnerGT`, `IsGenEigenpair`, `IsCrossGenEigenpair`, `IsRegularPencil`, `reducedMatrix`, `genRayleighQuotient`, `genEigenvalues`, `genSpectrum`, `eigenfreq`, `criticalTimeStep`, `condNum`, `genCondNum` |
| `Papers.arxiv_2410_23816.GlobalMassScaling` | Sec. 2.1 (Lemma 2.3, Lemma 2.4, Def. 2.5, Lemma 2.8, Def. 2.9, Theorem 2.10, Eq. (2.2), Lemma 2.11) | `classical_problem_complex_eigenvalue_real_nonneg`, `classical_problem_simultaneous_diag`, `equivalence_conditions_tfae`, `genEigenvalues_le_of_loewnerGE`, `lft`, `matrix_pencil_translation_cross`, `matrix_pencil_translation_same_eigenvectors`, `low_rank_pert_AB_eigenvectors`, `low_rank_pert_AB_eigenvalues`, `low_rank_pert_AB_eigenspace_counterexample`, `low_rank_pert_AB_same_eigenvectors_of_equiv`, `global_deflation_mass_scaling_eigenvalues`, `global_deflation_criticalTimeStep_ratio`, `common_eigenvector` |
| `Papers.arxiv_2410_23816.LocalPreliminaries` | Sec. 2.2.1 (Theorem 2.12, Eq. (2.4), Cor. 2.13, Eq. (2.5), Lemma 2.14, Eq. (2.6), Theorem 2.15) & Sec. 3.1 | `eig_bounds_first`, `eig_bounds_second`, `eig_pert_bounds_mass`, `conditioning_bound`, `elemExtract`, `assembleMatrix`, `globalExtract`, `blockDiagElem`, `assembleMatrix_eq_globalExtract`, `conditioning_FEM_matrices_max_le`, `conditioning_FEM_matrices_le_pmax_mul`, `conditioning_FEM_matrices_min_le`, `upper_cond_M`, `bounds_generalized_eig_min`, `bounds_generalized_eig_max`, `globalExtract_norm_sq_const` |
| `Papers.arxiv_2410_23816.LocalDeflation` | Sec. 2.2.2–2.2.3 (Cor. 2.16, Cor. 2.17, Cor. 2.18, Remark 2.19, eigenvalue stabilization) & Sec. 3.2 (Strategy 1 eigenvalue gap condition) | `cmsScaledElem`, `cms_eigenfreq_bounds`, `cms_first_eigenfreq_bounds`, `localDeflationSt1Mass`, `local_deflation_st1_bounds`, `local_deflation_st1_elem_max_eig`, `localDeflationSt2Mass`, `local_deflation_st2_bounds`, `local_deflation_st2_criticalTimeStep_bounds`, `stabilized_mass_cond_bound`, `local_deflation_witness` |
| `Papers.arxiv_2410_23816.HexahedralScaling` | Sec. 2.2.4–2.2.5 (Eq. (2.7), Eq. (2.9), Cor. 2.20, Eq. (2.11), Hoffmann element eigenvalues, Cor. 2.22) | `olovssonMass8`, `olovssonScaling8`, `olovssonScaling8_eq_projector`, `olovsson_element_eig`, `bounds_olovsson_eigenfreq`, `bounds_olovsson_cond`, `olovsson_upper_cond_Ms`, `olovsson_criticalTimeStep_bounds`, `hoffmannA`, `hoffmannG`, `hoffmann_element_eig`, `bounds_hoffmann_eigenfreq`, `bounds_hoffmann_cond`, `hoffmann_criticalTimeStep_bounds`, `olovsson_two_hex_witness`, `hoffmann_two_hex_witness` |
| `Papers.arxiv_2410_23816.AnalyticalSupplements` | Sec. 2.1.2 (polynomial SMS), Sec. 2.1.3 (Woodbury inverse), Sec. 2.2.3 (spectral stabilization), Sec. 2.2.4–2.2.5 (Olovsson/Hoffmann projector supplements), Sec. 3.1 (analytical mode & assembly identities) | `isGenEigenpair_inv_mul_one_iff`, `polynomial_matrix_sms_eigenpair`, `quadratic_polynomial_matrix_sms_eigenpair`, `deflatedBWoodburyInv`, `deflatedB_mul_woodburyInv`, `spectralStabilizedElem`, `spectralStabilizedCutMesh_cond_bound`, `olovssonScaling8_eigenvalues`, `uniform_lumped_mass_condNum`, `projectorGenScaling8`, `projectorGenScaling8_mul_basis`, `projectorGenScaling8_posSemidef`, `common_eigenvector_inverse_rayleigh`, `olovsson_rigid_body_orth_scaled_eigenpair`, `olovsson_elem_criticalTimeStep_ratio`, `olovsson_assembled_mulVec_ones`, `olovsson_assembled_quadForm_const`, `olovsson_uniform_mesh_const_quadForm`, `hoffmann_assembled_mulVec_ones`, `hoffmann_rayleigh_mem_element_eig` |
| `Papers.arxiv_2410_23816.ConditioningSupplements` | Sec. 3.1 (`v2` average connectivity & Olovsson asymptotics) & Sec. 3.2 (CMS / local deflation conditioning) | `cms_cond_bound`, `cms_first_cond_bound`, `local_deflation_st1_cond_bound`, `local_deflation_st2_cond_bound`, `sum_nodeMultiplicity_eq`, `globalExtract_norm_sq_const_eq_avg_multiplicity`, `olovssonScaledMass8_eq_gamma_form`, `olovsson_min_eig_eigenvector_cond_ratio_bound`, `olovsson_asymptotic_cond_witness` |

## Formalization Notes

### Eigenvector-Set vs. Eigenbasis Preservation in Global Deflation

- **Location**: Theorem 2.10 (first bullet) and the follow-up remark at the end of Section 2.1.3
  (`arXiv:2410.23816v2`).
- **Observation**: The first bullet of Theorem 2.10 states that *"The eigenvectors of $(A, B)$ and
  $(\overline{A}, \overline{B})$ are the same"*, and the follow-up remark reiterates that *"the
  eigenspaces of the original and scaled matrix pairs defined in Definition 2.9 are exactly the
  same."* Low-rank deflation preserves the chosen $B$-orthonormal eigenbasis columns
  $\mathbf{u}_1, \dots, \mathbf{u}_n$ of $U$ (each $\mathbf{u}_k$ remains a generalized eigenvector
  of $(\overline{A}, \overline{B})$), but when deflation merges distinct eigenvalues into a single
  repeated value — in particular for the paper's own mass-scaling choice in Eq. (2.2)
  ($f(\lambda) = 0$, $g(\lambda) = \lambda / \lambda_{n-r} - 1$) — the corresponding eigenspaces
  merge and $(\overline{A}, \overline{B})$ acquires generalized eigenvectors that are not
  generalized eigenvectors of $(A, B)$ (and conversely, splitting a repeated eigenvalue strictly
  shrinks the set of eigenvectors).
- **Formalized counterexample (standard Lean axioms)**:
  `Papers.arxiv_2410_23816.low_rank_pert_AB_eigenspace_counterexample` in
  `Papers/arxiv_2410_23816/GlobalMassScaling.lean` exhibits $n = 2$, $r = 1$,
  $A = \mathrm{diag}(1, 2) \in \mathcal{S}_2^+$, $B = I_2 \in \mathcal{S}_2^+$, $U = I_2$,
  $f \equiv 0$, and $g(\lambda) = \lambda / 1 - 1$, where
  $(\overline{A}, \overline{B}) = (\mathrm{diag}(1, 2), \mathrm{diag}(1, 2))$ admits
  $\mathbf{v} = (1, 1)^T$ as a generalized eigenvector (with eigenvalue $1$) whereas $\mathbf{v}$
  is not a generalized eigenvector of $(A, B)$.
- **Formalized sharp statements**:
  - `Papers.arxiv_2410_23816.low_rank_pert_AB_eigenvectors` proves that every basis eigenvector
    $\mathbf{u}_k$ of $U$ remains a generalized eigenvector of $(\overline{A}, \overline{B})$ with
    eigenvalue $\lambda_k$ ($k \le n - r$) or $(\lambda_k + f(\lambda_k)) / (1 + g(\lambda_k))$
    ($k > n - r$).
  - `Papers.arxiv_2410_23816.low_rank_pert_AB_same_eigenvectors_of_equiv` proves that the full
    sets of generalized eigenvectors of $(A, B)$ and $(\overline{A}, \overline{B})$ coincide
    whenever the transformed eigenvalues induce the same equality relation on indices as the
    original eigenvalues ($\mu_i = \mu_j \iff \lambda_i = \lambda_j$).
  - All downstream global and local deflation results (`global_deflation_mass_scaling_eigenvalues`,
    `local_deflation_st1_bounds`, `local_deflation_st2_bounds`, and their critical time step
    bounds) depend only on eigenbasis diagonalization and hold unconditionally as stated.

## Verification

Build and audit the full paper target:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2410_23816
```
