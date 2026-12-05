# Residual-Based a Posteriori Error Estimators for Algebraic Stabilizations

Lean 4 formalization of Abhinav Jha, *"Residual-Based a Posteriori Error Estimators for Algebraic Stabilizations"*, `arXiv:2404.02804v1` (`math.NA`, 2024). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No formalization notes were required in the compiled source statements of Abhinav Jha, *"Residual-Based a Posteriori Error Estimators for Algebraic Stabilizations"*, `arXiv:2404.02804v1` (`math.NA`, 2024).

### Clarifications in the Formalization

- **Facet normal sign convention in `facetResidual` (`afc_apost.tex`, Eq. (6))**: In `Papers.arxiv_2404_02804.facetResidual`, each interior mesh facet `p = (T, k)` carries its canonical outward unit normal `n_F = simplexOutwardNormal p.1 p.2` from simplex `T`, and the jump `⟦ε ∇u_h · n_F⟧` is evaluated as `ε (∇u_h|_T · n_F - ∇u_h|_{T'} · n_F)` where `T'` is the unique adjacent simplex sharing the facet (`IsConformingMesh.interiorPartner`), avoiding orientation-dependent sign ambiguity.
- **Explicit Scott–Zhang, facet trace, and edge inverse bounds (`afc_apost.tex`, Eq. (7) and Eq. (10))**: In `global_upper_bound_step` and `aPosteriori_energy_upper_bound`, the standard textbook quasi-interpolation (`[BS08, Cor. 4.8.15]`), facet trace (`[Ver13, Sec. 3.3]`), and edge inverse (`[BS08, Lem. 4.5.3]`, `[Jha20, Rem. 9]`) inequalities for the operator `I_h` are passed as explicit hypotheses on the concrete conforming mesh and finite element space rather than instantiated for a specific choice of Scott–Zhang dual basis.
- **Global `C^1` regularity representative for the weak solution `u` (`afc_apost.tex`, Eq. (7) and Eq. (10))**: In `global_upper_bound_step` and `aPosteriori_energy_upper_bound` (as well as `energyNormSq_add_stab_le_asBilinearForm_error` and `residual_representation_error_eq`), the weak solution `u ∈ W^{1,2}(Ω)` is paired with a global `C^1` representative `uCont` (`hu_c1 : ContDiff ℝ 1 uCont`) agreeing with `u` and `∇u` almost everywhere on `Ω`, so that Gauss–Green integration by parts applies directly on mesh simplices and boundary facets.

## Source & Attribution

- **Title**: *Residual-Based a Posteriori Error Estimators for Algebraic Stabilizations*
- **Author(s)**: Abhinav Jha
- **Copyright**: Copyright © 2024 Abhinav Jha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02804 (`arXiv:2404.02804v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

This formalization covers all analytical results in Sections 1–4 of `arXiv:2404.02804v1` on conforming simplicial meshes (`PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh`) and `W^{1,2}(Ω)` Sobolev spaces (`TauCeti.W1p`):

1. **Reusable algebraic stabilization foundation (`PaperLib/NumericalAnalysis/FiniteElement/AlgebraicStabilization.lean`)**:
   - Generic algebraic stabilization matrix entries `FiniteElement.algebraicStabCoeff` and bilinear/nonlinear form `FiniteElement.algebraicStabForm`, edge-sum reformulations, symmetry, positive semi-definiteness (`0 ≤ b_h(u; v, v)`), and off-diagonal entry bounds `|b_{ij}| ≤ max{|a_{ij}|, |a_{ji}|}` for `0 ≤ α_{ij} ≤ 1`.
   - Coupled Young-absorption lemmas `FiniteElement.weighted_young_absorption_three` and `FiniteElement.weighted_young_absorption_three_four` used at `C_Y = 4`.
2. **Paper modules (`Papers/arxiv-2404.02804/`)**:
   - `Papers.arxiv_2404_02804.Defs`: convection-diffusion-reaction bilinear form `a(u, v)` (`cdrBilinearForm`), interior and Neumann pairings (`domainPairing`, `neumannBoundaryPairing`), energy norm `‖·‖_a^2` (`energyNormSq`), algebraically stabilized norm `‖·‖_{AS}^2` (`asNormSq`), algebraic stabilization form `b_h` (`asStabForm`), stabilized discrete form `a_{AS}` (`asStabilizedForm`), the four-step Symmetric Monotone Upwind-type Algebraically Stabilized (SMUAS) flux limiter (`smuasPPlus`, `smuasPMinus`, `smuasQPlus`, `smuasQMinus`, `smuasRPlus`, `smuasRMinus`, `smuasLimiter`), element and facet residuals (`cellResidual`, `facetResidual`), and estimator components `η_1^2, η_2^2, η_3^2, η^2` (`cellEstimatorSq`, `facetEstimatorSq`, `edgeEstimatorSq`, `totalEstimatorSq`).
   - `Papers.arxiv_2404_02804.AlgebraicStab`: Gauss–Green convection identity (`convection_gauss_green_eq`, `convection_gauss_green_piecewise_c1_eq`), coercivity `‖v‖_a^2 ≤ a(v, v)` under Eq. (2) and outflow boundary conditions (`energyNormSq_le_cdrBilinearForm`, `energyNormSq_le_cdrBilinearForm_piecewise_c1`), SMUAS limiter `[0, 1]` bounds (`smuasLimiter_mem_Icc`), linearity preservation (`smuasLimiter_eq_one_of_eq`), and positive semi-definiteness of `b_h` (`asStabForm_self_nonneg`).
   - `Papers.arxiv_2404_02804.ErrorIdentity`: Galerkin-orthogonality error expansion (`asBilinearForm_error_self_eq`, Eq. 5), elementwise Gauss–Green residual decomposition (`residual_representation_piecewise_c1_eq`, `residual_representation_error_eq`, `residual_representation_eq_fe`, Eq. 6), stabilization term cancellation (`stab_error_cancellation_eq`, Eq. 8), and edge-tangential representation (`stab_interp_node_diff_eq`, `stab_interp_edge_tangential_eq`, Eq. 9).
   - `Papers.arxiv_2404_02804.WeightedBounds`: SMUAS Dirichlet boundary rule (`smuasLimiter_eq_one_of_dirichlet`), vanishing of `b_h` on constants (`asStabForm_const_left`, `asStabForm_const_right`), and energy-weighted Scott–Zhang interpolation, facet trace, and edge inverse bounds (`cell_interp_min_weighted_bound`, `facet_trace_min_weighted_bound`, `edge_inverse_min_weighted_bound`).
   - `Papers.arxiv_2404_02804.ErrorBounds`: global upper bound with general Young parameter `C_Y > 1` (`global_upper_bound_step`, Eq. 7).
   - `Papers.arxiv_2404_02804.APosteriori`: main a posteriori energy-norm upper bound `‖u - u_h‖_a^2 ≤ η^2` with `C_Y = 4` (`aPosteriori_energy_upper_bound`, Eq. 10) and Remark 1 SMUAS edge stabilization bound (`smuas_edge_stabCoeff_bound`).
   - `Papers.arxiv_2404_02804.Examples`: Section 4 Example 1 boundary-layer PDE on `(0, 1)^2` (`example1ExactSol`, `example1ExactSol_eq_zero_of_mem_frontier`, `contDiff_example1ExactSol`, `example1ExactSol_strong_cdr`, `example1_coercivity_cond`) and a concrete joint non-vacuity witness on `unitSquareOpen` with `uniformTriMesh 2` and the nonzero `P_1` Courant nodal hat (`example1_joint_nonvacuity_witness`). Numerical plots in Section 4 (Figures 1–2) report experimental simulation curves and are not formalized as theorem statements.

## Source-to-Lean Map (`arXiv:2404.02804v1`)

| Source Reference | Description | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| `introduction.tex`, Eq. (1) | Convection-diffusion-reaction PDE, bilinear form `a(u, v)`, and pairings | `cdrBilinearForm`, `domainPairing`, `neumannBoundaryPairing` |
| `algebraic_stab.tex`, Eq. (2) | Coercivity condition `c - \frac{1}{2}\nabla\cdot b \ge \sigma > 0` | `vecDiv`, `convection_gauss_green_eq`, `convection_gauss_green_piecewise_c1_eq`, `energyNormSq_le_cdrBilinearForm`, `energyNormSq_le_cdrBilinearForm_piecewise_c1` |
| `algebraic_stab.tex`, Eq. (3)–(4) | Algebraic stabilization `b_h`, stabilized form `a_{AS}`, and `0 \le \alpha_{ij} \le 1` properties | `asStabCoeff`, `asStabForm`, `asStabilizedForm`, `asStabForm_symm`, `asStabForm_self_nonneg` |
| `algebraic_stab.tex` (SMUAS Steps 1–4) | Symmetric Monotone Upwind-type Algebraically Stabilized flux limiter | `smuasPPlus`, `smuasPMinus`, `smuasQPlus`, `smuasQMinus`, `smuasRPlus`, `smuasRMinus`, `smuasLimiter`, `smuasLimiter_mem_Icc`, `smuasLimiter_eq_one_of_eq`, `smuasLimiter_eq_one_of_dirichlet` |
| `afc_apost.tex` (Energy & AS norms) | Energy norm `‖·‖_a^2` and algebraically stabilized norm `‖·‖_{AS}^2` | `energyNormSq`, `asNormSq`, `energyNormSq_le_asNormSq` |
| `afc_apost.tex`, Eq. (5) | Galerkin-orthogonality error expansion | `asBilinearForm_error_self_eq`, `energyNormSq_add_stab_le_asBilinearForm_error` |
| `afc_apost.tex`, Eq. (6) | Elementwise Gauss–Green residual decomposition | `cellResidual`, `facetResidual`, `residual_representation_piecewise_c1_eq`, `residual_representation_error_eq`, `residual_representation_eq_fe` |
| `afc_apost.tex`, Eq. (7) | Global upper bound with general Young parameter `C_Y > 1` | `cell_interp_min_weighted_bound`, `facet_trace_min_weighted_bound`, `global_upper_bound_step` |
| `afc_apost.tex`, Eq. (8) | Stabilization term cancellation identity | `stab_error_cancellation_eq` |
| `afc_apost.tex`, Eq. (9) | Edge-tangential representation of `b_h(u_h; u_h, I_h u - u_h)` | `stab_interp_node_diff_eq`, `stab_interp_edge_tangential_eq` |
| `afc_apost.tex`, Eq. (10) | Main a posteriori energy-norm upper bound `‖u - u_h‖_a^2 \le \eta^2` | `kappaOne`, `kappaTwo`, `cellEstimatorSq`, `facetEstimatorSq`, `edgeEstimatorSq`, `totalEstimatorSq`, `aPosteriori_energy_upper_bound` |
| `afc_apost.tex` (Remark 1) | SMUAS edge stabilization bound `|b_E(u_h)| \le C(\varepsilon + \|b\|_\infty h + \|c\|_\infty h^2)h_E^{d-2}` | `smuas_edge_stabCoeff_bound` |
| `example_1_ABR17.tex` (Section 4, Example 1) | Boundary-layer exact solution on `(0, 1)^2` and joint non-vacuity witness | `example1Eps`, `example1Conv`, `example1React`, `example1Profile`, `example1ExactSol`, `example1Rhs`, `example1ExactSol_eq_zero_of_mem_frontier`, `contDiff_example1ExactSol`, `example1ExactSol_strong_cdr`, `example1_coercivity_cond`, `example1_joint_nonvacuity_witness` |
