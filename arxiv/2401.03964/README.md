# Well-Balanced Convex Limiting for Finite Element Discretizations of Steady Convection-Diffusion-Reaction Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petr Knobloch, Dmitri Kuzmin, and Abhinav Jha, *"Well-balanced convex limiting for finite element discretizations of steady convection-diffusion-reaction equations"*, `arXiv:2401.03964v1` (2024).

All definitions, intermediate constructions, lemmas, theorems, corollaries, benchmark PDE verifications, and non-vacuity witnesses are proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Well-balanced convex limiting for finite element discretizations of steady convection-diffusion-reaction equations*
- **Author(s)**: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha
- **Copyright**: Copyright © 2024 Petr Knobloch, Dmitri Kuzmin, Abhinav Jha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03964 (`arXiv:2401.03964v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete theoretical coverage (`AFC_Source_Terms.tex`, Sections 2–5)**: Every definition, algebraic equivalence, continuity estimate, coercivity/divergence estimate, existence theorem (Theorem 1), defect bound (Lemma 2), local and global discrete maximum principle (Theorems 2–3), positivity-preservation result (Corollary 1), and remark (Remarks 1–5, including the bound-preserving fixed-point iteration in Remark 3, exact well-balanced preservation of linear equilibria in Remark 4, and the simplified fictitious-node-free limiter in Remark 5) is formalized inside `namespace Papers.arxiv_2401_03964` on top of `FiniteElement.IsConformingMesh`, `FiniteElement.lagrangeSimplexSubmodule`, `FiniteElement.ConformingScalarFE`, and `exists_zero_of_inner_pos_on_sphere` (Temam's lemma).
- **Non-stagnant velocity guard (`HasNonStagnantVelocity`)**: Balancing fluxes $P_{ij}$ divide by $(\max\{|\mathbf{v}(\mathbf{x}_i)|, |\mathbf{v}(\mathbf{x}_j)|\})^2$, matching Lean's totalized real division only when $|\mathbf{v}(\mathbf{x}_i)| + |\mathbf{v}(\mathbf{x}_j)| > 0$; this non-stagnation hypothesis is carried explicitly by `P1LagrangeMesh.HasNonStagnantVelocity`.
- **Slight generalizations of mesh diffusion hypotheses**:
  - `P1LagrangeMesh.exists_offDiag_diffMat_neg` proves $\exists j \in \mathcal{N}_i \setminus \{i\},\, a_{ij}^D < 0$ solely from $\varepsilon > 0$ via $a_{ii}^D > 0$ and zero row sums, without requiring off-diagonal nonpositivity.
  - `P1LagrangeMesh.wmc_global_dmp` and `P1LagrangeMesh.wmc_positivity_preservation` (and their simplified-limiter counterparts) require `HasNonposOffDiagDiff data.eps` and `IsDiffConnected data.eps` without a redundant `0 < data.eps` hypothesis: whenever interior nodes exist ($M > 0$), nonpositive off-diagonal diffusion and diffusion connectivity already force $\varepsilon > 0$, while boundary-only meshes ($M = 0$) satisfy the global DMP trivially for any $\varepsilon \in \mathbb{R}$.
- **Section 6 numerical benchmarks (`numres.tex`)**: All four 2D test-problem data specifications (`interiorLayersData`, `boundaryLayerData`, `circularLayersData`, `circularConvectionData`), exact smooth manufactured PDE verifications (`boundaryLayerExactSol_pde`, `circularConvectionExactSol_pde`), and the divergence-free identity `rotatingVel_div_zero` are formalized. In Subsection 6.3 (`circularLayersData`), the PDE benchmark additionally imposes a homogeneous Neumann condition on the outflow boundary $\Gamma_N = \{(x, 0) : 0 < x < 1\}$, while `CDRData` models the purely Dirichlet boundary-value interface ($u_D = 0$ on $\Gamma_D = \Gamma \setminus \Gamma_N$). `ParMooN` finite element simulation runs, coarse grid figures (`grid_1.pdf`, `grid_2.pdf`), solution contour plots, and empirical E.O.C. tables (`Tables 1–2`) are computational experiments outside theorem-proving scope.
- **Concrete joint non-vacuity witness**: `unitIntervalTwoElemMesh` constructs a concrete two-element conforming $P_1$ Lagrange mesh on $(0, 1) \subset \mathbb{R}^1$ (`M = 1`, `N = 3`), and `unitIntervalTwoElemMesh_joint_wmc_witness` verifies data admissibility, mesh hypotheses, Remark 4 exact linear-equilibrium preservation, Theorem 1 solvability, Theorems 2–3 local/global DMPs, Corollary 1 positivity, and Remark 5 properties simultaneously.

## Formalization Notes

None.

## Module Map

All modules are re-exported by [`Papers/arxiv_2401_03964.lean`](Papers/arxiv_2401_03964/):

| Module | Sections / Items | Key Declarations |
| :--- | :--- | :--- |
| `Discretization.lean` | Secs. 2–3 (BVP, Galerkin, convective MCL) | `CDRData`, `IsIntegrableCDRData`, `P1LagrangeMesh`, `diffMat`, `convMat`, `reacMat`, `loadVec`, `lumpedReac`, `IsGalerkinSolution`, `artDiff`, `barState`, `targetFlux`, `convMCLFlux`, `convMCLBarState_bounds` |
| `WellBalanced.lean` | Secs. 4.1–4.3 (equilibria, balancing fluxes, fictitious nodes, $\alpha_{ij}$) | `linearEquilibriumState`, `linearEquilibrium_pde`, `HasNonStagnantVelocity`, `balFlux`, `wbBarState`, `wbFlux`, `fictNode`, `fictVal`, `boundPlus`, `boundMinus`, `limRatio`, `corrFactor`, `wbBarState_le_max_of_eq_max`, `min_le_wbBarState_of_eq_min` |
| `WellBalancedScheme.lean` | Secs. 4.4–4.6, Remarks 3–5 (WMC system, fixed-point, well-balancedness) | `corrFactor_mul_balFlux_eq`, `limRatio_mul_abs_balFlux_eq`, `wbLimitedFlux`, `wbCorrectedBarState_bounds`, `IsWMCSolution`, `wmc_row_iff_fixedPoint`, `wellBalanced_linearEquilibrium`, `simplifiedCorrFactor`, `simplifiedWBBarState_bounds` |
| `FluxContinuity.lean` | Sec. 5 Part 1, Lemma 1 (Temam), residual equivalence, flux continuity | `temam_acute_angle_zero`, `wbFlux_eq_barState_form`, `wmc_row_iff_galerkin_defect`, `continuous_corrFactor_mul_balFlux`, `continuous_wbLimitedFlux`, `continuous_simplified_wbLimitedFlux`, `HasNonposOffDiagDiff`, `IsDiffConnected` |
| `Coercivity.lean` | Sec. 5 Part 2, Eq. `(eq:est1)` (diffusion coercivity, $\nabla \cdot v = 0$) | `intFE`, `toConformingScalarFE_intFE_mem_zeroOnFacets`, `sum_diffMat_quad_eq`, `exists_diffMat_coercive`, `sum_convMat_quad_eq_zero` |
| `Existence.lean` | Sec. 5 Part 3, Theorem 1, Remark 5 (WMC solvability) | `fluxCorrRatio`, `fluxCorrRatio_symm`, `fluxCorrRatio_mem_Icc`, `extendBC`, `wmcRhs`, `wmcOp`, `wmcOp_eq_zero_iff`, `exists_wmc_solution_with`, `exists_wmc_solution`, `exists_simplified_wmc_solution` |
| `NumericalExamples.lean` | Sec. 6 (Subsecs. 6.1–6.4), 1D conforming mesh witness | `unitSquareDomain`, `interiorLayersData`, `boundaryLayerExactSol_pde`, `rotatingVel_div_zero`, `circularLayersData`, `circularConvectionExactSol_pde`, `isConformingMesh_unitIntervalTwoElem`, `unitIntervalTwoElemMesh` |
| `DiscreteMaxPrinciple.lean` | Sec. 5 Part 4, Remark 3, Lemma 2, Thms. 2–3, Cor. 1, Remark 5, joint witness | `fixedPoint_weights_nonneg`, `wbFlux_defect_bounds`, `diffMat_diag_pos`, `exists_offDiag_diffMat_neg`, `wmc_local_dmp`, `simplified_wmc_local_dmp`, `wmc_global_dmp`, `simplified_wmc_global_dmp`, `wmc_positivity_preservation`, `simplified_wmc_positivity_preservation`, `unitIntervalTwoElemMesh_joint_wmc_witness` |
