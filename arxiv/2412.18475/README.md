# A Positivity-Preserving Second-Order Scheme for Multi-Dimensional Systems of Non-Local Conservation Laws

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-volume scheme, positivity-preserving property, $L^1$ mass conservation, mesh-uniform exponential $L^\infty$ stability, and analytical model examples from `arXiv:2412.18475v2` (`namespace Papers.arxiv_2412_18475`).

## Formalization Notes

Formalized source: Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., *"A positivity-preserving second-order scheme for multi-dimensional systems of non-local conservation laws"*, `arXiv:2412.18475v2` (`final.tex`, posted 2024-12-24).

None.

## Source & Attribution

- **Title**: *A positivity-preserving second-order scheme for multi-dimensional systems of non-local conservation laws* (arXiv metadata title: *A positivity preserving second-order scheme for multi-dimensional system of non-local conservation laws*)
- **Authors**: Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K.
- **Copyright**: Copyright © 2024 Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K. (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2412.18475 (`arXiv:2412.18475v2`, posted 2024-12-24; arXiv math.NA (2024); formalized from the staged compiled source `final.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2412_18475.lean` and `Papers/arxiv_2412_18475/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, remarks, theorems, corollaries, proofs, and analytical model examples into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every formalized theorem in this directory is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `megatheorem` pillars, open-conjecture hypotheses, or custom axioms are used.
- **Formalized scope**:
  - **Sections 2–6 (Analytical Theory)**: All analytical definitions, functional norms, Hypotheses **(H0)**–**(H2)**, continuous and midpoint-quadrature nonlocal convolutions, generalized `minmod` slope limiters, cell-wise linear MUSCL reconstructions, first-order and two-stage SSP-RK2 second-order Lax–Friedrichs finite-volume schemes, CFL conditions, mathematical remarks (Remarks 4.1, 5.1, 5.2, and 5.3), positivity preservation (Theorem 5.1), $L^1$-stability / mass conservation (Corollary 5.1), and mesh-uniform exponential $L^\infty$-stability (Theorem 6.1).
  - **Section 7 (Analytical Model Examples & Joint Instantiation)**: The compactly supported $C^2 \cap W^{1,\infty}(\mathbb{R}^2)$ radial cubic spline convolution kernel (`\eqref{eq:kern_crowd}` and Example 3) with unit $L^1$ integral, radial monotonicity, and global maximum at the origin, the discontinuous piecewise-constant initial densities (`\eqref{eq:ic}` and `\eqref{eq:ic_kk}`) in $L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+^N)$, the CFL time-step verification $\Delta t = 0.026\,\Delta x$ under $\|\partial_\rho f^k\|, \|\partial_\rho g^k\| \le 2$ (Example 1), the 2D nonlocal Keyfitz–Kranzer conservation law fluxes (`\eqref{eq:kksystem}`) with Hypothesis **(H0)** regularity and verification of the time-step $\Delta t = 0.05\,\Delta x$ under $\theta = 0.5$ and $\alpha = \beta = 1/6$ (Example 3), and an end-to-end joint instantiation of Theorem 5.1, Corollary 5.1, and Theorem 6.1 on a spatially inhomogeneous, cross-species coupled $2 \times 2$ nonlocal conservation law system.
- **Out-of-scope empirical material**: Floating-point mesh-refinement simulations, solution plots, experimental order of convergence tables (Example 2, Table 1), and empirical singular-limit error tables (Example 4, Table 2) in Section 7, together with literature commentary on external convergence results in Sections 1, 3, and 8, are numerical experiments or prose remarks rather than proved theorems and are outside the formalization scope.

## Section-to-Module Mapping

| Paper Section (`final.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1, §3, §4 (Cartesian mesh, cell averages, $L^1$/$L^\infty$ norms, space-time slices) | `Papers/arxiv_2412_18475/Grid.lean` | `xHalf`, `yHalf`, `cellBox`, `InitialDensityReg`, `densityVecL1Norm`, `densityLInftyNorm`, `densityVecLInftyNorm`, `initCellAvg`, `piecewiseConstSlice`, `piecewiseConstApprox` |
| §2–§5 (Hypotheses **(H0)**–**(H2)**, nonlocal convolutions, MUSCL reconstruction, FO/SO schemes, CFL) | `Papers/arxiv_2412_18475/Defs.lean` | `nonlocalConv`, `NonlocalFluxReg`, `NonlocalFluxGrowth`, `KernelReg`, `exists_w1p_of_kernelReg_component`, `minmodFin`, `minmod3`, `slopeX`, `slopeY`, `reconCellPoly`, `cellAvg_reconCellPoly`, `convA`, `convB`, `numFluxX`, `numFluxY`, `foStep`, `soStep`, `soApprox`, `CFL2D`, `CFLFO` |
| §5 (Positivity preservation, FO reduction, viscosity ranges, $L^1$ conservation) | `Papers/arxiv_2412_18475/Positivity.lean` | `abs_faceXMinus_sub_faceXPlus_le`, `sweep1D_eq_decomp`, `aCoeff1D_bCoeff1D_bounds`, `positivity_soApprox`, `positivity_foApprox`, `alpha_beta_mem_Ioo_of_cfl2D`, `alpha_beta_mem_Ioo_two_ninths_of_cfl2D`, `alpha_beta_mem_Ioo_one_third_of_cflFO`, `integrable_soApprox`, `summable_conv_soState_and_rk2Stage1`, `l1_stability_soApprox_component`, `l1_stability_soApprox_vec` |
| §6 (Convolution & flux jump estimates, uniform exponential $L^\infty$ stability) | `Papers/arxiv_2412_18475/LInftyStability.lean` | `norm_convA_sub_prev_le`, `norm_convB_sub_prev_le`, `abs_numFluxX_same_arg_sub_le`, `abs_numFluxY_same_arg_sub_le`, `abs_soStep_le_max`, `soState_abs_le_pow`, `linftyGrowthConst`, `memLp_top_soApprox`, `linfty_stability_soApprox` |
| §7 (Radial spline kernels, multi-region initial data, crowd & Keyfitz–Kranzer CFL, joint stability witness) | `Papers/arxiv_2412_18475/Examples.lean` | `radialCubicKernel`, `radialCubicKernel_anti_radius`, `diagKernelMatrix`, `kernelReg_diagKernelMatrix`, `crowdInitialDensity`, `kkInitialDensity`, `cfl2D_crowd_paper_params`, `kkFluxF`, `kkFluxG`, `cfl2D_kkFlux_paper_params`, `coupledNonlocalSystem_positivity_l1_linfty_stability` |
| Paper umbrella | `Papers/arxiv_2412_18475.lean` | Re-exports `Grid`, `Defs`, `Positivity`, `LInftyStability`, and `Examples` |
