# Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind Schemes (`arXiv:2405.01929`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the numerical schemes, well-balancedness theorems, characteristic eigensystems, and benchmark problem formulations in Shaoshuai Chu, Michael Herty, and Alexander Kurganov, *Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind Schemes* (`arXiv:2405.01929v1`).

## Formalization Notes

The following discrepancies in compiled formulas of Chu, Herty, and Kurganov, *Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind Schemes* (`CHK.tex`, `arXiv:2405.01929v1`) were identified during formalization and verified with compiling counterexamples and exact algebraic repairs:

1. **Sign of nonconservative product matrices $B(\bm{U})$ and $C(\bm{U})$ for compressible multifluids (Section 5.1, `CHK.tex` lines 538–539, Eq. `(1.2)`)**:
   - **Printed formula**: In Eq. `(1.2)`, the nonconservative product terms $B(\bm{U})\bm{U}_x + C(\bm{U})\bm{U}_y$ appear on the right-hand side of $\bm{U}_t + \bm{F}(\bm{U})_x + \bm{G}(\bm{U})_y = B(\bm{U})\bm{U}_x + C(\bm{U})\bm{U}_y + \bm{S}^x(\bm{U}) + \bm{S}^y(\bm{U})$, while Section 5.1 specifies $B(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, u, u)$ and $C(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, v, v)$ (`multifluidB1DPrinted`, `multifluidB2DPrinted`, `multifluidC2DPrinted`).
   - **Note**: With positive diagonal entries $+u, +v$ on the right-hand side, the last two equations read $\Gamma_t = +u\Gamma_x + v\Gamma_y$ and $\Pi_t = +u\Pi_x + v\Pi_y$ (advecting with velocity $(-u, -v)$ instead of $(u, v)$), and $\frac{\partial\bm{F}}{\partial\bm{U}} - B(\bm{U})$ has $-u$ rather than $+u$ in the last diagonal entries, contradicting Eqs. `(A.1)` and `(A.2)`.
   - **Counterexample and formalization**: `nonconsMatrix_multifluidFlux1D_printed_ne` in [`MultifluidEigensystem.lean`](Papers/arxiv_2405_01929/MultifluidEigensystem.lean) proves $J_{\bm{F}}(\bm{U}) - B_{\mathrm{printed}}(\bm{U}) \neq \mathcal{A}(\bm{U})$ on the admissible state $(\rho, u, p, \gamma, \pi_\infty) = (1, 1, 1, 7/5, 0)$. Setting $B(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, -u, -u)$ and $C(\bm{U}) = \mathrm{diag}(0, 0, 0, 0, -v, -v)$ (`multifluidB1D`, `multifluidB2D`, `multifluidC2D`) restores exact material advection $\Gamma_t + u\Gamma_x + v\Gamma_y = 0$, $\Pi_t + u\Pi_x + v\Pi_y = 0$ (`deriv_comp_species_add_flux_eq_zero_iff_advection`) and exact Jacobian identities (`nonconsMatrix_multifluidFlux1D_eq_of_isAdmissible`, `nonconsMatrix_multifluidFluxX2D_eq_of_isAdmissible`, `nonconsMatrix_multifluidFluxY2D_eq_of_isAdmissible`).

2. **Sign of entry `(4, 5)` in the 1-D multifluid inverse eigenvector matrix $R^{-1}_{j+1/2}$ (Appendix A.1, `CHK.tex` line 1004)**:
   - **Printed formula**: Row 4, column 5 (1-indexed) of $R^{-1}_{j+1/2}$ is printed as $-\frac{2\hat c^2}{\hat p}$ (`multifluidRInv1DPrinted`).
   - **Note**: Multiplying $R_{j+1/2}$ (where column 4 is $(0, 0, 0, -1, \hat p)^\top$) by $R^{-1}_{j+1/2}$ produces $(R_{j+1/2} R^{-1}_{j+1/2})_{5,5} = -1 \neq 1$.
   - **Counterexample and formalization**: `multifluidR1D_mul_printed_ne` in [`MultifluidEigensystem.lean`](Papers/arxiv_2405_01929/MultifluidEigensystem.lean) proves $R_{j+1/2} R^{-1}_{\mathrm{printed}} \neq I_5$ on the ambient air state $(\hat\gamma, \hat u, \hat p, \hat c) = (7/5, 0, 1, \sqrt{7/5})$. Changing entry `(4, 5)` to $+\frac{2\hat c^2}{\hat p}$ (`multifluidRInv1D`) yields $R^{-1}_{j+1/2} R_{j+1/2} = R_{j+1/2} R^{-1}_{j+1/2} = I_5$ (`multifluidRInv1D_mul_multifluidR1D`, `multifluidR1D_mul_multifluidRInv1D`) and exact spectral diagonalization (`multifluidRInv1D_mul_multifluidMatrixA1_mul_multifluidR1D`).

3. **Omitted fifth row in the 2-D multifluid $x$-direction inverse eigenvector matrix $R^{-1}_{j+1/2,k}$ (Appendix A.2, `CHK.tex` lines 1050–1056)**:
   - **Printed formula**: The displayed matrix for $R^{-1}_{j+1/2,k}$ contains only five rows (`multifluidRInv2DXPrinted`, size $5 \times 6$), omitting the row corresponding to the fifth eigenvector $(0, 0, 0, 0, 1, -\hat p)^\top$ of $R_{j+1/2,k}$.
   - **Note**: A $5 \times 6$ matrix has a nontrivial right kernel and cannot invert the $6 \times 6$ matrix $R_{j+1/2,k}$.
   - **Counterexample and formalization**: `not_exists_left_inv_multifluidRInv2DXPrinted` in [`MultifluidEigensystem.lean`](Papers/arxiv_2405_01929/MultifluidEigensystem.lean) proves that $w = (0, 0, 0, 0, 1, -1)^\top$ lies in the kernel of $R^{-1}_{\mathrm{printed}}$ at $(\hat\gamma, \hat u, \hat v, \hat p, \hat c) = (7/5, 0, 0, 1, \sqrt{7/5})$, so no $6 \times 5$ matrix $L$ satisfies $L R^{-1}_{\mathrm{printed}} = I_6$. Restoring the fifth row $\frac{1}{2\hat c^2}(0, 0, 0, 0, 0, -2\hat c^2 / \hat p)$ (`multifluidRInv2DX`) yields the exact two-sided inverse of `multifluidR2DX` (`multifluidRInv2DX_mul_multifluidR2DX`, `multifluidR2DX_mul_multifluidRInv2DX`) and exact diagonalization (`multifluidRInv2DX_mul_multifluidMatrixA21_mul_multifluidR2DX`).

4. **Index typo in the 2-D multifluid cell $y$-velocity formula (Appendix A.2, `CHK.tex` line 1035)**:
   - **Printed formula**: $v_{j,k} = \frac{(\overline{\rho u})_{j,k}}{\overline{\rho}_{j,k}}$.
   - **Note**: Cell $y$-velocity is the ratio of $y$-momentum $\overline{\rho v}_{j,k}$ to density $\overline{\rho}_{j,k}$, whereas $(\overline{\rho u})_{j,k}/\overline{\rho}_{j,k}$ is the $x$-velocity $u_{j,k}$ defined immediately before it.
   - **Formalization**: `multifluidAvg2DX` in [`MultifluidEigensystem.lean`](Papers/arxiv_2405_01929/MultifluidEigensystem.lean) computes $v_{j,k}$ via `multifluidVelY2D` ($(\rho v)/\rho$).

5. **Swapped `(1, 2)` and `(1, 3)` entries in the 2-D TRSW $x$-direction inverse eigenvector matrix $R^{-1}_{j+1/2,k}$ (Appendix B.2, `CHK.tex` lines 1116–1118)**:
   - **Printed formula**: The first row of $R^{-1}_{j+1/2,k}$ is printed as $\frac{1}{4}\big(\hat b + 2\hat u\sqrt{\hat b/\hat h},\; 0,\; -2\sqrt{\hat b/\hat h},\; 1\big)$ (`trswRInv2DXPrinted`), placing $-2\sqrt{\hat b/\hat h}$ in column 3 ($y$-momentum) instead of column 2 ($x$-momentum), whereas row 4 correctly places $+2\sqrt{\hat b/\hat h}$ in column 2 and $0$ in column 3.
   - **Note**: For every physically admissible interface state ($\hat h > 0$, $\hat b > 0$), $R_{j+1/2,k} R^{-1}_{\mathrm{printed}} \neq I_4$ (with `(0, 2)` entry $-\sqrt{\hat b/\hat h}/(2\hat b) \neq 0$), $R^{-1}_{\mathrm{printed}} \widehat{\mathcal{A}}^{\bm{F}}_{j+1/2,k} R_{j+1/2,k}$ is non-diagonal, and the resulting numerical flux fails consistency on uniform steady states.
   - **Counterexample and formalization**: `trswR2DX_mul_trswRInv2DXPrinted_ne_one`, `trswRInv2DXPrinted_conj_trswMatrixD2_ne_diagonal`, `trswRInv2DXPrinted_conj_example10_ne_diagonal`, and `trsw_lcdCuFlux_printed_inconsistent_example10` in [`ShallowWaterEigensystem.lean`](Papers/arxiv_2405_01929/ShallowWaterEigensystem.lean) establish the failure on every admissible state and on the concrete state $(\hat h, \hat u, \hat v, \hat b) = (1, 0, 0, 1)$. Swapping entries `(1, 2)` and `(1, 3)` (`trswRInv2DX`) restores exact two-sided invertibility (`trswR2DX_mul_trswRInv2DX`, `trswRInv2DX_mul_trswR2DX`), exact spectral diagonalization (`trswRInv2DX_mul_trswMatrixD2_mul_trswR2DX`), and exact flux consistency (`trsw_lcdCuFlux_2DX_self`).

## Source & Attribution

- **Title**: *Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind Schemes*
- **Author(s)**: Shaoshuai Chu, Michael Herty, Alexander Kurganov
- **Copyright**: Copyright © 2024 Shaoshuai Chu, Michael Herty, Alexander Kurganov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01929 (`arXiv:2405.01929`, version `v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalizations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Sections 1–2 (Nonconservative balance laws, flux globalization, and 1-D LCD-CU scheme)**:
  Continuous nonconservative balance-law PDE formulation, equilibrium-variable characterization of steady states, integral flux globalization and reference-point invariance, arbitrary-arity `minmod` and MUSCL piecewise-linear reconstruction, desingularized 1-D LCD-CU numerical fluxes, reduction to scalar-speed PCCU fluxes, and semi-discrete conservation under 3-stage Shu–Osher SSP-RK3 time stepping.
- **Sections 3–4 (1-D and 2-D flux-globalization based well-balanced LCD-PCCU schemes)**:
  Equilibrium-variable MUSCL reconstruction, modified interface state recovery, Dal Maso–LeFloch–Murat path integrals and equilibrium residual integrals, bidirectional cumulative discrete global fluxes, reference-interface shift invariance, and general 1-D and 2-D discrete steady-state well-balancedness theorems.
- **Section 5.1 & Appendix A ($\gamma$-based stiffened-gas compressible multifluid equations)**:
  1-D and 2-D conservative/primitive thermodynamics, $(\Gamma, \Pi)$ variables, exact Fréchet Jacobians $\mathcal{A}(\bm{U}) = \frac{\partial\bm{F}}{\partial\bm{U}} - B(\bm{U})$, interface averages, eigenvector matrices $R, R^{-1}$, spectral diagonalizations, closed-form linear-path DLM integrals, concrete 1-D multifluid LCD-PCCU scheme, exact vanishing of moving-contact numerical dissipation (contrasted with nonzero scalar PCCU contact diffusion), ideal-gas resting-bubble MUSCL preservation, exponential Schlieren shading, and initial data admissibility for Examples 1–5.
- **Section 5.2 & Appendix B (Thermal rotating shallow water and 1-D Ripa equations)**:
  2-D TRSW and 1-D Ripa PDE formulations, thermo-hydrostatic steady-state characterizations, directional Fréchet Jacobians, interface averages, eigenvector matrices, spectral diagonalizations, Cao–Kurganov–Liu numerical diffusion switch, concrete 1-D and 2-D well-balanced TRSW LCD-PCCU schemes, exact discrete preservation of the discontinuous constant-pressure steady state (Example 6) and nonflat lake-at-rest equilibria, and initial data admissibility for Examples 7–10.
- **Boundary of formalization**: Floating-point numerical PDE simulation runs, mesh-convergence timings, and empirical plots in Section 5 are experimental observations and are not simulated in Lean; every mathematical formula, initial condition, steady-state property, eigensystem identity, and scheme theorem is formalized. Five typographical discrepancies in the printed matrices/formulas of Section 5.1 and Appendices A–B are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2405_01929.lean`](Papers/arxiv_2405_01929/): Root export module importing all formalization components.
- [`CharacteristicDecomposition.lean`](Papers/arxiv_2405_01929/CharacteristicDecomposition.lean): Nonconservative balance laws, steady-state equilibria, continuous flux globalization (Section 1), `minmod` / MUSCL reconstructions, 1-D LCD-CU scheme (Section 2), PCCU reduction, and SSP-RK3 conservation (Section 5).
- [`FluxGlobalization.lean`](Papers/arxiv_2405_01929/FluxGlobalization.lean): Equilibrium reconstruction, DLM path integrals, discrete global fluxes, shift invariance, and 1-D/2-D well-balanced LCD-PCCU schemes (Sections 3–4).
- [`MultifluidEigensystem.lean`](Papers/arxiv_2405_01929/MultifluidEigensystem.lean): 1-D and 2-D stiffened-gas compressible multifluid models (Section 5.1), Fréchet Jacobians, and eigensystems (Appendix A).
- [`ShallowWaterEigensystem.lean`](Papers/arxiv_2405_01929/ShallowWaterEigensystem.lean): 2-D TRSW and 1-D Ripa models, thermo-hydrostatic steady states (Section 5.2), and directional eigensystems (Appendix B).
- [`MultifluidApplications.lean`](Papers/arxiv_2405_01929/MultifluidApplications.lean): Concrete 1-D multifluid LCD-PCCU scheme, zero moving-contact dissipation vs. PCCU diffusion, resting-bubble MUSCL preservation, Schlieren shading, and Examples 1–5 (Section 5.1).
- [`ShallowWaterApplications.lean`](Papers/arxiv_2405_01929/ShallowWaterApplications.lean): Cao–Kurganov–Liu diffusion switch, concrete 1-D/2-D well-balanced TRSW LCD-PCCU schemes, Example 6 discontinuous constant-pressure steady-state theorem, and Examples 7–10 (Section 5.2).
- `## Formalization Notes`: Verified statement discrepancies in `arXiv:2405.01929v1` with Lean counterexamples and repairs.
