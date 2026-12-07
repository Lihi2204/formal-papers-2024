# Classical Grand Angular Momentum in N-Body Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongqi Liang and Jesús Pérez-Ríos, *Classical Grand Angular Momentum in N-Body Problems* (`arXiv:2405.05233`, *Few-Body Syst.* **66**, 25 (2025)).

## Formalization Notes

### 1. Three-Body Kinetic Energy Subscript Typo (Section 2, `main.tex` line 112)

- **Source location**: `arXiv:2405.05233` (`main.tex`, Section 2 `\label{Jacobi}`, line 112).
- **Note**: In the three-body Hamiltonian display equation, the third particle's kinetic energy term is typeset with denominator $2m_1$ rather than $2m_3$:
  $$H = \frac{\boldsymbol{p}_1^2}{2m_1} + \frac{\boldsymbol{p}_2^2}{2m_2} + \frac{\boldsymbol{p}_3^2}{2m_1} + V(\boldsymbol{r}_2 - \boldsymbol{r}_1, \boldsymbol{r}_3 - \boldsymbol{r}_2, \boldsymbol{r}_1 - \boldsymbol{r}_3).$$
  For $m_3 \neq m_1$, this expression does not match the Jacobi kinetic decomposition on line 113,
  $$\frac{\boldsymbol{P}_1^2}{2\mu_{1,2}} + \frac{\boldsymbol{P}_2^2}{2\mu_{12,3}} + \frac{\boldsymbol{P}_{\mathrm{CM}}^2}{2M},$$
  which corresponds to the physical kinetic energy $\sum_{i=1}^3 \boldsymbol{p}_i^2 / (2m_i)$ with denominator $2m_3$ in the third term.
- **Lean counterexample**: `Papers.arxiv_2405_05233.threeBody_line112_kinetic_ne_jacobi` in [`JacobiCoordinates.lean`](Papers/arxiv_2405_05233/JacobiCoordinates.lean) instantiates positive masses $(m_1, m_2, m_3) = (1, 1, 2)$ and momenta $(\boldsymbol{p}_1, \boldsymbol{p}_2, \boldsymbol{p}_3) = (\boldsymbol{0}, \boldsymbol{0}, \boldsymbol{e}_1)$, showing that the printed kinetic sum evaluates to $1/2$ whereas the Jacobi kinetic sum evaluates to $1/4$.
- **Formalized statement**: `Papers.arxiv_2405_05233.threeBodyHamiltonian_eq_jacobi` in [`JacobiCoordinates.lean`](Papers/arxiv_2405_05233/JacobiCoordinates.lean) proves the exact identity for arbitrary positive masses $(m_1, m_2, m_3) \in (0, \infty)^3$ and momenta $(\boldsymbol{p}_1, \boldsymbol{p}_2, \boldsymbol{p}_3)$ after replacing $2m_1$ by $2m_3$ in the third kinetic term.

## Source & Attribution

- **Title**: *Classical Grand Angular Momentum in N-Body Problems*
- **Author(s)**: Zhongqi Liang, Jesús Pérez-Ríos
- **Copyright**: Copyright © 2025 Zhongqi Liang, Jesús Pérez-Ríos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05233 (`arXiv:2405.05233v2`); DOI: https://doi.org/10.1007/s00601-025-01996-8; Few-Body Syst. 66, 25 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2405_05233` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders or extra axioms.

The formalization covers Sections 2–4 of the paper:
1. **Binary Jacobi Trees & Mass-Weighted Reduction (Section 2)**: two-body center-of-mass reduction and momentum conservation; three-body Jacobi reduction (including the typographical subscript discrepancy documented in `## Formalization Notes`); recursive $N$-body caterpillar Jacobi coordinates and the $m_1 \to +\infty$ limit; Smith's $N$-body reduced mass; and the linear isometric reduction of $N$ bodies in $\mathbb{R}^3$ to a single virtual body in $\mathbb{R}^{3N-3}$.
2. **Hyperspherical Coordinate Trees (Section 3)**: binary hyperspherical trees, Aquilanti hyperangle domain intervals ($[0, 2\pi)$, $[0, \pi]$, $[0, \pi/2]$) with global surjectivity for left-leaf-aligned trees and a sharpness counterexample, and worked six-dimensional $N = 3$ trees.
3. **Grand Angular Momentum & Tree Angular Speed (Section 4)**: the skew-symmetric tensor $\Lambda_{ij} = \rho_i P_j - \rho_j P_i$, exterior bivector $\boldsymbol{\rho} \wedge \boldsymbol{P}$, Lagrange's identity $\Lambda^2 = \|\boldsymbol{\rho}\|^2\|\boldsymbol{P}\|^2 - \langle\boldsymbol{\rho},\boldsymbol{P}\rangle^2$, radial-angular separation $\Lambda^2 = \mu^2 \rho^4 \|\dot{\hat{\boldsymbol{\rho}}}\|^2$, and the tree angular speed theorem.
4. **3D Angular Momentum Decomposition (Section 4.1)**: attaching spherical forks to the leaves of a binary macro-tree and decomposing $\Lambda^2$ into $2N - 3$ three-dimensional squared angular momenta ($N - 1$ virtual-body terms $L_i^2$ and $N - 2$ relative node terms $L_\gamma^2$) weighted by products of $\csc^2$ and $\sec^2$, together with the $N = 3$ and $N = 4$ worked formulas and unweighted coordinate invariance.
5. **Effective Hyperradial Potential & Scattering Angle Equations (Section 4.2)**: centrifugal barrier bounds, hyperplane impact parameter projection $\boldsymbol{b} \in (\mathbb{R}\boldsymbol{P}_0)^\perp$ with $\Lambda_0^2 = 2\mu E \|\boldsymbol{b}\|^2$, central-force conservation of $\Lambda_{ij}$ and $\Lambda^2$, angular-averaged effective potential $V_{\mathrm{eff}}(\rho)$, and the first- and second-order hyperspherical scattering differential equations.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2405_05233.*`) |
|:--- |:--- |:--- |
| Sec. 2 (`\label{Jacobi}`, Eqs. (1)–(17)) | [`JacobiCoordinates.lean`](Papers/arxiv_2405_05233/JacobiCoordinates.lean) | `twoBodyHamiltonian_eq_cm_add_rel`, `twoBodyCMMomentum_eq_of_hamiltonian`, `threeBodyHamiltonian_eq_jacobi`, `caterpillarHamiltonian_eq_recursiveJacobi`, `tendsto_recursiveJacobiCoord_atTop`, `tendsto_recursiveReducedMass_atTop`, `stackedMassWeightedCoord`, `nBodyHamiltonian_eq_oneBodyHamiltonian_of_cm_zero` |
| Sec. 3 (`\label{hpsph}`, Eqs. (18)–(19)) & Sec. 4 | [`HypersphericalTree.lean`](Papers/arxiv_2405_05233/HypersphericalTree.lean) | `hypersphericalUnit`, `hypersphericalCoord`, `hyperangleRange`, `IsLeftLeafAligned`, `surjective_hypersphericalCoord_of_isLeftLeafAligned`, `cascadedSixTree`, `twoForkSixTree`, `treeAngularSpeedSq`, `norm_deriv_hypersphericalUnit_sq`, `grandAngularSq_hypersphericalCoord` |
| Sec. 4 & Sec. 4.2 (conservation, impact parameter) | [`GrandAngularMomentum.lean`](Papers/arxiv_2405_05233/GrandAngularMomentum.lean) | `grandAngularTensor`, `grandAngularBivector`, `grandAngularSq`, `grandAngularSq_eq_norm_sq_sub_inner_sq`, `grandAngularSq_radial_smul`, `oneBodyHamiltonian_eq_radial_add_grandAngularSq`, `centrifugal_barrier_pos_and_le_norm_sq`, `impactParameterVec`, `grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq`, `grandAngularTensor_and_sq_eq_of_centralForce` |
| Sec. 4.1 (`\label{L}`, Eqs. (20)–(21)) | [`AngularMomentumDecomposition.lean`](Papers/arxiv_2405_05233/AngularMomentumDecomposition.lean) | `attachSphericalForks`, `forkRadius`, `forkVec3`, `grandAngularSq_forkVec3`, `nodeRelVec3`, `grandAngularSq_nodeRelVec3_branchRadius`, `grandAngularSq_eq_sum_fork_add_sum_node`, `grandAngularSq_threeBodyForkMacroTree`, `grandAngularSq_fourBodyForkMacroTree`, `grandAngularSq_forkVec3_unweighted` |
| Sec. 4.2 | [`ScatteringAngle.lean`](Papers/arxiv_2405_05233/ScatteringAngle.lean) | `effectiveHyperradialPotential`, `effectiveHyperradialPotential_eq_integral`, `scatteringAngleRHS`, `norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS`, `treeAngularSpeedSq_eq_scatteringAngleRHS`, `inner_unit_deriv_deriv_eq_neg_scatteringAngleRHS`, `jacobi_centralForce_scattering_equations`, `jacobi_hypersphericalTree_scattering_equation` |

## Source Notes

One minor typographical subscript discrepancy in the printed three-body kinetic energy expression (Section 2, line 112 of `main.tex`) is documented with a compiling counterexample and amended identity in `## Formalization Notes`.
