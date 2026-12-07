# Generation of Energy-Optimal Low-Thrust Forced Periodic Trajectories in the CR3BP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Colby C. Merrill, Jackson Kulik, and Dmitry Savransky, *Generation of Energy-Optimal Low-Thrust Forced Periodic Trajectories in the CR3BP* (`arXiv:2411.11615v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generation of Energy-Optimal Low-Thrust Forced Periodic Trajectories in the CR3BP*
- **Author(s)**: Colby C. Merrill, Jackson Kulik, Dmitry Savransky
- **Copyright**: Copyright © 2024 Colby C. Merrill, Jackson Kulik, Dmitry Savransky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11615 (`arXiv:2411.11615`, formalized from `arXiv:2411.11615v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the analytical, variational, optimal-control, and spectral geometry results of Sections 1–4 of `arXiv:2411.11615v1` under standard Lean axioms:

1. **Spatial CR3BP Dynamics, Jacobian, Equilibria & Reference Orbits (`Papers/arxiv-2411.11615/CR3BP.lean`)**:
   - Rotating synodic frame equations of motion (`cr3bpField`, `IsControlledCR3BPTrajectoryOn`, `IsNaturalCR3BPTrajectoryOn`), effective potential `effectivePotential` ($\Omega$), and Jacobi constant conservation (`jacobiConstant_eq_of_isNaturalCR3BPTrajectoryOn`).
   - Exact Fréchet derivative and `6 × 6` variational Jacobian matrix `cr3bpJacobianMatrix` ($\partial F/\partial x$), symmetry of the effective potential Hessian `potentialHessianMatrix`, and Liouville's divergence-free property `trace_cr3bpJacobianMatrix_eq_zero`.
   - Triangular Lagrange points $L_4, L_5$ (`lagrangeL4`, `lagrangeL5`) and existence and uniqueness of the three collinear Lagrange points $L_1, L_2, L_3$ (`existsUnique_collinear_L1`, `existsUnique_collinear_L2`, `existsUnique_collinear_L3`) for mass parameter $0 < \mu < 1$.
   - Closed-form synodic circular reference orbits (`synodicCircularOrbit`) with non-zero synodic velocity and exact period $T = 2\pi / |\omega_0 - 1|$.

2. **Augmented State–Costate TPBVP & Boundary-Value Energy Matrix (`Papers/arxiv-2411.11615/AugmentedTPBVP.lean`)**:
   - Twelve-dimensional augmented state–costate space $y = [x^\top, \lambda^\top]^\top \in \mathbb{R}^{12}$ (`stackStateCostate`, `augState`, `augCostate`, `augVelocityCostate`).
   - Quadratic specific control energy $J = \frac{1}{2} \int_{t_0}^{t_f} \|u(t)\|^2\,dt$ (`energyCost`), Pontryagin optimal control law $u = -\lambda_v$, coupled 12D Pontryagin dynamics (`pontryaginAugmentedField`), and global fixed-endpoint optimality of the linearized TPBVP solution (`energyCost_le_of_linearized_tpbvp`).
   - Infinitesimal symplecticity $J_{12} H(A) + H(A)^\top J_{12} = 0$ (`isInfinitesimallySymplectic_augmentedVariationalMatrix`), Liouville trace-zero identity, finite symplecticity $\Phi(t_f)^\top J_{12} \Phi(t_f) = J_{12}$ (`symplectic_of_isAugmentedSTMOn`), invertibility (`isUnit_of_isAugmentedSTMOn`), and uniqueness of variational trajectories (`eq_stm_mulVec_of_hasDerivAt`).
   - State transition matrix block projections (`stmXX`, `stmXLam`, `stmLamX`, `stmLamLam`, `stmLamVelY`), positive semi-definite costate Gramian $M = \int_{t_0}^{t_f} (\Phi^{\lambda_v}_y(t))^\top \Phi^{\lambda_v}_y(t)\,dt$ (`augmentedCostGramian`), exact linear TPBVP boundary map $K$ (`tpbvpBoundaryMap`, `tpbvp_boundary_iff`), and symmetric positive semi-definite boundary-value energy matrix $E = K^\top M K$ (`boundaryEnergyMatrix`, `energyCost_eq_boundaryEnergyMatrix`).

3. **Forced Periodic Reachable Hyperellipsoid & Along-Track Modes (`Papers/arxiv-2411.11615/ReachableEllipsoid.lean`)**:
   - Specialization to forced periodic trajectories ($\delta x_f = \delta x_0$) via the folding map $[I_6; I_6]$ (`periodicBoundaryFold`), yielding the symmetric positive semi-definite $6 \times 6$ periodic energy matrix $E^* = [I_6\ I_6]\,E\,[I_6\ I_6]^\top$ (`periodicEnergyMatrix`, `energyCost_eq_periodicEnergyMatrix`).
   - Hyperellipsoidal energy-limited reachable set $\{\delta x_0 \in \mathbb{R}^6 \mid \frac{1}{2}\delta x_0^\top E^* \delta x_0 \le J^*\}$ (`forcedPeriodicReachableSet`), orthogonal eigenbasis diagonalization (`mem_forcedPeriodicReachableSet_iff_eigenbasis`), central symmetry, convexity (`convex_forcedPeriodicReachableSet`), and norm bound on positive-definite modes (`norm_le_of_mem_forcedPeriodicReachableSet_of_posDef`).
   - Eigenpair semi-axis vectors $a_i = \sqrt{2 J^* / \gamma_i}\,w_i$ (`reachableSemiAxis`, `energy_reachableSemiAxis`, `norm_reachableSemiAxis_anti`) and the thrust-constrained maximum energy bound $J^* = \frac{1}{2} u_{\max}^2 (t_f - t_0)$ (`thrustEnergyBound`, `energyCost_le_thrustEnergyBound`).
   - Zero-energy along-track phase shift eigenvector $F(x_0)$ of $E^*$ along periodic CR3BP orbits (`alongTrack_zero_energy_mode`, `synodicCircularOrbit_alongTrack_zero_energy_mode`) and state periodicity versus costate non-periodicity (`terminalCostateJump`, `augCostate_terminal_sub_init_eq`).

Numerical continuation and collocation trajectory demonstrations in the Earth–Moon system (Figures 1–5 of Section 3) are illustrative numerical case studies and are not reproduced as numerical tables.

## Source-to-Module Mapping

| Source Section (`main.tex`, `arXiv:2411.11615v1`) | Mathematical Content | Lean 4 Module |
| --- | --- | --- |
| Section 2, Eqs. (1)–(4) (lines 111–145) | Spatial CR3BP dynamics, effective potential $\Omega$, Jacobi constant $C$ | `Papers/arxiv-2411.11615/CR3BP.lean` |
| Section 2.1, Eq. (8) (line 171) | CR3BP variational Jacobian $\partial F/\partial x$, equilibria $L_1$–$L_5$, circular orbits | `Papers/arxiv-2411.11615/CR3BP.lean` |
| Section 2.1, Eqs. (5)–(13) (lines 160–207) | Quadratic energy cost $J$, Pontryagin TPBVP, 12D augmented STM $\Phi(t, t_0)$, symplecticity | `Papers/arxiv-2411.11615/AugmentedTPBVP.lean` |
| Section 2.1, Eqs. (14)–(18) (lines 209–243) | Costate Gramian $M$, linear TPBVP map $K$, boundary energy matrix $E = K^\top M K$ | `Papers/arxiv-2411.11615/AugmentedTPBVP.lean` |
| Section 2.1, Eqs. (19)–(22) (lines 246–269) | Periodic energy matrix $E^*$, hyperellipsoidal reachable set, semi-axes $a_i$ | `Papers/arxiv-2411.11615/ReachableEllipsoid.lean` |
| Sections 3.2 & 4, Eq. (23) (lines 308–386) | Thrust energy bound $J^*$, along-track zero-energy mode, costate jump $\delta\lambda_f - \delta\lambda_0$ | `Papers/arxiv-2411.11615/ReachableEllipsoid.lean` |
