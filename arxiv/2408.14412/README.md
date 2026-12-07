# Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust Trajectory Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2408.14412v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust Trajectory Optimization*
- **Author(s)**: Nicholas P. Nurre, Saeid Tafazzol, Ehsan Taheri
- **Copyright**: Copyright © 2024 Nicholas P. Nurre, Saeid Tafazzol, Ehsan Taheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14412 (`arXiv:2408.14412v2`, submitted 2024-08-26); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical, algebraic, differential, and variational definitions and
results of `arXiv:2408.14412v2` under standard Lean axioms, without imported megatheorems or
open-conjecture assumptions:

1. **Hyperspherical $N$-dimensional rotation matrix parameterization**: planar $2 \times 2$
   rotations, hyperspherical unit vectors on $\mathbb{R}^{N - i + 1}$, sequential null-space
   orthonormal projection (`NullSpaceBasisChoice`, `algorithm1Rotation`), and an explicit oriented
   Gram–Schmidt construction (`orientedGramSchmidtBasis`, `hypersphericalRotation`) surjecting
   box-constrained triangular angle arrays of dimension $N(N - 1)/2$ onto $\mathrm{SO}(N)$.
2. **Spectral parameterization of symmetric positive-definite weighting matrices**:
   eigendecomposition $\bm{K} = \bm{Q}\bm{\Lambda}\bm{Q}^\top$, equivalence of positive definiteness
   with strict eigenvalue positivity $\lambda_i > 0$, surjectivity onto all $N \times N$ real
   symmetric and symmetric positive-definite matrices under box constraints, exact degree-of-freedom
   matching $N(N - 1)/2 + N = N(N + 1)/2 = \dim \mathrm{Sym}_N(\mathbb{R})$, and strict enlargement
   of both the matrix family and the induced quadratic Control-Lyapunov Function (CLF) class over
   diagonal weighting matrices for all dimensions $N \ge 2$ (with equality for $N \le 1$).
3. **Spacecraft dynamics, classical orbital elements, and transfer error vectors**: continuous
   low-thrust Cartesian equations of motion on Euclidean 3-space $\mathbb{R}^3$, specific angular
   momentum $\bm{h} = \bm{r} \times \bm{v}$ and eccentricity vector $\bm{e}$ with exact
   orthogonality $\langle \bm{h}, \bm{e} \rangle = 0$ and powered time derivatives, inclination $i$,
   quadrant-checked right ascension of the ascending node $\Omega \in [0, 2\pi)$, short-way-round
   angular error $\arccos(\cos\Delta\Omega)$, and the five benchmark error vectors
   $\bm{w}_{\mathrm{A}}, \dots, \bm{w}_{\mathrm{E}}$.
4. **Pointwise optimal steering law and closed-loop Lyapunov decrease**: total time derivative of
   general and autonomous CLFs along powered trajectories, global optimality and strict uniqueness
   on $S^2$ of the thrust steering law
   $\hat{\bm{\alpha}}^* = -(\partial V / \partial \bm{v})^\top / \|\partial V / \partial \bm{v}\|$,
   universal cancellation of two-body Keplerian drift for every differentiable CLF factoring through
   $(\bm{h}, \bm{e})$ across Cases A–E, and closed-form position/velocity gradients and strict
   Lyapunov decrease $\dot{V}_{\mathrm{E}} < 0$ for Case E under arbitrary symmetric weighting
   matrices.
5. **CLF class enlargement, canonical scaling, and variational time-of-flight bounds**:
   function-space strict enlargement of the quadratic CLF family for $N \ge 2$ (with equality for
   $N \le 1$), universal two-body Keplerian drift cancellation for every differentiable CLF
   factoring through $(\bm{h}, \bm{e})$ across Cases A–E, full powered canonical distance/time
   scaling to unit gravitational parameter $\tilde{\mu} = 1$ (with Earth and Vesta $\mathrm{DU}/
   \mathrm{TU}$ consistency bounds), the $\ell^\infty$ orbit insertion criterion $\|\bm{w}\|_\infty
   \le \epsilon$ ($\epsilon = 10^{-4}$), the canonical Riesz velocity gradient
   `quadraticCLFVelocityGrad`, variational infimal closed-loop time-of-flight monotonicity over
   box-constrained eigenvalue families $(0, M)$ ($M = 100$), and Picard–Lindelöf existence of
   positive-duration 3D closed-loop insertion trajectories.
6. **Benchmark transfer parameters and Case E synthesis**: dimensionally coherent spacecraft
   parameters and orbital boundary conditions for Cases A–E, exact 3D Case E initial periapsis
   state and target orbital vectors $(\bm{h}_{\mathrm{T}}, \bm{e}_{\mathrm{T}})$ realizing all five
   target orbital elements $(h, e, i, \Omega, \omega)$, explicit coercive sum-of-squares bounds, and
   complete closed-loop ODE/Lyapunov synthesis verification for the reported $6 \times 6$ Case E,
   Run 5 matrices $\bm{K}_1$ and $\bm{K}_2$.

**Scope boundary on numerical experiments**: The stochastic Particle Swarm Optimization (PSO) runs
and variable-step numerical MATLAB `ode113` integrations/plots reported in Table 2 and Figures 1–11
are empirical numerical experiments outside formal scope. Instead of tabulating empirical solver
outputs, `VariationalScaling.lean` proves the exact analytical variational theorem that the infimal
closed-loop insertion time over the box-constrained full spectral family is bounded above by that
over the diagonal family along genuine `SatisfiesEOM` trajectories (together with a 3D
Picard–Lindelöf existence witness), and `BenchmarkTransfers.lean` verifies all algebraic,
spectral, coercive sum-of-squares, and closed-loop decrease properties of the reported Run 5
matrices $\bm{K}_1$ and $\bm{K}_2$ on the exact 3D Case E boundary conditions.

## Paper-to-Lean Module Mapping

| Source section (`arXiv:2408.14412v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2, planar rotation, Eq. (4) (`eq:unit_vec`), Algorithm 1 (`alg:rotation`), angle count $N(N - 1)/2$ | `Papers/arxiv_2408_14412/HypersphericalRotation.lean` | `rotationMatrix2D`, `hypersphericalUnitVec`, `HypersphericalAngles`, `sum_angle_counts`, `NullSpaceBasisChoice`, `algorithm1Rotation`, `orientedGramSchmidtBasis`, `hypersphericalRotation`, `exists_hypersphericalRotation_eq_of_mem_specialOrthogonalGroup` |
| Section 1–2, Eq. (2) (`eq:spectral`), parameter count $N(N + 1)/2$, Section 4 Case E Run 5 matrices $\bm{K}_1, \bm{K}_2$ | `Papers/arxiv_2408_14412/SPDParameterization.lean` | `diagonalWeightMatrix`, `spectralMatrix`, `spdParameterization`, `posDef_spdParameterization_iff`, `exists_spdParameterization_eq_of_posDef`, `diagonalPosDefFamily_ssubset_fullPosDefFamily`, `finrank_spdParameters_eq_finrank_symmetric`, `caseERun5K1`, `caseERun5K2`, `posDef_caseERun5K2`, `caseERun5K2_eigenvalues_mem_Ioo` |
| Section 3, Eq. (5) (`eq: eom`), Eqs. (6)–(9), orbital elements, quadrant check, powered derivatives of $(\bm{h}, \bm{e})$ | `Papers/arxiv_2408_14412/OrbitalMechanics.lean` | `SpacecraftParams`, `SpacecraftState`, `velocityAccel`, `massRate`, `IsUnitSteering`, `SatisfiesEOM`, `specificAngularMomentumVec`, `eccentricityVec`, `inclination`, `lineOfNodesVec`, `raan`, `shortWayAngularError`, `errorVecA`–`errorVecE`, `hasDerivAt_specificAngularMomentumVec_along_eom`, `hasDerivAt_eccentricityVec_along_eom` |
| Section 1 Eq. (1) (`eq:lyap`), Section 3 Eqs. (10)–(12) (`eq: CLF`, `eq: control law`) | `Papers/arxiv_2408_14412/ControlLaw.lean` | `quadraticCLF`, `le_quadraticCLF_of_forall_le_eigenvalues`, `norm_le_of_quadraticCLF_le`, `transferCLFA`–`transferCLFE`, `clfTimeDerivExpr`, `hasDerivAt_spacecraftStateTimeCLF_along_eom`, `optimalSteeringVec`, `clfTimeDerivExpr_eq_min_iff_eq_optimalSteeringVec`, `transferCLFEVelocityGrad`, `deriv_transferCLFE_optimalSteering_neg` |
| Section 1 & 3–4, CLF class enlargement, Keplerian drift cancellation, canonical $\mathrm{DU}/\mathrm{TU}$ scaling, insertion tolerance, variational TOF bound | `Papers/arxiv_2408_14412/VariationalScaling.lean` | `eq_of_isSymm_of_quadraticCLF_eq`, `diagonalCLFFamily_ssubset_fullCLFFamily`, `benchmarkTransferCLF`, `keplerianDrift_eq_zero_of_factors_through_he`, `satisfiesEOM_canonicalScaling`, `WithinInsertionTolerance`, `diagonalBoxPosDefFamily_ssubset_fullBoxPosDefFamily`, `quadraticCLFVelocityGrad`, `IsClosedLoopInsertionTrajectory`, `infClosedLoopTOF`, `infClosedLoopTOF_fullBoxPosDefFamily_le_diagonalBoxPosDefFamily`, `exists_pos_tof_isClosedLoopInsertionTrajectory` |
| Section 3–4, Table 1 (`tab: orbit transfers`), Case E Run 5 boundary & closed-loop synthesis | `Papers/arxiv_2408_14412/BenchmarkTransfers.lean` | `benchmarkParams`, `caseETarget_orbitalElements_of_errorVecE_eq_zero`, `caseEInitial_orbitalElements`, `le_dotProduct_caseERun5K1`, `le_dotProduct_caseERun5K2`, `caseEEndToEndClosedLoopTheorem` |
| Paper umbrella export | `Papers/arxiv_2408_14412.lean` | Re-exports all six modules above |
