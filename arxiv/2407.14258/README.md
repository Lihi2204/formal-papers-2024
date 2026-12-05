# Optimal Path Planning of Airborne Wind Energy Systems with a Flexible Tether

Lean 4 formalization of the modeling, index-1 differential-algebraic equation (DAE) reduction,
periodic optimal control problem (OCP), and penalty-based homotopy framework from Omid Heydarnia,
Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur.

## Formalization Notes

All references below are to the compiled LaTeX source `clean_main.tex` of *Optimal Path Planning of Airborne Wind Energy Systems with a Flexible Tether* by Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur (`arXiv:2407.14258`; staged `SOURCE_LICENSE.txt` publication date `2026-07-01`, no explicit `vN` tag in staged metadata).

### 1. First Column of the Euler Body-Rate Jacobian

- **Source location**: `clean_main.tex` lines 73 and 78–84 (`\label{eq:euler}`, Eq. (2)).
- **Note**: With the ZYX body-relative Euler attitude parameterization
  $$\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} = \mathrm{R}_x(\phi)\,\mathrm{R}_y(\theta)\,\mathrm{R}_z(\psi),$$
  Eq. (2) prints the body angular velocity Jacobian as
  $$\begin{pmatrix} c_\theta c_\psi & s_\psi & 0 \\ -s_\psi & c_\psi & 0 \\ s_\theta c_\psi & 0 & 1 \end{pmatrix}.$$
  By direct differentiation of $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}(t)$ using $\dot{\mathrm{R}} = \mathrm{R}\,\widehat{\boldsymbol{\omega}_{\mathrm{aircraft}}^{\mathcal{B}}}$, the exact first column is instead $(c_\theta c_\psi,\; -c_\theta s_\psi,\; s_\theta)^\top$. Under the printed first column, at $(\theta, \psi) = (\pi/2, \pi/4)$, the first two columns fail to be orthogonal ($\mathrm{col}_0 \cdot \mathrm{col}_1 = -1/2 \neq 0$), the matrix has nonzero determinant $1/2$ despite the $\theta = \pi/2$ gimbal-lock singularity, and the body-rate identity $\dot{\mathrm{R}} = \mathrm{R}\,\widehat{\boldsymbol{\omega}}$ fails along $\phi(s) = s$.
- **Lean counterexamples** ([`Kinematics.lean`](Papers/arxiv_2407_14258/Kinematics.lean)):
  - `Papers.arxiv_2407_14258.printedEulerJacobian_col_not_orthogonal`
  - `Papers.arxiv_2407_14258.det_printedEulerJacobian_gimbal_lock_ne_zero`
  - `Papers.arxiv_2407_14258.printedEulerJacobian_ne_eulerBodyJacobian_mulVec`
  - `Papers.arxiv_2407_14258.not_hasDerivAt_attitudeOB_printedEulerJacobian`
- **Amended formulation** ([`Kinematics.lean`](Papers/arxiv_2407_14258/Kinematics.lean)):
  - `Papers.arxiv_2407_14258.eulerBodyJacobian` gives the exact Jacobian with `Papers.arxiv_2407_14258.hasDerivAt_attitudeOB_eq_mul_so3Hat`, `Papers.arxiv_2407_14258.det_eulerBodyJacobian` ($\det J = \cos\theta$), and `Papers.arxiv_2407_14258.isUnit_eulerBodyJacobian_iff`.

### 2. Coordinate Ordering in the Spherical Velocity Jacobian

- **Source location**: `clean_main.tex` line 92 and lines 98–105 (`\label{eq:position}`, Eq. (5)).
- **Note**: Line 92 defines the spherical coordinate vector $\mathbf{q}_{\mathrm{s}} \in \mathbb{R}^3$ in the order $(\lambda, \eta, r)^\top$ (azimuth, polar/elevation angle, radial distance). However, Eq. (5) writes the columns of the linear velocity Jacobian in $(\dot{r}, \dot{\lambda}, \dot{\eta})$ order: column 0 is $(c_\lambda c_\eta, s_\lambda c_\eta, s_\eta)^\top$, column 1 is $(-s_\lambda c_\eta r, c_\lambda c_\eta r, 0)^\top$, and column 2 is $(-c_\lambda s_\eta r, -s_\lambda s_\eta r, c_\eta r)^\top$. Multiplying the literally printed matrix by $\dot{\mathbf{q}}_{\mathrm{s}} = (\dot{\lambda}, \dot{\eta}, \dot{r})^\top$ fails to recover $\frac{d}{dt}\mathbf{p}_{\mathrm{aircraft}}^{\mathcal{W}}$, e.g. along the pure radial motion $\lambda = 0$, $\eta = 0$, $r(t) = 1 + t$ at $t = 0$.
- **Lean counterexample** ([`Kinematics.lean`](Papers/arxiv_2407_14258/Kinematics.lean)):
  - `Papers.arxiv_2407_14258.not_hasDerivAt_sphericalPosW_literal_order`
- **Amended formulation** ([`Kinematics.lean`](Papers/arxiv_2407_14258/Kinematics.lean)):
  - `Papers.arxiv_2407_14258.sphericalVelocityJacobian` pairs with $(\dot{r}, \dot{\lambda}, \dot{\eta})^\top$ (`Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW`), while `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered` permutes the columns to match $\dot{\mathbf{q}}_{\mathrm{s}} = (\dot{\lambda}, \dot{\eta}, \dot{r})^\top$ (`Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW_ordered`).

### 3. Attitude Rotation Direction in Body-Frame Force and Velocity Transformations

- **Source location**: `clean_main.tex` lines 71–73, line 134, and line 264.
- **Note**: Lines 71–73 define $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} = \mathrm{R}_x(\phi)\,\mathrm{R}_y(\theta)\,\mathrm{R}_z(\psi) \in \mathrm{SO}(3)$ and describe it as mapping $\mathcal{O}$ into $\mathcal{B}$. However, Eq. (`\label{eq:euler}`, lines 78–84) relates $\dot{\mathbf{q}}_{\mathrm{a}}$ to $\boldsymbol{\omega}_{\mathrm{aircraft}}^{\mathcal{B}}$ via the right-invariant body-rate identity $\dot{\mathrm{R}} = \mathrm{R}\,\widehat{\boldsymbol{\omega}_{\mathrm{aircraft}}^{\mathcal{B}}}$ (`Papers.arxiv_2407_14258.hasDerivAt_attitudeOB_eq_mul_so3Hat`), which holds if and only if $\mathrm{R} = \mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$ maps body-frame coordinates to inertial-frame coordinates ($\mathbf{v}^{\mathcal{O}} = \mathrm{R}_{\mathcal{O}}^{\mathcal{B}} \mathbf{v}^{\mathcal{B}}$, matching $\mathrm{R}_{\mathcal{O}}^{\mathcal{W}} : \mathcal{W} \to \mathcal{O}$ and $\mathrm{R}_{\mathcal{W}}^{\mathcal{T}} : \mathcal{T} \to \mathcal{W}$).
  1. Line 134 writes the body-frame gravitational force as $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} (mg \mathbf{E}_3^{\mathcal{O}})$ without transposing $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$. At pure nose-up pitch $(\phi, \theta, \psi) = (0, \pi/4, 0)$ with $m > 0$ and $g > 0$, the body $x$-axis points above the horizontal plane ($\mathbf{e}_0^{\mathcal{O}} \cdot \mathbf{E}_3^{\mathcal{O}} = -\sqrt{2}/2 < 0$), so gravity pulls aft along $-x^{\mathcal{B}}$ ($-mg\sqrt{2}/2 < 0$), whereas $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}(mg\mathbf{E}_3^{\mathcal{O}})$ yields $+mg\sqrt{2}/2 > 0$. Conversely, treating $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$ as an $\mathcal{O} \to \mathcal{B}$ map ($\mathbf{v}^{\mathcal{O}} = (\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}\mathbf{v}^{\mathcal{B}}$) violates the translational Newton–Euler identity $m\dot{\mathbf{v}}^{\mathcal{O}} = (\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}(m\dot{\mathbf{v}}^{\mathcal{B}} + m\boldsymbol{\omega}^{\mathcal{B}}\times\mathbf{v}^{\mathcal{B}})$ under `\label{eq:euler}`.
  2. Line 264 similarly writes $\mathbf{f}_{\mathrm{aircraft},\mathrm{tether}}^{\mathcal{B}} = -\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} \mathrm{R}_{\mathcal{W}}^{\mathcal{O}} \mathbf{f}_0$ without inverting $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$.
- **Lean counterexamples** ([`AircraftAndWinch.lean`](Papers/arxiv_2407_14258/AircraftAndWinch.lean)):
  - `Papers.arxiv_2407_14258.erratum_gravityForceB_transpose_pitch_sign`
  - `Papers.arxiv_2407_14258.not_newtonEulerTrans_of_inv_attitudeOB`
- **Amended formulation** ([`AircraftAndWinch.lean`](Papers/arxiv_2407_14258/AircraftAndWinch.lean), [`TetherDAE.lean`](Papers/arxiv_2407_14258/TetherDAE.lean), [`AWESPlant.lean`](Papers/arxiv_2407_14258/AWESPlant.lean)):
  - Using $(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}$ for $\mathcal{O} \to \mathcal{B}$ in `Papers.arxiv_2407_14258.gravityForceB`, `Papers.arxiv_2407_14258.apparentVelB`, and `Papers.arxiv_2407_14258.aircraftTetherForceB`, and $(\mathrm{R}_{\mathcal{O}}^{\mathcal{W}})^{-1} \mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$ for $\mathcal{B} \to \mathcal{W}$ in `Papers.arxiv_2407_14258.DiffState.velW`, restores exact 6-DOF Newton–Euler frame consistency (`Papers.arxiv_2407_14258.newtonEulerTrans_attitudeOB_iff_body` and `Papers.arxiv_2407_14258.isDiffStateDerivAt_implies_posW_and_velW_deriv`).

### 4. Causal Drag Coupling in the Lumped-Mass Tether Shooting Recursion

- **Source location**: `clean_main.tex` lines 190, 195, 224–231, and 244–251.
- **Note**: Lines 190 and 244 state that the shooting procedure starts from $(\mathbf{f}_N, \mathbf{p}_N)$ at the winch and, given $(\mathbf{f}_j, \mathbf{p}_j)$, uses Eq. to solve explicitly for $\mathbf{f}_{j-1}$ before advancing via Hooke's law to $\mathbf{p}_{j-1}$. However, line 231 writes the segment chord used to compute the normal relative wind velocity in $\mathbf{f}_{j,\mathrm{drag}}$ as $\Delta \mathbf{p}_j = \mathbf{p}_{j-1} - \mathbf{p}_j = l_{j-1}\mathbf{f}_{j-1}/\|\mathbf{f}_{j-1}\|$. Because this chord depends on the yet-unknown constraint force $\mathbf{f}_{j-1}$, the right-hand side of `\label{eq:tether_forces}` varies with $\mathbf{f}_{j-1}$ rather than forming an explicit step from $(\mathbf{f}_j, \mathbf{p}_j)$ alone.
- **Lean counterexample** ([`TetherMechanics.lean`](Papers/arxiv_2407_14258/TetherMechanics.lean)):
  - `Papers.arxiv_2407_14258.erratum_tether_drag_causal_coupling` shows that `Papers.arxiv_2407_14258.literalUpperStepForceRhs` produces strictly distinct values for orthogonal nonzero candidate vectors $\mathbf{e}_0$ and $\mathbf{e}_1$ on `Papers.arxiv_2407_14258.sampleTetherParams`.
- **Amended formulation** ([`TetherMechanics.lean`](Papers/arxiv_2407_14258/TetherMechanics.lean)):
  - `Papers.arxiv_2407_14258.tetherShootStep`, `Papers.arxiv_2407_14258.tetherShootState`, and `Papers.arxiv_2407_14258.tetherShootChain` use the lower-segment chord $\Delta \mathbf{p}_j = \mathbf{p}_j - \mathbf{p}_{j+1}$ (with winch anchor $\mathbf{p}_{N+1} = 0$), preserving an explicit causal recursion and the exact global force-sum telescope (`Papers.arxiv_2407_14258.tetherForceZero_eq_sum_forces`).

### 5. Algebraic Jacobian Nonsingularity Criterion

- **Source location**: `clean_main.tex` lines 273–278, lines 315–319, and line 445.
- **Note**: Line 445 states that nonsingularity of $\partial \mathbf{g}/\partial \mathbf{z}$ is achieved when $z_3 > 0$ (winch tension $T > 0$) and $z_2 > 0$, describing $z_2 > 0$ as "none of the tether lumped masses collide with the ground". Under the 1-based indexing of $\mathbf{z} = (\phi_N, \theta_N, T)^\top$, the literal second coordinate $z_2$ is the polar angle $\theta_N$, whereas the vertical height of the first lumped mass above ground is $(\mathbf{p}_N)_z = L_s \cos\theta_N \cos\phi_N$. When $\phi_N = \pi/2$, $\theta_N = 1$, and $T = 100$, both $z_2 = 1 > 0$ and $z_3 = 100 > 0$ hold, yet $\cos\phi_N = 0$ makes $\mathbf{f}_N$ and $\mathbf{p}_N$ independent of $\theta_N$, so the Fréchet derivative of the full flexible-tether algebraic residual is singular for every `Papers.arxiv_2407_14258.TetherParams`, positive tether length, and wind/density profile.
- **Lean counterexample** ([`TetherDAE.lean`](Papers/arxiv_2407_14258/TetherDAE.lean)):
  - `Papers.arxiv_2407_14258.erratum_fullTether_singular_under_literal_z2_pos`
- **Amended formulation** ([`TetherDAE.lean`](Papers/arxiv_2407_14258/TetherDAE.lean)):
  - Under the standing discretization assumption $N \ge 1$ (`Papers.arxiv_2407_14258.TetherParams.numInternalNodes_pos`), requiring $T > 0$ and strict vertical ground clearance $(\mathbf{p}_N)_z > 0$ enforces $\cos\phi_N \neq 0$ and guarantees invertibility of the algebraic Jacobian (`Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_of_groundClearance`, `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_iff`, and `Papers.arxiv_2407_14258.masslessTetherAlgMap_has_local_implicit_branch`).

## Source & Attribution

- **Title**: *Optimal Path Planning of Airborne Wind Energy Systems with a Flexible Tether*
- **Authors / Creators**: Omid Heydarnia, Jolan Wauters, Tom Lefebvre, Guillaume Crevecoeur
- **Source**: [https://arxiv.org/abs/2407.14258](https://arxiv.org/abs/2407.14258) (`arXiv:2407.14258`, staged `SOURCE_LICENSE.txt` listing `arXiv math.OC (2026)` and publication date `2026-07-01`; the staged directory contains no `arxiv_metadata.json`, DOI, or explicit `vN` revision tag)
- **Copyright**: Copyright © 2026 Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind; see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 development (`Papers/arxiv_2407_14258.lean`, `Papers/arxiv_2407_14258/*.lean`, and `README.md`) is an AI-generated formalization adapted from the source preprint. Mathematical models, kinematic/dynamical equations, index-1 DAE reductions, optimal control formulations, and concrete non-vacuity proofs were translated and formalized in Lean 4, including explicit mathematical clarifications and repairs recorded in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2407_14258` are compiled in Lean 4 (`v4.36.0`) with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

### Covered in Lean 4
- **Section 2.1 (Parameterization and kinematics)**: $\mathrm{SO}(3)$ frames $\mathcal{O}, \mathcal{B}, \mathcal{W}, \mathcal{T}$, exact Euler body-rate Jacobian and $\dot{R} = R\widehat{\boldsymbol{\omega}}$ derivation, spherical position/velocity Jacobians, speed-squared identities, and printed-vs.-exact Jacobian comparisons.
- **Section 2.2 (Rigid-body aircraft dynamics)**: positive-definite symmetric inertia tensor, inertial-vs.-body Newton–Euler equivalence, translational and rotational kinetic energy balances, and Euler free-top conservation laws.
- **Section 2.3 (Aerodynamic model)**: apparent wind vector invariance across $\mathrm{SO}(3)$ frames, angle of attack $\alpha$ and sideslip angle $\beta$ in $(-\pi/2, \pi/2)$ with exact derivatives, quadratic coefficient surrogates, and surface force/torque evaluation.
- **Section 2.4 (Winch model)**: 1-DOF winch–generator residual, rotational kinetic energy balance, and steady frictionless generator power identity.
- **Section 2.5 & Section 4.1 (Quasi-static flexible tether and rigid ablation)**: lumped-mass discretization ($N \ge 1$), instantaneous rigid-body tether kinematics, normal/parallel relative wind splitting, aerodynamic drag dissipativity, Hooke elasticity, causal shooting chain with global force telescope, rigid-ablation collinearity, closed-form massless tip position and unique algebraic root solution, and continuous virtual-work integrals deriving the whole-tether drag and gravitational forces (`Papers.arxiv_2407_14258.integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`, `Papers.arxiv_2407_14258.integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`).
- **Section 3.1–3.2 (Periodic OCP and penalty homotopy)**: 14-dimensional differential state space `Papers.arxiv_2407_14258.DiffState`, algebraic state `Papers.arxiv_2407_14258.AlgState`, control and auxiliary homotopy inputs, body-frame tether collision elevation safety bounds, full semi-explicit DAE differential equivalence (`Papers.arxiv_2407_14258.isDiffStateDerivAt_iff_awesEqs`), 6-DOF inertial/wind-frame transport consistency (`Papers.arxiv_2407_14258.isDiffStateDerivAt_implies_posW_and_velW_deriv`), Stage 1 aerodynamic decoupling, and exact $\mathbf{\Phi} = 0$ feasibility equivalence and global optimality recovery between the homotopy OCP and the original OCP.
- **Section 4 (Index-1 DAE reduction and MegAWES instantiation)**: general $C^1$ semi-explicit index-1 DAE trajectory reduction via the implicit function theorem, exact Fréchet derivative and determinant $\det(\partial \mathbf{g}/\partial \mathbf{z})$ of the massless rigid tether, local implicit algebraic branch under $N \ge 1$, $T > 0$, and strict ground clearance $(\mathbf{p}_N)_z > 0$, cold-start ODE reduction, and joint non-vacuity of the $42.5\,\mathrm{m}$ MegAWES model (`15 m/s` logarithmic wind profile, $N = 10$ tether segments, $T_f = 90\,\mathrm{s}$, $N_t = 270$) at $\mathbf{\Phi} = 0$ in both rigid-ablation (`Papers.arxiv_2407_14258.megawesSteadyEq_isOcpFeasible`) and quasi-static flexible-tether (`Papers.arxiv_2407_14258.megawesFlexibleEq_isOcpFeasible`) modes as well as Stage 1 $\mathbf{\Phi} = (1, 0, 1)$ (`Papers.arxiv_2407_14258.megawesStageOnePeriodic_isHomotopyOcpFeasible`).

### Outside Formal Scope
- **Empirical numerical NLP benchmarks (Section 4.2)**: CasADi/IPOPT optimization trajectories, generated power comparison curves (`Power_0`, `Power_8`), body-frame tether force sag plots (`tether_force_0`, `tether_force_8`), and laptop CPU timing benchmarks (`computational_cost_08`) are empirical simulation outcomes rather than mathematical theorems and are not formalized.
- **Unbundled visual figures and external lookup tables**: External PDF figure files referenced in `clean_main.tex` are absent from the source archive. Full wing/elevator/rudder lookup tables from the external MegAWES toolbox are outside `clean_main.tex`; the concrete MegAWES plants in [`MegawesExamples.lean`](Papers/arxiv_2407_14258/MegawesExamples.lean) and [`FlexibleTetherExamples.lean`](Papers/arxiv_2407_14258/FlexibleTetherExamples.lean) instantiate the smooth quadratic polynomial structure of Section 2.3 and Section 4 physical dimensions (`42.5 m` span, `15 m/s` log wind at `240 m`, `N = 10` tether segments, `T_f = 90 s`, `N_t = 270`).

## Module Guide

| Module | Source Sections (`clean_main.tex`) | Core Formalized Content |
|:--- |:--- |:--- |
| [`Kinematics.lean`](Papers/arxiv_2407_14258/Kinematics.lean) | Section 2.1 (`70-105`, Eqs. (1)–(5)) | $\mathrm{SO}(3)$ frames, `attitudeOB`, `windFrameOW`, `tetherFrameWT`, `eulerBodyJacobian`, `sphericalVelocityJacobianOrdered` |
| [`TetherMechanics.lean`](Papers/arxiv_2407_14258/TetherMechanics.lean) | Section 2.5 (`170-278`) | `TetherParams`, `tetherShootChain`, `tetherForceZero_eq_sum_forces`, causal drag-coupling witness |
| [`RigidTetherAblation.lean`](Papers/arxiv_2407_14258/RigidTetherAblation.lean) | Section 4.1 (`449-465`) | `rigidTetherShoot`, `rigidTetherShoot_collinear`, `existsUnique_masslessTetherNodeTipPos_eq`, `integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`, `integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity` |
| [`AircraftAndWinch.lean`](Papers/arxiv_2407_14258/AircraftAndWinch.lean) | Sections 2.2–2.4 (`115-169`, line `346`) | `AircraftParams`, `newtonEulerTrans_inertial_iff_body`, `newtonEulerTrans_attitudeOB_iff_body`, `hasDerivAt_transKineticEnergy`, `angleOfAttack`, `sideslipAngle`, `WinchParams`, `hasDerivAt_winchKineticEnergy` |
| [`TetherDAE.lean`](Papers/arxiv_2407_14258/TetherDAE.lean) | Section 2.5 (`262-266`), Section 3.1 (`330-354`), Section 4 (`435-445`) | `aircraftTetherForceB`, `IsTetherCollisionSafe`, `indexOneDAE_trajectory_ode_reduction`, `det_masslessTetherAlgJacobian`, `masslessTetherAlgMap_has_local_implicit_branch`, `isUnit_masslessTetherAlgJacobian_of_groundClearance` |
| [`AWESPlant.lean`](Papers/arxiv_2407_14258/AWESPlant.lean) | Sections 3.1–3.2 (`302-339`, `381-409`), Section 4 (`424`) | `DiffState`, `AlgState`, `CtrlInput`, `HomotopyCtrlInput`, `HomotopyParams`, `LogWindSpec`, `AWESPlant`, `isDiffStateDerivAt_iff_awesEqs`, `isDiffStateDerivAt_implies_posW_and_velW_deriv` |
| [`OptimalControlAndHomotopy.lean`](Papers/arxiv_2407_14258/OptimalControlAndHomotopy.lean) | Sections 3.1–3.2 (`284-297`, `341-421`), Section 4 (`435-445`) | `IsOcpFeasible`, `IsHomotopyOcpFeasible`, `homotopyOcp_equiv_original_at_zero`, `homotopyOcp_optimal_at_zero_implies_original`, `coldStart_massless_ode_reduction` |
| [`MegawesExamples.lean`](Papers/arxiv_2407_14258/MegawesExamples.lean) | Section 4 (`424-445`) | `megawesPlant`, `megawesSteadyEq_isOcpFeasible`, `megawesStageOnePeriodic_isHomotopyOcpFeasible` |
| [`FlexibleTetherExamples.lean`](Papers/arxiv_2407_14258/FlexibleTetherExamples.lean) | Section 2.5 (`224-251`), Section 4 (`424-445`) | `megawesFlexiblePlant`, `megawesFlexibleF0`, `megawesFlexibleP0`, `megawesFlexibleEq_isOcpFeasible` |
| [`../arxiv-2407.14258.lean`](Papers/arxiv_2407_14258/) | Sections 2–4.1 | Root entry module re-exporting all nine submodules |
