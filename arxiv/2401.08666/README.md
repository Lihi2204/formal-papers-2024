# Modeling and Control of the Rodwheel (`arXiv:2401.08666v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luc Jaulin, *Modeling and control of the rodwheel* (`arXiv:2401.08666v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_08666`.

## Formalization Notes

The notes below record minor typesetting discrepancies identified in the compiled LaTeX source (`rodwheel.tex`) of Luc Jaulin, *Modeling and control of the rodwheel* (`arXiv:2401.08666v1`), together with the corresponding repairs and Lean 4 counterexamples.

### 1. Omitted rod-tip body vector $(0, 0, \ell)^\top$ in Section 2.3 display equation

- **Source location**: `rodwheel.tex`, Section 2.3 (lines 228–230).
- **Compiled statement**: The display equation for the rod tip position $\mathbf{s}$ writes
  $$\mathbf{s} = \mathbf{c} + \mathbf{R}_{\text{euler}}(\beta,\theta,\psi),$$
  adding a $3 \times 3$ rotation matrix to the $3$-vector $\mathbf{c}$ without right-multiplying by the rod-axis body vector $(0, 0, \ell)^\top$.
- **Discrepancy & counterexample**: As written, the matrix dimensions do not match, and even if $\mathbf{R}_{\text{euler}}(\beta,\theta,\psi)$ is evaluated on the unit body vector $(0, 0, 1)^\top$, the resulting point lies at Euclidean distance $1$ from $\mathbf{c}$ rather than $\ell$. Under the paper's benchmark parameter tuple `benchmarkParams` ($\ell = 2\text{ m}$, Eq. (29)), this violates $\|\mathbf{s} - \mathbf{c}\| = \ell$; see `erratum_rodEndpoint_unit_offset_counterexample` in `Papers/arxiv_2401_08666/SimulationAndControl.lean`.
- **Formalization repair**: `rodEndpoint` in `Papers/arxiv_2401_08666/KinematicsAndLagrangian.lean` uses $\mathbf{s} = \mathbf{c} + \mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)(0, 0, \ell)^\top$, matching both the accompanying `sympy` code (`s = Reuler(β,θ,ψ)*Matrix([[0],[0],[l]]) + c`, line 257) and the expanded Lagrangian (lines 291–297), and satisfies $\|\mathbf{s} - \mathbf{c}\| = \ell$ (`norm_rodEndpoint_sub_wheelCenter_of_isPhysical`).

### 2. Truncated 8-component left-hand side in initial-state displays (Eqs. (28) and (33))

- **Source location**: `rodwheel.tex`, Section 3.1 Eq. (28) (line 705) and Section 3.2 Eq. (33) (line 811).
- **Compiled statement**: Both displays write an 8-component tuple on the left-hand side for a 10-component right-hand side:
  $$\left(c_{1},c_{2},\varphi,\theta,\psi,\dot{\varphi},\dot{\theta},\dot{\psi}\right)=\left(4,0,0,0.3,0,-0.5,6,-3,0,0\right).$$
- **Discrepancy & counterexample**: The rod angle $\beta$ and its rate $\dot{\beta}$ are omitted from the left-hand side tuple, whereas the right-hand side specifies the full 10-component state vector $\mathbf{x}(0) = (c_1, c_2, \varphi, \theta, \psi, \beta, \dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$ introduced in Section 2.1 (line 105) and Eq. (31) (line 775). Projecting to an 8-tuple drops the nonzero initial rod angle $\beta(0) = -0.5 \neq 0$; see `erratum_initialState_lhs_tuple_counterexample` in `Papers/arxiv_2401_08666/SimulationAndControl.lean`.
- **Formalization repair**: `simInitialState` in `Papers/arxiv_2401_08666/SimulationAndControl.lean` defines the full 10-component state vector $(4, 0, 0, 0.3, 0, -0.5, 6, -3, 0, 0) \in \mathbb{R}^{10}$.

## Source & Attribution

- **Title**: *Modeling and control of the rodwheel*
- **Author(s)**: Luc Jaulin
- **Copyright**: Copyright © 2024 Luc Jaulin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08666 (`arXiv:2401.08666v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, identities, structural remarks, invariance/uncontrollability arguments, and feedback-control equilibrium characterizations in `rodwheel.tex` (`arXiv:2401.08666v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Rigid-body kinematics and Lagrangian (Section 2.1–2.3)**: Physical parameter bundle `RodwheelParams` with positivity predicate `RodwheelParams.IsPhysical` and benchmark tuple `benchmarkParams` $(m, g, r, \mu, \ell) = (5, 9.81, 1, 1, 2)$; conversions between the 6-dimensional configuration vector $\mathbf{q} = (c_1, c_2, \varphi, \theta, \psi, \beta)$ and 10-dimensional state vector $\mathbf{x} = (c_1, c_2, \varphi, \theta, \psi, \beta, \dot{\varphi}, \dot{\theta}, \dot{\psi}, \dot{\beta})$; $Z$–$Y$–$X$ Euler orientation matrix `eulerZYX`, $\mathrm{SO}(3)$ membership, body rotation vector `bodyRotVec`, and the skew-symmetric kinematic identity $\mathbf{R}^\top \dot{\mathbf{R}} = \widehat{\boldsymbol{\omega}_r}$; wheel center $\mathbf{c}$, rod endpoint $\mathbf{s}$, rod-length invariance $\|\mathbf{s} - \mathbf{c}\| = \ell$, principal-axis disk inertia matrix $\mathbf{I}$, kinetic energy $E_K$, potential energy $E_p = m g c_3 + \mu s_3$ (matching the symbolic code and expanded Lagrangian of Section 2.3), and the full 9-line and cyclic-reduced symbolic expansions of $\mathcal{L}(\mathbf{q}, \dot{\mathbf{q}})$.
- **Nonholonomic rolling constraints and D'Alembert's principle (Section 2.5–2.6)**: Constraint matrix $\mathbf{A}(\mathbf{q}) \in \mathbb{R}^{2 \times 6}$ and constraint velocity $\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\dot{\mathbf{q}}$; superposition of pure spin, pure lean, and pure steering motions; geometric contact-point velocity identity; virtual displacements $\delta\mathbf{q} \in \ker \mathbf{A}(\mathbf{q})$; full row rank of $\mathbf{A}(\mathbf{q})$ and uniqueness of Lagrange multipliers $\boldsymbol{\lambda} \in \mathbb{R}^2$; and D'Alembert's principle $\boldsymbol{\tau} \in (\ker \mathbf{A}(\mathbf{q}))^\perp \iff \exists! \boldsymbol{\lambda},\, \boldsymbol{\tau} = \mathbf{A}(\mathbf{q})^\top \boldsymbol{\lambda}$.
- **Euler–Lagrange equations and linearity in accelerations (Section 2.4)**: Symmetric $6 \times 6$ configuration mass matrix $\mathbf{M}_{qq}(\mathbf{q})$, quadratic kinetic-energy identity $E_K = \frac{1}{2}\dot{\mathbf{q}}^\top \mathbf{M}_{qq}(\mathbf{q})\dot{\mathbf{q}}$, and positive definiteness away from gimbal lock ($\cos\theta \neq 0$); Fréchet-derivative definitions of $\partial\mathcal{L}/\partial\dot{\mathbf{q}}$ and $\partial\mathcal{L}/\partial\mathbf{q}$ with cyclic-coordinate vanishing for $(c_1, c_2, \varphi)$; the Euler–Lagrange differential operator $\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}})$, verification along twice-differentiable curves, Remark 1 proving affine dependence $\mathcal{Q}(\mathbf{q}, \dot{\mathbf{q}}, \ddot{\mathbf{q}}) = \mathbf{M}_{qq}(\mathbf{q})\ddot{\mathbf{q}} + \mathbf{h}(\mathbf{q}, \dot{\mathbf{q}})$, and internal motor torque $(0, 0, u, 0, 0, -u)^\top$.
- **Augmented system and state-space equations (Section 2.7)**: Acceleration-level constraint $\frac{d}{dt}\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\ddot{\mathbf{q}} + \dot{\mathbf{A}}(\mathbf{q}, \dot{\mathbf{q}})\dot{\mathbf{q}}$; $8 \times 8$ augmented mass-constraint matrix $\mathbf{M}(\mathbf{q})$ and nonsingularity $\mathbf{M}(\mathbf{q}) \in \mathrm{GL}_8(\mathbb{R})$ under physical parameters away from gimbal lock; and full equivalence between the 10-dimensional state-space ODE $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u)$ and the constrained Euler–Lagrange equations.
- **Simulation, upright invariance, uncontrollability, and feedback control (Section 3)**: Ralston 2-stage Runge–Kutta step `ralstonRK2Step`, second-order Taylor consistency at $\Delta t = 0$, and linear-subspace invariance; upright straight-ahead invariant manifold $\theta = \dot{\theta} = \dot{\psi} = 0$ (`IsUprightStraight`), closed-form reduced accelerations $(\ddot{\varphi}, \ddot{\beta})$, invariance under both `rodwheelStateRHS` and `rodwheelRK2Iter`, and Gronwall uniqueness showing uncontrollability of the transverse variables $(\theta, \dot{\theta}, \dot{\psi})$ on the upright manifold for every measurable control $u(t)$; and the two feedback controllers (`case1Controller` and `stabilizingController`) with steady-state upright equilibrium characterizations ($\beta = 0$, $\dot{\varphi} = 2$ and $\dot{\varphi} = 10$, respectively). Numerical trajectory plots (Figures 3–6 of the preprint) are qualitative illustrations rather than formal theorems.

## Module Map

- [`Papers/arxiv_2401_08666.lean`](Papers/arxiv_2401_08666/): Top-level public import module re-exporting all five formalization files.
- [`Papers/arxiv_2401_08666/KinematicsAndLagrangian.lean`](Papers/arxiv_2401_08666/KinematicsAndLagrangian.lean): Physical parameters, state/coordinate projections, $Z$–$Y$–$X$ Euler orientation, body angular velocity, positions, velocities, inertia matrix, energies, and expanded Lagrangians.
- [`Papers/arxiv_2401_08666/RollingConstraints.lean`](Papers/arxiv_2401_08666/RollingConstraints.lean): Nonholonomic rolling constraints, motion superposition, contact-point velocity, and D'Alembert's principle of virtual work.
- [`Papers/arxiv_2401_08666/EulerLagrange.lean`](Papers/arxiv_2401_08666/EulerLagrange.lean): Configuration mass matrix, Fréchet-derivative Lagrangian gradients, Euler–Lagrange operator, acceleration linearity (Remark 1), and forced Euler–Lagrange equations.
- [`Papers/arxiv_2401_08666/StateEquations.lean`](Papers/arxiv_2401_08666/StateEquations.lean): Differentiated rolling constraints, $8 \times 8$ augmented mass-constraint matrix, nonsingularity away from gimbal lock, and 10-dimensional state-space vector field.
- [`Papers/arxiv_2401_08666/SimulationAndControl.lean`](Papers/arxiv_2401_08666/SimulationAndControl.lean): Ralston RK2 integrator, upright straight-ahead invariant manifold, transverse uncontrollability, feedback controllers, and counterexamples for display discrepancies in `## Formalization Notes`.
- `## Formalization Notes`: Formalization notes on display discrepancies in `arXiv:2401.08666v1`.
