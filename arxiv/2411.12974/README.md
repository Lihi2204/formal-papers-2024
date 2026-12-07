# Formalization of `arXiv:2411.12974v1`: Kinetic Crowd Dynamics Inverse Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical model, variational optimality
theory, numerical optimization algorithm, finite-difference discretization, and benchmark chamber
configurations from Kim, Labate, Mily, and Quaini, *Data driven learning to enhance a kinetic model
of distressed crowd dynamics* (`arXiv:2411.12974v1`). All declarations are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies encountered in the compiled LaTeX source
(`arXiv.tex`, `arXiv:2411.12974v1`) of Kim, Labate, Mily, and Quaini,
*Data driven learning to enhance a kinetic model of distressed crowd dynamics*, together with
compiling Lean 4 counterexamples and amended formulations.

---

### 1. Linear Angular Difference vs. Circular Distance in Transition Weights

- **Source location (`arXiv:2411.12974v1`)**: Section 2.1, Equations (2.6) and (2.8)
  (`arXiv.tex` lines 518–532 and 586–609), and the unit-row-sum constraints
  $\sum_{i=1}^{N_d} \mathcal{A}_h^i = 1$ (`arXiv.tex` line 476) and Equation (2.4)
  (`arXiv.tex` line 484).
- **Note**: Equations (2.6) and (2.8) define the transition probabilities $\mathcal{A}_h^i$ and
  $\mathcal{B}_{hk}^i$ using the linear absolute difference $|\theta_G - \theta_i|$ and
  $|\theta_P - \theta_i|$:
  $$\mathcal{A}_h^i = \begin{cases} 1 - \frac{4}{\pi}|\theta_G - \theta_i| & \text{if } |\theta_G - \theta_i| \le \frac{\pi}{4}, \\ 0 & \text{if } |\theta_G - \theta_i| > \frac{\pi}{4}, \end{cases}$$
  even though the circular angular distance
  $$d(\theta_p, \theta_q) = \begin{cases} |\theta_p - \theta_q| & \text{if } |\theta_p - \theta_q| \le \pi, \\ 2\pi - |\theta_p - \theta_q| & \text{if } |\theta_p - \theta_q| > \pi \end{cases}$$
  is introduced immediately below Equation (2.6) as Equation (2.7) and used implicitly in
  Equation (2.9) via $\arccos(\mathbf{u}_P \cdot \mathbf{u}_i)$. For angles
  $\theta_G, \theta_P \in [0, 2\pi)$ near $2\pi$ (such as $\theta = 15\pi/8$, which lies midway
  between $\theta_7 = 7\pi/4$ and $\theta_0 = 0 \equiv 2\pi$ in the $N_d = 8$ discretization),
  $|\theta - \theta_0| = 15\pi/8 > \pi/4$ assigns zero weight to direction $0$, so the row sum
  evaluates to $1/2 \neq 1$, violating the stochastic partition-of-unity constraints and disagreeing
  with Equation (2.9).
- **Lean counterexample**: In `Papers/arxiv_2411_12974/TransitionOperators.lean`,
  `Papers.arxiv_2411_12974.naiveAbsHatTransition` models the literal linear-difference formula, and
  - `Papers.arxiv_2411_12974.sum_naiveAbsHatTransition_eight_at_wrap` proves
    `∑ i : Fin 8, naiveAbsHatTransition 8 (15 * Real.pi / 8) i = 1 / 2`;
  - `Papers.arxiv_2411_12974.sum_naiveAbsHatTransition_eight_at_wrap_ne_one` proves
    `(∑ i : Fin 8, naiveAbsHatTransition 8 (15 * Real.pi / 8) i) ≠ 1`.
- **Formalized statement**: Defining the angular hat transition kernel with `circularAngleDist`
  (`Papers.arxiv_2411_12974.dirHatTransition`, `Papers.arxiv_2411_12974.envTransition`, and
  `Papers.arxiv_2411_12974.interactionTransition`) matches $\arccos(\mathbf{u} \cdot
  \mathbf{u}_i)$ (`circularAngleDist_eq_arccos_inner`, `envTransition_eq_dirHatTransition`) and
  restores the exact unit-row-sum identity for all angles in $[0, 2\pi)$
  (`sum_dirHatTransition_eight_eq_one`, `sum_envTransition_eight_eq_one`, and
  `sum_interactionTransitionTensor_eight_eq_one`).

---

### 2. Cell-Average Substitution in the Finite-Difference Adjoint Equation

- **Source location (`arXiv:2411.12974v1`)**: Section 4.1, Equation (4.6)
  (`arXiv.tex` line 958), the unnumbered cell-average display immediately following it, and
  Equation (4.7) (`arXiv.tex` lines 969–977).
- **Note**: Equation (4.6) states that for each direction $i = 1, \dots, N_d$, the
  semi-discrete adjoint satisfies
  $$\frac{\lambda_{k+1}^i}{\Delta t} = -\int_\Omega (\rho_{k+1} - \rho_v^{n+1}) \, d\mathbf{x},$$
  so $\lambda_{k+1}^i(x, y)$ is spatially constant over $\Omega$. Taking the cell average over dual
  cell $[x_{p-1/2}, x_{p+1/2}] \times [y_{q-1/2}, y_{q+1/2}]$ of area $\Delta x \, \Delta y$,
  $$\Lambda_{k+1}^{i,pq} = \frac{1}{\Delta x \, \Delta y} \int_{y_{q-1/2}}^{y_{q+1/2}} \int_{x_{p-1/2}}^{x_{p+1/2}} \lambda_{k+1}^i(x, y) \, dx \, dy,$$
  therefore evaluates to the global domain integral $-\Delta t \int_\Omega (\rho_{k+1} -
  \rho_v^{n+1}) \, d\mathbf{x}$, rather than the cell-restricted integral
  $$\Lambda_{k+1}^{i,pq} = -\Delta t \int_{y_{q-1/2}}^{y_{q+1/2}} \int_{x_{p-1/2}}^{x_{p+1/2}} (\rho_{k+1} - \rho_v^{n+1}) \, dx \, dy$$
  written in Equation (4.7) (`arXiv.tex` line 975). Mathematically, the cell-restricted
  integral is the exact KKT adjoint multiplier of the spatially discretized cell-level Lagrangian,
  rather than a cell average of the global semi-discrete adjoint in Equation (4.6).
- **Lean counterexample**: In `Papers/arxiv_2411_12974/SteepestDescentAndDiscretization.lean`,
  - `Papers.arxiv_2411_12974.cellAvg_globalAdjoint_eq` proves that for any structured rectangular
    mesh `M` and walkable domain `W`, the exact cell average of `steepestDescentAdjointStep 8 W dt ρ_k ρ_v`
    on cell `(p, q)` equals `-dt * ∫ x in W.domain, (ρ_k x - ρ_v x)`;
  - `Papers.arxiv_2411_12974.exists_cellAvg_globalAdjoint_ne_fdAdjointCell` exhibits a $2 \times 2$
    `StructuredRectMesh` on the $31 \times 31$ square chamber (`squareChamberDomain`) with interior
    cell `(1, 1)`, $\Delta t = 1$, $\rho_{k+1} = 1$, and $\rho_v^{n+1} = 0$, where `cellAvg` of the
    semi-discrete adjoint equals $-961$ whereas `fdAdjointCell` equals $-961 / 4$.
- **Formalized statement**: Defining the cell-integrated discrete Lagrangian
  `Papers.arxiv_2411_12974.cellLagrangian` on dual cell `(p, q)` restores exact KKT stationarity
  (`hasGradientAt_cellLagrangian_state` and `hasDerivAt_cellLagrangian_control`) for `fdAdjointCell`
  and `fdStressUpdate`.

## Source & Attribution

- **Title**: *Data driven learning to enhance a kinetic model of distressed crowd dynamics*
- **Author(s)**: Daewa Kim, Demetrio Labate, Kamrun Mily, Annalisa Quaini
- **Copyright**: Copyright © 2024 Daewa Kim, Demetrio Labate, Kamrun Mily, Annalisa Quaini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12974 (`arXiv:2411.12974v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers the mathematical constructions, analytical derivations, and experimental
problem formulations across Sections 2–5 of `arXiv:2411.12974v1` under standard Lean axioms:

- **Walkable domains and crowd kinematics (Section 2.1)**: Bounded two-dimensional walkable
  domains $\Omega \subset \mathbb{R}^2$ with exit/wall boundary partitions
  $\overline{E} \cup \overline{W} = \overline{\partial \Omega}$ and $E \cap W = \emptyset$,
  exit distance $d_E(\mathbf{x})$, discrete angular velocity grid
  $\theta_i = \frac{i}{N_d} 2\pi$, Dirac-delta angular distribution measure
  $f(t, \mathbf{x}, \theta) = \sum_i f^i(t, \mathbf{x}) \delta(\theta - \theta_i)$, local
  macroscopic density $\rho = \sum_i f^i$, the $C^1$ Hermite cubic congestion walking speed
  $v(\rho)$ with critical density $\rho_c = 1/5$, and the kinetic transport flux $\mathbf{v}[\rho] f^i$.
- **Transition operators and stress derivatives (Sections 2.1 & 4.1)**: Circular angular distance
  $d(\theta_1, \theta_2)$ and its equivalence with $\arccos(\mathbf{u}(\theta_1) \cdot
  \mathbf{u}(\theta_2))$, linear hat transition weights, eight-direction stochastic partitions of
  unity ($\sum_{i=0}^7 \mathcal{A}_h^i = 1$ and $\sum_{i=0}^7 \mathcal{B}_{hk}^i(\varepsilon) = 1$),
  geometrical preferred direction $\mathbf{u}_G$, congestion-avoidance direction $\mathbf{u}_C$,
  stress-weighted interaction direction $\mathbf{u}_P(\varepsilon)$, and exact analytical
  derivatives $\partial(\mathbf{u}_P \cdot \mathbf{u}_i)/\partial \varepsilon$ and piecewise
  derivatives $\partial \mathcal{B}_{hk}^i / \partial \varepsilon$.
- **Continuous kinetic PDE, inverse problem, and CFL time stepping (Sections 2.1, 2.2 & 3.1)**:
  Environment interaction $\mathcal{I}_G^i$, quadratic peer interaction $\mathbf{b}(\mathbf{f},
  \varepsilon)$, net interaction conservation $\sum_i \mathcal{I}^i = 0$, the continuous kinetic PDE
  and macroscopic continuity conservation law, the time-continuous Tikhonov-regularized inverse
  problem over the convex $L^\infty(\Omega)$ admissible control set $\mathcal{E}$, and the explicit
  first-order time-discrete forward scheme with discrete mass balance, nonnegativity, and $[0, 1]$
  density invariance under the CFL condition.
- **Time-discrete variational problem and KKT system (Section 3.2)**: The discretize-then-optimize
  variational problem, inner-product and Euclidean dot-product Lagrangians, exact partial Fréchet
  gradients and derivatives, the coupled KKT system (state, adjoint, and control optimality
  equations), unregularized orthogonality ($\xi = 0$), equality of all $N_d$ adjoint components, and
  equivalence with `Optimization.NonlinearProgram.IsKKTPoint`.
- **Steepest descent and finite-difference discretization (Sections 4 & 4.1)**: The four-step
  steepest-descent iteration, its exact fixed-point equivalence with the KKT system, the structured
  rectangular mesh $[0, L] \times [0, H]$ with exact Lebesgue cell measure $\Delta x \Delta y$,
  cell-level finite-difference adjoint and stress updates, cell-Lagrangian KKT stationarity, and a
  constructive $N_d = 8$ joint KKT and CFL evolution witness.
- **Experimental chamber geometries and benchmark configurations (Section 5)**: Reference
  nondimensionalization scales ($D, V_M, T, \rho_M$), exact geometric `WalkableDomain` models for the
  $35\text{ mm}$ circular chamber (with and without the $5\text{ mm}$ obstructing column) and the
  $31\text{ mm} \times 31\text{ mm}$ corner-exit square chamber, the area comparison
  $0 < \pi(35/2)^2 - 31^2 < 2$, initial directional velocity fields, parameter setups for all four
  numerical tests, and single-step constructive KKT/CFL witnesses (empirical video comparisons and
  multi-step floating-point PDE trajectory plots in Section 5 are not executed as numerical code).

## Module Map

| Module | Source Section | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_12974.DomainAndKinematics` | Section 2.1 | `WalkableDomain`, `walkingAngle`, `walkingDir`, `angularDistMeasure`, `localDensity`, `walkingSpeed`, `velocityVec`, `kineticFlux` |
| `Papers.arxiv_2411_12974.TransitionOperators` | Sections 2.1, 4.1 | `circularAngleDist`, `dirHatTransition`, `envTransition`, `congestionAvoidIdx`, `interactionPreferredDir`, `interactionTransitionTensor`, `interactionDotDeriv`, `interactionTransitionDeriv` |
| `Papers.arxiv_2411_12974.KineticForwardAndInverse` | Sections 2.1, 2.2, 3.1 | `envInteraction`, `peerInteraction`, `netInteraction`, `IsForwardPDESolution`, `macroscopic_continuity_of_isForwardPDESolution`, `continuousRegObjective`, `admissibleControlSet`, `IsTimeContinuousMinimizer`, `discreteForwardStep`, `discreteForwardStep_nonneg_of_cfl`, `localDensity_discreteForwardStep_mem_Icc` |
| `Papers.arxiv_2411_12974.BenchmarkConfigurations` | Section 5 | `NondimScale`, `circularChamberDomain`, `circularColumnDomain`, `squareChamberDomain`, `InverseExperimentConfig`, `circularUnregConfig`, `circularRegConfig`, `circularColumnConfig`, `squareRegConfig`, `circularInitDir`, `circularColumnInitDir`, `squareInitDir` |
| `Papers.arxiv_2411_12974.VariationalKKT` | Section 3.2 | `discreteRegObjective`, `IsTimeDiscreteMinimizer`, `discreteInnerLagrangian`, `discreteDotLagrangian`, `IsTimeDiscreteKKT`, `isTimeDiscreteKKT_iff_stationarity`, `isTimeDiscreteKKT_unregularized_iff_orthogonal`, `adjoint_components_eq_of_isTimeDiscreteKKT`, `timeDiscreteNLP`, `isTimeDiscreteKKT_iff_isKKTPoint` |
| `Papers.arxiv_2411_12974.SteepestDescentAndDiscretization` | Sections 4, 4.1 | `steepestDescentStateStep`, `steepestDescentAdjointStep`, `steepestDescentResidual`, `steepestDescentStressUpdate`, `steepestDescentStoppingNorm`, `steepestDescent_fixedPoint_iff_isTimeDiscreteKKT`, `StructuredRectMesh`, `fdAdjointCell`, `fdInteractionQuadVecDeriv`, `fdStressUpdate`, `cellLagrangian`, `exists_benchmark_kkt_and_cfl_witness` |
| `Papers.arxiv_2411_12974` | All | Top-level umbrella re-exporting all modules |
