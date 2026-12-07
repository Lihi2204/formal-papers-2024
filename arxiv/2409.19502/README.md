# Numerical Approximation of the In-Situ Combustion Model Using the Nonlinear Mixed Complementarity Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical modeling, Crank–Nicolson finite-difference discretization,
matrix complementarity theory, and nonlinear mixed complementarity problem (MNCP) formulation of
**`arXiv:2409.19502v1`**.

## Source & Attribution

- **Title**: *Numerical approximation of the insitu combustion model using the nonlinear mixed complementarity method*
- **Author(s)**: Julio Cesar Agustin Sangay, Alexis Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano, Eddy Cristiam Miranda Ramos
- **Copyright**: Copyright © 2024 Julio Cesar Agustin Sangay, Alexis Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano, Eddy Cristiam Miranda Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19502 (`arXiv:2409.19502v1`, submitted 2024-09-28); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: Formalized in Lean 4 for Formal Papers; adapted mathematical statements, definitions, and proofs from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_19502/PhysicalModel.lean` | Spatial and temporal partial derivative operators via `deriv`; 1D dimensional heat-fuel-gas combustion PDEs (Eqs. (1)–(3)), Arrhenius kinetics (Eq. (4)), and Table 1 reservoir constants; dimensionless constitutive laws, reaction-convection-diffusion PDEs (Eqs. (5)–(6)), dimensionless constants (Eq. (7)), initial and Dirichlet/Neumann boundary conditions, continuous mixed complementarity PDE formulation (Eqs. (14)–(15)), and exact chain-rule nondimensionalization equivalences |
| `Papers/arxiv_2409_19502/MatrixComplementarity.lean` | Crank–Nicolson $M \times M$ tridiagonal diffusion matrices $A, B$ (Eqs. (20)–(21)) and diagonal fuel matrix $\mathrm{Diag}(2)$ (Eq. (28)); strict row diagonal dominance (uniform margin $\ge 4$), Levy–Desplanques invertibility, Varah $\ell_\infty$ inverse bound, discrete minimum principle, and nonsingular M-matrix / P-matrix properties; general MNCP characterizations, Schur equality-block reduction to pure NCP, a priori $\ell_\infty$ bounds, compactness, and bounded-perturbation solvability |
| `Papers/arxiv_2409_19502/Discretization.lean` | Crank–Nicolson temporal, second-order spatial, central convective-flux, and midpoint reaction difference operators (Eqs. (8)–(11)); discrete Dirichlet invariance (Eq. (12)) and homogeneous Neumann ghost-point reflection (Eq. (13)); assembled vectors $P, \Phi, UR, LD, G^n, LDQ, Q^n$ (Eqs. (16)–(29)); exact $4k$ and $2k$ Crank–Nicolson scaling equivalences; and Section 4 benchmark constants with counterexamples to three printed sign/ratio/superscript typos |
| `Papers/arxiv_2409_19502/CombustionMNCP.lean` | Closed-form nodal and vector resolution of $Q^n(\theta^{n+1}, \eta^{n+1}) = 0$, monotone $[0, 1]$ fuel-conversion invariance, exact bijection between each $2M$-variable combustion MNCP step and the reduced $M$-variable pure NCP (Eqs. (30)–(32)), unconditional single-step solvability for all $k, h > 0$, strict ignition positivity from cold unburned reservoir data, multi-step trajectories for Algorithm 3.1, and benchmark / spatial-refinement verification |
| `Papers/arxiv_2409_19502.lean` | Umbrella module re-exporting all four submodules in `namespace Papers.arxiv_2409_19502` |

---

## Coverage & Key Results

| Paper item (`articlecomplehiper.tex`) | Lean declarations (`namespace Papers.arxiv_2409_19502`) | Status |
| :--- | :--- | :--- |
| Section 2, Eqs. (1)–(4) & Table 1: dimensional 1D heat balance, immobile fuel molar balance, ideal gas law $\rho = P / (T R)$, Arrhenius reaction rate $W_r = k_p \rho_f \exp(-E_r / (R T))$, and typical reservoir constants | `idealGasDensity`, `arrheniusRate`, `IsDimensionalCombustionSolOn`, `isDimensionalCombustionSolOn_reservoir_equilibrium`, `isDimensionalCombustionSolOn_benchmark_params`, `isDimensionalCombustionSolOn_table1_iff_dimensionless` | Formalized & proved |
| Section 2, Eqs. (5)–(6): dimensionless system for $(\theta, \eta)$ with $\rho(\theta) = \theta_0 / (\theta + \theta_0)$, convective flux $F(\theta) = u \rho(\theta) \theta$, and $\Phi(\theta, \eta) = \beta (1 - \eta) \exp(-E / (\theta + \theta_0))$ | `dimlessGasDensity`, `unitConvectiveFlux`, `convectiveFlux`, `arrheniusFactor`, `dimlessReactionRate`, `strictMonoOn_unitConvectiveFlux`, `abs_convectiveFlux_sub_le`, `thermalPDEResidual`, `fuelPDEResidual`, `IsDimensionlessCombustionSolOn`, `isDimensionlessCombustionSolOn_parabolic_burned` | Formalized & proved |
| Section 2, Eq. (7) & initial/injection conditions: dimensionless constants, reservoir initial state $(\theta, \eta) = (0, 0)$, left-Dirichlet injection $(\theta, \eta) = (0, 1)$, and chain-rule equivalence | `dimlessActivationEnergy`, `dimlessReservoirTemp`, `dimlessWaveVelocity`, `arrhenius_exponent_rescale`, `idealGasDensity_ratio_eq_dimlessGasDensity`, `arrheniusRate_rescale`, `convectiveEnthalpy_rescale`, `IsReservoirInitialCond`, `IsDirichletLeftCond`, `isDimensionalCombustionSolOn_iff_dimensionless`, `isDimensionalCombustionSolOn_table1_iff_dimensionless` | Formalized & proved |
| Section 3, Eqs. (8)–(11): Crank–Nicolson forward-time, spatial second-derivative, central convective-flux, and midpoint reaction difference operators | `cnTimeDiff`, `cnSecondSpaceDiff`, `cnCentralFluxDiff`, `cnReactionAvg` | Formalized & proved |
| Section 3, Eqs. (12)–(13): discrete left-Dirichlet stationarity and right-Neumann ghost-node reflection $\theta_{M+1}^n = \theta_{M-1}^n \Rightarrow F_{M+1}^n = F_{M-1}^n$ | `IsNeumannRightCond`, `IsNeumannRightCond.partialX_convectiveFlux_eq_zero`, `dirichlet_step_eq`, `IsDirichletLeftCond.step_eq`, `neumann_ghost_eq_iff`, `neumann_flux_ghost_eq`, `neumann_flux_ghost_eq_of_centralDiff_eq_zero`, `extendGridVec`, `extendGridVec_ghost_eq_penultimate`, `extendGridVec_neumann_centralDiff_eq_zero` | Formalized & proved |
| Section 3, Eqs. (14)–(15): continuous complementarity PDE formulation and active-zone PDE recovery where $\theta > 0$ | `IsContinuousComplementaritySolOn`, `IsDimensionlessCombustionSolOn.isContinuousComplementaritySolOn`, `IsContinuousComplementaritySolOn.pde_eq_zero_of_pos`, `IsContinuousComplementaritySolOn.isDimensionlessCombustionSolOn_activeZone` | Formalized & proved |
| Section 3, Eqs. (16)–(23): tridiagonal diffusion matrices $A, B$, boundary/interior thermal inequalities, assembled operator $G^n$, M-matrix / Varah inverse theory, and exact $4k$ Crank–Nicolson equivalence | `diffusionMatrixA`, `diffusionMatrixB`, `diffusionMatrixA_add_diffusionMatrixB`, `four_le_rowDomMargin_diffusionMatrixA`, `isStrictlyRowDiagDominant_diffusionMatrixA`, `norm_inv_diffusionMatrixA_mulVec_le`, `nonneg_of_diffusionMatrixA_mulVec_nonneg`, `isPMatrix_diffusionMatrixA`, `isNonsingularMMatrix_diffusionMatrixA`, `fluxDiffVec`, `reactionVec`, `boundaryVecUR`, `thermalRhsLD`, `discreteThermalMapG`, `nonneg_discreteThermalMapG_of_val_eq_zero_iff`, `nonneg_discreteThermalMapG_of_interior_iff`, `nonneg_discreteThermalMapG_of_val_add_one_eq_iff`, `discreteThermalMapG_eq_four_mul_k_cn`, `nonneg_discreteThermalMapG_convectiveFlux_iff_cn` | Formalized & proved |
| Section 3, Eqs. (24)–(29): diagonal matrix $\mathrm{Diag}(2)$, fuel right-hand side $LDQ$, operator $Q^n$, and exact $2k$ Crank–Nicolson equivalence | `diagTwoMatrix`, `isUnit_diagTwoMatrix`, `inv_diagTwoMatrix`, `fuelRhsLDQ`, `discreteFuelMapQ`, `discreteFuelMapQ_apply_eq_zero_iff`, `discreteFuelMapQ_eq_two_mul_k_cn`, `discreteFuelMapQ_eq_zero_iff_cn` | Formalized & proved |
| Section 3, Eqs. (30)–(32) & Algorithm 3.1: discrete MNCP step, closed-form fuel resolution, MNCP $\leftrightarrow$ reduced pure-NCP equivalence, unconditional step and multi-step trajectory existence, $[0, 1]$ fuel monotonicity, and strict reservoir ignition | `IsMNCPSolution`, `isMNCPSolution_iff_reduced_isNCPSolution`, `exists_isMNCPSolution_diffusionMatrixA_add`, `resolvedFuelCoord`, `resolvedFuelVec`, `discreteFuelMapQ_eq_zero_iff_resolvedFuelVec`, `resolvedFuelCoord_mem_Icc`, `IsCombustionMNCPStep`, `reducedThermalNCPMap`, `isCombustionMNCPStep_iff_reduced_ncp`, `exists_isCombustionMNCPStep_cn`, `reservoir_ignition_pos_of_isCombustionMNCPStep`, `IsCombustionMNCPTrajectory`, `IsCombustionMNCPTrajectory.eta_mem_Icc_and_monotone`, `exists_isCombustionMNCPTrajectory` | Formalized & proved |
| Section 4 benchmark simulation constants ($[0, 0.05]$, $N = 10^5$, $k = 10^{-5}$, $M = 50, 100, 200, 400$, $P_{e_T} = 1406$, $\beta = 7.44 \times 10^{10}$, $E = 93.8$, $\theta_0 = 3.67$, $u = 3.76$) and structural coincidence of MNCP and reduced NCP step solutions | `benchmarkM`, `benchmarkHorizonN`, `benchmarkDt`, `benchmarkDx`, `benchmarkPeT`, `benchmarkBeta`, `benchmarkE`, `benchmarkTheta0`, `benchmarkU`, `benchmarkDt_mul_arrheniusFactor_zero_lt_two`, `exists_refined_mesh_combustion_trajectory`, `exists_benchmark_combustion_trajectory` | Formalized & proved |

**Outside formalization scope**:
- The internal feasible-direction subproblem iteration of the FDA-MNCP solver referenced externally to citations `[6, 11]` (whose inner subproblem equations are not defined in `articlecomplehiper.tex`).
- Empirical floating-point Matlab plots, CPU wall-clock runtime tables, and empirical relative mesh-refinement tables reported in Sections 4 and 5.

---

## Formalization Notes

### 1. Modeling, Indexing, and Domain-Guard Conventions

- **Explicit nonvanishing and positivity guards**: Every real quotient in the continuous and
  discrete models carries explicit hypotheses ruling out degenerate denominators: $R \ne 0$ and
  $T(x, t) > 0$ in `IsDimensionalCombustionSolOn`; $P_{e_T} \ne 0$ and $\theta(x, t) + \theta_0 > 0$
  in `IsDimensionlessCombustionSolOn` and `IsContinuousComplementaritySolOn`; $h \ne 0$ and $k > 0$
  in the Crank–Nicolson scaling equivalences; and the proved uniform bound
  $2 \le 2 + k \beta \exp(-E / (\theta + \theta_0))$ (`two_le_two_add_mul_arrheniusFactor`) in
  `resolvedFuelCoord`.
- **Nondimensionalization parameterization**: Under the affine rescaling
  $T = T_{\mathrm{res}} + \Delta T^\star \theta(x / x^\star, t / t^\star)$ and
  $\rho_f = \rho_f^\star (1 - \eta(x / x^\star, t / t^\star))$ with adiabatic temperature-rise
  balance $Q_r \rho_f^\star = C_m \Delta T^\star$ ($4 \times 10^5 \cdot 372 = 2 \times 10^6 \cdot
  74.4$ for Table 1 and Section 4) and $\mu_f = 1$, the exact chain-rule nondimensionalization of
  Eqs. (1)–(4) into Eqs. (5)–(6) is proved as a bidirectional equivalence in
  `Papers.arxiv_2409_19502.isDimensionalCombustionSolOn_iff_dimensionless` and instantiated on all
  eleven Table 1 constants in
  `Papers.arxiv_2409_19502.isDimensionalCombustionSolOn_table1_iff_dimensionless` (see Section 2.1
  below for the discrepancy against the printed formulas in Eq. (7)). All dimensionless PDE and
  discrete Crank–Nicolson theorems treat $(u, P_{e_T}, \beta, E, \theta_0)$ as independent real
  parameters and therefore apply directly to the Section 4 benchmark tuple
  $(3.76, 1406, 7.44 \times 10^{10}, 93.8, 3.67)$.
- **Unknown spatial grid indexing and shorthand symbols**: Unknown mesh nodes $m = 1, \dots, M$ are
  indexed by `i : Fin M` via $m = i.1 + 1$, while `extendGridVec` embeds the known left-Dirichlet
  node $m = 0$ and the reflected right-Neumann ghost node $m = M + 1$ ($\tilde{\theta}_{M+1} =
  \tilde{\theta}_{M-1}$, also resolving the prose slip `for n=M` on line 294 to the right-boundary
  spatial index $m = M$). Section 3 writes $H$ for the inverse Péclet diffusivity $1 / P_{e_T}$ and
  uses both $\Phi$ and $\varphi$ for the nodal Arrhenius reaction vector `reactionVec`.

### 2. Source Typographical Discrepancies, Counterexamples, and Repaired Statements

1. **Printed dimensionless parameter formulas in Eq. (7)**:
   - **Discrepancy**: Eq. (7) in `articlecomplehiper.tex` prints the dimensionless constants as
     $P_{E_T} = x^\star / (\lambda \Delta T^\star)$, $\beta = \rho_f^\star k_p Q_r$, and
     $u = u_{\mathrm{inj}} t^\star / x^\star$ (together with $E = E_r / (R \Delta T^\star)$ and
     $\theta_0 = T_{\mathrm{res}} / \Delta T^\star$). Applying the chain rule to the dimensional
     system Eqs. (1)–(4) under $T = T_{\mathrm{res}} + \Delta T^\star \theta(x / x^\star,
     t / t^\star)$, $\rho_f = \rho_f^\star (1 - \eta(x / x^\star, t / t^\star))$, adiabatic balance
     $Q_r \rho_f^\star = C_m \Delta T^\star$, and $\mu_f = 1$ shows that these three printed
     expressions are erroneous (in particular, $P_{E_T}$ and $\beta$ are not dimensionless as
     printed, and $u$ omits the heat-capacity and gas-density factor $C_g \rho_{\mathrm{res}} /
     C_m$).
   - **Repaired theorems**: `Papers.arxiv_2409_19502.isDimensionalCombustionSolOn_iff_dimensionless`
     and `Papers.arxiv_2409_19502.isDimensionalCombustionSolOn_table1_iff_dimensionless` repair
     Eq. (7) to the exact chain-rule parameters $P_{e_T} = C_m (x^\star)^2 / (\lambda t^\star)$,
     $\beta = k_p t^\star$, and $u_{\mathrm{dim}} = (C_g \rho_{\mathrm{res}} / C_m)
     (u_{\mathrm{inj}} t^\star / x^\star)$ (retaining the unchanged $E = E_r / (R \Delta T^\star)$
     and $\theta_0 = T_{\mathrm{res}} / \Delta T^\star$) and prove bidirectional equivalence between
     the dimensional system Eqs. (1)–(4) and the dimensionless system Eqs. (5)–(6).

2. **Convective flux sign on the right-hand side of the interior thermal inequality (Eq. (16))**:
   - **Discrepancy**: Substituting the Crank–Nicolson approximations Eqs. (8)–(11) into Eq. (14),
     multiplying by $4 k > 0$, and moving the time-level-$n$ convective term
     $+\frac{k}{h} (F_{m+1}^n - F_{m-1}^n)$ to the right-hand side yields
     $-\lambda [F_{m+1}^n - F_{m-1}^n]$ (with $\lambda = k / h$). The intermediate scalar display
     Eq. (16) (lines 284–287) prints $+\lambda [F_{m+1}^n - F_{m-1}^n]$ on its right-hand side,
     whereas the left-boundary specialization Eq. (17) (line 292) and the assembled vector
     $LD = B \theta^n - \lambda P(\theta^n, \eta^n) + 2 k \Phi(\theta^n, \eta^n) + UR$ in Eq. (19)
     (line 302) carry the consistent $-\lambda$ sign.
   - **Counterexample and repaired theorems**: Witnessed on the exact Section 4 benchmark carrier
     ($M = 50$, $h = 10^{-3}$, $k = 10^{-5}$, $\theta^n, \theta^{n+1} \ge 0$,
     $\eta^n, \eta^{n+1} \in [0, 1]^M$) by
     `Papers.arxiv_2409_19502.printed_interior_thermal_ineq_counterexample`, and repaired in
     `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_of_interior_iff`,
     `Papers.arxiv_2409_19502.discreteThermalMapG_eq_four_mul_k_cn`, and
     `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_convectiveFlux_iff_cn`.

3. **Inline convective step ratio $\lambda = h / h$ below Eq. (16)**:
   - **Discrepancy**: Line 288 writes `where \lambda=\frac{h}{h} and \mu=\frac{k}{h^^2}`.
     Multiplying the central convective difference $\frac{F_{m+1}^{n+1} - F_{m-1}^{n+1}}{4 h} +
     \frac{F_{m+1}^n - F_{m-1}^n}{4 h}$ (line 251) by $4 k$ produces the Courant-type ratio
     $\lambda = k / h$, which differs from $h / h = 1$ whenever $k \ne h$ (including the Section 4
     benchmark $k = 10^{-5}$, $h = 10^{-3}$).
   - **Counterexample and repaired theorems**: Witnessed on the Section 4 benchmark parameters by
     `Papers.arxiv_2409_19502.printed_courant_one_counterexample`, and repaired with
     $\lambda = k / h$ and $\mu = k / h^2$ in
     `Papers.arxiv_2409_19502.discreteThermalMapG_eq_four_mul_k_cn` and
     `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_convectiveFlux_iff_cn`.

4. **Time-level superscript in Step 2 of Algorithm 3.1**:
   - **Discrepancy**: Equations Eq. (19) (lines 300–302) and Eq. (27) (lines 402–404) define the
     known time-level-$n$ right-hand side vectors $LD(\theta^n, \eta^n)$ and
     $LDQ(\theta^n, \eta^n)$. When Step 2 of Algorithm 3.1 restates those equations on lines
     467–468, the second argument is printed with superscript $n + 1$ ($LD(\theta^n, \eta^{n+1})$
     and $LDQ(\theta^n, \eta^{n+1})$), which disagrees with the known time-level-$n$ vectors
     whenever $\eta^{n+1} \ne \eta^n$ and $\beta \ne 0$.
   - **Counterexample and repaired declarations**: Witnessed on the Section 4 benchmark parameters
     by `Papers.arxiv_2409_19502.printed_step2_superscript_counterexample`, and formalized with
     the consistent time-level-$n$ vectors `thermalRhsLD ... θ_curr η_curr` and
     `fuelRhsLDQ ... θ_curr η_curr` in `Papers.arxiv_2409_19502.IsCombustionMNCPStep`,
     `Papers.arxiv_2409_19502.IsCombustionMNCPTrajectory`,
     `Papers.arxiv_2409_19502.exists_isCombustionMNCPStep_cn`, and
     `Papers.arxiv_2409_19502.exists_isCombustionMNCPTrajectory`.

---

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build +Papers.arxiv_2409_19502
lake exe module-system --require-oleans Papers.arxiv_2409_19502
lake exe axioms --module Papers.arxiv_2409_19502
```
