# Multiscale Modeling Framework using Element-based Galerkin Methods (`arXiv:2407.05927v1`)

Lean 4 formalization of the mathematical formulations, multiscale coupling operators, continuous
Galerkin spectral-element discretizations, nonconforming vertical grid projections, and parallel
complexity analysis of `arXiv:2407.05927v1`.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing `arXiv:2407.05927v1`
(*"Multiscale Modeling Framework using Element-based Galerkin Methods for Moist Atmospheric
Limited-Area Simulations"* by Soonpil Kang, James F. Kelly, Anthony P. Austin, and Francis X.
Giraldo): one mathematical remark on staggered feedback vanishing in Section 3.2, and one literal
equality with 3-decimal-rounded coefficients in Section 5.3. All formal statements, exact repairs,
and counterexample witnesses are verified under standard Lean axioms.

---

### 1. Vanishing of the Staggered SSP Feedback Term (`sections/MMF.tex`, Section 3.2, line 56)

- **Source location (`arXiv:2407.05927v1`)**: `sections/MMF.tex`,
  Section 3.2 (*Temporal discretization*), lines 52–56, referencing `\eqref{eq:coupling_condition}`,
  `\eqref{eq:forcing}`, and `\eqref{eq:feedback}`.
- **Source statement**: After defining the discrete forcing and feedback tendencies
  $$\mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n) = \frac{\langle \mathbf{q}^n \rangle - \mathbf{Q}^n}{\Delta T}, \qquad \mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) = \frac{\mathbf{Q}^{n+1} - \langle \mathbf{q}^n \rangle}{\Delta T},$$
  line 56 states:
  > *"Both \eqref{eq:forcing} and \eqref{eq:feedback} will vanish if the coupling condition in
  > Eq.\ \eqref{eq:coupling_condition} is exactly satisfied at each time step."*
- **Mathematical note**: Suppose $\Delta T > 0$ and the column coupling condition
  $\mathbf{Q}^k = \langle \mathbf{q}^k \rangle$ (`\eqref{eq:coupling_condition}`) holds at every
  time step $k$ (in particular at both $k = n$ and $k = n + 1$):
  1. Because `\eqref{eq:forcing}` compares $\langle \mathbf{q}^n \rangle$ and $\mathbf{Q}^n$ at the
     **same** time level $n$, $\mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n) = 0$ holds unconditionally
     whenever $\mathbf{Q}^n = \langle \mathbf{q}^n \rangle$.
  2. By contrast, in the staggered superparameterization update,
     `\eqref{eq:feedback}` compares $\mathbf{Q}^{n+1}$ at time level $n + 1$ against
     $\langle \mathbf{q}^n \rangle$ at time level $n$. Substituting the coupled LSP update
     $\mathbf{Q}^{n+1} = \mathbf{Q}^n + \Delta T [\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1}) + \mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n)]$
     gives Grabowski's large-scale tendency identity
     $$\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) = \frac{\mathbf{Q}^{n+1} - \langle \mathbf{q}^n \rangle}{\Delta T} = \mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1}).$$
     Consequently, when $\mathbf{Q}^n = \langle \mathbf{q}^n \rangle$ and
     $\mathbf{Q}^{n+1} = \langle \mathbf{q}^{n+1} \rangle$, the staggered feedback
     $\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1})$ vanishes **if and only if**
     $\mathbf{Q}^{n+1} = \mathbf{Q}^n$ (i.e., when the net LSP tendency
     $\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})$ vanishes across step $n \to n + 1$),
     whereas the same-time relaxation $(\mathbf{Q}^{n+1} - \langle \mathbf{q}^{n+1} \rangle) / \Delta T$
     vanishes unconditionally.
- **Lean formalization and counterexample (`Papers/arxiv_2407_05927/MultiscaleCoupling.lean`)**:
  - `Papers.arxiv_2407_05927.mmfForcing_eq_zero_iff`: proves
    $\mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n) = 0 \iff \mathbf{Q}^n = \langle \mathbf{q}^n \rangle$
    for $\Delta T \neq 0$.
  - `Papers.arxiv_2407_05927.mmfFeedback_eq_imexTendencyOp`: proves
    $\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) = \mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})$
    for $\Delta T \neq 0$ under the coupled LSP step.
  - `Papers.arxiv_2407_05927.mmfFeedback_eq_zero_iff_of_coupled`: proves that under exact coupling
    at steps $n$ and $n + 1$, $\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) = 0 \iff \mathbf{Q}^{n+1} = \mathbf{Q}^n$,
    while same-time relaxation $(\mathbf{Q}^{n+1} - \langle \mathbf{q}^{n+1} \rangle)/\Delta T = 0$
    holds unconditionally.
  - `Papers.arxiv_2407_05927.exists_coupled_moistPDE_trajectory_feedback_ne_zero` (with smooth
    continuum companions `isMoistEvolution_advectedThermalLSP` and
    `isContinuousMMFEvolution_advectedThermal`): constructs a smooth moist Navier–Stokes horizontal
    advection wave on the 2D squall-line domain `squallDomain` with `standardMoistParameters`
    ($g = 9.81$, $\varepsilon = 0.608$, $\nu = 200$), hydrostatic `isothermalReferenceAtmosphere`,
    periodic SSP width $L_x = 8000\,\mathrm{m}$, LSP time step $\Delta T = 2\,\mathrm{s}$, and
    $M = 10$ SSP sub-steps ($\Delta t = 0.2\,\mathrm{s}$) such that exact coupling
    $\mathbf{Q}^n = \langle \mathbf{q}^n \rangle$ and both coupled evolution updates hold at every
    time step $n \in \mathbb{N}$, $\mathbf{F}^n = 0$ at every step, and $\mathbf{f}^n \neq 0$ at
    every step.

---

### 2. Literal Equality with Three-Decimal-Rounded Coefficients in Arithmetic Intensity (`sections/Complexity.tex`, Eq. `\eqref{eq:I}`, lines 86–92)

- **Source location (`arXiv:2407.05927v1`)**: `sections/Complexity.tex`,
  Section 5.3 (*Arithmetic intensity*), lines 86–92.
- **Source statement**: Under the isotropic partitioning and refinement assumptions
  $N_{rx} = N_{ry}$, $L_x = L_y = L$, $\Delta x = \Delta y$, $R_x = R_t = R$, and $R_z = 1$,
  `\eqref{eq:I}` writes literal `=` between the exact ratios $F^S / B^S$ (resp. $F^M / B^M$) from
  `\eqref{eq:F:final}` and `\eqref{eq:B:final}` and the 3-decimal-rounded polynomial factor
  $0.520 N_p + 2.956$:
  $$I^S = \frac{F^S}{B^S} = \frac{1}{2 (N_{rx} N \Delta x / L)} N_p (0.520 N_p + 2.956), \qquad I^M = \frac{F^M}{B^M} = \frac{1/R + R N_p}{(1/R + 1)(N_{rx} N \Delta x / L)} N_p (0.520 N_p + 2.956).$$
- **Mathematical note**: Substituting the exact FLOP expression `\eqref{eq:F:final}` (with kernel
  factor $816 N_p + 4635$) and exact MPI byte expression `\eqref{eq:B:final}` (with denominator
  factor $2 \times 784 = 1568$) yields the exact rational polynomial factor
  $$\frac{816}{1568} N_p + \frac{4635}{1568} = \frac{51}{98} N_p + \frac{4635}{1568} \approx 0.52040816\,N_p + 2.95599490,$$
  whose coefficients differ from the 3-decimal display constants $0.520$ and $2.956$ by
  $|(816 / 1568) - 0.520| = 1 / 2450$ and $|(4635 / 1568) - 2.956| = 1 / 196000$. Thus literal
  equality with $0.520 N_p + 2.956$ does not hold identically, although the relative rounding
  difference is strictly below $10^{-3}$ for all $N_p \ge 0$ and cancels out completely in the
  ratio $I^M / I^S = 2 (1 + R^2 N_p) / (1 + R)$.
- **Lean formalization and benchmark witnesses (`Papers/arxiv_2407_05927/Complexity.lean`)**:
  - `Papers.arxiv_2407_05927.standardArithmeticIntensity_isotropic_eq` and
    `Papers.arxiv_2407_05927.mmfArithmeticIntensity_isotropic_eq`: prove the exact rational
    identities for $F^S / B^S$ and $F^M / B^M$ with coefficients $816 / 1568 = 51 / 98$ and
    $4635 / 1568$.
  - `Papers.arxiv_2407_05927.abs_leadCoeff_sub_display` and
    `Papers.arxiv_2407_05927.abs_constCoeff_sub_display`: prove the exact coefficient rounding
    differences $|(816 / 1568) - 0.520| = 1 / 2450$ and $|(4635 / 1568) - 2.956| = 1 / 196000$.
  - `Papers.arxiv_2407_05927.supercell_isotropic_standardIntensity_ne_display` and
    `Papers.arxiv_2407_05927.supercell_isotropic_mmfIntensity_R4_ne_display`: concrete non-equality
    witnesses on the isotropic 3D supercell benchmark ($N = 4$, $N_p = 5$, $L = 150000$,
    $L_z = 24000$, $\Delta x = \Delta z = 500$, $T = 9600$, $\Delta t = 0.5$, $N_{rx} = 6$,
    $R = 4$), proving $F^S / B^S = 155625 / 896 \neq 1389 / 8$ and
    $F^M / B^M = 2521125 / 448 \neq 112509 / 20$.
  - `Papers.arxiv_2407_05927.standardIntensityDisplay_rel_error_lt` and
    `Papers.arxiv_2407_05927.mmfIntensityDisplay_rel_error_lt`: prove that the 3-decimal display
    expressions `standardIntensityDisplay` and `mmfIntensityDisplay` approximate $F^S / B^S$ and
    $F^M / B^M$ within `< 1 / 1000` ($< 10^{-3}$) relative error.
  - `Papers.arxiv_2407_05927.standardArithmeticIntensity_lt_mmfArithmeticIntensity` and
    `Papers.arxiv_2407_05927.standardIntensityDisplay_lt_mmfIntensityDisplay`: prove the headline
    inequality $I^S < I^M$ for both the exact rational quantities and the 3-decimal display
    formulas whenever $R \ge 1$ and $N_p \ge 1$.

## Source & Attribution

- **Title**: *Multiscale Modeling Framework using Element-based Galerkin Methods for Moist Atmospheric Limited-Area Simulations*
- **Author(s)**: Soonpil Kang, James F. Kelly, Anthony P. Austin, Francis X. Giraldo
- **Copyright**: Copyright © 2024 Soonpil Kang, James F. Kelly, Anthony P. Austin, Francis X. Giraldo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05927 (`arXiv:2407.05927v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2407.05927v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all compiled mathematical definitions, governing PDEs, thermodynamic and sponge-layer relations, multiscale horizontal-averaging and selective-coupling operators, linear IMEX and multistage additive Runge–Kutta (`IMEXButcherTableau`) time-stepping identities, continuous Galerkin spectral-element weak forms and mass/assembly matrices, nonconforming vertical least-squares projection operators, parallel FLOP/communication/arithmetic-intensity formulas and inequalities, and benchmark initial-condition, symmetry, and kinetic-energy formulations across Sections 2–6 of `arXiv:2407.05927v1`.
- **Empirical simulation plots**: Multi-hour numerical simulation contour plots and empirical storm comparisons in Sections 6.1–6.2 (`2D Squall line` and `3D Supercell`) report numerical experiments rather than mathematical theorems; their domain geometries, elliptical cosine-squared thermal perturbations, random SSP perturbation bounds, midplane reflection symmetry, domain-averaged kinetic-energy functional, and parallel MPI rank/complexity parameters are formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_05927/GoverningEquations.lean` | Spatial differential calculus on `EuclideanSpace ℝ (Fin d)` via canonical `gradient` and `Laplacian.laplacian` (`spatialDiv`, `convectiveScalar`, `convectiveVec`, `gradient_verticalLift`, `laplacian_const_add_mul_coord`), moist equation of state and hydrostatic reference atmospheres (`IsHydrostaticBalance`, `isothermalReferenceAtmosphere`), classical spatial regularity (`IsSpatiallyRegularMoistField`) and compressible nonhydrostatic moist Navier–Stokes evolution (`moistTendencyOp`, `IsMoistEvolution`), implicit Rayleigh upper sponge layer (`rayleighSpongeCoeff`, `spongeMoistTendencyOp`, kinetic-energy dissipation, and mass conservation), and 2D squall-line / 3D supercell benchmark initial states, midplane reflection invariance, and set-averaged kinetic energy (`avgKineticEnergy`). |
| `Papers/arxiv_2407_05927/MultiscaleCoupling.lean` | Periodic horizontal interval averaging (`horizAvg`, `horizAvg_eq_integral`, `horizAvgState`, translation invariance, vanishing average of periodic derivatives), selective prognostic coupling (`horizVelProj`, `coupledStateProj` leaving `ρ'` and vertical velocity uncoupled), spatially regular continuous (`IsContinuousMMFEvolution`, `isContinuousMMFEvolution_advectedThermal`) and DSS-assembled semi-discrete (`semiDiscreteTendency_dssAssemble_coupled`) coupled MMF equations, linear IMEX (`imexTendencyOp`) and multistage `IMEXButcherTableau` (`ars111Tableau`, `ars222Tableau`, `imexTableau_mmfFeedback_eq`, `ars222Tableau_mmfFeedback_eq`) coupling updates, staggered sub-step loop (`IsSSPSubstepChain`), Grabowski's large-scale tendency identity (`mmfFeedback_eq_imexTendencyOp`), horizontal-average coupling conservation (`horizAvgState_sspStep_eq`, `isColumnCoupled_next_iff`), nonconforming vertical MMF round-trip coupling (`nonconforming_mmf_roundtrip_coupling`), and the coupling-vanishing analysis and moist Navier–Stokes counterexample (`mmfFeedback_eq_zero_iff_of_coupled`, `isMoistEvolution_advectedThermalLSP`, `exists_coupled_moistPDE_trajectory_feedback_ne_zero`). |
| `Papers/arxiv_2407_05927/SpectralElement.lean` | Legendre–Gauss–Lobatto (LGL) nodes (`Quadrature.gaussLobattoNodes`), positive weights (`Quadrature.gaussLobattoWeights`, `sum_gaussLobattoWeights_eq_two`), degree `2N - 1` quadrature exactness, and Lagrange bases (`lglLagrangePoly`, `integral_lglLagrangePoly_eq_weight`); continuous Galerkin Sobolev subspace `cgSpectralSubmodule` inside `TauCeti.W1p`; discrete weak variational formulation (`IsDiscreteWeakForm`, `isDiscreteWeakForm_iff_dssGlobalMass_mulVec`, `isDiscreteWeakForm_iff_semiDiscreteTendency`); co-located diagonal element mass matrices (`elemCoLocatedMass_eq_diagonal`) and direct stiffness summation (`dssGlobalMass`, symmetry, positive definiteness, invertibility, and `O(1)` diagonal inversion); affine sub-element coordinate maps (`subElemMap`) and nonconforming vertical `S → L` / `L → S` projection matrices (`projS2L`, `projL2S`) with discrete-`L^2` adjointness, Ritz and continuous-`L^2` least-squares optimality (`projS2L_ritz_leastSquares_optimality`, `projS2L_continuousL2_leastSquares_optimality`, `projL2S_discreteL2_leastSquares_optimality`), mass conservation, and degree `N - 1` round-trip polynomial reproduction. |
| `Papers/arxiv_2407_05927/Complexity.lean` | Parallel SSP column simulator and MPI rank counts (`sspSimulatorCount`, `mpiRankCount`), `Θ(N_p^4)` per-element kernel scaling (`elemKernelFlops`, `isTheta_elemKernelFlops`), standard vs. MMF FLOP counts (`standardFlops`, `mmfFlops`, `F^M / F^S = 1 / (R_t R_x R_z) + N_p`, `F^S < F^M`), lateral halo MPI byte counts (`standardBytes`, `mmfBytes`, `B^M ≤ B^S` and `B^M < B^S`), exact rational (`standardArithmeticIntensity_isotropic_eq`, `mmfArithmeticIntensity_isotropic_eq`) and 3-decimal (`standardIntensityDisplay`, `mmfIntensityDisplay`) isotropic arithmetic intensities (`I^M / I^S = 2(1 + R^2 N_p)/(1 + R)`, `I^S < I^M`), `< 10^{-3}` relative rounding bounds (`standardIntensityDisplay_rel_error_lt`, `mmfIntensityDisplay_rel_error_lt`), and concrete 216-rank 3D supercell evaluations (`supercell_isotropic_standardIntensity_ne_display`, `supercell_isotropic_mmfIntensity_R4_ne_display`). |
| `Papers/arxiv_2407_05927.lean` | Umbrella module re-exporting all four formalization modules. |

## Formalization Notes & Notes

See `## Formalization Notes` for details on:
1. Section 3.2 (`sections/MMF.tex`, line 56 of `arXiv:2407.05927v1`), where staggered feedback
   `\eqref{eq:feedback}` equals the large-scale IMEX tendency
   $\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})$ under exact step-by-step coupling and
   therefore vanishes if and only if $\mathbf{Q}^{n+1} = \mathbf{Q}^n$.
2. Section 5.3 (`sections/Complexity.tex`, `\eqref{eq:I}`, lines 86–92 of `arXiv:2407.05927v1`),
   where `\eqref{eq:I}` writes literal `=` between $F^S / B^S$ (resp. $F^M / B^M$) and the
   3-decimal-rounded polynomial factor $0.520 N_p + 2.956$ rather than the exact rational factor
   $(816 / 1568) N_p + 4635 / 1568 = (51 / 98) N_p + 4635 / 1568$.
