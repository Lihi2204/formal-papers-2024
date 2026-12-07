# A Numerical Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, semi-implicit vertical double-sweep and five-diagonal free-surface coupling algorithm, structural matrix properties, and analytical hydrodynamics validation benchmarks of **Ali Shahabi** and **Reza Ghiassi** (`arXiv:2408.00990v1`).

## Formalization Notes

The notes below record sign and typographical discrepancies identified while formalizing **Ali Shahabi** and **Reza Ghiassi**, *"A Numerical Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean Models"*, `arXiv:2408.00990v1` (`https://arxiv.org/abs/2408.00990`, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Each entry cites the compiled location in `source.tex`, explains the discrepancy under the paper's standing physical assumptions, points to a compiling Lean counterexample witness on positive physical parameters, and points to the repaired formalized statement.

---

### 1. Superdiagonal Sign of $c_k$ in Eq. (18) and Bottom $y$-Stress Sign in Eq. (19)

- **Compiled source location (`arXiv:2408.00990v1`)**: Section 3, Eq. (18) (`source.tex`, line 238) and Eq. (19) (`source.tex`, line 255).
- **Note**:
  1. In the semi-implicit horizontal momentum discretizations Eqs. (10)–(13) (`source.tex`, lines 140, 145, 155, 160), the lower-face vertical eddy-viscosity term on the right-hand side is $-\frac{V_{k+1/2}(u_k^{n+1} - u_{k+1}^{n+1})}{\Delta z_{k+1/2}\,\Delta z_k}$. Multiplying by $\Delta t$ and moving $u^{n+1}$ to the left-hand side $\mathbf{A}^n \mathbf{U}^{n+1} = \mathbf{D}^{n+1}$ gives negative off-diagonal coefficients $a_k = -\frac{\nu_{z_{k-1/2}} \Delta t}{\Delta z_{k-1/2}\,\Delta z_k} \le 0$ and $c_k = -\frac{\nu_{z_{k+1/2}} \Delta t}{\Delta z_{k+1/2}\,\Delta z_k} \le 0$ with diagonal $b_k = 1 - (a_k + c_k) \ge 1$. In Eq. (18) (line 238), $c_k$ is printed without the minus sign as $c_k = +\frac{v_{z_{k+1/2}} \Delta t}{\Delta z_{k+1/2}\,\Delta z_k}$. With that positive sign under strictly positive physical parameters ($\Delta t > 0$, $\Delta z > 0$, $\nu_z > 0$), $\mathbf{A}^n \mathbf{U}^{n+1} = \mathbf{D}^{n+1}$ no longer matches Eqs. (10)–(13), the first forward-sweep denominator $b_1 = 1 - c_1$ in Eq. (22) can vanish (e.g. $\Delta t = 1$, $\Delta z = (1, 1)$, $\Delta z_{3/2} = 1$, $\nu_{z_{3/2}} = 1$), and $\mathbf{A}^n$ can become singular ($\det \mathbf{A}^n = 0$ at $\Delta t = 1$, $\Delta z = (1, 2)$, $\Delta z_{3/2} = 1$, $\nu_{z_{3/2}} = 2$).
  2. In the bottom-layer $v$-momentum discretization Eq. (15) (`source.tex`, line 173), bed shear stress enters with a minus sign ($-\tau_{by} / \Delta z_{n_k}$, matching $-\tau_{bx} / \Delta z_{n_k}$ in Eq. 14 and Eq. 19 line 253), whereas Eq. (19) (line 255) prints $+\frac{\Delta t\,\tau_{by}}{\Delta z_{i,j-1/2,n_k}}$ in $d'_{i,j-1/2,n_k}$.
- **Lean counterexample witnesses**:
  - `Papers.arxiv_2408_00990.colSuperDiagPrinted_disagrees_and_singular_witness` (`Papers/arxiv_2408_00990/VerticalSweep.lean`)
  - `Papers.arxiv_2408_00990.colExplicitRhsYBottomPrinted_disagrees_witness` (`Papers/arxiv_2408_00990/VerticalSweep.lean`)
- **Amended Lean declarations**:
  - `Papers.arxiv_2408_00990.colSuperDiag`, `Papers.arxiv_2408_00990.colExplicitRhs`, `Papers.arxiv_2408_00990.colMomentumDiscretization_iff_mulVec`, `Papers.arxiv_2408_00990.one_le_colSweepPivot`, and `Papers.arxiv_2408_00990.isUnit_colTridiagMatrix` (`Papers/arxiv_2408_00990/VerticalSweep.lean`).

---

### 2. Vertical Difference Sign in Eq. (34) (and Staggered $y$-Flux Symbol in Eq. 32)

- **Compiled source location (`arXiv:2408.00990v1`)**: Section 3, Eq. (32) (`source.tex`, line 459) and Section 3.4, Eq. (34) (`source.tex`, line 492).
- **Note**:
  1. Throughout Section 2 (Eqs. 3–8) the vertical coordinate $z$ points upward from the bed $z = -h$ to the free surface $z = \xi$ (with linearized kinematic surface relation $\partial_t \xi = w$), while throughout Section 3 (lines 151–175) vertical layers are indexed from the top surface layer $k = 1$ downward to the bottom bed layer $k = n_k$. Consequently, upper interface $k - 1/2$ lies above lower interface $k + 1/2$, so the centered vertical derivative $\partial w / \partial z$ across cell $k$ is $(w_{i,j,k-1/2}^{n+1} - w_{i,j,k+1/2}^{n+1}) / \Delta z_{i,j,k}$. Equation (34) (line 492) prints $(w_{i,j,k+1/2}^{n+1} - w_{i,j,k-1/2}^{n+1}) / \Delta z_{i,k}$; summing from the impermeable flat bottom $w_{n_k+1/2}^{n+1} = 0$ upward yields surface vertical velocity $w_{1/2}^{n+1} = -(\zeta_{i,j}^{n+1} - \zeta_{i,j}^n)/\Delta t$ rather than $+(\zeta_{i,j}^{n+1} - \zeta_{i,j}^n)/\Delta t$.
  2. In Eq. (32) (line 459), the $y$-direction depth-integrated flux difference prints $\mathbf{U}_{i,j\pm 1/2}^{n+1}$ in place of the staggered $y$-velocity $\mathbf{V}_{i,j\pm 1/2}^{n+1}$ (Eq. 33 immediately below uses the intended $y$-face vectors $\mathbf{\Omega}_{i,j\pm 1/2}$). In addition, the summary list on lines 480–484 cites shifted equation numbers `(21)–(22), (25), (29), (32), (36)` for Eqs. `(18)–(19), (22), (26)–(26c), (29)–(29b), (33)`.
- **Lean counterexample witness**:
  - `Papers.arxiv_2408_00990.reconstructVertVelPrinted_sign_discrepancy_witness` (`Papers/arxiv_2408_00990/StaggeredCoupling.lean`)
- **Amended Lean declarations**:
  - `Papers.arxiv_2408_00990.IsDiscreteDepthContinuity`, `Papers.arxiv_2408_00990.reconstructVertVel`, `Papers.arxiv_2408_00990.existsUnique_columnVertContinuity`, and `Papers.arxiv_2408_00990.reconstructVertVel_zero_eq_eta_diff_div_dt` (`Papers/arxiv_2408_00990/StaggeredCoupling.lean`).

---

### 3. Standing-Wave $y$-Velocity Mode and Vertical/Dispersion Conventions in Eqs. (35)–(37)

- **Compiled source location (`arXiv:2408.00990v1`)**: Section 4.1, Eqs. (35)–(37) and inline parameter definitions (`source.tex`, lines 504–514).
- **Note**:
  1. In Eq. (36) (`source.tex`, line 508), the $y$-velocity component $v$ in the closed rectangular basin $[0, L_x] \times [0, L_y]$ repeats the $x$-velocity trigonometric mode $k_y \sin(k_x x)\cos(k_y y)$ instead of $k_y \cos(k_x x)\sin(k_y y)$ (and Eq. 35 writes $\omega$ where Eqs. 36–37 write $\sigma$). On the paper's Section 4.1 test parameters ($A = 0.1\,\mathrm{m}$, $L_x = L_y = 500\,\mathrm{m}$, $h = 10\,\mathrm{m}$, $g = 9.81\,\mathrm{m/s^2}$, $k_x = k_y = \pi/500$), this printed $v$ has nonzero normal velocity across the closed wall $y = 0$ and causes $\partial_x u + \partial_y v + \partial_z w \ne 0$ at interior points of the basin.
  2. Equations (36)–(37) write the vertical argument as $h + (-z)$ with a positive prefactor on $w$, reflecting a downward depth coordinate $z \in [0, h]$ rather than Section 2's upward coordinate $z \in [-h, 0]$ (where distance above the bed $z = -h$ is $h + z$ and upward $w$ carries a minus sign so that $\partial_t \xi = w|_{z=0}$). Furthermore, line 514 pairs the finite-depth hyperbolic Airy vertical structure with the shallow-water frequency $\sigma = k \sqrt{g h}$; exact linearized free-surface kinematics $\partial_t \xi = w|_{z=0}$ holds either for the hyperbolic Airy wave under $\sigma = \sqrt{g k \tanh(k h)}$ or for the depth-uniform linearized inviscid hydrostatic (HPE) standing wave under $\sigma = k \sqrt{g h}$.
- **Lean counterexample witness**:
  - `Papers.arxiv_2408_00990.standingWavePrinted_discrepancy_witness` (`Papers/arxiv_2408_00990/ValidationBenchmarks.lean`)
- **Amended Lean declarations**:
  - `Papers.arxiv_2408_00990.standingWaveU`, `Papers.arxiv_2408_00990.standingWaveV`, `Papers.arxiv_2408_00990.standingWaveW`, and `Papers.arxiv_2408_00990.standingWave_airy_benchmark_solution` (`Papers/arxiv_2408_00990/ValidationBenchmarks.lean`)
  - `Papers.arxiv_2408_00990.hpeStandingWaveU`, `Papers.arxiv_2408_00990.hpeStandingWaveV`, `Papers.arxiv_2408_00990.hpeStandingWaveW`, and `Papers.arxiv_2408_00990.hpeStandingWave_benchmark_solution` (`Papers/arxiv_2408_00990/ValidationBenchmarks.lean`).

## Source & Attribution

- **Title**: *A Numerical Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean Models*
- **Author(s)**: Ali Shahabi, Reza Ghiassi
- **Copyright**: Copyright © 2024 Ali Shahabi, Reza Ghiassi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00990 (`arXiv:2408.00990v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_00990`, with zero external custom axioms, megatheorems, or open-conjecture assumptions:

- **Formalized in full**:
  - **Section 2 (Eqs. 1–9)**: Continuous 3D constant-density hydrostatic primitive equations (HPE) with Coriolis acceleration and variable vertical eddy viscosity, kinematic bottom and moving free-surface boundary conditions, the exact moving-boundary Leibniz + Fundamental Theorem of Calculus derivation of the depth-integrated continuity equation (Eq. 6) from 3D incompressibility (Eq. 3) and the kinematic boundary conditions (Eqs. 4–5), dynamic wind and bed shear-stress boundary conditions, and Chezy's quadratic bed-friction law.
  - **Section 3 (Eqs. 10–34, Lemmas 1–2, Steps 1–5)**: Semi-implicit staggered-grid vertical-column momentum discretization and tridiagonal matrix equivalence; Step 1 forward sweep with unconditional pivot lower bound $\delta_k \ge 1$ and contraction $0 \le e_k < 1$ under nonnegative vertical eddy viscosity; Step 2 recursive affine decomposition of the swept right-hand side (**Lemma 1**); Step 3 backward sweep expressing horizontal column velocities affinely in neighbor free-surface elevation differences (**Lemma 2**) together with strict negativity of the barotropic sensitivity vector $\mathbf{\Omega}^{(2)}$; exact substitution into the discretized depth-integrated continuity equation to obtain the coupled five-diagonal free-surface linear system (Eq. 33); proof that the five-diagonal matrix is sparse, symmetric positive definite, and strictly row and column diagonally dominant with Conjugate Gradient finite termination and Chebyshev energy-norm contraction; end-to-end existence, uniqueness, and discrete global volume conservation of the coupled semi-implicit time step; and bottom-to-top vertical velocity reconstruction from discrete 3D continuity (Eq. 34).
  - **Section 4 (Eqs. 35–39 & Section 4.3)**: Both analytical validation benchmarks — the 3D uni-nodal standing wave in a closed rectangular basin (in both finite-depth Airy dispersive and linearized inviscid hydrostatic shallow-water forms) and the steady wind-driven circulatory flow in a closed basin under constant vertical eddy viscosity and linearized bottom friction (existence, 3D PDE/BC embedding, global uniqueness, and circulatory velocity reversal on the paper's physical parameters) — together with an operation-instrumented iterative implementation (`colCouplingIter`, exact scalar count $30 n_k - 11$ for $n_k \ge 1$) formally certified against the mathematical double-sweep recurrences and per-layer bound (`colCouplingOpCount`) to achieve exact $\Theta(n_k)$ per-column arithmetic complexity.
- **Empirical material outside formal scope**: Graphical comparisons of floating-point time-marching outputs in Figures 2–4 and empirical CPU wall-clock measurements in Figure 5 are represented via their exact analytical benchmark counterparts and operation-count asymptotics.

## Section-to-Module Mapping

| Source Section (`arXiv:2408.00990v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2, Governing Equations (Eqs. 1–9) | `Papers/arxiv_2408_00990/GoverningEquations.lean` | `IsXMomentumAt`, `IsYMomentumAt`, `IsContinuity3DAt`, `IsBottomKinematicBCAt`, `IsSurfaceKinematicBCAt`, `IsDepthIntegratedContinuityAt`, `isDepthIntegratedContinuityAt_of_continuity3D`, `IsSurfaceDynamicBCAt`, `IsBottomDynamicBCAt`, `chezyBedShear_dissipation_pos`, `isDepthIntegratedContinuityAt_shearedUnsteady` |
| Section 3, Vertical Column Sweep (Eqs. 10–31, Lemmas 1–2) & Section 4.3 ($O(n_k)$ Bound) | `Papers/arxiv_2408_00990/VerticalSweep.lean` | `colMomentumDiscretization_iff_mulVec`, `one_le_colSweepPivot`, `colTridiagMatrix_mulVec_eq_iff_colUpperBidiagMatrix`, `colSweepF_colRhs_eq_colPsi1_add_colPsi2_mul`, `colTridiagMatrix_mulVec_colRhs_iff_omega`, `dotProduct_dz_colOmega2_neg`, `colCouplingOpCount_isTheta` |
| Section 3 Steps 1–4 & Section 4.3, Instrumented Iterative $O(n_k)$ Complexity | `Papers/arxiv_2408_00990/CouplingComplexity.lean` | `Counted`, `colCoeffsIter`, `colForwardSweepIter`, `colBackwardSweepIter`, `colDepthDotIter`, `colCouplingIter`, `colCouplingIter_val_eq`, `colCouplingIter_solves_colMomentumDiscretization`, `colCouplingIter_ops_eq`, `colCouplingIter_ops_le_colCouplingOpCount`, `colCouplingIter_ops_isTheta`, `colCouplingIter_ops_isLittleO_sq` |
| Section 3, Coupled Five-Diagonal System & 3D Velocity Recovery (Eqs. 32–34, Steps 1–5) | `Papers/arxiv_2408_00990/StaggeredCoupling.lean` | `isDiscreteDepthContinuity_iff_fiveDiagMatrix_mulVec`, `fiveDiagMatrix_apply_eq_zero_of_l1Dist_gt_one`, `isSymm_fiveDiagMatrix`, `isStrictlyRowDiagDominant_fiveDiagMatrix`, `posDef_fiveDiagMatrix`, `cgIterate_fiveDiagMatrix_eq_exact`, `energyNorm_cgIterate_fiveDiagMatrix_le_chebyshev`, `existsUnique_coupledOceanStep`, `sum_etaNext_eq_sum_etaCurr_of_isDiscreteDepthContinuity`, `existsUnique_columnVertContinuity`, `twoByTwoByTwo_viscous_basin_witness` |
| Section 4.1–4.2, Analytical Validation Benchmarks (Eqs. 35–39) | `Papers/arxiv_2408_00990/ValidationBenchmarks.lean` | `standingWave_airy_benchmark_solution`, `hpeStandingWave_benchmark_solution`, `windDrivenClosedBasinVel_solves_bvp`, `windDrivenU3D_solves_governing_equations`, `eq_windDrivenClosedBasinVel_and_slope_of_solves_bvp`, `windDrivenClosedBasinVel_circulatory_reversal`, `windDrivenPaperBenchmark_check` |
