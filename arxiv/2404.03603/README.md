# A Semi-Implicit Second-Order Temporal Scheme for Solving the Pressure Head-Based Form of Richards' and Advection-Dispersion Equations (`arXiv:2404.03603v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical and numerical formulation in Toutlini, Beljadid, and Soulaïmani (`arXiv:2404.03603v3`).

## Formalization Notes

Two typographical discrepancies in compiled Appendix A (`Docts/TError.tex`) of `arXiv:2404.03603v3` are noted and repaired in the formalization (neither alters the $O(\Delta t^2)$ consistency conclusions of the schemes):

1. **Chain-rule inner-derivative factors in Appendix A (`Docts/TError.tex`, lines 120–121)**:
   - **Compiled statement**: When expanding $[A(\varphi(t_{n+\delta}))] = (\delta + \mu)F(\varphi(t_{n+1})) + (1 - \delta - 2\mu)F(\varphi(t_n)) + \mu F(\varphi(t_{n-1}))$ around $t_{n+\delta}$, the $\Delta t^2$ term is printed as
     $$\Delta t^2 \left[\frac{(\delta + \mu)(1-\delta)^2}{2} + \frac{(1 - \delta - 2\mu)\delta^2}{2} + \frac{\mu(1+\delta)^2}{2}\right]\bigl(F'(\varphi(t_{n+\delta})) + F''(\varphi(t_{n+\delta}))\bigr),$$
     omitting the inner-derivative factors $\varphi''(t_{n+\delta})$ multiplying $F'(\varphi(t_{n+\delta}))$ and $(\varphi'(t_{n+\delta}))^2$ multiplying $F''(\varphi(t_{n+\delta}))$ from the second derivative $(F \circ \varphi)'' = F'(\varphi)\varphi'' + F''(\varphi)(\varphi')^2$.
   - **Counterexample**: Taking $\varphi(s) = 0$, $F(u) = u$, $(\delta, \mu) = (1, 1)$, and any $\Delta t \ne 0$ gives $[A(\varphi(t_{n+1}))] = 0$ identically, whereas the printed $\Delta t^2$ formula evaluates to $\Delta t^2 (1 + 0) \ne 0$ (`Papers.arxiv_2404_03603.centeredRHSCombo_const_ne_unweighted_deriv_sum` in `Papers/arxiv_2404_03603/TruncationError.lean`).
   - **Formalized statement**: Formalized in `Papers.arxiv_2404_03603.abs_centeredRHSCombo_sub_taylor2_le` with the exact composite coefficient $\Delta t^2 \frac{2\mu + \delta - \delta^2}{2}\bigl(F'(\varphi(t_{n+\delta}))\varphi''(t_{n+\delta}) + F''(\varphi(t_{n+\delta}))(\varphi'(t_{n+\delta}))^2\bigr)$.

2. **Missing stabilization factor $\nu$ in the $\mathrm{SILF2}$ quadratic remainder (`Docts/TError.tex`, line 141)**:
   - **Compiled statement**: For $[\![R_h(t_n)]\!]_\nu = \nu \Psi_h(t_{n+1}) + (1 - 2\nu)\Psi_h(t_n) + \nu \Psi_h(t_{n-1})$, the Taylor expansion is printed as
     $$[\![R_h(t_n)]\!]_\nu = \Psi_h(t_n) + \Delta t^2 \frac{\partial^2 \Psi_h}{\partial t^2}(t_n) + O(\Delta t^3),$$
     omitting the factor $\nu$ multiplying $\Delta t^2 \frac{\partial^2 \Psi_h}{\partial t^2}(t_n)$ (which coincides with the true expansion only when $\nu = 1$).
   - **Counterexample**: Taking $\Psi_h(s) = s^2$, any $\nu \ne 1$, and any $\Delta t \ne 0$ gives $[\![R_h(t_n)]\!]_\nu = t_n^2 + 2\nu \Delta t^2 \ne t_n^2 + 2\Delta t^2$ (`Papers.arxiv_2404_03603.silf2StabilizedAvg_sq_ne_unscaled` in `Papers/arxiv_2404_03603/TruncationError.lean`).
   - **Formalized statement**: Formalized in `Papers.arxiv_2404_03603.abs_silf2StabilizedAvg_sub_taylor2_le` with the exact $\nu$-scaled quadratic term $\nu \Delta t^2 \frac{\partial^2 \Psi_h}{\partial t^2}(t_n)$.

### Minor Notational Notes

- **Saturation clamp on $\Psi > 0$**: In `Docts/Ph.RHC.tex` (retention curve equations), the van Genuchten formula $S = [1 + (\alpha_v|\Psi|)^{n_v}]^{-m_v}$ is written without an explicit piecewise branch for $\Psi > 0$, whereas `Docts/timediscrete.tex` (Remark 3.1) and `Docts/Nitrate.tex` (line 8) specify $S = 1$ in saturated zones ($\Psi \ge 0$). `vgSaturation` sets $S(\Psi) = 1$ on $\Psi > 0$, preserving $C^1(\mathbb{R})$ regularity for $n_v > 1$.
- **Boundary label, Strategy C window, and table units**: In `Docts/numerical_tests.tex` (line 54), Test 2's bottom Dirichlet condition (described in line 49) is printed as $\Psi(x=0, z, t) = \Psi_d$ rather than $\Psi(x, z=0, t) = \Psi_d$; the analytical series `gaHeadTest2` satisfies both $\Psi(x, 0, t) = \Psi_d$ and $\Psi(0, z, t) = \Psi_d$. In `Docts/Nitrate.tex` (line 84), Strategy (C) states $1/8$ water, $1/2$ $\mathrm{NH}_4\mathrm{NO}_3$, and the "remaining $3/4$" water (where $1 - 1/8 - 1/2 = 3/8$), and `Imgs/Strategies.pdf` labels the $180^\circ$ semicircle endpoint $255\;\mathrm{min}$ rather than $5T/8 = 225\;\mathrm{min}$ for $T = 360\;\mathrm{min}$; `fertigationWindow .strategyC T` uses $[T/8, 5T/8]$. In Table 7 (`Docts/Nitrate.tex`, lines 61–63), the row for transverse dispersivity prints symbol $\lambda_L$ for $\lambda_T = 0.0032\;\mathrm{cm}$, and $\lambda_m = 0.0015$ is tabulated in $\mathrm{cm}^2/\mathrm{min}$ alongside $K_s = 1.96\;\mathrm{cm}/\mathrm{hour}$ (both raw and $\times 60$ hour-consistent parameter records are provided in `Papers/arxiv_2404_03603/Constitutive.lean`).
- **Abstract finite-element space and mesh partition (`Docts/weak_form.tex`, §3.1)**: `SimplicialTriangulation` models a finite partition of $\overline{\Omega}$ into closed bounded cells with pairwise disjoint interiors, and `Vh` is modeled as an abstract `Submodule` rather than concrete $P_1$ piecewise-linear simplex elements, as no formalized theorem depends on $P_1$ simplex geometry.

## Source & Attribution

- **Title**: *A semi-implicit second-order temporal scheme for solving the pressure head-based form of Richards' and advection-dispersion equations*
- **Author(s)**: Nour-eddine Toutlini, Abdelaziz Beljadid, Azzeddine Soulaïmani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.03603 (`arXiv:2404.03603v3`); arXiv `math.NA` (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, PDE formulations, finite element weak forms, temporal discretization schemes, linear well-posedness and consistency proofs, analytical Green–Ampt Fourier series, and benchmark parameter specifications in `arXiv:2404.03603v3` under standard Lean axioms:

- **Governing PDEs & constitutive models (Section 2)**: mixed, $\Psi$-based, $\theta$-based, and saturation-based forms of Richards' equation and their exact equivalences; conservative advection-dispersion equation (ADE) and continuity-based transport reduction; Gardner and van Genuchten–Mualem retention and conductivity curves; Leverett $J$-function inversions; unsaturated diffusivity; Bear 2D hydrodynamic dispersion tensor with Millington–Quirk tortuosity.
- **Galerkin semi-discretization & temporal schemes (Section 3)**: continuous $H^1_0(\Omega)$ weak formulations, inhomogeneous Dirichlet boundary lifts, simplicial triangulation mesh size, semi-discrete Galerkin formulation, fully discrete `BDF2`, `SBDF2`, `CN2`, `SILF2`, and `BDF1` startup schemes, coercivity and Lax–Milgram unique solvability of the linear `SILF2` step across unsaturated and saturated zones, modified Picard linearization with quadratic Taylor error bound, $L^2(\Omega)$ stopping criterion, and one-way flow-to-solute coupling.
- **Analytical solutions & benchmark specifications (Section 4)**: empirical $L^2$ convergence order recovery, relative $L^2$ error, relative mass-balance error ($\mathrm{MBE}$), exponential-decay summability and exact boundary-condition verification for the 2D Green–Ampt analytical infiltration Fourier series (Tests 1 and 2), heterogeneous L-shaped hydraulic conductivity field, soil salt Cauchy inflow condition, nitrate drip-fertigation schedules (Strategies A, B, and C), and all material/soil parameter tables. Empirical FreeFem++ simulation outputs (CPU runtimes and numerically measured tables) are outside the scope of deductive formalization.
- **Truncation error analysis (Appendix A)**: $(\delta, \mu)$ linear multistep consistency of order $2$ and $O(\Delta t^3)$ Banach-space defect bounds, $t_{n+\delta}$-centered Taylor expansions, and $\mathrm{SILF}2$ centered-$t_n$ Taylor expansions (including repaired quadratic remainder coefficients; see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | Compiled TeX File(s) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2.1–§2.2 Constitutive & dispersion laws | `Docts/Ph.RHC.tex`, `Docts/ADE.tex` | `Papers/arxiv_2404_03603/Constitutive.lean` | `gardnerSaturation`, `vgSaturation`, `hasDerivAt_vgSaturation`, `vgRelCond_eq_vgRelCondExpanded`, `vgUnsatDiffusivity_mul_vgMoistureCapacity_eq`, `bearDispersionTensor2D`, `bearDispersionTensor2D_quadratic_bounds` |
| §2.1–§2.2, §3.1 PDEs & weak forms | `Docts/ARichards_equation.tex`, `Docts/ADE.tex`, `Docts/weak_form.tex` | `Papers/arxiv_2404_03603/GoverningEquations.lean` | `richardsMixedResidual`, `richardsMixedResidual_eq_richardsHeadResidual_vg`, `richardsMixedResidual_eq_richardsMoistureResidual_vg`, `advectionDispersionResidual_eq_nonconservative_of_continuity`, `weakRichardsForm_dirichletLift`, `SimplicialTriangulation.meshSize`, `semiDiscreteGalerkinSystem` |
| §3.2–§3.3 Temporal schemes & linearization | `Docts/timediscrete.tex`, `Docts/linearisation.tex` | `Papers/arxiv_2404_03603/TimeSteppingSchemes.lean` | `bdf2RichardsResidual`, `sbdf2RichardsResidual`, `cn2RichardsResidual`, `silf2RichardsResidual`, `bdf1RichardsResidual`, `silf2RichardsBilin_self_ge`, `existsUnique_silf2RichardsStep`, `abs_sub_modifiedPicardSaturation_le`, `oneWayCoupledStep` |
| §4 Benchmarks & analytical solutions | `main.tex`, `Docts/numerical_tests.tex`, `Docts/Heter.tex`, `Docts/SolutePENNS.tex`, `Docts/Nitrate.tex` | `Papers/arxiv_2404_03603/AnalyticalSolutions.lean` | `empiricalConvergenceOrder_pow`, `relativeMassBalanceError_eq_zero`, `summable_gaSeriesTerm`, `gaHeadTest1`, `gaHeadTest2`, `gaHeadTest1_bottom_eq`, `gaHeadTest2_bottom_eq`, `heterogeneousLShapeKs`, `NitrateFertigationStrategy` |
| Appendix A Truncation error | `Docts/TError.tex` | `Papers/arxiv_2404_03603/TruncationError.lean` | `deltaMuMultistep`, `isConsistentOfOrder_two_deltaMuMultistep`, `norm_multistepDefect_deltaMuMultistep_le`, `abs_centeredTimeDiff_sub_taylor3_le`, `abs_centeredRHSCombo_sub_taylor2_le`, `abs_deltaMu_ode_truncation_le`, `abs_silf2StabilizedAvg_sub_taylor2_le` |
