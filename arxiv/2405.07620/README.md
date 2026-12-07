# Formalization of *New Low-Dissipation Central-Upwind Schemes. Part II*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaoshuai Chu, Alexander Kurganov, and Ruixiao Xin, *New Low-Dissipation Central-Upwind Schemes. Part II* (`arXiv:2405.07620v1`, `CKX_Ustar.tex`).

## Source & Attribution

- **Title**: *New Low-Dissipation Central-Upwind Schemes. Part II*
- **Author(s)**: Shaoshuai Chu, Alexander Kurganov, Ruixiao Xin
- **Copyright**: Copyright © 2024 Shaoshuai Chu, Alexander Kurganov, Ruixiao Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07620 (`arXiv:2405.07620v1`); DOI: https://doi.org/10.1007/s10915-025-02845-w; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algebraic derivations, Bochner cell-average integrals, semi-discrete $\Delta t \to 0^+$ limits, exact contact-discontinuity resolution theorems, discrete and continuous-time conservation laws, SSP-RK3 time-integration properties, boundary conditions, benchmark initial-boundary value problem formulations, and discrepancy repairs in `Papers/arxiv_2405_07620/` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_07620`.

- **Formalized analytical & numerical theory**:
  - 1-D and 2-D hyperbolic systems of conservation laws (Eqs. (1.1), (1.2), and (2.20)), canonical ideal-gas Euler states and fluxes on `ℝ × EuclideanSpace ℝ (Fin d) × ℝ` (`CompressibleEuler`), and generalized $\theta$-minmod piecewise-linear reconstructions ($\theta = 1.3$).
  - Shifted subcell piecewise-constant projection (Eqs. (2.1)–(2.5)), 1-D 5-equation subcell algebraic solver (Eqs. (2.6)–(2.8)), maximal-jump density projection (Eqs. (2.9)–(2.10)), and dimension-by-dimension 2-D subcell solver with the Jensen shear-kinetic deficit (Section 2.3.1).
  - 1-D fully discrete update (Eqs. (2.11)–(2.12)), $\Delta t \to 0^+$ semi-discrete limit (Eqs. (2.13)–(2.16)), 2-D semi-discrete fluxes and ODE system (Eqs. (2.17)–(2.19)), HLL reduction, exact 1-D and 2-D contact-vortex resolution, rectangular telescoping and continuous-time conservation, and desingularization (Remark 2.1, Remark 2.2).
  - Three-stage third-order Shu–Osher SSP-RK3 time integration (convex invariant-domain preservation, linear order-3 consistency, discrete conservation), Section 3 parameters ($\gamma = 1.4$, $\theta = 1.3$, $\mathrm{CFL} = 0.475$, $\varepsilon = 10^{-12}$), free and solid-wall reflective boundary conditions, initial-boundary value problems for Examples 1–5, and Rankine–Hugoniot shock jump analysis.
- **Numerical figure plots**: Qualitative visual comparisons of plotted numerical density profiles in Figures 3.1–3.5 (Section 3) are numerical experiment visualizations rather than formal theorems (all scheme formulas, parameters, boundary conditions, initial-boundary value problems, and Rankine–Hugoniot shock relations for Examples 1–5 are formalized).
- **Source discrepancies**: Three mathematical discrepancies in `arXiv:2405.07620v1` (Eq. (2.11) Line 1 drift sign, Section 2.3.1 swapped wave-speed indices in $q^E$, and Section 3 Example 1 Mach number / post-shock density) are documented with compiling counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Repository Layout

- [`Papers/arxiv_2405_07620.lean`](Papers/arxiv_2405_07620/): Root module re-exporting all six formalization modules.
- [`Papers/arxiv_2405_07620/Projection1D.lean`](Papers/arxiv_2405_07620/Projection1D.lean): 1-D conservation laws, ideal-gas Euler carrier, $\theta = 1.3$ reconstruction, shifted subcell projection, 5-equation subcell solver, and maximal-jump density bounds (Sections 1–2.2, Eqs. (1.1), (2.1)–(2.10)).
- [`Papers/arxiv_2405_07620/Projection2D.lean`](Papers/arxiv_2405_07620/Projection2D.lean): 2-D conservation laws, 1-D trace restriction, 2-D Euler carrier and swap symmetry, 2-D reconstruction, and 2-D subcell solver with Jensen shear-kinetic deficit (Sections 1, 2.3–2.3.1, Eqs. (1.2), (2.20)).
- [`Papers/arxiv_2405_07620/FullyDiscrete1D.lean`](Papers/arxiv_2405_07620/FullyDiscrete1D.lean): 1-D fully discrete update (Eqs. (2.11)–(2.12)), Bochner cell-average derivation, Line 1 / Line 2 equivalence, and Line 1 drift-sign counterexample (Section 2.2.1).
- [`Papers/arxiv_2405_07620/Scheme1D.lean`](Papers/arxiv_2405_07620/Scheme1D.lean): 1-D semi-discrete LDCU fluxes (Eqs. (2.13)–(2.16)), $\Delta t \to 0^+$ limit, exact 1-D contact resolution, conservation, and Remark 2.1 desingularization (Section 2.2.2).
- [`Papers/arxiv_2405_07620/Scheme2D.lean`](Papers/arxiv_2405_07620/Scheme2D.lean): 2-D semi-discrete LDCU fluxes and ODEs (Eqs. (2.17)–(2.19)), 2-D anti-diffusion vectors, exact 2-D contact-vortex resolution, Remark 2.2 desingularization, and energy anti-diffusion index-order counterexample (Sections 2.3–2.3.1).
- [`Papers/arxiv_2405_07620/Benchmarks.lean`](Papers/arxiv_2405_07620/Benchmarks.lean): Shu–Osher SSP-RK3 time integration, Section 3 parameters, free and solid-wall boundary conditions, Examples 1–5, and Example 1 Rankine–Hugoniot analysis (Section 3).
- [Formalization Notes](#formalization-notes): Detailed statement discrepancies, compiling counterexamples, and repaired statements.
- Reusable `PaperLib` foundations:
  - [`PaperLib/NumericalAnalysis/FiniteVolume/CartesianGrid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/CartesianGrid.lean): 2-D uniform Cartesian cell geometry, iterated Bochner cell averages, 2-D conservative updates, and split CFL bounds (newly added).
  - [`PaperLib/NumericalAnalysis/FiniteVolume/CentralUpwind.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/CentralUpwind.lean), [`LaxFriedrichs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/LaxFriedrichs.lean), [`RiemannSolver.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/RiemannSolver.lean), [`EntropyPair.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CompressibleEuler/EntropyPair.lean), and [`RungeKutta.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/RungeKutta.lean): Existing upstream finite-volume, compressible Euler, and SSP-RK3 modules.

## Formalization Notes

Formalization notes for Shaoshuai Chu, Alexander Kurganov, and Ruixiao Xin, *New Low-Dissipation Central-Upwind Schemes. Part II*, `arXiv:2405.07620v1` (`CKX_Ustar.tex`).

### 1. Drift-Term Sign in the 1-D Fully Discrete Update (Eq. (2.11), Line 1, `CKX_Ustar.tex:339`)

- **Printed statement (`CKX_Ustar.tex:336–339`)**: Integrating the shifted piecewise-constant interpolant (Eqs. (2.1) and (2.4)) over $C_j = [x_{j-1/2}, x_{j+1/2}]$ is written as
  $$\bar{\mathbf{U}}^{n+1}_j = \bar{\mathbf{U}}^{\mathrm{int}}_j + \frac{\Delta t^n}{\Delta x}\Bigl[a^+_{j-1/2}(\bar{\mathbf{U}}^{\mathrm{int},R}_{j-1/2} - \bar{\mathbf{U}}^{\mathrm{int}}_j) - a^-_{j+1/2}(\bar{\mathbf{U}}^{\mathrm{int},L}_{j+1/2} - \bar{\mathbf{U}}^{\mathrm{int}}_j) + \max(u^{\mathrm{int}}_{j-1/2}, 0)(\bar{\mathbf{U}}^{\mathrm{int},L}_{j-1/2} - \bar{\mathbf{U}}^{\mathrm{int},R}_{j-1/2}) - \max(u^{\mathrm{int}}_{j+1/2}, 0)(\bar{\mathbf{U}}^{\mathrm{int},L}_{j+1/2} - \bar{\mathbf{U}}^{\mathrm{int},R}_{j+1/2})\Bigr].$$
- **Discrepancy**: For $\widetilde{x}_{j+1/2} = x_{j+1/2} + u^{\mathrm{int}}_{j+1/2}\Delta t^n \in [x_{j+1/2,\ell}, x_{j+1/2,r}]$, the subinterval of $[x_{j-1/2}, x_{j+1/2}]$ where $\widetilde{x}_{j+1/2}$ lies to the left of $x_{j+1/2}$ has signed width $\min(u^{\mathrm{int}}_{j+1/2}, 0)\Delta t^n \le 0$. Integrating Eqs. (2.1) and (2.4) over $[x_{j-1/2}, x_{j+1/2}]$ yields $+\min(u^{\mathrm{int}}_{j+1/2}, 0)(\bar{\mathbf{U}}^{\mathrm{int},L}_{j+1/2} - \bar{\mathbf{U}}^{\mathrm{int},R}_{j+1/2})$ (using $\max(u, 0) + \min(u, 0) = u$). The printed $-\max(u^{\mathrm{int}}_{j+1/2}, 0)$ term differs by $-u^{\mathrm{int}}_{j+1/2}(\bar{\mathbf{U}}^{\mathrm{int},L}_{j+1/2} - \bar{\mathbf{U}}^{\mathrm{int},R}_{j+1/2})$ and disagrees with Line 2 of Eq. (2.11) (`CKX_Ustar.tex:340–343`) whenever $u^{\mathrm{int}}_{j+1/2} \ne 0$ and $\bar{\mathbf{U}}^{\mathrm{int},L}_{j+1/2} \ne \bar{\mathbf{U}}^{\mathrm{int},R}_{j+1/2}$.
- **Formalization**:
  - Repaired derivation and Line 1 / Line 2 equivalence: `Papers.arxiv_2405_07620.cellAverageInt_globalInterp1D_eq_repaired` and `Papers.arxiv_2405_07620.fullyDiscreteRepairedRHS1D_eq_line2` (`Papers/arxiv_2405_07620/FullyDiscrete1D.lean`).
  - Discrepancy identity and $\gamma = 7/5$ air counterexample: `Papers.arxiv_2405_07620.fullyDiscretePrintedRHS1D_sub_repaired`, `Papers.arxiv_2405_07620.fullyDiscretePrintedRHS1D_ne_repaired`, and `Papers.arxiv_2405_07620.erratum1_air_printed_line1_counterexample` (`Papers/arxiv_2405_07620/FullyDiscrete1D.lean`).

### 2. Wave-Speed Index Order in the 2-D Energy Anti-Diffusion Terms (Section 2.3.1, `CKX_Ustar.tex:513–517` and `CKX_Ustar.tex:538–542`)

- **Printed statement (`CKX_Ustar.tex:513–517`, `538–542`)**: The $x$-directional energy anti-diffusion coefficient is written as
  $$q^E_{j+1/2,k} = \frac{a^{*,+}_{j+1/2,k} a^{*,-}_{j+1/2,k}}{a^+_{j+1/2,k} - a^-_{j+1/2,k}} \left\{ \frac{\bigl((\rho v)^*_{j+1/2,k} + q^{\rho v}_{j+1/2,k} / a^{*,+}_{j+1/2,k}\bigr)^2}{2\bigl(\rho^*_{j+1/2,k} + q^\rho_{j+1/2,k} / a^{*,+}_{j+1/2,k}\bigr)} - \frac{\bigl((\rho v)^*_{j+1/2,k} + q^{\rho v}_{j+1/2,k} / a^{*,-}_{j+1/2,k}\bigr)^2}{2\bigl(\rho^*_{j+1/2,k} + q^\rho_{j+1/2,k} / a^{*,-}_{j+1/2,k}\bigr)} \right\} + \frac{(u^*_{j+1/2,k})^2}{2} q^\rho_{j+1/2,k},$$
  and symmetrically with $b^{*,+}$ before $b^{*,-}$ in $q^E_{j,k+1/2}$ (`CKX_Ustar.tex:538–542`).
- **Discrepancy**: In the 2-D subcell definitions (`CKX_Ustar.tex:478–481`), the left subcell state $L$ uses $a^{\mathrm{int},-}_{j+1/2,k}$ and the right subcell state $R$ uses $a^{\mathrm{int},+}_{j+1/2,k}$. Passing to the semi-discrete limit from $\bar{E}^{\mathrm{int},L}_{j+1/2,k} - \bar{E}^{\mathrm{int},R}_{j+1/2,k}$ therefore places the $a^{*,-}_{j+1/2,k}$ fraction first and subtracts the $a^{*,+}_{j+1/2,k}$ fraction. Swapping $a^{*,+}$ and $a^{*,-}$ reverses the sign of the transverse kinetic-energy anti-diffusion term and prevents exact resolution of isolated 2-D shear/contact waves when $v^- \ne v^+$.
- **Formalization**:
  - Repaired definitions, subcell limit identity, and exact 2-D contact-vortex resolution: `Papers.arxiv_2405_07620.qEnergy2DX`, `Papers.arxiv_2405_07620.qEnergy2DY`, `Papers.arxiv_2405_07620.qVec2DX_eq_subcell_diff`, `Papers.arxiv_2405_07620.ldcuFlux2DX_contact_exact`, and `Papers.arxiv_2405_07620.ldcuFlux2DY_contact_exact` (`Papers/arxiv_2405_07620/Scheme2D.lean`).
  - Discrepancy identity and $\gamma = 7/5$ sheared-air counterexample: `Papers.arxiv_2405_07620.qEnergy2DXPrinted_sub_repaired`, `Papers.arxiv_2405_07620.qEnergy2DYPrinted_sub_repaired`, and `Papers.arxiv_2405_07620.erratum2_air_printed_qEnergy_counterexample` (`Papers/arxiv_2405_07620/Scheme2D.lean`).

### 3. Shock Mach Number and Post-Shock Density in Example 1 (Section 3, `CKX_Ustar.tex:580–582`)

- **Printed statement (`CKX_Ustar.tex:580–582`)**: The initial condition for the shock-entropy interaction problem with $\gamma = 1.4$ is given as $(\rho_L, u_L, p_L) = (1.51695, 0.523346, 1.805)$ for $x < -4.5$ and $(\rho(x, 0), u(x, 0), p(x, 0)) = (1 + 0.1\sin(20x), 0, 1)$ for $x > -4.5$, and described as `"a forward-facing shock wave of Mach number 1.1"`.
- **Discrepancy**: For an ideal gas with $\gamma = 1.4$ propagating into $(\rho_R, u_R, p_R) = (1, 0, 1)$, the Rankine–Hugoniot pressure jump $p_L / p_R = 1 + \frac{2\gamma}{\gamma + 1}(M_s^2 - 1)$ at $p_L = 1.805$ gives $M_s^2 = 1.69$, i.e., $M_s = 1.3$ (whereas $M_s = 1.1$ yields $p_L = 1.245$), and the exact Rankine–Hugoniot post-shock density at $M_s = 1.3$ is $\rho_L = \frac{(\gamma + 1) M_s^2}{(\gamma - 1) M_s^2 + 2} = \frac{338}{223} \approx 1.515695$ (the printed `1.51695` omits a digit of `1.515695`).
- **Formalization**: `Papers.arxiv_2405_07620.IsRankineHugoniotShock1D`, `Papers.arxiv_2405_07620.rankineHugoniot_jump_ratios`, `Papers.arxiv_2405_07620.rankineHugoniot_mach13_air_witness`, and `Papers.arxiv_2405_07620.erratum3_shock_entropy_mach_witness` (`Papers/arxiv_2405_07620/Benchmarks.lean`).

### 4. Minor Typographical Notes in `CKX_Ustar.tex`

- In Eq. (2.8) (`CKX_Ustar.tex:288`, `290`), $\rho^{\mathrm{int}}_{j+1/2}$ omits the cell-average overbar $\bar{\rho}^{\mathrm{int}}_{j+1/2}$.
- In `CKX_Ustar.tex:308`, the prose prints $\rho^{\mathrm{int}}_{j+1/2,\ell}$ twice rather than $\rho^{\mathrm{int}}_{j+1/2,\ell}$ and $\rho^{\mathrm{int}}_{j+1/2,r}$.
