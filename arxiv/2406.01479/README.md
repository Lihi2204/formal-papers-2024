# Non-Splitting Eulerian–Lagrangian WENO Schemes for Two-Dimensional Nonlinear Convection–Diffusion Equations (`arXiv:2406.01479v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, and Jianxian Qiu, *Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear convection-diffusion equations* (`arXiv:2406.01479v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source of Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, and Jianxian Qiu, *Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear convection-diffusion equations* (`arXiv:2406.01479v1`).

### 1. Drift and Exponent Signs in the 0D2V Lenard–Bernstein Fokker–Planck Benchmark (Eq. (3.4) and Eq. (3.5))

- **Source location**: `numerical.tex`, Section 3.1, Eq. (3.4) and Eq. (3.5) (`arXiv:2406.01479v1`).
- **Note**: Eq. (3.4) prints opposing signs on the two velocity-drift terms,
  $$f_t + \frac{1}{\epsilon}\bigl((v_x - \overline{v}_x)f\bigr)_{v_x} - \frac{1}{\epsilon}\bigl((v_y - \overline{v}_y)f\bigr)_{v_y} = \frac{1}{\epsilon}D\bigl(f_{v_x v_x} + f_{v_y v_y}\bigr),$$
  and Eq. (3.5) prints a positive sign inside the exponential of the equilibrium Maxwellian,
  $$f_M(v_x, v_y) = \frac{n}{2\pi R T}\exp\!\left(\frac{(v_x - \overline{v}_x)^2 + (v_y - \overline{v}_y)^2}{2RT}\right).$$
  Under the paper's standing parameter values ($\epsilon = 1$, $R = 1/6$, $T = 3$, $D = 1/2$, $n = \pi$, $\overline{v}_x = \overline{v}_y = 1$, so $v_{\mathrm{th}} = \sqrt{2RT} = \sqrt{2D} = 1$), $f_M$ is not an equilibrium solution of Eq. (3.4), nor does it satisfy the amended equation with two negative drift signs, nor does the standard Gaussian Maxwellian satisfy Eq. (3.4).
- **Counterexamples in Lean (`Papers/arxiv_2406_01479/LinearBenchmarks.lean`)**:
  - `Papers.arxiv_2406_01479.printedLBFPResidual_printedMaxwellian2D_ne_zero`: evaluates the printed PDE residual on the printed $f_M$ at $(v_x, v_y, t) = (1, 1, 0) \in [-2\pi, 2\pi]^2 \times \{0\}$, obtaining $-2 \ne 0$.
  - `Papers.arxiv_2406_01479.lbfpResidual_printedMaxwellian2D_ne_zero`: evaluates the standard Lenard–Bernstein PDE residual on the printed $f_M$ at $(1, 1, 0)$, obtaining $-4 \ne 0$.
  - `Papers.arxiv_2406_01479.printedLBFPResidual_gaussianMaxwellian2D_ne_zero`: evaluates the printed PDE residual on the decaying Gaussian Maxwellian at $(1, 1, 0)$, obtaining $2 \ne 0$.
- **Amended statements in Lean (`Papers/arxiv_2406_01479/LinearBenchmarks.lean`)**:
  - `Papers.arxiv_2406_01479.lbfpResidual_gaussianMaxwellian2D`: proves that with minus signs on both drift terms (`lbfpResidual`) and a minus sign in the exponential (`gaussianMaxwellian2D`), $f_M$ is a $C^\infty$ stationary solution for every $\epsilon \ne 0$ and $D = RT$ ($R, T \ne 0$), and conversely any stationary solution of this form requires $D = RT$.
  - `Papers.arxiv_2406_01479.integral_gaussianMaxwellian2D`, `Papers.arxiv_2406_01479.integral_vx_mul_gaussianMaxwellian2D`, `Papers.arxiv_2406_01479.integral_vy_mul_gaussianMaxwellian2D`: verify exact total mass $n$ and bulk momentum $(n\overline{v}_x, n\overline{v}_y)$ on $\mathbb{R}^2$ for $R, T > 0$.

### 2. Velocity Sign in the 2D Incompressible Navier–Stokes Vorticity Equation (Eq. (3.8))

- **Source location**: `numerical.tex`, Section 3.2, Eq. (3.8) (`arXiv:2406.01479v1`).
- **Note**: Eq. (3.8) prints the velocity recovery from the streamfunction $\psi$ as $(u, v) = (\psi_y, \psi_x)$ rather than $(u, v) = (-\psi_y, \psi_x)$. With $(u, v) = (\psi_y, \psi_x)$, the velocity field is not divergence-free in general ($u_x + v_y = 2\psi_{xy}$), and the Taylor–Green vortex $\omega(x, y, t) = -2\sin(x)\sin(y)\exp(-2t\nu)$ (Eq. (3.9)) does not satisfy the vorticity transport equation $\omega_t + (u\omega)_x + (v\omega)_y = \nu(\omega_{xx} + \omega_{yy})$.
- **Counterexample in Lean (`Papers/arxiv_2406_01479/NonlinearBenchmarks.lean`)**:
  - `Papers.arxiv_2406_01479.printed_ns_taylorGreen_counterexample`: proves (using periodic Poisson gradient uniqueness `Papers.arxiv_2406_01479.periodic_poisson_grad_eq`) that for every viscosity $\nu \in \mathbb{R}$ (in particular $\nu = 1/100$) and every doubly $2\pi$-periodic $C^2$ streamfunction $\psi$ solving $\Delta \psi(\cdot, \cdot, 0) = \omega(\cdot, \cdot, 0)$, the velocity $(u, v) = (\psi_y, \psi_x)$ has divergence $2 \ne 0$ at $(0, 0, 0)$ and leaves vorticity residual $-2 \ne 0$ at $(\pi/4, \pi/4, 0)$.
- **Amended statement in Lean (`Papers/arxiv_2406_01479/NonlinearBenchmarks.lean`)**:
  - `Papers.arxiv_2406_01479.taylorGreen_exact_solution`: proves that with the standard incompressible recovery $(u, v) = (-\psi_y, \psi_x)$ and streamfunction $\psi(x, y, t) = \sin(x)\sin(y)\exp(-2t\nu)$, the fields $(\omega, \psi, u, v)$ are doubly $2\pi$-periodic, vanish on $\partial([0, 2\pi]^2)$, and satisfy $\Delta\psi = \omega$, $v_x - u_y = \omega$, $u_x + v_y = 0$, and $\omega_t + (u\omega)_x + (v\omega)_y = \nu(\omega_{xx} + \omega_{yy})$ identically on $\mathbb{R}^3$ for all $\nu \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear convection-diffusion equations*
- **Author(s)**: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, Jianxian Qiu
- **Copyright**: Copyright © 2024 Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, Jianxian Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01479 (`arXiv:2406.01479v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: All analytical constructions, spatial/temporal discretizations, conservation laws, accuracy theorems (Propositions 2.1 and 2.2, Remark 2.1, Remark A.1), and benchmark PDE analyses in Sections 2–3 and Appendix A of `arXiv:2406.01479v1`. Floating-point convergence tables and empirical plots in Section 3 are outside the formal scope; for the two benchmark equations in Section 3 containing typographical sign discrepancies (Eqs. (3.4)–(3.5) and Eq. (3.8)), both counterexamples to the printed formulas and sharp theorems for the corrected equations are proved (see `## Formalization Notes`).

## Module Map

### Supporting Reusable Modules (`PaperLib.NumericalAnalysis`)

- `PaperLib.NumericalAnalysis.SemiLagrangian.BilinearMap`: Planar $Q^1$ bilinear functions, nodal corner interpolation, bilinear Lagrangian deformation maps, signed corner triangle areas, Jacobian positivity equivalence, Lipschitz injectivity, and image-volume identities.
- `PaperLib.NumericalAnalysis.SemiLagrangian.PiolaReynolds`: Oriented counterclockwise quadrilateral boundary-flux calculus, shared-edge flux cancellation, the 2D Piola–Gauss–Green divergence theorem on deformed bilinear cells, and the 2D Reynolds transport theorem for moving bilinear quadrilaterals.
- `PaperLib.NumericalAnalysis.SemiLagrangian.MeanShiftRemap`: Conservative cell mean-shift remapping operator, constant-shift invariance, exact mass conservation, $2\varepsilon_1 + \varepsilon_0$ pointwise error transfer, and $L^\infty$ / $L^2$ minimum-discrepancy optimality.
- `PaperLib.NumericalAnalysis.FiniteVolume.WENO`: General $m$-stencil WENO-Z smoothness weights and central/directional CWENO blending.
- `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D`: Periodic 1D and 2D fourth-order finite-difference Laplacian matrices.
- `PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta`: Butcher tableau structures, stage-order conditions, and IMEX Runge–Kutta coupling predicates.

### Paper Formalization (`Papers.arxiv_2406_01479`, root `Papers/arxiv_2406_01479.lean`)

- `Papers/arxiv_2406_01479/ModifiedCharacteristics.lean`: Section 2.1 modified characteristic velocity field, straight characteristic lines, dynamic quadrilaterals $\widetilde{I}_{i,j}(t)$, Reynolds-transport derivation of the first-order EL-FV scheme, shared-edge flux cancellation, global discrete conservation, and Remark 2.1 empirical CFL/spatial-error time-step bounds.
- `Papers/arxiv_2406_01479/WenoZQ.lean`: Appendix A 2D 9-cell stencil averages, quadratic central polynomial $q_0$, eight directional linear polynomials $q_1,\dots,q_8$, Jiang–Shu smoothness indicators $\beta_k$, WENO-Z nonlinear weights $\omega_k$, and 2D WENO-ZQ reconstruction polynomial.
- `Papers/arxiv_2406_01479/WenoZQApprox.lean`: Quantitative 2D $C^2$/$C^3$ Taylor bounds and cell-average derivative estimates for $q_0$ and $q_1,\dots,q_8$.
- `Papers/arxiv_2406_01479/WenoZQAccuracy.lean`: Smoothness-indicator asymptotics, WENO-Z nonlinear weight bounds, and Remark A.1 third-order $O((dx+dy)^3)$ pointwise and second-order $O((dx+dy)^2)$ first-derivative error estimates.
- `Papers/arxiv_2406_01479/Remapping.lean`: Section 2.2.1 three-step flux discretization and conservative WENO-ZQ remapping, intersecting stencil selection, Proposition 2.1 (local and global mass conservation), and Proposition 2.2 ($O((dx+dy)^3)$ accuracy on in-cell and shifted Lagrangian regions plus $L^\infty$/$L^2$ optimality).
- `Papers/arxiv_2406_01479/DiffusionStencil.lean`: Section 2.2.2 five-point fourth-order cell-average Laplacian stencil, degree-$\le 5$ monomial exactness, and $O(h^4)$ truncation error bound.
- `Papers/arxiv_2406_01479/DiffusionMatrix.lean`: Global periodic differential matrix $\mathbf{D}$, diagonal cell-area mass matrix $\mathbf{M}$, symmetry/negative-semidefiniteness, and implicit stage matrix invertibility.
- `Papers/arxiv_2406_01479/TimeTableaus.lean`: Butcher tableaus for `IMEX(1,1,1)`, `IMEX(1,2,2)`, explicit `RK3`, and `IMEX(2,3,3)`, order conditions, and the convective CFL time-step bound.
- `Papers/arxiv_2406_01479/ELScheme.lean`: Full discrete schemes for `IMEX(1,1,1)`, `IMEX(1,2,2)`, and `IMEX(2,3,3)`, unique stage solvability, discrete mass conservation, and Section 2.3 nonlinear convection–diffusion discretization with Modifications 1 and 2.
- `Papers/arxiv_2406_01479/LinearBenchmarks.lean`: Section 3.1 swirling deformation flow and 0D2V Lenard–Bernstein linearized Fokker–Planck equation (incompressibility, Gaussian moments, H-theorem dissipation, printed-formula counterexamples, and repaired equilibrium theorems).
- `Papers/arxiv_2406_01479/NonlinearBenchmarks.lean`: Section 3.2 guiding-center Vlasov Kelvin–Helmholtz model and 2D incompressible Navier–Stokes vorticity–streamfunction model (periodic Poisson gradient uniqueness, printed-velocity counterexample, repaired Taylor–Green exact solution, and vortex-patch datum).
