# Formalization of `arXiv:2411.13569v1`

Lean 4 formalization of *Unconditionally stable symplectic integrators for the Navier-Stokes equations and other dissipative systems* (`arXiv:2411.13569v1`) by Sutthikiat Sungkeetanon, Joseph S. Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, and John W. Sanders.

## Source & Attribution

- **Title**: *Unconditionally stable symplectic integrators for the Navier-Stokes equations and other dissipative systems*
- **Author(s)**: Sutthikiat Sungkeetanon, Joseph S. Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, John W. Sanders
- **Copyright**: Copyright © 2024 Sutthikiat Sungkeetanon, Joseph S. Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, John W. Sanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13569 (`arXiv:2411.13569v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_2411_13569` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and `PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator`.

The formalization covers every analytical construction, equation, derivation, and stability/convergence theorem in Sections 1–5 of `arXiv:2411.13569v1` (numerical simulation figures and the qualitative outlook on multi-degree-of-freedom Navier-Stokes systems in Section 6 are prose commentary rather than formal mathematical claims):

1. **Discrete Variational Mechanics & Least-Squares Variational Principle** (`LeastSquaresSymplectic.lean`):
   - Discrete Hamilton–Jacobi differential identity $dS_h = p_N\,dq_N - p_0\,dq_0$ along solutions of the discrete Euler–Lagrange equations.
   - MacKay's trapezoidal-forward-difference discrete Lagrangian and exact recovery of the Störmer–Verlet method for classical mechanical Lagrangians $L(q, \dot{q}) = \frac{1}{2}m\dot{q}^2 - V(q)$.
   - Time-averaged least-squares functional $\mathcal{S}^*[v] = \int_0^\tau \frac{1}{2}(\dot{v} - f(t, v))^2\,dt$ for generic first-order dissipative systems $\dot{v} = f(t, v)$: non-negativity and global minimality of exact trajectories, integration by parts of the first variation, strict positivity of the second variation under vanishing initial perturbation, equivalence between the first-order initial-value problem and the second-order Euler–Lagrange initial-value problem via Grönwall's inequality, conjugate momentum identity $p(t) = \dot{v} - f(t, v)$, Legendre Hamiltonian, and invariant plane confinement $p = 0$.
2. **One-Dimensional Linear Drag** (`LinearDrag.lean`):
   - Exact solution $v(t) = v_0 e^{-t}$ to $\dot{v} = -v$, second-order least-squares Lagrangian $L(v, \dot{v}) = \frac{1}{2}(\dot{v} + v)^2$, and closed-form discrete momenta $p_n, p_{n+1}$.
   - Symplecticity and exponential instability of the conventional second-order central finite-difference discretization, and instability of explicit discrete momentum enforcement ($p_n = 0$).
   - Closed-form amplification factors for Method I ($p_{n+1} = 0$) and Method II ($p_{n+1} - p_n = 0$), unconditional contractivity ($0 < R_1(h) < 1$ and $|R_2(h)| < 1$) for all $h > 0$, global convergence to the exact exponential solution as $h \to 0^+$, instability of RK4 for $h \ge 3$, and characterization of general linear and homogeneous momentum constraints.
3. **Nonlinear Quadratic Drag** (`QuadraticDrag.lean`):
   - Exact solution $v(t) = (1 + t)^{-1}$ to $\dot{v} = -v^2$ with $v(0) = 1$ and second-order least-squares Lagrangian $L(v, \dot{v}) = \frac{1}{2}(\dot{v} + v^2)^2$.
   - Factorization of the Method I ($p_{n+1} = 0$) cubic update equation, existence and uniqueness of positive iterates for $0 < h v_n < 2$, explicit positive-branch Method II ($p_{n+1} - p_n = 0$) updates, monotone convergence $v_n \to 0$, and asymptotic error decay $|v_n - (1 + nh)^{-1}| \to 0$.
4. **Unsteady Planar Poiseuille Channel Flow** (`PoiseuilleFlow.lean`):
   - Channel flow PDE $-\gamma - \partial_{yy} u + \partial_t u = 0$ on $(-1, 1) \times (0, \infty)$ with no-slip boundary conditions $u(\pm 1, t) = 0$ and quiescent initial condition $u(y, 0) = 0$, steady parabolic profile $u_s(y) = \frac{1}{2}\gamma(1 - y^2)$, and exact odd-harmonic Fourier series solution $u(y, t)$.
   - Single-degree-of-freedom parabolic ansatz $u(y, t) = \frac{1}{2}c(t)(1 - y^2)$, spatial least-squares Lagrangian $L(c, \dot{c}) = \int_{-1}^1 \frac{1}{2}\mathcal{R}^2\,dy$, and MacKay discrete momenta.
   - Closed-form Method I ($p_{n+1} = 0$) and Method II ($p_{n+1} - p_n = 0$) updates, unconditional convergence $c_n \to \gamma$ (and centerline velocity $u_{\mathrm{ansatz}}(0, t_n) \to \frac{1}{2}\gamma$) for every $h > 0$, large-step limits as $h \to \infty$, comparison against the domain-averaged exact ODE, implicit Euler, Crank–Nicolson, and RK4, and proof that the parabolic ansatz cannot match the exact PDE solution at positive finite times.

## Module Map

- `Papers/arxiv_2411_13569.lean`: Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_2411_13569/LeastSquaresSymplectic.lean`: Discrete Hamilton–Jacobi identity, MacKay's method, Störmer–Verlet recovery, and least-squares variational principle (Sections 1–2).
- `Papers/arxiv_2411_13569/LinearDrag.lean`: Linear drag $\dot{v} = -v$ stability and convergence analysis (Section 3).
- `Papers/arxiv_2411_13569/QuadraticDrag.lean`: Nonlinear quadratic drag $\dot{v} = -v^2$ stability and convergence analysis (Section 4).
- `Papers/arxiv_2411_13569/PoiseuilleFlow.lean`: Unsteady planar Poiseuille channel flow variational discretization and asymptotic convergence (Section 5).
- `## Formalization Notes`: Formalization notes for `arXiv:2411.13569v1`.
