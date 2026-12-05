# Automatic Differentiation for All-at-once Systems Arising in Certain PDE-Constrained Optimization Problems

Lean 4 formalization of `arXiv:2408.17312v1` (`Control_Class.tex`).

## Source & Attribution

- **Title**: *Automatic Differentiation for All-at-once Systems Arising in Certain PDE-Constrained Optimization Problems*
- **Author(s)**: Santolo Leveque, James R. Maddison, John W. Pearson
- **Copyright**: Copyright © 2024 Santolo Leveque, James R. Maddison, John W. Pearson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17312 (`arXiv:2408.17312v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All mathematical definitions, optimality characterizations, block-matrix factorizations, spectral bounds, and benchmark analytical properties in Sections 2–4 of `arXiv:2408.17312v1` are formalized inside `namespace Papers.arxiv_2408_17312` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Stationary PDE-constrained optimal control (Section 2)**: continuous $L^2(\Omega)$ and Hilbert-space tracking-plus-regularization functionals, general two-mass and equal-space finite-element KKT equations, stabilized saddle-point all-at-once linear systems, directional first-variation calculus, and necessary and sufficient global constrained optimality.
- **Instationary PDE-constrained optimal control (Section 2)**: continuous space–time $L^2$ cost functionals, method-of-lines semi-discrete ODE constraints and continuous-in-time KKT optimality, and all-at-once backward-Euler and trapezoidal-rule space–time KKT systems together with positive definiteness of their symmetric forward-block parts.
- **Block-triangular preconditioning and matching strategy (Section 3.3)**: ideal and approximate $2 \times 2$ block lower-triangular preconditioners, exact spectrum $\{1\}$, degree-$2$ minimal polynomial, and two-iteration GMRES convergence for the ideal preconditioner, Pearson–Wathen matching Schur complement approximations (principal square root, Cholesky, and proportional scaling $\widehat{\Lambda} = \beta^{-1/2} A$) with spectral enclosures in $[1/2, 1]$ and $[1/2, 1)$, Jacobi/Chebyshev $(1,1)$-block smoothing, and block pressure–convection–diffusion (PCD) Schur approximations.
- **Incompressible saddle-point systems, nonlinear iterations, and benchmark problems (Sections 3.2, 4.1, and 4.2)**: coupled velocity–pressure KKT systems and Schur-complement positive definiteness under discrete inf–sup stability, Picard positive-definiteness preservation vs. Gauss–Newton symmetry/positivity failure for convective terms, boundary vanishing of the Section 3.2 heat control data, exact Dirichlet boundary conditions, Laplacian identities, and analytical optimal control solutions for the Section 4.1 Poisson control problem on $(-1, 1)^2$, and support disjointness, boundary vanishing, and pointwise divergence-freeness for the Section 4.2 Navier–Stokes target velocity field on $(-1, 1)^2 \times (0, 2)$.

Empirical solver runtimes, GMRES iteration counts in Tables 2–4, and Python/Firedrake/PETSc code execution are numerical software experiments and lie outside the formal theorem scope.

## Module Map

- `Papers/arxiv-2408.17312.lean`: root export module importing all submodules below.
- `Papers/arxiv-2408.17312/StationaryKKT.lean`: continuous and discretized stationary optimal control, KKT systems, first variations, and constrained optimality.
- `Papers/arxiv-2408.17312/InstationaryKKT.lean`: continuous space–time cost, semi-discrete method-of-lines KKT optimality, and backward-Euler and trapezoidal all-at-once KKT matrices.
- `Papers/arxiv-2408.17312/MatchingPreconditioner.lean`: block-triangular saddle-point preconditioners, ideal spectral/GMRES properties, Pearson–Wathen matching strategy, Chebyshev/Jacobi smoothing, and PCD Schur complement approximations.
- `Papers/arxiv-2408.17312/ControlProblems.lean`: coupled incompressible KKT systems, Picard vs. Gauss–Newton linearization analysis, and the Section 3.2 heat, Section 4.1 Poisson, and Section 4.2 Navier–Stokes benchmark formulations.

## Formalization Notes

- **Section 3.2 heat-control domain convention**: In `Control_Class.tex` Section 3.2, the prose writes $\Omega = (0, 1)^2$, whereas Figure 1 (`heat_control_code`) defines `UnitSquareMesh(10, 10, 2.0, 2.0)` and shifts coordinates by `x - 1`, `y - 1` so that `heatDesiredState` and `heatForcing` vanish on $\partial(0, 2)^2$. The formalization in `ControlProblems.lean` aligns with Figure 1's domain $(0, 2)^2$.
- **Section 3.3 standing assumptions**: In `MatchingPreconditioner.lean`, routine non-degeneracy hypotheses omitted from the paper prose are made explicit: `[Nonempty (n ⊕ m)]` for `spectrum_idealPrecond_eq_singleton_one` (ensuring a nonempty spectrum `{1}`), `B₁ ≠ 0` for `minpoly_natDegree_idealPrecond_eq_two_iff` (while degree $\le 2$ and two-step GMRES convergence hold unconditionally), and `IsUnit (matchingSchur A B Λhat)` for the universal `1 / 2` spectral lower bound when mixed-term positivity is not assumed.
- **Section 4.1 objective prefactor**: `Control_Class.tex` line 838 omits the `1 / 2` prefactor on $\|v - v_d\|^2$ that appears in Eq. (1) and in Figure 2 (`Poisson_control_code`). Both conventions are equivalent up to rescaling $\beta$ by `2`; the formalization in `ControlProblems.lean` uses the standard `(1 / 2)` tracking prefactor from Eq. (1).
- **Trapezoidal mixed-term positivity and KKT symmetry hypotheses**: In `InstationaryKKT.lean`, `posDef_trapezoidalForwardBlock_add_transpose` assumes `D.PosSemidef` (which implies `D` is symmetric/self-adjoint) rather than `(D + Dᵀ).PosSemidef` (unlike `posDef_backwardEulerForwardBlock_add_transpose`), because non-symmetric operators satisfying `(D + Dᵀ).PosSemidef` can introduce indefinite off-diagonal skew-symmetric coupling in `trapezoidalForwardBlock + (trapezoidalForwardBlock)ᵀ`. Likewise, `isSymm_stationaryKKTMatrix`, `isSymm_backwardEulerKKTMatrix`, and `isSymm_trapezoidalKKTMatrix` assume `Mv.PosDef` (which implies `Mv.IsSymm`).
