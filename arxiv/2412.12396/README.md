# Formalization of `arXiv:2412.12396`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following typographical discrepancies appear in the compiled LaTeX source (`Anisotropic_CG_SUPG.tex`, `arXiv:2412.12396`, submitted 2024-12-16). Each discrepancy is accompanied by a compiling counterexample and a verified corrected statement in [`AnalyticTests.lean`](Papers/arxiv_2412_12396/AnalyticTests.lean).

1. **Section 4.1, Eq. (4.1) and line 504 (Gaussian exponent square and Fourier mode decay rate)**:
   - *Source text*: In Eq. (4.1) (`Anisotropic_CG_SUPG.tex:502`), the initial Gaussian profile is printed as
     $$T_0(x, y) = f(y) e^{-(x - 0.5)/\sigma^2},$$
     omitting the square on $(x - 0.5)$. In `Anisotropic_CG_SUPG.tex:504`, the 1D Fourier decomposition on $[0, 1]$ is printed as
     $$T_F = a_0 + \sum_{n=1}^m b_n \sin(\pi n x) e^{-\kappa_\parallel \pi^2 t},$$
     omitting the factor $n^2$ in the exponential decay rate.
   - *Formal verification*: In [`AnalyticTests.lean`](Papers/arxiv_2412_12396/AnalyticTests.lean), `gaussianInitialTempOrig_not_symm` shows that the unsquared profile fails reflection symmetry across $x = 0.5$, whereas `gaussianInitialTempRepaired_symm` verifies symmetry for $f(y) e^{-(x - 0.5)^2 / \sigma^2}$. Similarly, `fourierSeries1DOrig_not_heat_eq` proves that the decay rate $e^{-\kappa_\parallel \pi^2 t}$ fails $\partial_t T_F = \kappa_\parallel \partial_x^2 T_F$, whereas `fourierSeries1D_satisfies_heat_eq` proves that $T_F = a_0 + \sum_{n=1}^m b_n \sin(\pi n x) e^{-\kappa_\parallel \pi^2 n^2 t}$ satisfies the 1D parallel heat equation.

2. **Section 4.2, Eq. (4.4), line 527 (Square root in exponential denominator)**:
   - *Source text*: In Eq. (4.4) (`Anisotropic_CG_SUPG.tex:527`), the exact parallel Gaussian solution for $\zeta \in (-1, 1)$ is printed as
     $$T(\xi, \zeta, t) = T_b + \left(1 + 4\kappa_\parallel \xi_0^2 t\right)^{-1/2} e^{-\frac{(\xi_0 \xi)^2}{\sqrt{1 + 4\kappa_\parallel \xi_0^2 t}}} (1 + \cos(\pi \zeta))/2,$$
     with $\sqrt{1 + 4\kappa_\parallel \xi_0^2 t}$ rather than $1 + 4\kappa_\parallel \xi_0^2 t$ in the denominator of the Gaussian exponent.
   - *Formal verification*: Theorem `fluxSurfaceExactTempOrig_not_heat_eq` in [`AnalyticTests.lean`](Papers/arxiv_2412_12396/AnalyticTests.lean) proves that at the paper's parameters $(T_b, \kappa_\parallel, \xi_0) = (0.2, 10, 2.5)$, $(\xi, \zeta) = (0, 0)$, and $t = 3 / (4\kappa_\parallel \xi_0^2)$, the printed formula fails $\partial_t T = \kappa_\parallel \partial_\xi^2 T$. Theorem `fluxSurfaceExactTemp_satisfies_heat_eq` proves that replacing $\sqrt{1 + 4\kappa_\parallel \xi_0^2 t}$ by $1 + 4\kappa_\parallel \xi_0^2 t$ in the exponential denominator yields an exact solution for all $\zeta \in (-1, 1)$ and $1 + 4\kappa_\parallel \xi_0^2 t > 0$.

3. **Appendix A, Eq. (A.7b), line 830 (Non-dimensional parallel conductivity exponent)**:
   - *Source text*: In `Anisotropic_CG_SUPG.tex:830`, the non-dimensionalized parallel ion thermal conductivity is printed as
     $$\kappa_{i_\parallel} = \frac{3.9 n_0 T_0 \tau_{i_0}}{m_i} \tilde{T}^{3/2} = \kappa_{i_{\parallel 0}} \tilde{T}^{3/2}.$$
     Substituting $\tau_i = \tau_{i_0} \tilde{n}^{-1} \tilde{T}^{3/2}$, $n_i = n_0 \tilde{n}$, and $T_i = T_0 \tilde{T}$ into $\kappa_{i_\parallel} = 3.9 n_i T_i \tau_i / m_i$ yields $\tilde{T}^{5/2}$ rather than $\tilde{T}^{3/2}$.
   - *Formal verification*: Theorem `braginskiiKappaPar_nondim_erratum_counterexample` in [`AnalyticTests.lean`](Papers/arxiv_2412_12396/AnalyticTests.lean) gives an explicit counterexample at $\tilde{n} = 1$, $\tilde{T} = 4$, while `braginskiiKappaPar_nondim` proves $\kappa_{i_\parallel} = \kappa_{i_{\parallel 0}} \tilde{T}^{5/2}$.

## Source & Attribution

- **Title**: *An accurate SUPG-stabilized continuous Galerkin discretization for anisotropic heat flux in magnetic confinement fusion*
- **Author(s)**: Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang
- **Copyright**: Copyright © 2024 Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12396 (`arXiv:2412.12396v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This directory contains a complete Lean 4 formalization of the mathematical definitions, variational formulations, consistency proofs, block-matrix Schur-complement properties, analytic test solutions, and Braginskii non-dimensionalization identities in `arXiv:2412.12396` (`Anisotropic_CG_SUPG.tex`, submitted 2024-12-16).

- [`Papers/arxiv_2412_12396.lean`](Papers/arxiv_2412_12396/): Top-level umbrella module re-exporting all submodules under `Papers.arxiv_2412_12396`.
- [`Operators.lean`](Papers/arxiv_2412_12396/Operators.lean): Continuous anisotropic heat-conduction equation (Eqs. (2.1a)–(2.1b)), unit magnetic field direction $\mathbf{s} = \mathbf{B} / |\mathbf{B}|$, parallel/perpendicular gradient decomposition, primal CG (Eq. (2.7)) and standard mixed CG (Eq. (2.9)) weak formulations, SUPG operators $\mathcal{M}_u, \mathcal{M}_f, \mathcal{G}_\parallel$ (Definition 3.1, Eqs. (3.6a)–(3.7)), and the SUPG stabilization parameter $\tau$ (Eq. (3.15)) with positivity, upper bounds, and asymptotic limits as $\Delta t \to 0$ and $\Delta x \to 0$.
- [`Consistency.lean`](Papers/arxiv_2412_12396/Consistency.lean): Integration-by-parts identities on Gauss–Green domains, weak consistency of the primal and standard mixed CG schemes, advective SUPG energy dissipation (Eq. (3.1)), the SUPG-stabilized mixed CG method (Definition 3.2, Eqs. (3.8a)–(3.8b)), the auxiliary equation reformulation (Eq. (3.9)) and reduced temperature residual (Eq. (3.11)), **Proposition 3.1** establishing strong consistency of the SUPG-stabilized discretization, the simplified alternative mixed SUPG formulation (Remark 3.1, Eq. (3.16)), conservative time-rate invariance when $1 \in V_h$ (Footnote 2), and an explicit 3D Euclidean ball realization.
- [`BlockMatrix.lean`](Papers/arxiv_2412_12396/BlockMatrix.lean): $2 \times 2$ block saddle-point matrices and Schur complements for the standard mixed CG discretization (Eqs. (3.3)–(3.4)), discontinuous-Galerkin upwind variant (Eq. (3.5)), and SUPG-stabilized mixed CG discretization (Eqs. (3.13)–(3.14)), including LDU block factorizations, determinant formulas, symmetry and symmetric positive definiteness of the standard mixed and DG Schur complements, finite-element Galerkin stiffness/mass identifications, convergence of the SUPG block system to the standard mixed block system as boundary $\tau \to 0$, and concrete $2 \times 2$ witnesses demonstrating strict asymmetry of the SUPG Schur complement.
- [`AnalyticTests.lean`](Papers/arxiv_2412_12396/AnalyticTests.lean): Section 4 analytic test solutions and diagnostic quantities — 1D Fourier series verification (Eq. (4.1)), relative $L^2$ error (Eq. (4.2)), magnetic flux-surface Gaussian exact solution (Eq. (4.4)), smooth tokamak parallel-conductivity limiter and flux-aligned steady-state invariance (Eq. (4.6)), relative total available temperature (Eq. (4.7)), axisymmetric tokamak perturbation forcing (Eqs. (4.8)–(4.9)), and Appendix A Braginskii collisional time, gyrofrequency, thermal conductivity scaling laws, and non-dimensionalized temperature equation (including Eq. (A.7b)), together with formal counterexamples and repairs for three typographical slips in the source preprint (see [Formalization Notes](#formalization-notes)).

## Verification & Scope

- All definitions, theorems, and counterexamples are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.
- Section 4 also presents empirical finite-element convergence plots and linear-solver iteration counts from Firedrake/PETSc/MUMPS simulations; those empirical plots and runtime measurements are experimental observations rather than mathematical theorems.
