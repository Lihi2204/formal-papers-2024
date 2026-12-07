# Differential Inversion of the Implicit Euler Method: Symbolic Analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Uwe Naumann, *Differential Inversion of the Implicit Euler Method: Symbolic Analysis* (`arXiv:2409.05445v2`).

## Formalization Notes

### 1. Residual Partial Jacobian Display in Section 2.2

- **Source location**: `paper.tex` (`arXiv:2409.05445v2`), Section 2.2 (`Root Finding (Inner Iteration)`), lines 288–290.
- **Note**: For the nonlinear step residual
  $$F(x_i, x_{i-1}, \Delta t) = x_i - x_{i-1} - \Delta t \cdot G(i \cdot \Delta t, x_i) = 0,$$
  differentiating with respect to $x_i$ is displayed in lines 288–290 as
  $$F'(x_{j,i}, x_{i-1}, \Delta t) = I_n - x_{i-1} - \Delta t \cdot G'(i \cdot \Delta t, x_{j,i}) = 0,$$
  which retains the state vector $-x_{i-1}$ inside an $n \times n$ matrix expression and appends $= 0$ to a matrix required to be invertible in the inner Newton linear system (lines 275–277). Differentiating $F$ with respect to $x_i$ removes the constant $-x_{i-1}$ term and yields the invertible residual Jacobian
  $$\frac{\partial F}{\partial x_i}(x_{j,i}, x_{i-1}, \Delta t) = I_n - \Delta t \cdot G'(i \cdot \Delta t, x_{j,i}),$$
  which also matches the paper's C++ implementation `dFdx` on line 528.
- **Lean counterexample and amended statement (`Papers/arxiv_2409_05445/ImplicitEuler.lean`)**:
  - `eulerResidualJacobian_ne_zero` proves that on any nontrivial state space ($n > 0$), an invertible residual Jacobian cannot equal $0$.
  - `exists_smooth_ode_residual_jacobian_discrepancy` exhibits an explicit smooth ODE right-hand side $G : \mathbb{R} \times \mathbb{R}^1 \to \mathbb{R}^1$, $t = 1 > 0$, $m = 1 > 0$, nonzero initial state $x_0 = (1)$, and exact implicit Euler step root $x_1 = (1)$ where $\frac{\partial F}{\partial x_1}(x_1, x_0, \Delta t) = I_1$ is invertible (hence nonzero) and its $(0, 0)$ entry ($1$) differs from $1 - x_{0,0} - \Delta t \cdot G'(t_1, x_1)_{0,0} = 0$.
  - `jacobianMatrix_eulerResidual_fst` formalizes the exact partial Jacobian identity $\frac{\partial F}{\partial x_i}(y, z, \Delta t) = I_n - \Delta t \cdot G'(t_{i+1}, y)$.

## Source & Attribution

- **Title**: *Differential Inversion of the Implicit Euler Method: Symbolic Analysis*
- **Author(s)**: Uwe Naumann
- **Copyright**: Copyright © 2024 Uwe Naumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05445 (`arXiv:2409.05445v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalizable mathematical definitions, lemmas, theorems, algorithmic equivalences, asymptotic complexity bounds, and analytical convergence properties in `paper.tex` (`arXiv:2409.05445v2`, lines 1–831) are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Composite programs, AD modes, and matrix-free Newton (Section 1)**: Fréchet differentiability and Jacobian chain rule for composite programs $f = f_m \circ \cdots \circ f_1 : \mathbb{R}^n \to \mathbb{R}^n$, reverse-order Jacobian inversion $(f')^{-1} = (f'_1)^{-1} \cdots (f'_m)^{-1}$ (Lemma 1.1), vector tangent and adjoint Algorithmic Differentiation (`tangentAD`, `adjointAD`), and matrix-free factored Newton steps.
- **Implicit Euler discretization and Inverse-Function-Theorem realization (Section 2)**: uniform step size $\Delta t = t / m$, backward finite-difference Taylor truncation bounds, nonlinear step residual $F(x_i, x_{i-1}, \Delta t) = x_i - x_{i-1} - \Delta t \, G(i \Delta t, x_i)$, exact partial Jacobians $\frac{\partial F}{\partial x_i} = I_n - \Delta t \, G'(i \Delta t, x_i)$ and $\frac{\partial F}{\partial x_{i-1}} = -I_n$, inner Newton iteration, and local Inverse-Function-Theorem construction and germ uniqueness (`IsLocalImplicitEulerRealization`).
- **Black-box, partially symbolic, and fully symbolic differential inversion (Section 3)**:
  - Algorithm 3.1 (`blackBoxDiffInverse`): vector tangent AD seeded with $I_n$ followed by linear system solve, proved unconditionally equal to `differentialInverse`.
  - Lemma 3.1 & Algorithm 3.2 (`partiallySymbolicJacobian`, `partiallySymbolicDiffInverse`): forward product factorization $E'(t, m, x_0) = (F'_{x_m})^{-1} \cdots (F'_{x_1})^{-1}$ and LU-factored propagation (`IsMatrixLUFactorization`).
  - Theorem 3.2 & Algorithm 3.3 (`fullySymbolicDiffInverse`): order-reversing identity $(E'(t, m, x_0))^{-1} v = F'_{x_1} \cdots F'_{x_m} v$ evaluated via LIFO stack `jacobianTape` and `popMultiplyTape` without matrix inversions.
  - Adjoint AD duality (`adjointAD_differentialInversion_duality`), exact LIFO tape scalar memory and multiplication counts $m \cdot n^2$, asymptotic $\mathcal{O}(\cdot)$ / $o(\cdot)$ complexity separation across $\mathcal{O}(m \cdot p \cdot n^4)$, $\mathcal{O}(m \cdot n^3)$, and $\mathcal{O}(m \cdot n^2)$, and a concrete non-commuting 2D intended-domain witness.
- **Lotka-Volterra systems and 1,000-step benchmark (Sections 4–5)**: real-analyticity and exact Jacobians for the scalable $n$-species Lotka-Volterra system $\dot{x}_k = x_k(r_k + (Ax)_k)$ and the classic 2D predator-prey reference system, together with an unconditional proof of Picard root existence, quadratic inner-Newton convergence, positive-orthant preservation, residual Jacobian invertibility, local implicit Euler realization, and exact algorithmic equivalence across 1,000 time steps on $[0, 1]$ from $x_0 = (1, 1)^{\mathsf{T}}$. Empirical hardware timing and resident-set-size measurements in Section 5 (`Figures 1–3`) are runtime benchmarks rather than formal mathematical claims and are outside the formal scope.

## Module Overview

- `Papers/arxiv_2409_05445.lean`: top-level module importing and exporting all formalization modules.
- `Papers/arxiv_2409_05445/CompositeProgram.lean`: differential invertibility, ordered finite matrix products and sweeps, composite program chain rule (Lemma 1.1), vector tangent/adjoint AD, and matrix-free Newton steps (Section 1).
- `Papers/arxiv_2409_05445/ImplicitEuler.lean`: implicit Euler discretization, backward difference truncation bounds, step residuals and partial Jacobians, residual-Jacobian discrepancy counterexample, inner Newton iteration, and local IFT realization (Section 2).
- `Papers/arxiv_2409_05445/DifferentialInversion.lean`: Algorithms 3.1–3.3, Lemma 3.1, Theorem 3.2, LIFO Jacobian tape reversal, adjoint AD duality, exact operation/memory counts, asymptotic complexity bounds, and non-commuting 2D witness (Section 3).
- `Papers/arxiv_2409_05445/LotkaVolterra.lean`: $n$-species and 2D Lotka-Volterra systems, Picard contraction, quadratic inner-Newton convergence, 1,000-step trajectory invariant, and local implicit Euler realization (Sections 4–5).
- `Papers/arxiv_2409_05445/ReferenceBenchmark.lean`: instantiation of Algorithms 3.1–3.3, adjoint AD duality, and exact LIFO tape counts on the 1,000-step 2D Lotka-Volterra reference benchmark and scalable $n$-species systems (Sections 4–5).
- `## Formalization Notes`: formalization note on the residual-Jacobian display expression in Section 2.2.
