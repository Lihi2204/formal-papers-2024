# Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models

Formalization in Lean 4 of all theoretical results from `arXiv:2412.08595v2` (2025-06-09) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), under namespace `Papers.arxiv_2412_08595`.

## Formalization Notes

All references below refer to the compiled LaTeX source `template.tex` (`arXiv:2412.08595v2`, dated 2025-06-09).

### 1. Missing Uniform Endpoint-Weight Hypothesis in Corollary `\label{cor:conv_to_quad}`

- **Source location (`arXiv:2412.08595v2`)**: Section 4.3, `template.tex`, lines 1411–1465 (statement lines 1411–1443; proof lines 1445–1465).
- **Description**: Corollary `\label{cor:conv_to_quad}` states that for vectors
  $$c^n_j = \frac{1}{n} \sum_{l=0}^n (\alpha^{(n)}_l)_j f(lh)$$
  with Riemann integrable $f$, if a sequence of degree-$(j-1)$ polynomials $F^{(n)}$ interpolates the interior weights $(F^{(n)}(l/n))_j = (\alpha^{(n)}_l)_j$ for $1 \le l \le n - 1$ and converges uniformly on $[0, 1]$ to $\sqrt{2j-1}\, P_{j-1}(2\cdot - 1)$, then $\|c^n - c(t_n)\| \to 0$. In the proof (line 1447), the argument introduces a uniform bound $\sup_{n,l} (\alpha^{(n)}_l)_j \le C_j$ alongside the uniform bound on $F^{(n)}$. However, because $F^{(n)}$ only interpolates the interior indices $1 \le l \le n - 1$, no hypothesis in the statement of Corollary `\label{cor:conv_to_quad}` constrains the endpoint weights $\alpha^{(n)}_0$ and $\alpha^{(n)}_n$. Without a uniform bound on those endpoint weights, the quadrature sum can diverge as $n \to \infty$.
- **Lean counterexample**: `Papers.arxiv_2412_08595.not_tendsto_quadrature_of_unbounded_endpoint_weight` (`RiemannQuadrature.lean`) exhibits $N = 1$, $T = 1$, $f \equiv 1$, degree-$0$ constant polynomials $F^{(n)} \equiv 1$ interpolating $\alpha^{(n)}_l = 1$ for $1 \le l \le n - 1$, and $\alpha^{(n)}_0 = n^2$, for which $c^n = n + 1 \to \infty$ rather than converging to $\int_0^1 1\,ds = 1$.
- **Formalized statement**: `Papers.arxiv_2412_08595.tendsto_euclidean_quadrature_of_tendstoUniformlyOn` (`RiemannQuadrature.lean`) adds the uniform endpoint-weight bound `∀ j : Fin N, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |alpha n 0 j| ≤ C ∧ |alpha n n j| ≤ C`. For the five HiPPO-LegS schemes, this hypothesis is discharged by `exists_bound_legsMethodWeight_endpoints` (`Discretization.lean`), yielding `tendsto_legsMethodIterate_quadrature` and `tendsto_legsMethodIterate_of_isRiemannIntegrableOn` (`Convergence.lean`).

### 2. Singularity of the Prefix Matrix Products $Q_n$ and $\tilde{Q}_n$ in the Proof of Lemma `\label{lem:numsol_linear}`

- **Source location (`arXiv:2412.08595v2`)**: Section 4.2, proof of Lemma `\label{lem:numsol_linear}`, `template.tex`, line 1192 (and inverse formulas at lines 1204, 1210, 1257, 1269, 1280–1281, 1301, 1309, and Section 5 line 1925).
- **Description**: In the proof of Lemma `\label{lem:numsol_linear}`, the prefix products
  $$Q_n := \prod_{j=1}^{n-1} \Big(I - \frac{1}{j+1} A\Big) \quad (n \ge 2), \qquad \tilde{Q}_n := \prod_{j=1}^n \Big(I - \frac{1}{2j} A\Big) \quad (n \ge 1)$$
  are stated at line 1192 to be invertible alongside $R_n$ and $\tilde{R}_n$, and the inverses $Q_l^{-1}$ and $\tilde{Q}_l^{-1}$ are used in the intermediate telescoping formulas for the forward Euler, bilinear, and approximate bilinear methods. However, $A$ has eigenvalues $\{1, 2, \dots, N\}$, so whenever $N \ge 2$ the $j = 1$ factor $I - \frac{1}{2} A$ has eigenvalue $1 - \frac{2}{2} = 0$. Consequently, for every dimension $N \ge 2$, both $Q_n$ ($n \ge 2$) and $\tilde{Q}_n$ ($n \ge 1$) are singular (non-invertible), whereas $R_n$ and $\tilde{R}_n$ remain invertible for all $N \ge 1$.
- **Lean counterexamples**: `Papers.arxiv_2412_08595.not_isUnit_legsForwardEulerPrefix` and `Papers.arxiv_2412_08595.not_isUnit_legsBilinearPrefix` (`Convergence.lean`) prove `¬ IsUnit` for $Q_n$ ($N \ge 2, n \ge 2$) and $\tilde{Q}_n$ ($N \ge 2, n \ge 1$).
- **Amended proof**: The statement of Lemma `\label{lem:numsol_linear}` itself holds as stated for every $N \ge 1$ and $n \ge 1$ without matrix inversion. `Papers.arxiv_2412_08595.legsMethodIterate_eq_quadrature` (`Discretization.lean`) establishes the exact quadrature weights for all five methods by direct induction on the one-step recurrence in the eigenbasis `legsEigenV`, avoiding $Q_l^{-1}$ and $\tilde{Q}_l^{-1}$ completely (and Lemma `\label{lem:degree_bound}` in `Discretization.lean` follows directly from the resulting scalar weights `legsMethodDiagWeight`).

## Source & Attribution

- **Title**: *Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models*
- **Author(s)**: Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, Ernest K. Ryu
- **Copyright**: Copyright © 2025 Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, Ernest K. Ryu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08595 (`arXiv:2412.08595v2`, 2025-06-09); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, theorems, lemmas, corollaries, counterexamples, and analytical remarks in Sections 2–5 of `template.tex` (`arXiv:2412.08595v2`). Section 6 consists of numerical simulation experiments (Figure 1, whose image files are not distributed in the arXiv source archive) and is outside the formal scope, though non-vacuous $N = 2$ analytical convergence benchmarks on $f(t) = \sqrt{t}$ and $f(t) = 1 + t^3$ are proved in `Convergence.lean`.
- **Indexing convention**: The source preprint uses $1$-based indexing $i, j \in \{1, \dots, N\}$; the formalization uses canonical Lean `0`-based indexing `i : Fin N` (`i.1 ∈ {0, ..., N - 1}`), corresponding to $j = i.1 + 1$ (so $2j - 1 = 2 i.1 + 1$).
- **Statement & proof notes**: Two mathematical discrepancies identified in `arXiv:2412.08595v2` (a missing uniform endpoint-weight hypothesis in `\label{cor:conv_to_quad}`, and a matrix invertibility claim for $Q_n$ and $\tilde{Q}_n$ in the proof of `\label{lem:numsol_linear}`) are recorded with Lean counterexamples and repaired proofs in `## Formalization Notes`.

## Module Overview

| Module | Sections (`template.tex`) | Key Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2412_08595/Defs.lean) | Section 2 & preliminaries | Shifted Legendre polynomials `legsShiftedLegendre`, recurrence `\label{eq:shifted_legen_rel}`, $L^2([0, t])$ orthonormality, HiPPO-LegS matrices `legsMatrixA` ($A$), `legsVecB` ($B$), `legsBasisE1` ($e_1$), eigendecomposition $A = V D V^{-1}$ (`legsEigenV`, `legsEigenVInv`), spectral functional calculus `legsSpectralMap`, generating polynomial `legsSpectralPolyVec`, `IsAbsolutelyContinuousOnIoc`, `HasRightLebesguePointAtZero`, `IsLegSSolution` |
| [RiemannQuadrature.lean](Papers/arxiv_2412_08595/RiemannQuadrature.lean) | Sections 4.3 & 5 | Riemann integrability closure (`sq`, `mul`, `BoundedVariationOn`), weighted Riemann-sum convergence, finite-degree polynomial uniformization, repaired vector quadrature theorem `tendsto_euclidean_quadrature_of_tendstoUniformlyOn`, counterexample `not_tendsto_quadrature_of_unbounded_endpoint_weight`, bounded-variation Riemann-sum bound, and $O(1/n)$ / $O(1/n^2)$ composite trapezoidal bounds (`aveTrapezoidal`) |
| [WellPosed.lean](Papers/arxiv_2412_08595/WellPosed.lean) | Section 3 | Explicit solution `legsDiagSolution` / `legsSolution`, existence and uniqueness (`legsSolution_isLegSSolution`, `exists_unique_isLegSSolution`, `not_exists_isLegSSolution_of_ne`), non-AC counterexample `nonAcCounterexampleInput` on $[0, 1/2]$, $L^2([0, t])$ Legendre projection (`legsSolution_apply_eq_legendre`), $A = -1$ non-uniqueness (`IsNegOneLegSSolution`, `negOneLegS_not_unique`), and right derivative at $0$ (`hasDerivWithinAt_legsSolution_zero`) |
| [Discretization.lean](Papers/arxiv_2412_08595/Discretization.lean) | Sections 2, 4.1, 4.2, 4.3 | Five schemes (`LegSMethod`: `forwardEuler`, `backwardEuler`, `bilinear`, `approxBilinear`, `zoh`), step/iterate/LTE/global-error/convergence-order definitions, 1D approximate bilinear nonzero step-$0$ LTE (`approxBilinear_oneDim_lte_linear_ne_zero`), spectral weights `legsMethodDiagWeight` / `legsMethodWeight`, quadrature representation `legsMethodIterate_eq_quadrature`, uniform endpoint bounds, and fixed-degree interpolation `legsInterpCompPoly` with $O(1/n)$ and bilinear $O(1/n^2)$ rates |
| [Convergence.lean](Papers/arxiv_2412_08595/Convergence.lean) | Sections 4.3 & 5 | Uniform convergence `tendstoUniformlyOn_legsInterpCompPoly`, ODE `smul_deriv_legsSpectralPolyVec`, Riemann-integrable convergence (`isConvergentLegSMethod_of_isRiemannIntegrableOn`), BV $O(1/n)$ and smooth bilinear $O(1/n^2)$ rates (`hasLegSConvergenceOrder_one_of_boundedVariationOn`, `hasLegSConvergenceOrder_two_bilinear_of_contDiffOn`), $\Omega(1/n)$ / $\Omega(1/n^2)$ sharpness lower bounds on $t^2$ / $t^3$, prefix-matrix singularity witnesses (`not_isUnit_legsForwardEulerPrefix`, `not_isUnit_legsBilinearPrefix`), and $N = 2$ witnesses (`hasLegSConvergenceOrder_one_sqrt_two_dim`, `hasLegSConvergenceOrder_two_bilinear_one_add_cube_two_dim`) |

Umbrella import: [../arxiv-2412.08595.lean](Papers/arxiv_2412_08595/).
