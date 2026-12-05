# Formalization of *On Generalized Free Electron Laser Equation* (`arXiv:2411.00014v1`)

## Formalization Notes

All citations refer to the compiled LaTeX source `Sintu_1980_=+.tex` of Dharmendra Kumar Singh, *On Generalized Free Electron Laser Equation* (`arXiv:2411.00014v1`).

### 1. Fox–Wright Representation of $k$-Fold Cauchy-Convolution Prabhakar Kernels in `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)`

- **Source location**: `arXiv:2411.00014v1`, compiled source `Sintu_1980_=+.tex`, Section 2, equations `(2.5)` (line 194), `(2.7)` (line 200), `(2.19)` (line 294), and `(2.21)` (line 300).
- **Note**: In `(2.3)` and `(2.17)`, the $k$-th term of the resolvent series arises from the $k$-fold Cauchy convolution of the incomplete Prabhakar kernel $t^{b - 1} E_{\rho, b}^{[c; x]}(i\zeta t^\rho)$ with $t^{a - r - 1}$ (or $t^{a - 1}$), whose Taylor coefficients are $\frac{([c; x]\star k)_m}{m!\,\Gamma(\rho m + \beta)}$ where $([c; x]\star k)_m$ is the $k$-fold discrete Cauchy convolution of $m \mapsto [c; x]_m = \frac{\Gamma(c + m, x)}{\Gamma(c)}$ (`Complex.cauchyConvPrabhakar`). In `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)`, the preprint rewrites this $k$-fold convolution kernel in terms of the single-parameter incomplete Fox–Wright function as
  $$
  \frac{1}{\Gamma(ck)} \, {}_1\overline{\Psi}_1\!\left[\begin{matrix} [ck, 1; xk] \\ (\beta, \rho) \end{matrix} \,\middle|\, i\zeta \mu^\rho \right] = \sum_{m = 0}^{\infty} \frac{\Gamma(ck + m, xk)}{\Gamma(ck)\,\Gamma(\rho m + \beta)} \frac{(i\zeta \mu^\rho)^m}{m!}.
  $$
  For $x > 0$ and $k \ge 2$, the $k$-fold discrete convolution $([c; x]\star k)_m$ does not equal $\frac{\Gamma(ck + m, xk)}{\Gamma(ck)}$. Specifically, at $c = 1$, $x = 1$, $k = 2$, $\rho = 1$, $\beta = 1$, and $z = i\zeta \mu^\rho = 0$ (the $m = 0$ constant term), the true $2$-fold Cauchy-convolution Prabhakar value is
  $$
  ([1; 1]_0)^2 = \left(\frac{\Gamma(1, 1)}{\Gamma(1)}\right)^2 = \mathrm{e}^{-2},
  $$
  whereas the right-hand side evaluates to
  $$
  \frac{\Gamma(2, 2)}{\Gamma(2)\,\Gamma(1)} = (2 + 1)\mathrm{e}^{-2} = 3\mathrm{e}^{-2} \ne \mathrm{e}^{-2}.
  $$
- **Formal verification and adjusted formulation**:
  - Counterexample: `Papers.arxiv_2411_00014.erratum_foxWright_cauchyConv_counterexample` in [`Errata.lean`](Papers/arxiv_2411_00014/Errata.lean).
  - Amended identities: the Fox–Wright form holds identically at $x = 0$ for all $k \ge 1$ (`Papers.arxiv_2411_00014.erratum_foxWright_cauchyConv_repaired_zero_right`, corresponding to Corollaries 2.1 and 2.2) and at $k = 1$ for all $x \ge 0$ (`Papers.arxiv_2411_00014.erratum_foxWright_cauchyConv_repaired_k_one`). Theorems 2.1 and 2.2 in [`RLGeneralizedFEL.lean`](Papers/arxiv_2411_00014/RLGeneralizedFEL.lean) and [`CaputoGeneralizedFEL.lean`](Papers/arxiv_2411_00014/CaputoGeneralizedFEL.lean) are stated directly on the exact Cauchy-convolution series `(2.3)` and `(2.17)`.

### 2. Initial Condition Derivative Order and Index Range in `(2.16)`

- **Source location**: `arXiv:2411.00014v1`, compiled source `Sintu_1980_=+.tex`, Section 2, equation `(2.16)` (line 283).
- **Note**: Equation `(2.16)` prints the initial conditions for the Caputo fractional problem `(2.15)` of order $n - 1 < a \le n$ ($n \ge 1$) as
  $$
  \left.\frac{d^a}{d\mu^a} h(\mu)\right|_{\mu = 0} = a_r, \quad r = 1, \dots, n - 1,
  $$
  writing the fractional order $a$ in place of the integer derivative order $r$ and omitting $r = 0$. When $n = 1$ ($0 < a \le 1$), the index range $r = 1, \dots, n - 1$ is empty; even for $n = 1, a = 1, \omega = 0, \delta = 0$ (the equation $h'(\mu) = 0$ on $(0, 1)$), any constant function satisfies the differential equation and the vacuous $r \in \{1, \dots, 0\}$ condition (as well as $\lim_{\mu \to 0^+} ({}^C D_{0+}^1 h)(\mu) = 0$), so the initial-value problem fails to have a unique solution.
- **Formal verification and adjusted formulation**:
  - Counterexample: `Papers.arxiv_2411_00014.erratum_caputo_init_condition_counterexample` in [`Errata.lean`](Papers/arxiv_2411_00014/Errata.lean), exhibiting $h_0(\mu) = 0$ and $h_1(\mu) = 1$ at $n = 1, a = 1$.
  - Amended formulation: matching the Laplace-transform identity `(1.7)` and the explicit solution `(2.17)`, the initial conditions in Theorem 2.2 ([`CaputoGeneralizedFEL.lean`](Papers/arxiv_2411_00014/CaputoGeneralizedFEL.lean)) are formalized as $\lim_{\mu \to 0^+} h^{(r)}(\mu) = a_r$ for $r \in \{0, \dots, n - 1\}$.

### 3. Source Regularity Requirement for Classical Caputo Differentiability in Theorem 2.2 (`(2.15)`–`(2.17)`)

- **Source location**: `arXiv:2411.00014v1`, compiled source `Sintu_1980_=+.tex`, Section 2, Theorem 2.2, equations `(2.15)` and `(2.17)` (lines 273–288).
- **Note**: Theorem 2.2 assumes only that the inhomogeneous forcing term $g(t)$ is continuous on $[0, T]$ (and of exponential order $e^{\rho\mu}$), while defining the Caputo fractional derivative `(1.6)` via ${}_0^c D_t^a h(t) = \frac{1}{\Gamma(n - a)} \int_0^t (t - u)^{n - a - 1} h^{(n)}(u)\,du$, which requires $h$ to be $n$-times differentiable on $(0, T)$. In `(2.17)`, the inhomogeneous contribution is $\delta \int_0^\mu \aleph(\mu - t) g(t)\,dt = \delta (I_{0+}^a g)(\mu) + \delta \omega (I_{0+}^{2a + b} g)(\mu) + \cdots$. When $n - 1 < a < n$ and $\delta \ne 0$, continuity of $g$ on $[0, T]$ alone does not ensure that $I_{0+}^a g \in C^n((0, T))$. Specifically, at $n = 1, a = 1/2, b = 1, c = 1, \omega = 0, \rho = 1, x = 0, \zeta = 0, a_0 = 0, \delta = 1, T = 1$, the function $g(t) = \max(0, t - 1/2)^{1/4}$ is continuous on $[0, 1]$, yet the candidate solution `(2.17)` equals $(I_{0+}^{1/2} g)(\mu) = \frac{B(1/2, 5/4)}{\Gamma(1/2)} \max(0, \mu - 1/2)^{3/4}$, which is not differentiable at $\mu = 1/2 \in (0, 1)$.
- **Formal verification and adjusted formulation**:
  - Counterexample: `Papers.arxiv_2411_00014.erratum_caputo_source_regularity_counterexample` in [`Errata.lean`](Papers/arxiv_2411_00014/Errata.lean), proving `ContinuousOn g (Set.Icc 0 1)` together with `¬ DifferentiableAt ℝ (caputoFELSolution 1 (1 / 2) 1 1 0 1 0 0 (fun _ ↦ 0) 1 g) (1 / 2)`.
  - Amended formulation: `caputoFELSolution_solves` and `existsUnique_caputoFELSolution` in [`CaputoGeneralizedFEL.lean`](Papers/arxiv_2411_00014/CaputoGeneralizedFEL.lean) include the explicit regularity hypothesis $\delta = 0 \lor a = n \lor g \in C^n([0, T])$, under which $h \in C([0, T]) \cap C^n((0, T))$ with $h^{(n)} \in L^1(0, T)$ holds unconditionally.

## Source & Attribution

- **Title**: *On Generalized Free Electron Laser Equation*
- **Author(s)**: Dharmendra Kumar Singh
- **Copyright**: Copyright © 2024 Dharmendra Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00014 (`arXiv:2411.00014`, version `arXiv:2411.00014v1`); arXiv `math.CA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, operational identities, and main theorems of Dharmendra Kumar Singh, *On Generalized Free Electron Laser Equation* (`arXiv:2411.00014v1`, compiled TeX source `Sintu_1980_=+.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Incomplete Special Functions & Convolution Kernels (Section 1)**: lower and upper incomplete Gamma functions and incomplete Pochhammer symbols `(1.12)`–`(1.14)`; upper and lower incomplete Prabhakar / Mittag-Leffler functions `(1.12)`–`(1.13)` with their one-sided Laplace transforms `(1.8)` and $k$-fold Cauchy-convolution powers; and incomplete Fox–Wright functions `(1.15)`–`(1.16)` with the incomplete-Pochhammer series representation and entireness condition `(1.17)`.
- **Unified Fractional Derivatives & Laplace Operational Calculus (Section 1)**: Riemann–Liouville fractional integral and derivative `(1.2)`–`(1.4)` and Caputo fractional derivative `(1.6)` of order $n - 1 < a \le n$ ($n \ge 1$), boundary-defect conversion, power-function formulas, and one-sided Laplace transform formulas `(1.5)` and `(1.7)`.
- **Riemann–Liouville Generalized FEL Initial-Value Problem (Theorem 2.1, `(2.1)`–`(2.6)`)**: existence, explicit series-integral solution `(2.3)`–`(2.4)` / `(2.6)`, Laplace resolvent derivation `(2.8)`–`(2.14)`, and Volterra–Gronwall uniqueness on $(0, T]$ for the generalized FEL integro-differential equation `(2.1)` with upper-incomplete Prabhakar memory kernel $t^{b - 1} E_{\rho, b}^{[c; x]}(i\zeta t^\rho)$.
- **Caputo Generalized FEL Initial-Value Problem (Theorem 2.2, `(2.15)`–`(2.24)`)**: existence, explicit series-integral solution `(2.17)`–`(2.18)` / `(2.20)`, Laplace resolvent derivation `(2.22)`–`(2.24)`, and Volterra–Gronwall uniqueness on $[0, T]$ under unified Caputo initial conditions.
- **Classical Reductions (`(1.1)`, `(1.9)`–`(1.11)`, and `x = 0` specializations)**: specialization at $x = 0$ to the standard Prabhakar kernel and at $(b, c, \rho, x) = (1, 1, 1, 0)$ and $(2, 1, 1, 0)$ to the classical Free Electron Laser equations.

Three mathematical discrepancies identified in the source preprint—concerning the unrestricted Fox–Wright rewrite of $k$-fold Cauchy-convolution kernels for $x > 0, k \ge 2$ in `(2.5)`, `(2.7)`, `(2.19)`, `(2.21)`, the misprinted index range and derivative order in `(2.16)`, and the missing $C^n$ source-regularity condition on $g$ for classical Caputo differentiability in Theorem 2.2—are documented with formal counterexamples and sharp amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2411_00014/Errata.lean).

## Module Structure

### Shared Special-Function Modules (`PaperLib/`)

- [`PaperLib/Analysis/SpecialFunctions/IncompleteGammaPochhammer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/IncompleteGammaPochhammer.lean): complex lower and upper incomplete Gamma functions and incomplete Pochhammer symbols `(1.12)`–`(1.14)`, decomposition `(c)_n = [c; x]_n + {c; x}_n`, and factorial reductions.
- [`PaperLib/Analysis/SpecialFunctions/IncompleteMittagLeffler.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/IncompleteMittagLeffler.lean): upper and lower incomplete Mittag-Leffler / Prabhakar functions `(1.12)`–`(1.13)`, one-sided Laplace transform, and $k$-fold Cauchy-convolution Prabhakar kernels.
- [`PaperLib/Analysis/SpecialFunctions/IncompleteWright.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/IncompleteWright.lean): incomplete Fox–Wright functions ${}_p\overline{\Psi}_q$ and ${}_p\underline{\Psi}_q$ `(1.15)`–`(1.17)`, entireness, reduction to ${}_p\Psi_q$, and series representation.

### Paper Modules (`Papers/arxiv-2411.00014/`)

- [`Papers/arxiv-2411.00014.lean`](Papers/arxiv_2411_00014/): root module re-exporting all formalization modules under `namespace Papers.arxiv_2411_00014`.
- [`Definitions.lean`](Papers/arxiv_2411_00014/Definitions.lean): unified Riemann–Liouville and Caputo fractional derivatives of order $n - 1 < a \le n$, boundary-defect identity, power-function actions, and linearity/subtractivity APIs.
- [`VolterraUniqueness.lean`](Papers/arxiv_2411_00014/VolterraUniqueness.lean): Riemann–Liouville semigroup identity and fractional Volterra–Gronwall uniqueness theorems for homogeneous Riemann–Liouville and Caputo FEL equations.
- [`LaplaceOperational.lean`](Papers/arxiv_2411_00014/LaplaceOperational.lean): incomplete Pochhammer identity `(1.14)`, one-sided Laplace transforms of unified fractional derivatives `(1.5)` and `(1.7)`, and Laplace resolvent identities `(2.8)`–`(2.13)` and `(2.22)`–`(2.23)`.
- [`PowerPrabhakarSeries.lean`](Papers/arxiv_2411_00014/PowerPrabhakarSeries.lean): FEL memory kernel $t^{b-1} E_{\rho,b}^{[c;x]}(i\zeta t^\rho)$, power-weighted Cauchy-convolution Prabhakar series, uniform convergence, continuity, and termwise $C^\infty((0, \infty))$ differentiation.
- [`PowerPrabhakarOperators.lean`](Papers/arxiv_2411_00014/PowerPrabhakarOperators.lean): Riemann–Liouville fractional integrals, unified Riemann–Liouville and Caputo fractional derivatives, and FEL-kernel Volterra convolutions of power-weighted Cauchy-convolution Prabhakar series.
- [`GeneralizedFELKernels.lean`](Papers/arxiv_2411_00014/GeneralizedFELKernels.lean): homogeneous basis functions, resolvent kernel, explicit solution operators `(2.3)` and `(2.17)`, basis differential equations, initial-limit evaluations, and classical FEL kernel reductions `(1.1)`, `(1.9)`–`(1.11)`.
- [`DuhamelOperators.lean`](Papers/arxiv_2411_00014/DuhamelOperators.lean): Duhamel convolution operators with resolvent and tail kernels, continuity on $[0, T]$, Fubini–Beta semigroup laws, and $C^n((0, T))$ differentiability.
- [`RepeatedRLIntegral.lean`](Papers/arxiv_2411_00014/RepeatedRLIntegral.lean): repeated integer-order Riemann–Liouville integrals, Taylor-remainder splits on $C^n([0, T])$, and Caputo fractional inversion on $(0, T)$.
- [`RLGeneralizedFEL.lean`](Papers/arxiv_2411_00014/RLGeneralizedFEL.lean): resolvent Volterra identity and Theorem 2.1 (`rlFELSolution_solves`, `existsUnique_rlFELSolution`) for the Riemann–Liouville generalized FEL problem `(2.1)`–`(2.6)`.
- [`CaputoGeneralizedFEL.lean`](Papers/arxiv_2411_00014/CaputoGeneralizedFEL.lean): Theorem 2.2 (`caputoFELSolution_solves`, `existsUnique_caputoFELSolution`) for the Caputo generalized FEL problem `(2.15)`–`(2.20)`.
- [`GeneralizedFEL.lean`](Papers/arxiv_2411_00014/GeneralizedFEL.lean): umbrella module re-exporting Theorems 2.1 and 2.2.
- [`Errata.lean`](Papers/arxiv_2411_00014/Errata.lean): formal counterexamples and sharp amended statements corresponding to `## Formalization Notes`.
