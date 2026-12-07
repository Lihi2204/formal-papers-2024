# Scaling Limit of the Kuramoto Model on Random Geometric Graphs (`arXiv:2402.15311`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Scaling Limit of the Kuramoto Model on Random Geometric Graphs*
- **Author(s)**: Francisco Cirelli, Pablo Groisman, Ruojun Huang, Hernán Vivas
- **Copyright**: Copyright © 2025 Francisco Cirelli, Pablo Groisman, Ruojun Huang, Hernán Vivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15311 (`arXiv:2402.15311v3`); DOI: https://doi.org/10.1137/24m1641518; SIAM Journal on Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) of every mathematical definition, lemma, proposition, theorem, and corollary in Cirelli, Groisman, Huang, and Vivas (*Scaling Limit of the Kuramoto Model on Random Geometric Graphs*, `arXiv:2402.15311`, `main_black.tex`), including stationarity under the heat equation for the linear-tilt equilibria illustrated numerically in Section 4 (`heatSol_linearTilt_add_const` in [`HeatEquation.lean`](Papers/arxiv_2402_15311/HeatEquation.lean)).

### Formalized Results

1. **Flat Torus, Periodic Tiling & Universal-Covering Lifts ([`TorusLift.lean`](Papers/arxiv_2402_15311/TorusLift.lean))**:
   - Models the flat torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ as `PiLp 2 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))`, fundamental boxes $\Lambda_d = [0, 2\pi]^d$ and $\Lambda'_d = [-1, 2\pi+1]^d$, componentwise reduction $[y] = y \bmod 2\pi$, and closest periodic representatives $x^i_j$.
   - Defines pseudo-periodic functions, linear tilts, continuous twisted states $u_{k,\ell}(x) = k x_\ell \bmod 2\pi$, and proves existence and uniqueness (up to $2\pi\mathbb{Z}$) of continuous lifts and descents for static and time-dependent maps.
2. **Radial Kernel Calculus ([`RadialCalculus.lean`](Papers/arxiv_2402_15311/RadialCalculus.lean))**:
   - Defines the Euclidean unit ball volume $\sigma_d$, radially symmetric interaction kernels $K$ supported in $\overline{B(0, 1)}$, radial moments $\kappa_p$, the canonical normalized unit-ball indicator kernel, the cubic remainder bound $|\sin t - t| \le |t|^3$, and differentiation under the integral sign for shifted kernels.
3. **Pseudo-Periodic Heat Equation & Twisted Basins ([`HeatEquation.lean`](Papers/arxiv_2402_15311/HeatEquation.lean))**:
   - Formalizes local and global $C^{2,\alpha}$ regularity (`IsC2HolderLoc`), constructs the canonical pseudo-periodic solution `heatSol` to $\partial_t u = \frac{\kappa_2}{2d} \Delta u$ via tilt subtraction and the Gaussian Cauchy potential, establishes uniform-in-time spatial $C^1$, $C^2$, and $C^{2,\alpha}$ bounds, proves the periodic parabolic comparison principle and uniqueness, classifies harmonic pseudo-periodic equilibria as twisted states, and formalizes the $L^\infty$ domains of attraction $\mathcal{A}_{k,\ell}$ on both $\mathbb{R}^d$ and $\mathbb{T}^d$.
4. **Kuramoto ODE, Discrete Comparison & Concentration Inequalities ([`KuramotoGraph.lean`](Papers/arxiv_2402_15311/KuramotoGraph.lean))**:
   - Formalizes admissible scaling regimes $\varepsilon_n \to 0$ with $\liminf_{n\to\infty} \varepsilon_n^{d+2} n / \log n = \infty$, existence and uniqueness of global solutions to the homogeneous Kuramoto ODE, the discrete comparison principle, Hoeffding's concentration inequality, and Bernstein inequalities for independent Bernoulli trials.
5. **Nonlocal Sinusoidal Integral Equation ([`IntegralEquationDefs.lean`](Papers/arxiv_2402_15311/IntegralEquationDefs.lean), [`IntegralEquation.lean`](Papers/arxiv_2402_15311/IntegralEquation.lean), [`IntegralLipschitz.lean`](Papers/arxiv_2402_15311/IntegralLipschitz.lean))**:
   - Formalizes the nonlocal operator, periodicity preservation, global existence and uniqueness of pseudo-periodic $C([0, \infty); C^1(\mathbb{R}^d))$ solutions via Bielecki-weighted Banach fixed-point iteration, the nonlocal comparison principle, the $\varepsilon$-uniform spatial Lipschitz bound, and the $O(\varepsilon^{-1})$ time-Lipschitz bound.
6. **Convergence of the Integral Equation to the Heat Equation ([`IntegralToHeat.lean`](Papers/arxiv_2402_15311/IntegralToHeat.lean))**:
   - Proves the $O(\varepsilon^\alpha)$ pointwise-to-Laplacian approximation and uniform $O(\varepsilon^\alpha)$ convergence of `integralSol` to `heatSol` on $[0, T] \times \mathbb{R}^d$.
7. **Torus Random Geometric Graph & Discretization Tail Bound ([`RandomGeometricGraphDefs.lean`](Papers/arxiv_2402_15311/RandomGeometricGraphDefs.lean), [`RandomGeometricGraph.lean`](Papers/arxiv_2402_15311/RandomGeometricGraph.lean), [`DiscretizationTail.lean`](Papers/arxiv_2402_15311/DiscretizationTail.lean))**:
   - Formalizes the uniform probability measure on $\Lambda_d$, torus random geometric graph neighborhoods and weights, the lattice extension identity, Bernstein degree concentration, and the uniform space-time discretization tail bound.
8. **Microscopic-to-Integral Convergence & Main Scaling Limit ([`MicroscopicToIntegral.lean`](Papers/arxiv_2402_15311/MicroscopicToIntegral.lean), [`ScalingLimit.lean`](Papers/arxiv_2402_15311/ScalingLimit.lean))**:
   - Proves the non-asymptotic finite-$n$ concentration bound and almost-sure uniform convergence of the microscopic Kuramoto ODE to `integralSol`.
   - Proves the main scaling-limit theorem (`\label{thm.main}`, `kuramoto_scaling_limit_ae`), its finite-$n$ quantitative concentration form (`kuramoto_scaling_limit_quantitative` for all $\delta \in (0, 1)$ with $\delta$-independent constants), and long-time persistence near continuous twisted states (`\label{cor}`, `kuramoto_twisted_state_persistence_lift_ae` and `kuramoto_twisted_state_persistence_circle_ae`).
9. **Source Statement Discrepancies ([Formalization Notes](#formalization-notes), [`Counterexamples.lean`](Papers/arxiv_2402_15311/Counterexamples.lean))**:
   - Documents two minor discrepancies in `main_black.tex` (the factor of $2$ in the Bernstein exponent at line 462 and the arbitrary-minimizer derivative sign at $t_* = 0$ in the proof of Lemma `max-disc` at lines 991--998) with mechanized counterexamples in [`Counterexamples.lean`](Papers/arxiv_2402_15311/Counterexamples.lean).

### Entrypoint

- Root export module: [`Papers/arxiv_2402_15311.lean`](Papers/arxiv_2402_15311/) (`import Papers.arxiv_2402_15311`).

## Formalization Notes

This section records minor mathematical discrepancies identified in the compiled LaTeX source (`main_black.tex`) of Francisco Cirelli, Pablo Groisman, Ruojun Huang, and Hernán Vivas, *Scaling Limit of the Kuramoto Model on Random Geometric Graphs* (`arXiv:2402.15311`, DOI `10.1137/24m1641518`), together with the corresponding corrected statements and mechanized counterexamples in [`Counterexamples.lean`](Papers/arxiv_2402_15311/Counterexamples.lean).

---

### 1. Constant Factor in the Bernstein Tail Exponent (`\label{bernstein}`, line 462)

- **Source statement (`main_black.tex`, line 462)**:
  $$\mathbb{P}\left(\sup_{x_i \in V}\left|N_i - \frac{\sigma_d \varepsilon^d n}{(2\pi)^d}\right| > \lambda\right) \le 2n \exp\left\{-\frac{2\lambda^2}{\frac{\sigma_d \varepsilon^d n}{(2\pi)^d} + \frac{\lambda}{3}}\right\}, \quad \lambda > 0.$$
- **Discrepancy**: The numerator inside the exponential carries a factor of $2$ rather than $1/2$ in the denominator. The classical Bernstein inequality for independent $\mathrm{Bernoulli}(p)$ trials $X_1, \dots, X_m$ with variance bound $v = m p \ge \sum_{j=1}^m \mathrm{Var}(X_j)$ gives
  $$\mathbb{P}\left(\left|\sum_{j=1}^m (X_j - p)\right| \ge \lambda\right) \le 2 \exp\left(-\frac{\lambda^2}{2(m p + \lambda / 3)}\right).$$
- **Counterexample (`Counterexamples.lean`, `bernstein_source_exponent_false`)**: For a single symmetric $\mathrm{Bernoulli}(1/2)$ random variable ($m = 1$, $p = 1/2$) and deviation threshold $\lambda = 1/2$, we have $\mathbb{P}(|X_1 - 1/2| \ge 1/2) = 1$, whereas the source expression yields
  $$2 \exp\left(-\frac{2(1/2)^2}{1/2 + (1/2)/3}\right) = 2 e^{-3/4} < 1.$$
- **Formalization resolution**: [`KuramotoGraph.lean`](Papers/arxiv_2402_15311/KuramotoGraph.lean) (`bernstein_bernoulli_bound`) and [`RandomGeometricGraph.lean`](Papers/arxiv_2402_15311/RandomGeometricGraph.lean) (`rggDegree_bernstein_bound`) prove the two-sided Bernstein bound with the classical denominator $2(v + \lambda/3)$, which preserves the asymptotic exponential decay rate $O(n e^{-c \varepsilon^d n})$ required throughout the paper.

---

### 2. Arbitrary Minimizer at the First Zero-Crossing Time (`\label{max-disc}`, lines 991--998)

- **Source statement (`main_black.tex`, lines 991--998)**: In the proof of the discrete comparison principle, under $w(0, x_i) \ge 0$ for all $x_i \in V$, the proof defines
  $$t_* := \inf\Big\{t \ge 0 : \min_{x_i \in V} w(t, x_i) < 0\Big\},$$
  chooses an arbitrary index $i_*$ achieving $\min_{x_j \in V} w(t_*, x_j)$, and asserts that $\frac{d}{dt} w(t_*, x_{i_*}) \le 0$.
- **Discrepancy**: When $w(0, x_i) \ge 0$ holds with equality at multiple vertices, $t_*$ can equal $0$, and an arbitrary minimizer $i_*$ at $t_* = 0$ may have positive initial time derivative while another minimizer becomes immediately negative for $t > 0$.
- **Counterexample (`Counterexamples.lean`, `arbitrary_minimizer_deriv_not_nonpos`)**: For $n = 2$ and $w(t, 0) = t$, $w(t, 1) = -t$, we have $w(0, 0) = w(0, 1) = 0 \ge 0$, $t_* = 0$, and index $i_* = 0$ achieves $\min_j w(0, j) = 0$, yet $\frac{d}{dt} w(0, 0) = 1 > 0$.
- **Formalization resolution**: [`KuramotoGraph.lean`](Papers/arxiv_2402_15311/KuramotoGraph.lean) (`discrete_comparison_principle`) proves the discrete comparison principle by extracting a persistent minimizer index along a sequence of times $s_k \downarrow t_*$ via the pigeonhole principle on the finite vertex set, ensuring $\frac{d}{dt} w(t_*, i_*) \le 0$ at $t_*$.
