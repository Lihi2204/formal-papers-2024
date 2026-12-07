# Formalization of *A collocation heat polynomials method for one-dimensional inverse Stefan problems* (`arXiv:2410.19397v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical and notational discrepancies identified while formalizing Orazbek Narbek, Samat A. Kassabek, and Targyn Nauryz, *A collocation heat polynomials method for one-dimensional inverse Stefan problems* (`arXiv:2410.19397v1`, `Solution_of_the_inverse_Stefan_problems_by_HPM.tex`). All equation numbers below refer to the compiled equation numbers in the preprint PDF (Eqs. (1)–(2) in Section 1, Eqs. (3)–(8) in Section 2, Eq. (9) in Section 4, and Eq. (10) in Section 4.1).

1. **Factorial normalization in the exponential generating series (Section 1, Eq. (2))**:
   - **Preprint statement**: Defines $v_n(x, t) = \sum_{m=0}^{\lfloor n/2 \rfloor} \frac{a^{2m} n!}{m!(n - 2m)!} x^{n - 2m} t^m$ in Eq. (2) and writes the unnumbered Taylor expansion $g(x, t, z) = e^{x z + t a^2 z^2} = \sum_{n=0}^\infty v_n(x, t) z^n$ immediately before Eq. (1).
   - **Mathematical resolution**: With the $n!$ numerator in Eq. (2), the generating series carries the denominator $n!$:
     $$g(x, t, z) = \sum_{n=0}^{\infty} \frac{v_n(x, t)}{n!} z^n$$
     (proved in `PaperLib.PDE.tsum_heatPolynomial_div_factorial`). Without $1 / n!$, at $a = 1$, $x = 1$, $t = 0$, and $z = 1/2$, one has $\sum_{n=0}^\infty v_n(1, 0; 1) (1/2)^n = 2 \neq e^{1/2} = g(1, 0, 1/2; 1)$ (proved in `PaperLib.PDE.tsum_heatPolynomial_unnormalized_ne_heatGenFun`).

2. **Collocation matrix dimension $(N + 1) \times (N + 1)$ vs. $N \times N$ (Section 3)**:
   - **Preprint statement**: Expands $u(x, t) = \sum_{n=0}^N c_n v_n(x, t)$ (unnumbered display at the beginning of Section 3) with $N + 1$ coefficients $c_0, \dots, c_N$, and describes the resulting square algebraic system $\mathbf{A}\mathbf{c} = \mathbf{b}$ as "$N \times N$".
   - **Mathematical resolution**: Because $n$ ranges over $\{0, 1, \dots, N\}$, the unknown coefficient vector has $N + 1$ entries (`Fin (N + 1)`), yielding an $(N + 1) \times (N + 1)$ square system—consistent with Section 4, where the authors note solving a $13 \times 13$ system for $N = 12$ (Example 4.1) and an $11 \times 11$ system for $N = 10$ (Example 4.2).

3. **Similarity factor $\alpha$ in the moving boundary of Example 4.2 (Section 4.2)**:
   - **Preprint statement**: With $a = 1$, the moving-boundary display in Section 4.2 specifies $s(t) = 2 a \sqrt{t + t_0}$ (and $s_0 = 2 a \sqrt{t_0}$) with $t_0 = 0.162558$, $\alpha = 0.620063$, and exact temperature $u(x, t) = 1 - \frac{\operatorname{erf}(x / (2\sqrt{t + t_0}))}{\operatorname{erf}(\alpha)}$ with $u^* = 0$ and $-u_x(s(t), t) = s'(t)$.
   - **Mathematical resolution**: Evaluating $u(x, t)$ at $x = 2\sqrt{t + t_0}$ gives $1 - \operatorname{erf}(1) / \operatorname{erf}(\alpha) \neq 0$ whenever $\alpha \neq 1$. In the classical Neumann self-similar Stefan solution (at $a = 1$), the free boundary includes the factor $\alpha$, namely
     $$s(t) = 2 \alpha \sqrt{t + t_0}, \quad s_0 = 2 \alpha \sqrt{t_0},$$
     where $\alpha > 0$ is the unique positive root of $\sqrt{\pi} \alpha e^{\alpha^2} \operatorname{erf}(\alpha) = 1$ ($\alpha \approx 0.620063$, $t_0 \approx 0.162558$; proved for arbitrary $t_0 > 0$ and exact root $\alpha$ in `Papers.arxiv_2410_19397.existsUnique_neumannRoot` and `Papers.arxiv_2410_19397.example2_isOnePhaseStefanSolution`).

4. **Index range $n \ge 1$, diffusivity scaling, trace target, and trace norm in Theorem 4.1 (Section 4)**:
   - **Preprint statement**: Condition (b) states $|a_n^{(N)}| \le C (e / (2 n t_0))^{n/2}$ "for all $n$" (under the Section 4 standing parameters $a = \lambda = L = \gamma = 1$); condition (a) writes $\lim_{N \to \infty} \|S u_N - r\| = 0$ without specifying the function-space norm on the trace triple; and conclusion (2) writes the target triple as $r = (g(\cdot), \dot{s}(\cdot), f(\cdot))$ (also referring to $r$ as "the product norm").
   - **Mathematical resolution**:
     - Because $n = 0$ appears in the denominator $2 n t_0$, the sub-factorial Widder bound applies for all $n \ge 1$ alongside a uniform bound $|a_0^{(N)}| \le C_0$ at $n = 0$, and generalizes to $|a_n^{(N)}| \le C (e / (2 n a^2 t_0))^{n/2}$ for arbitrary diffusivity $a \neq 0$ (specialized to unit parameters $a = \lambda = L = \gamma = 1$ in `theorem_4_1_unit_params`).
     - To match the moving-boundary Dirichlet condition Eq. (6) ($u(s(t), t) = u^*$), the Stefan condition Eq. (7) ($\partial_x u(s(t), t) = -\frac{L \gamma}{\lambda} s'(t)$, which equals $-s'(t)$ at unit parameters), and the initial condition Eq. (4) ($u(x, 0) = f(x)$), the trace target $r = (g(\cdot), \dot{s}(\cdot), f(\cdot))$ in the preprint is repaired to $r = \bigl(u^*,\, -\frac{L \gamma}{\lambda} s'(\cdot),\, f(\cdot)\bigr)$ (`stefanTraceTarget`).
     - We equip $S u - r$ with the product $L^2$ norm on $(0, T) \times (0, T) \times (0, s(0))$ (`stefanTraceL2Norm`) and establish both uniform convergence on $\overline{D}$ and $L^2(D)$ convergence of $\partial_x^k u_N \to \partial_x^k u$, as well as uniform and $L^2([0, T])$ convergence of the reconstructed boundary heat flux $P_N(t) \to P(t)$ (`theorem_4_1_convergence`).

5. **Left-boundary heat flux sign convention in Examples 4.1 and 4.2 (Section 4.1, Eq. (10), and Section 4.2 vs. Section 2, Eq. (5))**:
   - **Preprint statement**: Eq. (5) defines the left-boundary Neumann heat flux with the outward Fourier minus sign $P(t) = -\lambda \frac{\partial u(0, t)}{\partial x}$, whereas the explicit benchmark formulas in Section 4.1 (Eq. (10)) and Section 4.2 write $P_1(t) = \frac{\partial u_1}{\partial x}(0, t) = -\frac{1}{\sqrt{2}} e^{1 - 1/\sqrt{2} + t/2}$ and $P_2(t) = \frac{\partial u_2}{\partial x}(0, t) = -\frac{1}{\sqrt{\pi (t + t_0)} \operatorname{erf}(\alpha)}$ without the leading minus sign (at $\lambda = 1$).
   - **Mathematical resolution**: `example1Flux` and `example2Flux` formalize the paper's explicit formulas $P_i(t) = \partial_x u_i(0, t)$ verbatim (`example1Temp_flux`, `example2Temp_deriv_zero_eq_flux`), while `example1_isOnePhaseStefanSolution` and `example2_isOnePhaseStefanSolution` verify the direct one-phase Stefan problem (Eqs. (3)–(8)) with Fourier boundary flux $-\lambda \partial_x u_i(0, t) = -P_i(t)$.

## Source & Attribution

- **Title**: *A collocation heat polynomials method for one-dimensional inverse Stefan problems*
- **Author(s)**: Orazbek Narbek, Samat A. Kassabek, Targyn Nauryz
- **Copyright**: Copyright © 2024 Orazbek Narbek, Samat A. Kassabek, Targyn Nauryz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19397v1 (`arXiv:2410.19397v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 development formalizes the mathematical theory of the Collocation Heat Polynomials Method (CHPM) for one-dimensional one-phase inverse Stefan problems presented in `arXiv:2410.19397v1`. All definitions, analytical benchmark verifications, and convergence theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Module Structure

- [`Papers/arxiv_2410_19397/StefanProblem.lean`](Papers/arxiv_2410_19397/StefanProblem.lean):
  - Appell–Rosenbloom–Widder heat generating kernel $g(x, t, z; a) = \exp(x z + t a^2 z^2)$, finite heat-polynomial approximations $u_N(x, t) = \sum_{n=0}^N c_n v_n(x, t; a)$, and exact verification of the 1D heat equation $\partial_t u_N = a^2 \partial_{xx} u_N$ (`deriv_time_heatPolyApprox_eq`).
  - Moving space-time domains $D$, $D^\circ$, and $\overline{D}$, classical direct and inverse one-phase Stefan problem predicates (`IsOnePhaseStefanSolution`, `IsInverseStefanSolution`), and uniqueness of both the temperature field on $\overline{D}$ (`inverseStefan_unique_on_closure`) and the reconstructed left-boundary heat flux $P(t) = -\lambda \partial_x u(0, t)$ (`inverseStefan_oneSidedFlux_unique`, `inverseStefan_flux_unique`) on $(0, T)$.
- [`Papers/arxiv_2410_19397/CollocationMethod.lean`](Papers/arxiv_2410_19397/CollocationMethod.lean):
  - Subinterval-integrated Dirichlet, Stefan Neumann, and initial-condition residuals (`dirichletIntervalResidual`, `stefanIntervalResidual`, `initialIntervalResidual`).
  - Algebraic collocation system $\mathbf{A} \mathbf{c} = \mathbf{b}$ (`chpmMatrix`, `chpmRhs`), closed-form polynomial initial-block entries (`chpmInitialMatrixEntry_eq`), fundamental-theorem Stefan right-hand side entries (`chpmStefanRhsEntry_eq`), and exact equivalence between $\mathbf{A} \mathbf{c} = \mathbf{b}$ and vanishing of all subinterval residuals (`chpmMatrix_mulVec_eq_chpmRhs_iff`).
  - Tikhonov regularization $(\mathbf{A}^{\mathsf{T}} \mathbf{A} + \beta I)\mathbf{c} = \mathbf{A}^{\mathsf{T}} \mathbf{b}$: matrix symmetry (`tikhonovMatrix_transpose`), strict positive definiteness for $\beta > 0$ (`tikhonovMatrix_posDef`), unique invertibility (`tikhonovMatrix_isUnit`), and global variational optimality (`tikhonov_normalEquations_iff_isMinOn`).
- [`Papers/arxiv_2410_19397/BenchmarkExamples.lean`](Papers/arxiv_2410_19397/BenchmarkExamples.lean):
  - Root mean square relative error metrics $\Delta u$ and $\Delta P$ (`rmsRelErrorDomain`, `rmsRelErrorFlux`).
  - Complete analytical verification of Example 4.1 (`example1_isOnePhaseStefanSolution`, `example1_isInverseStefanSolution`) and construction of its globally convergent Widder heat-polynomial expansion (`example1Coeffs`, `example1Coeffs_isWidderStripSeq`, `heatPolySeries_example1Coeffs_eq`).
  - Existence and uniqueness of the Neumann transcendental similarity root $\alpha > 0$ satisfying $\sqrt{\pi} \alpha e^{\alpha^2} \operatorname{erf}(\alpha) = 1$ (`exists_neumannRoot`, `existsUnique_neumannRoot`) and complete analytical verification of Example 4.2 (`example2_isOnePhaseStefanSolution`, `example2_isInverseStefanSolution`).
- [`Papers/arxiv_2410_19397/Convergence.lean`](Papers/arxiv_2410_19397/Convergence.lean):
  - Main convergence theorem (`theorem_4_1_convergence` and unit-parameter specialization `theorem_4_1_unit_params`): under $L^2$ trace convergence $\|S u_N - r\|_{L^2} \to 0$ and uniform Widder coefficient decay $|a_n^{(N)}| \le C (e / (2 n a^2 t_0))^{n/2}$ with $t_0 > T$, establishes exact Widder series representation $u(x, t) = \sum_{n=0}^\infty b_n v_n(x, t; a)$ on $\overline{D}$, coefficient convergence $a_n^{(N)} \to b_n$, uniform and $L^2(D)$ convergence of all spatial derivatives $\partial_x^k u_N \to \partial_x^k u$, and uniform and $L^2([0, T])$ convergence of the reconstructed boundary heat flux $P_N(t) \to P(t)$.
  - Joint non-vacuity instantiation on Example 4.1 (`theorem_4_1_example1_nonvacuous`).

### Scope Notes

- All mathematical definitions, equations, analytical benchmark solutions (Examples 4.1 and 4.2), and Theorem 4.1 are formalized in full.
- Floating-point numerical tables (Tables 1–10) and empirical noise-perturbation plots (Figures 1–5, whose image assets are absent from the arXiv LaTeX archive) are numerical illustrations rather than mathematical theorems and are not reproduced as numerical tables.
- Minor typographical and indexing discrepancies in the preprint are documented in `## Formalization Notes`.
