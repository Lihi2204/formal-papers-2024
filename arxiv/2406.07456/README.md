# fKAN: Fractional Kolmogorov–Arnold Networks with Trainable Jacobi Basis Functions (`arXiv:2406.07456v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, fractional Jacobi neural block (`fJNB`),
Fractional Kolmogorov–Arnold Network (`fKAN`) architectures, and exact analytical benchmark
differential equations from Alireza Afzal Aghaei, *fKAN: Fractional Kolmogorov-Arnold Networks
with trainable Jacobi basis functions* (`arXiv:2406.07456v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Alireza Afzal Aghaei, *fKAN: Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis
functions* (`arXiv:2406.07456v1`). Each discrepancy has a compiling counterexample in
[`ErrataCounterexamples.lean`](Papers/arxiv_2406_07456/ErrataCounterexamples.lean) and a verified corrected statement in
[`JacobiProperties.lean`](Papers/arxiv_2406_07456/JacobiProperties.lean) or [`DifferentialEquations.lean`](Papers/arxiv_2406_07456/DifferentialEquations.lean).

1. **Unsquared $L^2$ norm in the Jacobi orthogonality identity** (`main.tex`, Section 2.3,
   Theorem `\label{thm:domain}`, line 264):
   - *Printed statement*:
     $\langle \mathcal{J}_m^{(\alpha,\beta)}, \mathcal{J}_n^{(\alpha,\beta)} \rangle = \|\mathcal{J}_n^{(\alpha,\beta)}\|_2 \delta_{m,n}$.
   - *Discrepancy & repair*: The right-hand side requires the squared weighted $L^2([-1, 1])$ norm
     $\|\mathcal{J}_n^{(\alpha,\beta)}\|_2^2 = \frac{2^{\alpha+\beta+1}}{2n+\alpha+\beta+1}\frac{\Gamma(n+\alpha+1)\Gamma(n+\beta+1)}{n!\,\Gamma(n+\alpha+\beta+1)}$
     rather than its square root $\|\mathcal{J}_n^{(\alpha,\beta)}\|_2$. For $\alpha = \beta = 0$ and
     $n = 0$, the inner product equals $2 \neq \sqrt{2}$ (`counterexample_orthogonality_unsquared_norm`);
     the exact squared-norm identity is proved in `jacobi_weighted_norm_sq`.

2. **Omitted $1 / \Gamma(1 + \alpha)$ factor in the right-endpoint asymptotic** (`main.tex`,
   Section 2.3, Corollary, line 280):
   - *Printed statement*: $\mathcal{J}_n^{(\alpha,\beta)}(+1) \approx n^\alpha$ for $n \gg 1$.
   - *Discrepancy & repair*: Since $\mathcal{J}_n^{(\alpha,\beta)}(1) = \frac{\Gamma(n + 1 + \alpha)}{n!\,\Gamma(1 + \alpha)}$,
     the large-degree asymptotic is $\mathcal{J}_n^{(\alpha,\beta)}(1) \sim \frac{n^\alpha}{\Gamma(1 + \alpha)}$
     as $n \to \infty$ (agreeing with $n^\alpha$ only when $\Gamma(1 + \alpha) = 1$, i.e., $\alpha \in \{0, 1\}$).
     For $\alpha = 2, \beta = 0$, $\mathcal{J}_n^{(2,0)}(1) / n^2 \to 1 / \Gamma(3) = 1/2 \neq 1$
     (`counterexample_boundary_one_asymptotic_prefactor`, `counterexample_boundary_one_asymptotic_not_one`);
     the exact limit $1 / \Gamma(1 + \alpha)$ for all $\alpha > -1$ is proved in
     `tendsto_jacobi_eval_one_div_rpow`.

3. **Denominator Gamma index in the $m$-th derivative formula** (`main.tex`, Section 2.3,
   Derivative Theorem, line 288):
   - *Printed statement*:
     $\frac{\mathrm{d}^m}{\mathrm{d}\zeta^m}\mathcal{J}_n^{(\alpha,\beta)}(\zeta) = \frac{\Gamma(n + m + 1 + \alpha + \beta)}{2^m \Gamma(m + 1 + \alpha + \beta)} P_{n-m}^{(\alpha+m,\beta+m)}(\zeta)$.
   - *Discrepancy & repair*: Iterating $\frac{\mathrm{d}}{\mathrm{d}\zeta}\mathcal{J}_k^{(\alpha,\beta)}(\zeta) = \frac{k + \alpha + \beta + 1}{2}\mathcal{J}_{k-1}^{(\alpha+1,\beta+1)}(\zeta)$
     $m$ times yields the Pochhammer factor $(n + \alpha + \beta + 1)_m = \frac{\Gamma(n + m + 1 + \alpha + \beta)}{\Gamma(n + 1 + \alpha + \beta)}$,
     so the denominator Gamma argument is $n + 1 + \alpha + \beta$ rather than $m + 1 + \alpha + \beta$.
     At $n = 2, m = 1, \alpha = \beta = 0, \zeta = 1$, the first derivative equals $3$, whereas
     using $\Gamma(m + 1 + \alpha + \beta)$ yields $6 \neq 3$ (`counterexample_derivative_gamma_denominator`);
     the corrected formula is proved in `iteratedDeriv_jacobi`.

4. **Initial derivative condition in the Lane–Emden equation** (`main.tex`, Section 4.2.1,
   line 608):
   - *Printed statement*: $\chi(0) = 1$, $\chi'(0) = 1$.
   - *Discrepancy & repair*: Multiplying the Lane–Emden ODE $\chi''(\zeta) + \frac{2}{\zeta}\chi'(\zeta) + \chi(\zeta)^m = 0$
     by $\zeta$ and taking $\zeta \to 0$ shows that every $C^2$ solution must satisfy $2\chi'(0) = 0$,
     i.e., $\chi'(0) = 0 \neq 1$ (`counterexample_lane_emden_initial_slope_ne_one`), as satisfied by
     both Table 1 benchmark solutions $\chi_0(\zeta) = 1 - \zeta^2/6$ and $\chi_1(\zeta) = \sin(\zeta)/\zeta$
     (`laneEmdenSolZero_initial`, `laneEmdenSolOne_initial`).

5. **Second time derivative in the viscous Burgers diffusion term** (`main.tex`, Section 4.2.2,
   line 641):
   - *Printed statement*:
     $\frac{\partial}{\partial \tau}\chi(\zeta, \tau) + m_0 \chi(\zeta, \tau)\frac{\partial}{\partial \zeta}\chi(\zeta, \tau) - m_1 \frac{\partial^2}{\partial \tau^2}\chi(\zeta, \tau) = 0$.
   - *Discrepancy & repair*: The viscous diffusion term of the one-dimensional Burgers equation is
     $-m_1 \frac{\partial^2}{\partial \zeta^2}\chi(\zeta, \tau)$ (second spatial derivative, rather
     than second time derivative $\frac{\partial^2}{\partial \tau^2}$). Replacing $\partial_\zeta^2 \chi$
     by $\partial_\tau^2 \chi$ produces a nonzero residual on the traveling-wave solution at
     $(m_0, m_1, m_2) = (1, 1/100, 1/10)$ and $(\zeta, \tau) = (1, 0)$
     (`counterexample_burgers_second_time_deriv`).

6. **Sign of the $\tanh$ term in the viscous Burgers traveling-wave profile** (`main.tex`,
   Section 4.2.2, lines 642 and 645):
   - *Printed statement*:
     $\chi(\zeta, \tau) = \frac{m_2}{m_0} + 2\frac{m_1}{m_0}\tanh(\zeta - m_2 \tau)$ (with spatial
     argument printed as $x$ at line 642).
   - *Discrepancy & repair*: For the PDE $\partial_\tau \chi + m_0 \chi \partial_\zeta \chi - m_1 \partial_\zeta^2 \chi = 0$,
     the exact traveling-wave shock profile carries a minus sign before the hyperbolic tangent:
     $\chi(\zeta, \tau) = \frac{m_2}{m_0} - 2\frac{m_1}{m_0}\tanh(\zeta - m_2 \tau)$. With the $+$ sign,
     the spatial Burgers residual evaluates to $\frac{8 m_1^2}{m_0}\tanh(\zeta - m_2 \tau)/\cosh^2(\zeta - m_2 \tau) \neq 0$
     (`burgersPaperSignResidual_eq`, `counterexample_burgers_plus_sign_ansatz`), whereas the $-$ sign
     profile satisfies the PDE identically for all $m_0 \neq 0$ (`burgersTravelingWave_pde`).

## Source & Attribution

- **Title**: *fKAN: Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis functions*
- **Author(s)**: Alireza Afzal Aghaei
- **Copyright**: Copyright © 2024 Alireza Afzal Aghaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07456 (`arXiv:2406.07456v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, corollaries, analytical PDE/ODE/FDE solutions, and formalization notes
counterexamples are proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**:
  - **Jacobi polynomial & shifted fractional Jacobi foundations** (Section 1 Figure 1 and
    Section 2.3): Gauss hypergeometric ${}_2\mathcal{F}_1$ representation, specializations to
    Legendre, Gegenbauer, and Chebyshev polynomials of the first through fourth kinds, the
    Sturm–Liouville eigenvalue equation in both polynomial and self-adjoint forms on $(-1, 1)$,
    the three-term recurrence relation, weighted $L^2([-1, 1])$ orthogonality and exact squared
    norm, reflection symmetry, boundary values and large-degree endpoint asymptotics at $\pm 1$,
    higher-order derivative formulas, localization of all $n$ distinct real roots in $(-1, 1)$,
    affine interval bijections $\varphi_{(d_0, d_1)}$, fractional interval maps
    $\varphi_{(d_0, d_1, \gamma)}$, and orthogonality and root localization for shifted fractional
    Jacobi functions $\mathcal{P}_n^{(\alpha,\beta)}$ on $[0, 1]$.
  - **Fractional Jacobi Neural Block (`fJNB`) and `fKAN` layers** (Sections 2.1–2.2 and Section 3,
    Equation `(1)` and Figures 2–3): Exponential Linear Unit (`ELU`) lower-bound, range,
    continuity, and $C^1$-smoothness at $\kappa = 1$; Sigmoid range confinement in $(0, 1)$;
    unconditional parameter admissibility ($\mathrm{ELU}(\alpha, 1) > -1$,
    $\mathrm{ELU}(\beta, 1) > -1$, $\sigma(\gamma) \in (0, 1)$) and domain invariance
    $\varphi_{(0, 1; \sigma(\gamma))}(\sigma(\zeta)) \in (-1, 1)$; global $C^\infty$-smoothness
    and closed-form analytical backpropagation derivative of `fJNB`; finiteness of the zero set
    (at most $n$ roots) and non-vanishing on both $(-\infty, 0)$ and $(0, \infty)$; global
    boundedness and non-polynomiality for every degree $n \ge 1$; single-degree and multi-degree
    `fKAN` layer definitions, $C^\infty$-regularity, global boundedness, and polynomial-span
    completeness of the Jacobi basis.
  - **Exact analytical benchmark differential equations** (Section 4.2): closed-form solutions,
    initial conditions, residual vanishing, and first positive roots ($\sqrt{6}$ for $m = 0$ and
    $\pi$ for $m = 1$) for the Lane–Emden ordinary differential equation; initial profile and
    traveling-wave solution for the one-dimensional viscous Burgers partial differential equation
    (including both parameter configurations of Figure 5); and the exact cubic solution
    $\chi(\zeta) = \zeta^3$ to the order-$0.3$ Caputo fractional delay differential equation.
- **Empirical training benchmarks**: Numerical training experiments and runtime/accuracy tables on
  synthetic noisy regression, MNIST, Fashion-MNIST, and IMDB datasets (Section 4.1) are
  empirical evaluations rather than mathematical theorems and are outside the theorem scope.

## Module Map

All declarations live inside `namespace Papers.arxiv_2406_07456`.

- `Papers/arxiv_2406_07456.lean` — Root module re-exporting all submodules below.
- [`Papers/arxiv_2406_07456/JacobiProperties.lean`](Papers/arxiv_2406_07456/JacobiProperties.lean) — Hypergeometric
  representation and orthogonal-polynomial hierarchy, Sturm–Liouville equations, three-term
  recurrence, orthogonality and weighted $L^2$ norms, reflection symmetry, boundary evaluations
  and asymptotics, higher-order derivatives, root localization in $(-1, 1)$, and shifted
  fractional Jacobi functions on $[0, 1]$.
- [`Papers/arxiv_2406_07456/FractionalKAN.lean`](Papers/arxiv_2406_07456/FractionalKAN.lean) — `ELU` and Sigmoid activation
  properties, the Fractional Jacobi Neural Block (`fJNB`), parameter admissibility, domain
  confinement, $C^\infty$ smoothness, analytical derivative, zero-count bound, boundedness,
  non-polynomiality, and single-degree / multi-degree `fKAN` architectures.
- [`Papers/arxiv_2406_07456/DifferentialEquations.lean`](Papers/arxiv_2406_07456/DifferentialEquations.lean) — Analytical
  solutions and root verifications for the Lane–Emden ODE ($m = 0, 1$), the 1D viscous Burgers
  PDE, and the order-$0.3$ Caputo fractional delay differential equation.
- [`Papers/arxiv_2406_07456/ErrataCounterexamples.lean`](Papers/arxiv_2406_07456/ErrataCounterexamples.lean) — Concrete
  counterexamples for the six compiled statement discrepancies documented in `## Formalization Notes`.
