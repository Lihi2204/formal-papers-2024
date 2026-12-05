# Compact Finite-Difference Scheme for Some Sobolev-Type Equations with Dirichlet Boundary Conditions (`arXiv:2411.18445v1`)

Lean 4 formalization of the mathematical definitions, spatial-order derivations, local truncation error estimates, semi-discrete and fully discrete von Neumann stability theorems, conservation laws, and exact analytic benchmark solutions from:

> Lavanya V Salian, Samala Rathan, Rakesh Kumar,  
> *"Compact finite-difference scheme for some Sobolev type equations with Dirichlet boundary conditions"*,  
> `arXiv:2411.18445v1` (`math.NA`, 2025-06-04), <https://arxiv.org/abs/2411.18445>.

All declarations live in `namespace Papers.arxiv_2411_18445` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor typographical and truncation-order discrepancies identified in the compiled LaTeX source `LRRmain.tex` of:

> Lavanya V Salian, Samala Rathan, Rakesh Kumar,  
> *"Compact finite-difference scheme for some Sobolev type equations with Dirichlet boundary conditions"*,  
> `arXiv:2411.18445v1`.

All three items are local typographical or exponent slips that do not affect the interior sixth-order scheme, Theorem 2.1, or the von Neumann stability theorems (Theorems 3.1 and 3.2). For each item, a compiling counterexample on the actual discretization objects and the corrected mathematical statement are formalized in `Papers/arxiv_2411_18445/ExactSolutions.lean` and `Papers/arxiv_2411_18445/Defs.lean`.

---

### 1. Typographical Entry in the Boundary First-Derivative Matrix $\mathbf{B}_1$ (`LRRmain.tex:395`)

- **Compiled Location**: `LRRmain.tex`, line 395 (display defining $\mathbf{B}_1$).
- **Issue**: The last row (row $N - 4$) of the $(N - 4) \times (N - 4)$ matrix $\mathbf{B}_1$ corresponds to the one-sided sixth-order stencil for $u'_{N-2}$ written at `LRRmain.tex:366`:
  $$u'_{N-2} = \frac{1}{h} \left( -\frac{1}{20}u_N + \frac{1}{2}u_{N-1} + \frac{1}{3}u_{N-2} - u_{N-3} + \frac{1}{4}u_{N-4} - \frac{1}{30}u_{N-5} \right).$$
  In the matrix display of $\mathbf{B}_1$ at `LRRmain.tex:395`, the coefficient of $u_{N-3}$ at entry $(N - 4, N - 5)$ is printed as $-1/36$ instead of $-1$.
- **Witness & Repair**:
  - Printed matrix: `Papers.arxiv_2411_18445.compact6BoundaryB1Printed` (`Defs.lean`).
  - Corrected matrix: `Papers.arxiv_2411_18445.compact6BoundaryB1` (`Defs.lean`), whose stencil exactness on polynomials of degree $\le 5$ is proved in `compact6FirstRightBoundary_exact_pow` (`StencilOrder.lean`).
  - Counterexample theorem: `Papers.arxiv_2411_18445.erratum_boundaryB1_last_row_discrepancy` (`ExactSolutions.lean:937`), showing at $M = 2$ ($N = 6$) that the printed entry is $-1/36$ whereas the consistent stencil entry is $-1$.

---

### 2. Truncation-Order Exponent for the Six-Point One-Sided Boundary Stencils (`LRRmain.tex:362`)

- **Compiled Location**: `LRRmain.tex`, line 362 (and line 366; one-sided boundary formulas for $u'_3$ and $u'_{N-2}$).
- **Issue**: The text states that the six-point one-sided approximations at $x_3$ and $x_{N-2}$ achieve sixth-order accuracy $\mathcal{O}(h^6)$. Because a six-point one-sided stencil uses six nodal values ($u_1, \dots, u_6$ at $x_3$ and $u_{N-5}, \dots, u_N$ at $x_{N-2}$), it is exact on polynomials of degree $\le 5$, and its leading truncation error is proportional to $h^5 u^{(6)}(x)$ (specifically $\frac{1}{60} u^{(6)}(x_3) h^5 + \mathcal{O}(h^6)$ at $x_3$), which is $\mathcal{O}(h^5)$ rather than $\mathcal{O}(h^6)$.
- **Witness & Repair**:
  - Exactness on polynomials of degree $\le 5$ is proved in `compact6FirstLeftBoundary_exact_pow` and `compact6FirstRightBoundary_exact_pow` (`StencilOrder.lean`), and the exact truncation expansion is given in `compact6FirstLeftBoundary_truncation_eq` (`StencilOrder.lean`).
  - Counterexample theorem: `Papers.arxiv_2411_18445.erratum_oneSidedFirst_order_discrepancy` (`ExactSolutions.lean:949`), evaluating `compact6FirstLeftBoundary` on $u(x) = x^6$ at $x = 0$ for any $h \ne 0$ and proving the error equals $12 h^5 \ne 0$.

---

### 3. Missing Factor of $1/h$ in the Boundary-Corrected Second-Derivative Matrix Equation (`LRRmain.tex:410`)

- **Compiled Location**: `LRRmain.tex`, line 410 (matrix form of the boundary-modified Compact6 second-derivative approximation).
- **Issue**: Comparing `LRRmain.tex:404–405` (where the second-derivative compact stencil has $1/h^2$ on the right-hand side) and `LRRmain.tex:445` (where $\mathbf{A}_2^{-1}\mathbf{B}_2$ is multiplied by $1/h^2$), the intermediate display at `LRRmain.tex:410` omits one factor of $1/h$ and prints $\mathbf{A}_2 \mathbf{u}'' = \frac{1}{h}(\mathbf{B}_2 \mathbf{u}^n + \mathbf{C}_2^n)$ instead of $\mathbf{A}_2 \mathbf{u}'' = \frac{1}{h^2}(\mathbf{B}_2 \mathbf{u}^n + \mathbf{C}_2^n)$.
- **Witness & Repair**:
  - Corrected operators: `compact6BoundaryA2`, `compact6BoundaryB2`, and `compact6BoundaryC2` (`Defs.lean`), together with `isUnit_compact6BoundaryA2`.
  - Counterexample theorem: `Papers.arxiv_2411_18445.erratum_boundaryA2_scaling_discrepancy` (`ExactSolutions.lean:967`), evaluating on the quadratic $u(x) = x^2$ at $M = 3$ ($N = 7$) and $h = 1/2$, where the printed $1/h$ prefactor produces $1 \ne 2 = u''(1/2)$ while the consistent $1/h^2$ prefactor yields $2$.

## Source & Attribution

- **Title**: Compact finite-difference scheme for some Sobolev type equations with Dirichlet boundary conditions
- **Authors / Creators**: Lavanya V Salian, Samala Rathan, Rakesh Kumar
- **Identifier & URL**: `arXiv:2411.18445v1` — <https://arxiv.org/abs/2411.18445>
- **Copyright Notice**: Copyright © 2025 Lavanya V Salian, Samala Rathan, Rakesh Kumar
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2411_18445.lean` constitute an AI-generated Lean 4 adaptation translating the mathematical definitions, lemmas, theorems, remarks, and exact analytic examples from `LRRmain.tex` into formalized Lean 4 statements and proofs. Minor source typographical discrepancies in boundary-matrix entries and one-sided stencil order are documented with compiling counterexamples and repaired formulations in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization or its authors by Lavanya V Salian, Samala Rathan, Rakesh Kumar, or arXiv is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2411_18445.lean`](Papers/arxiv_2411_18445/) | Root umbrella re-exporting all five submodules |
| [`Defs.lean`](Papers/arxiv_2411_18445/Defs.lean) | Sobolev-type PDE residuals (`sobolevTypeResidual`, `quasiLinearSobolevResidual`, `linearSobolevResidual`, `linearSobolev2DResidual`, `equalWidthResidual`, `bbmbResidual`), uniform grids, interior and boundary `Compact6` stencils, tridiagonal/pentadiagonal discretization matrices (`compact6A1`, `compact6B1`, `compact6A2`, `compact6B2`, `compact6BoundaryA1`, `compact6BoundaryB1`, `compact6BoundaryA2`, `compact6BoundaryB2`), diagonal dominance and invertibility (`isUnit_compact6A1`, `isUnit_compact6A2`, `isUnit_compact6BoundaryA1`, `isUnit_compact6BoundaryA2`), and von Neumann symbols |
| [`StencilOrder.lean`](Papers/arxiv_2411_18445/StencilOrder.lean) | Monomial exactness up to degree $6$ (`compact6First_exact_pow`, `compact6Second_exact_pow`, boundary stencil exactness) and $\mathcal{O}(h^6)$ spatial truncation error (`compact6First_truncation_isBigO`, `compact6Second_truncation_isBigO`) |
| [`TruncationError.lean`](Papers/arxiv_2411_18445/TruncationError.lean) | Forward-Euler dispersive temporal error (`forwardEuler_sobolev_truncation_isBigO`) and Theorem 2.1 combined $\mathcal{O}(|\tau| + |h|^6)$ local truncation error in stencil form (`compact6_local_truncation_error`) and $\mathcal{A}_1^{-1}, \mathcal{A}_2^{-1}$ matrix-operator form (`compact6_matrix_local_truncation_error`) |
| [`Stability.lean`](Papers/arxiv_2411_18445/Stability.lean) | Fourier symbol bounds (`symbolP_nonpos`, `symbolP_ge_neg_96_div_7`, `symbolQ_eq_zero_iff`), semi-discrete decay estimate Theorem 3.1 (`semiDiscrete_decay_estimate`), fully discrete forward-Euler CFL stability Theorem 3.2 (`compact6_forwardEuler_stability`), sharp advection-free stability threshold (`advectionFree_stability_iff`), pure-advection unconditional instability Remark 3.3 (`pureAdvection_unconditional_instability`), and frozen-coefficient nonlinear flux linearization (`nonlinear_flux_linearization`) |
| [`ExactSolutions.lean`](Papers/arxiv_2411_18445/ExactSolutions.lean) | Exact analytic PDE verification for Examples 1–2 in 1D and 2D (`example1_exact_solves`, `example2D1_exact_solves`, `example2_exact_solves`, `example2D2_exact_solves`), Olver's three Equal Width conservation laws (`ew_conservation_law_1`, `ew_conservation_law_2`, `ew_conservation_law_3`), solitary-wave and undular-bore invariants for Examples 3 and 5 (`ew_solitaryWave_solves`, `ew_solitaryWave_invariants`, `ew_solitaryWave_invariants_numerical`, `undularBore_invariant_rates`, `undularBore_invariant_rates_numerical`), BBMB solitary wave for Example 6 (`bbmb_sech_solves`), and compiling counterexamples for the three formalization notes |

## Scope Notes

- All mathematical definitions, discretization operators, truncation-error theorems, semi-discrete and fully discrete stability results, conservation laws, and exact closed-form solutions in Sections 1–4 of `LRRmain.tex` are formalized.
- Section 4 also contains empirical floating-point simulation tables and error plots (`Figs/*.eps`) for Examples 1–6 (including Example 4, a Riemann-type problem with no closed-form analytic solution); these numerical simulation runs are empirical experiments rather than mathematical theorems.
