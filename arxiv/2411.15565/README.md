# Stabilization of Isogeometric Finite Element Method with Optimal Test Functions (`arXiv:2411.15565v1`)

Lean 4 formalization of the model advection–diffusion problems, $L_2$-optimal test functions, least-squares and Galerkin/least-squares formulations, B-spline $L^2$ inverse inequalities, and discrete continuity, coercivity, and well-posedness analysis from Marcin Łoś, Tomasz Służalec, Maciej Paszyński, and Eirik Valseth, *Stabilization of isogeometric finite element method with optimal test functions computed from $L_2$ norm residual minimization* (`arXiv:2411.15565v1`).

## Formalization Notes

The notes below record six mathematical and typographical discrepancies identified between the compiled LaTeX source `arxiv.tex` (`arXiv:2411.15565v1`, M. Łoś, T. Służalec, M. Paszyński, and E. Valseth, *Stabilization of isogeometric finite element method with optimal test functions computed from $L_2$ norm residual minimization*) and the corresponding mathematical statements proved in Lean 4. Every discrepancy below is accompanied by a compiling counterexample on canonical carriers.

---

### 1. Second Advection Partial Derivative in Eq. (1) (Section 2.1)

- **Printed statement**: Equation (1) writes the two-dimensional advection–diffusion equation on $\Omega = (0, 1)^2$ with convection vector $\beta = (\beta_x, \beta_y)$ as
  $$\beta_x \frac{\partial u}{\partial x} + \beta_y \frac{\partial u}{\partial x} - \epsilon\left(\frac{\partial^2 u}{\partial x^2} + \frac{\partial^2 u}{\partial y^2}\right) = 0,$$
  printing $\partial u / \partial x$ in both convection terms instead of $\partial u / \partial y$ in the second term (cf. the unnumbered strong-form PDE at the start of Section 4, which writes $-\varepsilon \Delta u + \beta \cdot \nabla u = f$).
- **Counterexample**: For $\beta = (0, 1)$, $u(x_0, x_1) = x_1$, and $x = (1/2, 1/2) \in (0, 1)^2$, the standard operator gives $(\beta \cdot \nabla u - \varepsilon \Delta u)(x) = 1$, whereas the printed expression evaluates to $0$ (`Papers.arxiv_2411_15565.advectionDiffusionPrintedOp_ne_advectionDiffusionOp_witness` in `Papers/arxiv_2411_15565/ModelProblems.lean`).
- **Formalized statement**: `Papers.arxiv_2411_15565.advectionDiffusionOp` uses $\beta_0 \partial_0 u + \beta_1 \partial_1 u - \varepsilon \Delta u$, while `advectionDiffusionPrintedOp` preserves the printed expression for comparison.

---

### 2. Non-Zero Right-Hand Side of the First Model Problem (Section 2.1.1, Eq. (2))

- **Printed statement**: Section 2.1.1 states that for $\Omega = (0, 1)^2$, $\beta = (1, 1)$, and homogeneous Dirichlet boundary conditions $g = 0$, the exact solution of the homogeneous advection–diffusion equation (Eq. (1)) is $u_{\mathrm{exact}}(x_1, x_2) = \phi_\varepsilon(x_1)\phi_\varepsilon(x_2)$ with $\phi_\varepsilon(t) = t + \frac{\exp(t/\varepsilon) - 1}{1 - \exp(1/\varepsilon)}$.
- **Counterexample**: By the divergence theorem (`Papers.arxiv_2411_15565.homog_advectionDiffusionOp_eq_zero`), any $C^2$ solution of $(\partial_0 + \partial_1 - \varepsilon \Delta) u = 0$ on $(0, 1)^2$ with $u|_{\partial [0, 1]^2} = 0$ vanishes identically on $(0, 1)^2$. Since $\phi_\varepsilon' - \varepsilon \phi_\varepsilon'' = 1$, the function $u_{\mathrm{exact}}(x_0, x_1) = \phi_\varepsilon(x_0)\phi_\varepsilon(x_1)$ instead solves the inhomogeneous problem
  $$(\partial_0 + \partial_1 - \varepsilon \Delta) u_{\mathrm{exact}}(x_0, x_1) = \phi_\varepsilon(x_0) + \phi_\varepsilon(x_1) > 0 \quad \text{on } (0, 1)^2$$
  (`Papers.arxiv_2411_15565.advectionDiffusionOp_firstModelExact` and `advectionDiffusionOp_firstModelExact_ne_zero_witness` in `Papers/arxiv_2411_15565/ModelProblems.lean`).
- **Formalized statement**: `advectionDiffusionOp_firstModelExact` proves the exact inhomogeneous PDE identity $(\partial_0 + \partial_1 - \varepsilon \Delta) u_{\mathrm{exact}}(x) = \phi_\varepsilon(x_0) + \phi_\varepsilon(x_1)$, alongside `firstModelExact_eq_zero_on_frontier` for homogeneous boundary values.

---

### 3. Exponent Parenthesization in Eq. (2) (Section 2.1.1)

- **Printed statement**: Equation (2) writes the second factor of $u_{\mathrm{exact}}(x_1, x_2)$ as
  $$x_2 + \frac{\exp(\frac{x_2}{\epsilon} - 1)}{1 - \exp(\frac{1}{\epsilon})}$$
  with $- 1$ inside the exponential rather than $\exp(x_2 / \epsilon) - 1$.
- **Counterexample**: At $\varepsilon = 1$ and $x_0 = (1/2, 0) \in \partial [0, 1]^2$, the printed formula evaluates to $\phi_1(1/2) \cdot \frac{e^{-1}}{1 - e} \neq 0$, violating $u|_{\partial\Omega} = 0$, and at $x = (1/2, 1/2)$ with $\varepsilon = 1/10$ it fails both the homogeneous PDE and the $f = \phi_\varepsilon(x_0) + \phi_\varepsilon(x_1)$ PDE (`Papers.arxiv_2411_15565.firstModelPrinted_frontier_ne_zero_witness` and `firstModelPrinted_not_homog_lit` in `Papers/arxiv_2411_15565/ModelProblems.lean`).
- **Formalized statement**: `Papers.arxiv_2411_15565.firstModelExact` uses $\phi_\varepsilon(x_0)\phi_\varepsilon(x_1)$ with $\exp(x_i/\varepsilon) - 1$, while `firstModelPrinted` records the literally printed expression.

---

### 4. Cox–de Boor Interval Endpoint and Second Denominator in Eq. (13) (Section 2.3.1)

- **Printed statement**: Equation (13) defines B-spline basis functions by
  $$B_{i,0}(\xi) = 1 \text{ if } \xi_i \le \xi \le \xi_{i+1}, \qquad B_{i,p}(\xi) = \frac{\xi - \xi_i}{\xi_{i+p} - \xi_i} B_{i,p-1}(\xi) + \frac{\xi_{i+p+1} - \xi}{\xi_{i+p+1} - \xi_i} B_{i+1,p-1}(\xi),$$
  using a closed interval $\xi_i \le \xi \le \xi_{i+1}$ at degree $0$ and $\xi_{i+p+1} - \xi_i$ in the second denominator at degree $p \ge 1$.
- **Counterexample**: On the uniform knot sequence $\xi_j = j$, the closed degree-$0$ indicator double-counts interior knots ($\sum_{i=0}^2 B_{i,0}(1) = 2 \neq 1$), and the degree-$1$ recursion with denominator $\xi_{i+2} - \xi_i$ sums to $3/4 \neq 1$ at $\xi = 3/2$ (`Papers.arxiv_2411_15565.bsplinePrinted_zero_not_partition` and `bsplinePrinted_one_not_partition` in `Papers/arxiv_2411_15565/ErikssonJohnsonAndSplines.lean`).
- **Formalized statement**: All B-spline partition-of-unity and polynomial-piece theorems use the standard half-open base case $\xi_i \le \xi < \xi_{i+1}$ and second denominator $\xi_{i+p+1} - \xi_{i+1}$ from `PaperLib.NumericalAnalysis.Approximation.BSpline`, while `bsplinePrinted` records the printed formula.

---

### 5. Diffusion Sign and $\beta_y$ Term in the SUPG Residual (Section 2.5, Eq. (17))

- **Printed statement**: Below Eq. (17), the strong-form residual in the SUPG stabilization term $(R(u_h), \tau \beta \cdot \nabla v_h)$ is printed as $R(u) = \frac{\partial u}{\partial x} + \epsilon \Delta u$, with $+\epsilon \Delta u$ instead of $-\epsilon \Delta u$ and without $\beta_y \frac{\partial u}{\partial y}$.
- **Counterexample**: For $\beta = (1, 0)$, $u(x_0, x_1) = x_0^2$, and $x = (0, 0)$, the PDE operator yields $(\beta \cdot \nabla u - \varepsilon \Delta u)(0, 0) = -2\varepsilon$, whereas the printed residual evaluates to $+2\varepsilon$ (`Papers.arxiv_2411_15565.supgPrintedResidual_ne_advectionDiffusionOp_witness` in `Papers/arxiv_2411_15565/OptimalTesting.lean`).
- **Formalized statement**: `Papers.arxiv_2411_15565.supgForm` uses the consistent PDE residual `advectionDiffusionOp ε β u = β · ∇u - ε Δu`.

---

### 6. Dimensional Factor in the Intermediate Laplacian-to-$H^2$ Bound (Section 4, Lemma 1)

- **Printed statement**: In the proof of Lemma 1 (Section 4, Eq. (26)), the first step writes
  $$\|\Delta v_h\|_{L_2}^2 \le |\nabla v_h|_{H^1}^2 = \sum_{k=1}^d |\partial_k v_h|_{H^1}^2$$
  without the dimensional Cauchy–Schwarz factor $d$ (which gives $\|\Delta v_h\|_{L^2}^2 \le d \sum_{k=1}^d |\partial_k v_h|_{H^1}^2$ in $d$ spatial dimensions).
- **Counterexample**: For $d = 2$ and $v(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ on $[0, 1]^2$, one has $\Delta v \equiv 2$ so $\|\Delta v\|_{L^2([0, 1]^2)}^2 = 4$, whereas $\sum_{k=0}^1 \|\nabla(\partial_k v)\|_{L^2([0, 1]^2)}^2 = 1 + 1 = 2 < 4$ (`Papers.arxiv_2411_15565.laplacian_sq_le_grad_h1_printed_false_witness` in `Papers/arxiv_2411_15565/InverseInequality.lean`).
- **Formalized statement**: `Papers.arxiv_2411_15565.laplacian_sq_le_sum_norm_spatialGrad_partialDeriv_sq` includes the sharp dimensional factor $d$, yielding the inverse constant $C = \max(1, 2\sqrt{3}\,d\,(p - 1)^2) > 0$ (which also covers $p \in \{0, 1\}$ where $p - 1 = 0$) in `laplacian_l2_inverse_ineq` and `boxL2NormSq_laplacian_le_inverse`.

## Source & Attribution

- **Title**: *Stabilization of isogeometric finite element method with optimal test functions computed from $L_2$ norm residual minimization*
- **Author(s)**: Marcin Łoś, Tomasz Służalec, Maciej Paszyński, Eirik Valseth
- **Copyright**: Copyright © 2024 Marcin Łoś, Tomasz Służalec, Maciej Paszyński, Eirik Valseth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15565 (`arXiv:2411.15565v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, and main stability theorems of `arXiv:2411.15565v1` are formalized inside `namespace Papers.arxiv_2411_15565` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **In formal scope**:
  - The 2D advection–diffusion PDE on $\Omega = (0, 1)^2$ and $\Omega_L = (0, L)^2$, homogeneous Dirichlet uniqueness via the divergence theorem, and exact analytical verification of both model problems (Section 2.1).
  - The Cox–de Boor B-spline recursion and the manually adapted ($26$-element geometric) and uniform ($10$- and $4$-element) quadratic $C^1$ clamped knot vectors (Sections 2.3.1–2.3.2).
  - The Bubnov–Galerkin, Petrov–Galerkin residual, $L_2$-optimal test function (with $L^2$ Riesz uniqueness), least-squares, Galerkin/least-squares (derived via Green's first identity), and SUPG bilinear forms (Sections 2.2–2.5 and Section 4).
  - Complete self-contained proofs of the 1D Legendre–Markov polynomial inverse inequality ($\|P'\|_{L^2(0,1)}^2 \le 12 p^4 \|P\|_{L^2(0,1)}^2$), uniform B-spline piece degree bounds, multidimensional gradient inverse inequality ($\|\nabla v\|_{L^2((0,L)^d)}^2 \le (2\sqrt{3d}\,p^2 / h)^2 \|v\|_{L^2((0,L)^d)}^2$), and Laplacian $L^2$ inverse inequality (Section 4, Lemma 1).
  - Continuity (Section 4, Lemma 2), coercivity in the weighted graph norm (Section 4, Theorem 1), Babuška inf–sup / Lax–Milgram discrete well-posedness, and a non-vacuous instantiation on a 2D quadratic bubble trial space.
- **Outside formal scope**: Floating-point finite-element simulation runs, solution plots, and relative $L^2$/$H^1$ error tables (Tables 1–12 in Sections 2.3.1–2.5.1 and Section 3) are empirical numerical benchmarks rather than formal mathematical theorems.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_15565.lean` | All | Root umbrella module re-exporting all five formalization files |
| `Papers/arxiv_2411_15565/ModelProblems.lean` | Section 2.1 | Unit square domain, `advectionDiffusionOp`, `homog_advectionDiffusionOp_eq_zero`, `firstModelExact`, and Formalization notes 1–3 witnesses |
| `Papers/arxiv_2411_15565/ErikssonJohnsonAndSplines.lean` | Sections 2.1.2, 2.3.1–2.3.2 | `erikssonJohnsonExact` (PDE, boundary values, positivity, monotonicity, $L^1$ bound), `adapted26Knot`, `uniform10Knot`, `uniform4Knot`, and Note 4 witnesses |
| `Papers/arxiv_2411_15565/OptimalTesting.lean` | Sections 2.2–2.5, 4 | `bubnovGalerkinForm`, `petrovGalerkinResidualForm`, `l2OptimalTest` Riesz uniqueness, `leastSquaresForm`, `stabilizedForm` integration-by-parts derivation, `supgForm`, and Note 5 witness |
| `Papers/arxiv_2411_15565/InverseInequality.lean` | Section 4, Lemma 1 | Legendre–Markov 1D polynomial inverse bound, B-spline piece degree, $d$-dimensional gradient and Laplacian $L^2$ inverse inequalities, and Note 6 witness |
| `Papers/arxiv_2411_15565/StabilityAnalysis.lean` | Section 4, Lemma 2 & Theorem 1 | `weightedGraphNorm`, convection skew-symmetry, 2D box Poincaré inequality, `stabilizedForm_continuity`, `stabilizedForm_bounded_below`, Babuška well-posedness, and `bubbleTrialSpace_wellPosed_witness` |
