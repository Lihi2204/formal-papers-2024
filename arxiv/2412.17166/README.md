# Second-Order Sufficient Optimality Conditions in the Calculus of Variations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William W. Hager, *"Second-order sufficient optimality conditions in the calculus of variations"* (`arXiv:2412.17166v1`, *Journal of Optimization Theory and Applications*, 2025, DOI `10.1007/s10957-025-02639-y`).

## Source & Attribution

- **Title**: Second-order sufficient optimality conditions in the calculus of variations
- **Author**: William W. Hager
- **arXiv E-Print**: [https://arxiv.org/abs/2412.17166](https://arxiv.org/abs/2412.17166) (`arXiv:2412.17166v1`)
- **Published Article**: *Journal of Optimization Theory and Applications* (2025), DOI [https://doi.org/10.1007/s10957-025-02639-y](https://doi.org/10.1007/s10957-025-02639-y)
- **Copyright & License**: Original paper copyright (c) 2024 William W. Hager, licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: This adapted work is provided without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Non-Endorsement**: Adapted (AI-generated Lean 4 formalization) — mathematical definitions, statements, and proofs have been translated and formalized in Lean 4; no endorsement by the original author is implied.

## Overview & Scope

All mathematical definitions, equations, intermediate steps, and results from `arXiv:2412.17166v1` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Variational Formulation & First-Order Necessary Condition (Section 1)**:
   - The Banach spaces $C^1([0, 1])$ and $C_0^1([0, 1])$ equipped with the $C^1$ maximum norm $\|y\|_{C^1} = \max(\|y\|_\infty, \|y'\|_\infty)$.
   - Strict local minimizers of $F(y) = \int_0^1 f(y'(x), y(x), x)\,dx$ over $C_0^1([0, 1])$ and Euler's necessary optimality condition $\frac{d}{dx} f_{y'}(y^*(x)', y^*(x), x) = f_y(y^*(x)', y^*(x), x)$.
   - Second-order Taylor expansion with integral remainder along line segments in $\mathbb{R}^2$.

2. **Quadratic Forms, Legendre Reduction, and Riccati Equation (Section 1)**:
   - The second-variation Hessian quadratic form $\Omega(h) = \int_0^1 (P h'^2 + 2 R h' h + Q_0 h^2)\,dx$ and its integration-by-parts reduction $\Omega(h) = \Gamma(h) = \int_0^1 (P h'^2 + Q h^2)\,dx$ with $Q = Q_0 - R'$ for $R \in C^1([0, 1])$.
   - Legendre's necessary condition $P(x) \ge 0$ on $[0, 1]$ whenever $\Omega \ge 0$ or $\Gamma \ge 0$ on $C_0^1([0, 1])$.
   - Extension of $\Gamma$ to the Sobolev space $H_0^1(0, 1)$ and Legendre's completion-of-the-square identity $\Gamma(h) = \int_0^1 P(x) (h'(x) + \frac{w(x)}{P(x)} h(x))^2\,dx$ for any solution $w$ of the Riccati equation $w' = w^2 / P - Q$.

3. **Jacobi–Euler Equation, Initial-Value Propagator, and Conjugate Points (Sections 1–2)**:
   - The Jacobi–Euler differential equation $(P u')' = Q u$ on closed subintervals $[a, b] \subseteq [0, 1]$, $C^2$ regularity of solutions when $P \in C^1$ is strictly positive and $Q \in C^0$, and the Riccati log-derivative formula $w = -P u' / u$.
   - Global existence and uniqueness for the linear initial-value problem $(P u')' = Q u$, $u(0) = u_0$, $u'(0) = u_1$ on $[0, 1]$, linearity in $(u_0, u_1)$, and characterization of points $a \in (0, 1]$ conjugate to $0$.

4. **Equivalence Theorem and Second-Order Sufficient Optimality Conditions (Sections 2–3)**:
   - **Theorem 1**: For $P \in C^1([0, 1])$ with $P(x) \ge \alpha > 0$ on $[0, 1]$ and $Q \in C^0([0, 1])$, equivalence of:
     - `(C1)` existence of a strictly positive solution $u$ of $(P u')' = Q u$ on $[0, 1]$;
     - `(C2)` existence of a uniformly bounded solution $w$ of the Riccati equation $w' = w^2 / P - Q$ on $[0, 1]$;
     - `(C3)` coercivity $\Gamma(h) \ge \gamma \int_0^1 (h'^2 + h^2)\,dx$ on $H_0^1(0, 1)$ for some $\gamma > 0$;
     - `(C4)` absence of points $a \in (0, 1]$ conjugate to $0$;
     - `(C5)` strict positivity on $(0, 1]$ of the initial-value solution to $(P u')' = Q u$, $u(0) = 0$, $u'(0) = 1$.
   - **Corollary 1**: Second-order sufficient optimality condition showing that $y^* \in C_0^1([0, 1])$ is a strict local minimizer of $F$ in $C_0^1([0, 1])$ whenever $f \in C^2$, $y^*$ solves Euler's equation, $P \in C^1([0, 1])$ is strictly positive, $R \in C^1([0, 1])$, and `(C5)` holds for $Q = Q_0 - R'$, together with the pointwise positive-definite Hessian criterion and the Dirichlet harmonic-oscillator benchmark $F(y) = \int_0^1 \frac{1}{2}(y'^2 - \omega^2 y^2)\,dx$ for $0 < \omega < \pi$.

## Module Structure

| Paper Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, eqs. `(P)`, `(E)`, Taylor remainder | [`Papers/arxiv-2412.17166/FunctionSpaces.lean`](Papers/arxiv_2412_17166/FunctionSpaces.lean) | `c1Submodule`, `c1ZeroSubmodule`, `IsStrictLocalMin`, `variationalObjective`, `variationalObjectiveC1Zero`, `line_taylor_two`, `IsEulerSol`, `isEulerSol_of_isLocalMin` |
| Section 1, eqs. `(Q)`, `(1.8)`, `(Γ)`, `(R)`, `(S)` | [`Papers/arxiv-2412.17166/VariationalForms.lean`](Papers/arxiv_2412_17166/VariationalForms.lean) | `hessianQuadForm`, `reducedQuadForm`, `sobolevQuadForm`, `hessianQuadForm_eq_reducedQuadForm`, `legendre_nonneg_of_hessianQuadForm_nonneg`, `IsPaperRiccatiSol`, `reducedQuadForm_eq_integral_sq_of_riccati`, `sobolevQuadForm_eq_integral_sq_of_riccati` |
| Sections 1–2, eqs. `(EE)`, `(BVP)`, `(IVP)` | [`Papers/arxiv-2412.17166/JacobiEquation.lean`](Papers/arxiv_2412_17166/JacobiEquation.lean) | `IsJacobiSolOn`, `contDiffOn_two_of_isJacobiSolOn`, `isRiccatiSolOn_neg_momentum_div`, `jacobiIVPSol`, `existsUnique_jacobiIVP_Icc`, `IsConjugateToZero`, `jacobiIVPSol_const_oscillator` |
| Sections 2–3, Theorem 1, Corollary 1 | [`Papers/arxiv-2412.17166/OptimalityConditions.lean`](Papers/arxiv_2412_17166/OptimalityConditions.lean) | `HasPositiveJacobiSol`, `HasBoundedRiccatiSol`, `IsCoerciveOnH1Zero`, `HasNoConjugatePointsOnUnit`, `IsPositiveNormalizedIVPSol`, `secondOrderConditions_tfae`, `isStrictLocalMin_of_hessian_posDef`, `isStrictLocalMin_of_positiveNormalizedIVPSol`, `isStrictLocalMin_dirichlet_oscillator_of_lt_pi` |
| Umbrella export | [`Papers/arxiv-2412.17166.lean`](Papers/arxiv_2412_17166/) | Re-exports all four modules in `namespace Papers.arxiv_2412_17166` |
