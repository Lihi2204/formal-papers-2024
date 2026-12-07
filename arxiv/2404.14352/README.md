# Integration of First-Order ODEs by Jacobi Fields (`arXiv:2404.14352`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields* (`arXiv:2404.14352v2`).

All definitions, propositions, integration procedures, constant-curvature and Schrödinger-type reductions, and illustrative examples from the compiled paper (`01_original.tex`) are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian geometry, differential-form, and ODE carriers. Three local discrepancies in the source text are documented with counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2404_14352.lean`](Papers/arxiv_2404_14352/) — root export umbrella re-exporting all seven modules in `namespace Papers.arxiv_2404_14352`.
- [`Coords.lean`](Papers/arxiv_2404_14352/Coords.lean) — coordinate charts on an open set $U \subseteq \mathbb{R}^2$, partial and directional derivatives, associated vector field $A = \partial_x + \phi \partial_u$, Lie brackets, and Lie point symmetries (`[X, A] = ρ A`).
- [`Pfaffian.lean`](Papers/arxiv_2404_14352/Pfaffian.lean) — first-order ODE solutions $u'(x) = \phi(x, u)$, equivalence with graph integral curves of $A$, the Pfaffian $1$-form $-\phi\,dx + du$, first integrals, and global/local integrating factors.
- [`Surface.lean`](Papers/arxiv_2404_14352/Surface.lean) — the associated Riemannian surface $\mathcal{S} = (U, g)$ with metric matrix $\begin{pmatrix} 1 + \phi^2 & -\phi \\ -\phi & 1 \end{pmatrix}$, orthonormal frame $(A, \partial_u)$, Levi-Civita connection formula, geodesic vector fields ($\nabla_X X = 0$, including $\nabla_A A = 0$), and the Gaussian curvature formula $\mathcal{K} = -\partial_u(A(\phi))$.
- [`JacobiOperators.lean`](Papers/arxiv_2404_14352/JacobiOperators.lean) — relative Jacobi fields $\nabla_X \nabla_X J + \mathcal{K}(g(X, X) J - g(J, X) X) = 0$, trivial relative Jacobi fields $(ax + b)A$, linear operators $\mathfrak{S}(h) = A(h) - \phi_u h$ and $\mathfrak{T}(h) = A(h) + \phi_u h$, Proposition 2.1(a)–(c), and Lie symmetry integrating factors.
- [`SchrodingerODE.lean`](Papers/arxiv_2404_14352/SchrodingerODE.lean) — complete solution characterization of the constant-curvature ODE $\ddot{\delta} + k\delta = 0$ ($k > 0, k = 0, k < 0$) and the linear-ODE Schrödinger equation $\ddot{\delta} - (q' + q^2)\delta = 0$, together with counterexamples and repair for the omitted $A_2 e^{Q(x)}$ family.
- [`Integration.lean`](Papers/arxiv_2404_14352/Integration.lean) — Section 3 frame decomposition $J = \sigma A + \delta \partial_u$, coupled equations $A^2(\sigma) = 0$ and $A^2(\delta) + \mathcal{K}\delta = (\mathfrak{T} \circ \mathfrak{S})(\delta) = 0$, the four-step integration procedure yielding a global smooth integrating factor on a nonempty simply connected open subset, constant-curvature integrability, Schrödinger-type ODE reduction, generalized Schrödinger PDE, and counterexamples to $\mathfrak{T}(\delta)$ as an integrating factor.
- [`Examples.lean`](Papers/arxiv_2404_14352/Examples.lean) — Section 4 Examples 4.1 ($u' = 1/u$), 4.2 ($u' = e^x + \sqrt{2u e^x - e^{2x} - u^2 + 1}$), and 4.3 ($u' = q(x)u + p(x)$), including Gaussian curvatures, non-trivial relative Jacobi fields, non-symmetry proofs, explicit primitives and general solutions, and the counterexample + repair for Example 4.1's stated first integral.

## Summary of Main Results

- **Section 1–2 (`Coords.lean`, `Pfaffian.lean`, `Surface.lean`, `JacobiOperators.lean`)**:
  - `isODESolutionOn_iff_graph_integralCurve`: correspondence between ODE solutions and integral curves of $A$.
  - `isLocalIntegratingFactor_of_isLieSymmetry`, `isIntegratingFactor_of_isLieSymmetry`: Lie point symmetries produce integrating factors $(\eta - \xi\phi)^{-1}$.
  - `assocOrthonormalBasis`, `surfNabla_frame`, `isGeodesicVecField_surfA`, `gaussianCurvature_assocSurface`: orthonormal frame $(A, \partial_u)$, Levi-Civita connection formula, $A$ as a geodesic vector field, and $\mathcal{K} = -\partial_u(A(\phi))$.
  - `isLocalIntegratingFactor_of_opT_eq_zero`, `isIntegratingFactor_of_opT_eq_zero`, `isLocalIntegratingFactor_inv_of_opS_eq_zero`, `isIntegratingFactor_inv_of_opS_eq_zero`, `opT_opS_eq_gaussianCurvature`: Proposition 2.1(a)–(c).
- **Section 3 (`Integration.lean`, `SchrodingerODE.lean`)**:
  - `isRelativeJacobiField_frame_iff`, `isRelativeJacobiField_frame_iff_opT_opS`: coupled Jacobi equations $A^2(\sigma) = 0$ and $(\mathfrak{T} \circ \mathfrak{S})(\delta) = 0$.
  - `integratingFactor_four_cases_of_nonTrivialJacobiField`, `exists_integratingFactor_of_nonTrivialJacobiField`: the four-step integration procedure from any non-trivial relative Jacobi field.
  - `constCurvODE_eq_iff`, `constCurv_jacobiField_sol_iff`, `constCurv_exists_nonTrivialJacobiField`, `constCurv_exists_integratingFactor`: Section 3.1 constant-curvature surfaces.
  - `schrodingerReduction_jacobiField_iff`, `schrodingerReduction_integratingFactor_of_opS_eq_zero`, `schrodingerReduction_integratingFactor_of_opS_ne_zero`, `generalizedSchrodingerPDE_iff_opT_opS_eq_zero`: Section 3.2 Schrödinger-type ODE reduction and generalized Schrödinger PDE.
- **Section 4 (`Examples.lean`, `SchrodingerODE.lean`)**:
  - Example 4.1: `ex1_gaussianCurvature`, `ex1_isRelativeJacobiField_and_nonTrivial`, `ex1_opS_delta`, `ex1_isIntegratingFactor_coordU`, `ex1_mextDeriv_firstIntegral`, `ex1_isODESolutionOn_iff`, `ex1_mlieBracket_and_not_isLieSymmetry`, and `ex1_erratum_counterexample`.
  - Example 4.2: `ex2_gaussianCurvature`, `ex2_jacobiField_and_not_isLieSymmetry`, `ex2_opS_cos`, `ex2_mextDeriv_firstIntegral`, `ex2_mextDeriv_muPrimitive`, `ex2_explicit_solution`, and `ex2_isODESolutionOn_imp_explicit`.
  - Example 4.3: `ex3_gaussianCurvature`, `schrodingerLinearODE_iff`, `ex3_jacobiField_iff`, `ex3_opS_particular`, `ex3_jacobiField_particular`, `ex3_mextDeriv_firstIntegral`, `ex3_isIntegratingFactor`, `ex3_isODESolutionOn_iff`, and `schrodingerLinearODE_paper_formula_incomplete_general` / `schrodingerLinearODE_paper_formula_incomplete_zero`.

## Source & Attribution

- **Title**: *Integration of first-order ODEs by Jacobi fields*
- **Author(s)**: A. J. Pan-Collantes, J. A. Alvarez-Garcia
- **Copyright**: Copyright © 2024 A. J. Pan-Collantes, J. A. Alvarez-Garcia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14352 (`arXiv:2404.14352v2`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following local discrepancies in A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields* (`arXiv:2404.14352v2`, `01_original.tex`), were identified during formalization. Each discrepancy is accompanied by a formally verified counterexample under standard Lean axioms and a repaired formalization of the intended result.

### 1. Operator name in Section 3.2 (`01_original.tex`, line 400)

- **Source statement**: In Section 3.2 (*Relation to Schrödinger equation*), the text refers to "finding the integrating factor $\mathfrak{T}(\delta)$ provided by our method".
- **Discrepancy**: By Step 4(b) of Section 3 (`01_original.tex`, line 360) and Proposition 2.1(a)–(c), the integrating factor produced from a solution $\delta$ of $A^2(\delta) + \mathcal{K}\delta = (\mathfrak{T} \circ \mathfrak{S})(\delta) = 0$ is $\mathfrak{S}(\delta)$ (when $\mathfrak{S}(\delta) \neq 0$) or $\delta^{-1}$ (when $\mathfrak{S}(\delta) = 0$). In general, $\mathfrak{T}(\delta)$ is not an integrating factor.
- **Counterexamples**:
  - `Papers.arxiv_2404_14352.schrodinger_opT_not_integratingFactor_exp` (`Integration.lean`): for $u'(x) = u$ on $\mathbb{R}^2$ (constant curvature $k = -1$) and $\delta(x) = e^x$, $\delta$ solves $\ddot{\delta} - \delta = 0$ with $\mathfrak{S}(\delta) = 0$ (so $\delta^{-1} = e^{-x}$ is a global integrating factor), whereas $\mathfrak{T}(\delta)(x, u) = 2e^x$ satisfies $d(\mathfrak{T}(\delta)(-u\,dx + du)) \neq 0$ and is not a local integrating factor.
  - `Papers.arxiv_2404_14352.schrodinger_opT_not_integratingFactor_sinh` (`Integration.lean`): for $u'(x) = u$ on the simply connected half-plane $\{(x, u) \in \mathbb{R}^2 : x > 0\}$ ($k = -1$) and nowhere-vanishing $\delta(x) = \sinh x$, $\mathfrak{S}(\delta) = e^{-x} \neq 0$ is a global integrating factor, whereas $\mathfrak{T}(\delta) = e^x$ satisfies $d(\mathfrak{T}(\delta)(-u\,dx + du)) \neq 0$ and is not a local integrating factor.
- **Repair**: `Papers.arxiv_2404_14352.schrodingerReduction_integratingFactor_of_opS_eq_zero` and `Papers.arxiv_2404_14352.schrodingerReduction_integratingFactor_of_opS_ne_zero` (`Integration.lean`) formalize the integrating factors $\delta^{-1}$ and $\mathfrak{S}(\delta)$ respectively.

### 2. Missing factor $\frac{1}{2}$ in Example 4.1 (`01_original.tex`, lines 448–450)

- **Source statement**: In Example 4.1 for $u'(x) = \frac{1}{u}$, using the integrating factor $\mu = u$ for $-\frac{1}{u}\,dx + du \equiv 0$, the text gives the first integral $I(x, u) = -x + u^2$ and general solution $-x + u^2 = C$.
- **Discrepancy**: Since $u(-\frac{1}{u}\,dx + du) = -dx + u\,du$, its primitive is $I(x, u) = -x + \frac{1}{2} u^2$ (up to an additive constant), whereas $I_{\mathrm{paper}}(x, u) = -x + u^2$ has $A(I_{\mathrm{paper}}) = -1 + \frac{1}{u}(2u) = 1 \neq 0$ and is not a first integral; correspondingly, $-x + u^2 = C$ does not define solutions of $u'(x) = 1/u$.
- **Counterexample**: `Papers.arxiv_2404_14352.ex1_erratum_counterexample` (`Examples.lean`) proves that $A(-x + u^2) = 1$ everywhere on $U_1 = \{(x, u) : u \neq 0\}$, that $-x + u^2$ is not a first integral of $u'(x) = 1/u$, and that $u(x) = \sqrt{x}$ lies on the level curve $-x + u^2 = 0$ on $(0, \infty)$ without solving $u'(x) = 1/u$ (whereas $u(x) = \sqrt{2x}$ solves $u'(x) = 1/u$).
- **Repair**: `Papers.arxiv_2404_14352.ex1_mextDeriv_firstIntegral` and `Papers.arxiv_2404_14352.ex1_isODESolutionOn_iff` (`Examples.lean`) prove that $I(x, u) = -x + \frac{1}{2} u^2$ satisfies $dI = u(-\frac{1}{u}\,dx + du)$ and characterizes solutions on nonempty preconnected open intervals by $-x + \frac{1}{2} u(x)^2 = C$.

### 3. Incomplete general solution parameterization in Example 4.3 (`01_original.tex`, lines 533–537)

- **Source statement**: In Example 4.3, the solutions of the Schrödinger equation $\ddot{\delta}(x) - (q'(x) + q(x)^2)\delta(x) = 0$ (Eq. (17)) are stated to be $\delta(x) = C_1(H(x) + C_2) e^{Q(x)}$ for $C_1, C_2 \in \mathbb{R}$, where $Q' = q$ and $H' = e^{-2Q}$.
- **Discrepancy**: Because $C_1$ multiplies $H(x)$ and $H' = e^{-2Q} > 0$ prevents $H$ from being constant on any nonempty open interval, the form $C_1(H(x) + C_2) e^{Q(x)}$ omits the one-parameter solution family $\delta(x) = A_2 e^{Q(x)}$ ($A_2 \neq 0$) corresponding to $A_1 = 0$ in the complete two-parameter general solution $\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$.
- **Counterexamples**:
  - `Papers.arxiv_2404_14352.schrodingerLinearODE_paper_formula_incomplete_general` (`SchrodingerODE.lean`): for any nonempty open $s \subseteq \mathbb{R}$ and differentiable $q, Q, H$ with $Q' = q$ and $H' = e^{-2Q}$, $\delta(x) = e^{Q(x)}$ solves Eq. (17) on $s$ yet cannot be written as $C_1(H(x) + C_2) e^{Q(x)}$ on $s$.
  - `Papers.arxiv_2404_14352.schrodingerLinearODE_paper_formula_incomplete_zero` (`SchrodingerODE.lean`): concrete specialization $q = 0$, $Q = 0$, $H(x) = x$, $\delta(x) = 1$ on $\mathbb{R}$.
- **Repair**: `Papers.arxiv_2404_14352.schrodingerLinearODE_iff` and `Papers.arxiv_2404_14352.schrodingerLinearODE_iff_contDiffOn` (`SchrodingerODE.lean`) establish the exact equivalence with $\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$ ($A_1, A_2 \in \mathbb{R}$) on preconnected open sets, and `Papers.arxiv_2404_14352.ex3_jacobiField_iff` (`Examples.lean`) applies this complete parameterization to Example 4.3.
