# Bivariate Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains

Formalization in Lean 4 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following algebraic sign, denominator, and domain adjustments appear relative to the compiled source `Paper.tex` (`arXiv:2402.05434v1`). Each printed algebraic discrepancy is refuted on a concrete nondegenerate example and replaced by its consistent repair in the formalization, and the domain/weight/Jacobian adjustments in Lemmas 3.2, 6.2, and Section 7 are recorded below.

### 1. Second-Degree Triangular Bernstein Polynomial Coefficients (`Paper.tex`, Section 2.2, lines 158–201, Equation (9))

- **Note**: In the expanded formulas for $K_n, M_n, O_n, P_n, T_n, U_n$, every denominator is printed as
  $$(x_{n1}(y_{n2}-y_{n3}) - x_{n2}(y_{n1}-y_{n3}) + x_{n3}(y_{n1}-y_{n3}))^2$$
  (repeating $y_{n1}-y_{n3}$ in the third term instead of $y_{n1}-y_{n2}$ as in $\delta^2$), and line 197 in the numerator of $U_n$ writes
  $$- (2 z_{n1} x_{n2} y_{n3} x_{n3} y_{n2} - 2 z_{n2} x_{n3} y_{n1} x_{n1} y_{n3} - 2 z_{n3} x_{n1} y_{n2} x_{n2} y_{n1})$$
  with minus signs before the second and third cross terms instead of subtracting all three cross terms (with edge-midpoint weights $m_1 = 2 f_{1,1,0}$, $m_2 = 2 f_{1,0,1}$, $m_3 = 2 f_{0,1,1}$).
- **Lean 4 counterexample and formalization**: On the nondegenerate triangle with vertices $(1, 1), (3, 1), (1, 2)$ and constant function $h = 1$, `Papers.arxiv_2402_05434.counterexample_printedBern2_const_one` ([BernsteinApproximation.lean](Papers/arxiv_2402_05434/BernsteinApproximation.lean)) shows that the literal printed expression `printedTriBern2Eval` has nonzero printed denominator $1$ yet evaluates at $(1, 1)$ to $24 \ne 1$ (under both the edge-midpoint weights $m_j = 2$ and unweighted samples $m_j = 1$), whereas `triangleBernsteinApprox T 2 (fun _ ↦ 1) (1, 1) = 1`. The corrected coefficients `triBern2CoeffXX` through `triBern2Const` are proved equal to `triangleBernsteinApprox T 2 h` in `Papers.arxiv_2402_05434.triangleBernsteinApprox_two_eq`.

### 2. Second-Degree Univariate Bernstein FIF Quadrature Formula (`Paper.tex`, Section 4, line 434, Equation (22))

- **Note**: Equation (22) prints the cubic contribution to $M_1$ with a positive sign:
  $$+\frac{\frac{p_N^3 - p_1^3}{3}\sum_{i=1}^{N-1} \alpha_i a_i c_i}{1 - \sum_{i=1}^{N-1} a_i \alpha_i},$$
  whereas Equation (20) (line 415) subtracts $\sum_{i=1}^{N-1} \alpha_i a_i \int_{p_1}^{p_N} B_2(g, p)\,dp$, requiring a negative sign on the cubic term.
- **Lean 4 counterexample and formalization**: On the uniform two-subinterval partition $p = (0, 1/2, 1)$ with $q = (0, 1, 0)$ and $\alpha = (1/2, 1/2)$, `Papers.arxiv_2402_05434.counterexample_printedUnivBern2Integral` ([UnivariateQuadrature.lean](Papers/arxiv_2402_05434/UnivariateQuadrature.lean)) proves that the literal printed formula `printedUnivBern2Integral` evaluates to $-2/3$, whereas the true integral `univBernsteinIntegral hp q α 2` equals $2/3$. The amended formula `univBern2Integral` is proved equal to `univBernsteinIntegral hp q α 2` in `Papers.arxiv_2402_05434.univBernsteinIntegral_two_eq`.

### 3. Denominator Signs in the Metric Weight $\gamma_1$ (`Paper.tex`, Section 6.2, lines 569–570, Lemma 6.1)

- **Note**: Lemma 6.1 defines $\gamma_1$ using $\max\{|f_n| - |\alpha_{n7}||E_n|\}$ and $\max\{|k_n| - |\alpha_{n7}||G_n|\}$ in the denominators (and line 579 upper-bounds $|f_n - \alpha_{n7} E_n|$ by $|f_n| - |\alpha_{n7}||E_n|$, reversing the triangle inequality). Whenever $f_n = 0$ and $|\alpha_{n7}||E_n| > 0$, the printed denominator is strictly negative, making $\gamma_1 < 0$ invalid as a positive metric weight.
- **Lean 4 counterexample and formalization**: On the 4-subtriangle midpoint partition of the triangle $(0, 0), (1, 0), (1/2, 1)$ with data $z(x, y) = x$, vertical scaling factors $\alpha_n = 3/4 \in (0, 1)$, and $\varepsilon_3 = 1/8$, `Papers.arxiv_2402_05434.counterexample_printedBivBern1Weight_neg` ([BivariateBernsteinFIF.lean](Papers/arxiv_2402_05434/BivariateBernsteinFIF.lean)) proves that the literal printed weight `printedBivBern1Weight` equals $-1/2 < 0$. Replacing the denominators by $\max\{|f_n| + |\alpha_{n7}||E_n|\}$ and $\max\{|k_n| + |\alpha_{n7}||G_n|\}$ yields the positive weight `bivBern1Weight` (`bivBern1Weight_pos`), for which hyperbolicity is proved in `Papers.arxiv_2402_05434.lemma_6_1_hyperbolic`.

### 4. Quadratic Term Signs in the Second-Degree Bivariate Quadrature Formula (`Paper.tex`, Section 7, line 675, Equation (31))

- **Note**: After pulling a minus sign in front of the second integral in Equations (30)–(31), line 675 (Equation (31)) writes
  $$- \frac{\sum_{n=1}^{N} \delta_n \iint_D [\alpha_{n7} K_n x^2 - \alpha_{n7} M_n y^2 - \alpha_{n7} O_n x y]\,dx\,dy}{1 - \sum_{n=1}^{N} \delta_n \alpha_{n7}},$$
  retaining minus signs on $\alpha_{n7} M_n y^2$ and $\alpha_{n7} O_n x y$ inside the subtracted numerator and thereby adding rather than subtracting those two integrals.
- **Lean 4 counterexample and formalization**: On the 4-subtriangle midpoint partition of $(0, 0), (1, 0), (0, 1)$ with $z(x, y) = y^2$ and $\alpha_n = 1/2$, `Papers.arxiv_2402_05434.counterexample_printedBivBern2Integral` ([BivariateQuadrature.lean](Papers/arxiv_2402_05434/BivariateQuadrature.lean)) proves that the literal printed formula `printedBivBern2Integral` evaluates to $1/6$, whereas the exact integral `bivBernsteinIntegral P z α 2` equals $1/12$. The amended formula `bivBern2Integral` with $+ \alpha_{n7} M_n y^2 + \alpha_{n7} O_n x y$ inside the subtracted integral is proved equal to `bivBernsteinIntegral P z α 2` in `Papers.arxiv_2402_05434.bivBernsteinIntegral_two_eq`.

### 5. Weight Endpoint Maximum and Strip Domain in Lemma 3.2 (`Paper.tex`, Section 3.2, Lemma 3.2)

- **Note**: Lemma 3.2 prints $2|\alpha_i||c_i||p_N|$ in the denominator of $\theta_2$, which does not bound $|p_1 + p_2|$ on $[p_1, p_N]$ when $|p_1| > |p_N|$ (e.g., when $p_1 < 0$ and $|p_1| > |p_N|$). Moreover, the quadratic map $c_i p^2$ is not globally Lipschitz on all of $\mathbb{R}$, so contraction requires restricting to the invariant strip $[p_1, p_N] \times \mathbb{R}$.
- **Lean 4 formalization**: `Papers.arxiv_2402_05434.univBern2Weight` ([UnivariateBernsteinFIF.lean](Papers/arxiv_2402_05434/UnivariateBernsteinFIF.lean)) replaces $|p_N|$ with `max |p 0| |p (Fin.last M)|` (proved equivalent to the printed weight when `|p 0| ≤ |p (Fin.last M)|` in `univBern2Weight_eq_printed`) and restricts the quadratic IFS `univBern2SkewMap` to the closed, complete, invariant strip `univBern2Domain p θ₂ = [p₀, p_M] × ℝ` in `Papers.arxiv_2402_05434.lemma_3_2_hyperbolic` and `lemma_3_2_isHyperbolicIFS`.

### 6. Uniform Coordinate Maxima and Prism Domain in Lemma 6.2 (`Paper.tex`, Section 6.2, Lemma 6.2)

- **Note**: Lemma 6.2 prints single-vertex coordinates $|x_2|$ and $|y_3|$ in the denominator of $\gamma_2$, which do not bound $|x|$ and $|y|$ across all of $D$ when other vertices have larger coordinate magnitudes. Likewise, the quadratic terms $K_n x^2 + M_n y^2 + O_n x y$ are not globally Lipschitz on $\mathbb{R}^2$, requiring restriction to the invariant triangular prism $D \times \mathbb{R}$.
- **Lean 4 formalization**: `Papers.arxiv_2402_05434.bivBern2Weight` ([BivariateBernsteinFIF.lean](Papers/arxiv_2402_05434/BivariateBernsteinFIF.lean)) replaces $|x_2|$ and $|y_3|$ with uniform coordinate maxima `triMaxAbsX D` and `triMaxAbsY D` over $D$ and restricts the degree-2 bivariate IFS `bivBern2SkewMap` to the closed, complete, invariant triangular prism `bivBern2Domain D γ₂ = D × ℝ` in `Papers.arxiv_2402_05434.lemma_6_2_hyperbolic` and `lemma_6_2_isHyperbolicIFS`.

### 7. Jacobian Absolute Value and Subtriangle Injectivity in Section 7 (`Paper.tex`, Section 7, Equations (28)–(31))

- **Note**: Under the affine change of variables $(u, v) = L_n^{-1}(x, y)$ from subtriangle $D_n$ to $D$, the change-of-variables Jacobian is $|\delta_n| = |\det(D L_n)|$, whereas `Paper.tex` writes $\delta_n$ without absolute values (which would flip the sign of integrals over orientation-reversing subtriangles).
- **Lean 4 formalization**: `Papers.arxiv_2402_05434.bivBernsteinIntegral` ([BivariateQuadrature.lean](Papers/arxiv_2402_05434/BivariateQuadrature.lean)) uses `|P.subDetRatio n|` for the Jacobian factor, and `Papers.arxiv_2402_05434.setIntegral_bivFIF_eq_bivBernsteinIntegral` explicitly assumes `Function.Injective P.sub` to decompose the integral over $D$ into the sum of integrals over the subtriangles $D_n$.

## Source & Attribution

- **Title**: *Bivariate Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains*
- **Author(s)**: Aparna M. P., P. Paramanathan
- **Copyright**: Copyright © 2024 Aparna M. P., P. Paramanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05434 (`arXiv:2402.05434v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, constructions, lemmas, theorems, closed-form quadrature formulas, and analytical test-function properties in `Paper.tex` (`arXiv:2402.05434v1`):

- **Bernstein approximations on intervals and triangles (Section 2)**: Piecewise linear interpolation on arbitrary strictly increasing subdivisions, general $m$-th degree univariate Bernstein approximations on $[p_1, p_N]$ (Equation (1)), endpoint preservation (Equation (2)), first- and second-degree univariate polynomial expansions (Equations (3)–(5)), $3 \times 3$ Cramer determinant formulas for planar barycentric coordinates, $m$-th degree triangular Bernstein approximations (Equations (6)–(7)), and first- and second-degree bivariate monomial expansions (Equations (8)–(9)).
- **Univariate Bernstein fractal interpolation functions (Section 3)**: General $m$-th degree, first-degree, and second-degree Bernstein iterated function systems (Equations (15)–(17)), weighted $\ell^1$ skew-product hyperbolicity (Lemma 3.1 on $\mathbb{R}^2$ and Lemma 3.2 on the invariant strip $[p_1, p_N] \times \mathbb{R}$), existence and continuity of the fractal interpolation function, node interpolation, recursive functional equation (Equation (19)), and attractor graph identification (Theorem 3.1).
- **Univariate Bernstein FIF quadrature and Weierstrass examples (Sections 4–5)**: General $m$-th degree definite integral formula (Equation (20)), first- and second-degree closed-form quadrature formulas (Equations (21)–(22)), summability and continuity of the Weierstrass-type oscillatory series in Examples 5.1–5.3, exact integral value $17/5$ for Examples 5.2 and 5.3, and exact 5-subdivision quadrature evaluation.
- **3-colored triangular partitions and bivariate Bernstein FIFs (Section 6)**: Nondegenerate planar triangular partitions with consistent 3-coloring, proof that the mesh vertex graph has chromatic number $3$, invertible affine subtriangle maps $L_n$, edge gluing of inverse maps, piecewise affine interpolants $h$, concrete 4-subtriangle midpoint partition witness, general/degree-1/degree-2 bivariate Bernstein IFS maps (Equations (24)–(26)), weighted $\ell^1$ skew-product hyperbolicity (Lemma 6.1 on $\mathbb{R}^3$ and Lemma 6.2 on the invariant triangular prism $D \times \mathbb{R}$), and continuity, vertex interpolation, recursive equation (Equation (27)), and attractor graph identification for constant vertical scaling factors (Theorem 6.1).
- **Bivariate Bernstein FIF numerical double integration and benchmark examples (Sections 7–8)**: General $m$-th degree double integral formula over $D$ (Equation (28)), first- and second-degree closed-form double integral formulas (Equations (29)–(31)), exact affine pullback and monomial double integrals on triangles, definitions and regularity of the four test functions in Examples 8.1–8.4, and exact analytical evaluation $\iint_D (0.26(x^2 + y^2) - 0.48 x y)\,dx\,dy = 2600$ for the Matyas test function (Example 8.3).

Minor sign, denominator, weight, domain, and Jacobian adjustments relative to `arXiv:2402.05434v1` (Sections 2.2, 3.2, 4, 6.2, and 7) are documented with formal counterexamples and amended statements in `## Formalization Notes`. Floating-point numerical tables (`Tables 1–4`) and matplotlib attractor figures (`Figures 1–7`) are empirical visualizations and are not simulated numerically.

## Module Map

- [Papers/arxiv_2402_05434.lean](Papers/arxiv_2402_05434/): Umbrella module re-exporting all six formalization modules.
- [BernsteinApproximation.lean](Papers/arxiv_2402_05434/BernsteinApproximation.lean): Section 2 univariate and triangular Bernstein approximations, barycentric determinants, first- and second-degree monomial expansions, and the Section 2.2 second-degree coefficient repair.
- [UnivariateBernsteinFIF.lean](Papers/arxiv_2402_05434/UnivariateBernsteinFIF.lean): Section 3 univariate Bernstein IFS constructions, Lemmas 3.1–3.2 (hyperbolicity), Theorem 3.1 (continuity, interpolation, functional equation, attractor graph), and joint non-vacuity witness.
- [UnivariateQuadrature.lean](Papers/arxiv_2402_05434/UnivariateQuadrature.lean): Sections 4–5 univariate Bernstein FIF quadrature formulas (Equations (20)–(22)), Section 4 sign repair, and Weierstrass test functions (Examples 5.1–5.3).
- [TriangularPartition.lean](Papers/arxiv_2402_05434/TriangularPartition.lean): Section 6 3-colored triangular partitions, chromatic number $3$ of the mesh graph, affine maps $L_n$, piecewise affine interpolant $h$, and midpoint triangulation witness.
- [BivariateBernsteinFIF.lean](Papers/arxiv_2402_05434/BivariateBernsteinFIF.lean): Section 6 bivariate Bernstein IFS constructions, Lemmas 6.1–6.2 (hyperbolicity and Lemma 6.1 denominator repair), Theorem 6.1 (continuity, vertex interpolation, recursive equation, attractor graph), and joint non-vacuity witness.
- [BivariateQuadrature.lean](Papers/arxiv_2402_05434/BivariateQuadrature.lean): Sections 7–8 bivariate Bernstein FIF numerical double integration formulas, Section 7 quadratic sign repair, exact triangle monomial integrals, and benchmark test functions (Examples 8.1–8.4).
