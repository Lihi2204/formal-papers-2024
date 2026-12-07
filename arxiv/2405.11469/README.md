# Numerical integration rules based on B-spline bases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source references below apply to the compiled LaTeX source `main.tex` (`arXiv:2405.11469`, lines 1–460 up to `\end{document}`, excluding `%`-commented material).

### 1. Remark 1: Euler–Maclaurin formula (`main.tex` line 296)

#### Source statement

In Remark 1 (end of Subsection 2.2, `main.tex` line 296), the Euler–Maclaurin formula is written as:
$$E_{[a,b],N}^{2p}(f) = T_{[a,b],N}(f) + h \sum_{k=1}^{p} \frac{B_{2k}}{(2k)!}\bigl(f^{(2k-1)}(b) - f^{(2k-1)}(a)\bigr) + O(h^{2p+2})$$
(the source also writes `f^{2k-1)}` with a missing left parenthesis).

#### Note

With the standard Bernoulli convention $B_2 = 1/6, B_4 = -1/30, \dots$ and trapezoidal expansion
$$T_{[a,b],N}(f) = \int_a^b f(x)\,dx + \sum_{k=1}^{p} \frac{B_{2k}}{(2k)!} h^{2k}\bigl(f^{(2k-1)}(b) - f^{(2k-1)}(a)\bigr) + O(h^{2p+2}),$$
the correction terms on the right-hand side require a minus sign and step-size powers $h^{2k}$ inside the sum rather than $+h$ outside the sum. Note that at `main.tex` line 304, when defining $M^2_{\alpha,[a,b],N}(f)$ at $p = 1$, the paper itself uses the standard $-h^2/12$ scaling rather than $+h/12$.

#### Lean counterexample

In [`Papers/arxiv_2405_11469/EulerMaclaurin.lean`](Papers/arxiv_2405_11469/EulerMaclaurin.lean), `paperEulerMaclaurinRHS` formalizes the right-hand side as printed in line 296 (`T_{[a,b],N}(f) + h ∑_{k=1}^p (B_{2k}/(2k)!)(f^{(2k-1)}(b) - f^{(2k-1)}(a))`). On the smooth quadratic polynomial $f(x) = x^2$ over $[0, 1]$ with $p = 1$:

- `paperEulerMaclaurinRHS_sq_unit_sub_integral` proves that for every $N > 0$,
  $$\text{paperEulerMaclaurinRHS}(1, x^2, 0, 1, N) - \int_0^1 x^2\,dx = \frac{1}{6N^2} + \frac{1}{6N}.$$
- `not_paperEulerMaclaurinRHS_sq_unit_isBigO` proves that the error is not $O(h^4)$ as $N \to \infty$ (since the $1/(6N) = h/6$ term only decays linearly in $h$).

#### Repaired formalization

`eulerMaclaurinRule` formalizes the corrected Euler–Maclaurin formula
$$E_{[a,b],N}^{2p}(f) = T_{[a,b],N}(f) - \sum_{k=1}^{p} \frac{B_{2k}}{(2k)!} h^{2k}\bigl(f^{(2k-1)}(b) - f^{(2k-1)}(a)\bigr),$$
and `abs_eulerMaclaurinRule_sub_integral_le` / `eulerMaclaurinRule_sub_integral_isBigO` prove the sharp $O(h^{2p+2})$ remainder bound and convergence rate for all $p \in \mathbb{N}$, $a \le b$, and $f \in C^{2(p+1)}(\mathbb{R})$.

---

### 2. Subsection 3.2 & Table `\ref{tablaerrores2}`: Runge function evaluation-count comparison (`main.tex` lines 363 and 370–373)

#### Source statement

In Section 3 (`main.tex` line 330), the number of function evaluations for $T^p_{[a,b],N}(f)$ is defined as
$$M = N + 1 + 4\left\lfloor \frac{p}{2} \right\rfloor.$$
In Subsection 3.2, for $f_2(x) = (1 + 25x^2)^{-1}$ on $[-1, 1]$, Table `\ref{tablaerrores2}` (`main.tex` lines 370–373) compares errors $e_M^1, e_M^2, e_M^3, e_M^S$ indexed by evaluation count $M \in \{15, 25, 45, 85\}$:

| $M$ | $e_M^1$ (Table) | $e_M^2$ | $e_M^3$ | $e_M^S$ |
|:--- |:--- |:--- |:--- |:--- |
| 15 | `1.8614e-03` | `2.4084e-03` | `2.4369e-03` | `5.3393e-03` |
| 25 | `1.1867e-04` | `7.6903e-06` | `9.1477e-06` | `2.2269e-04` |
| 45 | `3.0805e-05` | `2.0297e-07` | `2.8981e-07` | `4.5289e-07` |
| 85 | `7.7038e-06` | `1.2627e-08` | `1.7991e-08` | `2.8097e-09` |

The accompanying prose (`main.tex` line 363) states that in Table `\ref{tablaerrores2}` the B-spline integration formula achieves the same order with lower error than Simpson's rule.

#### Note

1. **Grid-count indexing in the $e_M^1$ column (`main.tex` lines 370–373)**: Because $M = N + 1$ for $p = 1$, achieving $M = 15, 25, 45, 85$ evaluations requires $N = 14, 24, 44, 84$ subintervals (matching Simpson's rule $e_M^S$), whereas $p = 2, 3$ use $M = N + 5$ and therefore $N = 10, 20, 40, 80$. The values tabulated in the $e_M^1$ column (`1.8614e-03, 1.1867e-04, 3.0805e-05, 7.7038e-06`) are actually the trapezoidal errors at $N = 10, 20, 40, 80$ ($M = 11, 21, 41, 81$ evaluations) rather than at $N = 14, 24, 44, 84$ (`6.0562e-05, 8.5147e-05, 2.5461e-05, 6.9876e-06`).
2. **Comparison with Simpson's rule at $M = 85$ (`main.tex` lines 363, 373)**: For $M = 15, 25, 45$, the $p = 2, 3$ rules indeed achieve smaller error than Simpson's rule (`2.4084e-03 < 5.3393e-03`, `7.6903e-06 < 2.2269e-04`, `2.0297e-07 < 4.5289e-07`). However, in the final row $M = 85$, Simpson's rule (`2.8097e-09` at $N = 84$) has strictly smaller error than $T^2$ (`1.2627e-08` at $N = 80$), $T^3$ (`1.7991e-08` at $N = 80$), and $T^1$ (`6.9876e-06` at $N = 84$).

#### Lean verification and witnesses

In [`Papers/arxiv_2405_11469/Examples.lean`](Papers/arxiv_2405_11469/Examples.lean):

- `exampleFun2_table_evals` certifies all evaluation counts (`evalCount 1 N = M` for $N = 14, 24, 44, 84$, `evalCount 2 N = evalCount 3 N = M` for $N = 10, 20, 40, 80$) and proves exact real enclosures for every $e_M^2, e_M^3, e_M^S$ entry across $M = 15, 25, 45, 85$.
- `erratum2_M15`, `erratum2_M25`, `erratum2_M45`, and `erratum2_M85` verify `evalCount 1 N_M = M`, enclose the true $M$-evaluation trapezoidal error `quadError 1 exampleFun2 (-1) 1 N_M`, and certify that the printed table numbers match `quadError 1 exampleFun2 (-1) 1 N_{2,3}` at $N = 10, 20, 40, 80$.
- `exampleFun2_simpson_lt_bSpline_at_85` proves at $M = 85$ that
  $$\text{simpsonError}(f_2, -1, 1, 84) < \text{quadError}(2, f_2, -1, 1, 80) < \text{quadError}(3, f_2, -1, 1, 80) < \text{quadError}(1, f_2, -1, 1, 84).$$

## Source & Attribution

- **Title**: *Numerical integration rules based on B-spline bases*
- **Author(s)**: Dionisio F. Yáñez
- **Copyright**: Copyright © 2024 Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11469 (`arXiv:2405.11469v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes `main.tex` (`arXiv:2405.11469`, compiled lines 1–460 up to `\end{document}`) in Lean 4 (`v4.36.0`, `module` system). Every theorem across all four modules (`Basic`, `Composite`, `EulerMaclaurin`, `Examples`) and their supporting cardinal B-spline, Speleers quasi-interpolation, and quadrature infrastructure is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All paper-specific definitions, lemmas, theorems, and proofs live under `namespace Papers.arxiv_2405_11469`. They build directly on general mathematical infrastructure for centered cardinal B-splines and Speleers quasi-interpolation (`PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Basis`, `PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Speleers`) as well as composite trapezoidal and Simpson quadrature (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`, `PaperLib.NumericalAnalysis.Quadrature.Simpson`, `PaperLib.NumericalAnalysis.Quadrature.MidpointEulerMaclaurin`).

### Scope Notes

1. **Exact real-arithmetic certification vs. IEEE-754 rounding in Table `\ref{tablaerrores}` (Subsection 3.1)**: In the preprint's numerical experiment on $f_1(x) = e^{x^2}$ over $[0, 1]$, double-precision floating-point arithmetic reaches its machine-epsilon floor ($\approx 4.44 \times 10^{-16}$) at $p = 6, 7$ for $N = 160, 320$, causing the displayed orders $o_N^6, o_N^7$ to be omitted. Our Lean formalization works over exact real numbers $\mathbb{R}$ and proves certified $0.5\%$ relative error bands around the true Euler–Maclaurin leading terms (`exampleFun1_bSpline_error_band`, `exampleFun1_simpson_error_band`) for all $p \in \{1, \dots, 7\}$ and all $N \ge 80$, establishing $e_N^{2k} < e_N^{2k+1}$ (`exampleFun1_even_lt_odd`), $e_N^S < e_N^2 < e_N^3$ (`exampleFun1_simpson_lt_p2_lt_p3`), and numerical-order enclosures $|o_N - (2\lfloor p/2 \rfloor + 2)| < 0.05$ (`exampleFun1_numOrder_bounds`) without floating-point stagnation.
2. **Smoothness envelope in Subsection 2.2**: For the asymptotic convergence proposition ($O(h^{p+1})$ for odd $p$ and $O(h^{p+2})$ for even $p$), `abs_compositeBSplineRule_sub_integral_le` establishes the finite-$N$ bound on the $h_N$-dependent extended interval $[a - 2\lfloor p/2\rfloor h_N, b + 2\lfloor p/2\rfloor h_N]$, while `compositeBSplineRule_sub_integral_isBigO` and `compositeBSplineRule_sub_integral_isBigO_of_step` fix a uniform envelope $\Omega_{N_0} = [a - 2\lfloor p/2\rfloor h_{N_0}, b + 2\lfloor p/2\rfloor h_{N_0}]$ as $N \to \infty$ (with $N_0 = 1$ giving $[a - 2\lfloor p/2\rfloor (b-a), b + 2\lfloor p/2\rfloor (b-a)]$).
3. **Statement discrepancies**: Two discrepancies identified in the source text—in Remark 1 (`main.tex` line 296) and in Subsection 3.2 / Table `\ref{tablaerrores2}` (`main.tex` lines 363 and 370–373)—are documented with compiling real-analysis counterexamples and corrected statements in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Source location (`main.tex`) | Mathematical content | Lean file & key declarations |
|:--- |:--- |:--- |
| §1 (`\eqref{problema0}`, `\eqref{trapezoide}`), §2 (`\eqref{operatorQ}`, `\eqref{operadorL}`, Table `\ref{tablaCs}`) | Speleers stencil functional $L_p$ and quasi-interpolant $Q_p$, exact polynomial reproduction up to degree $p$, rational coefficients $c_{p,j}$ ($p = 1,\dots,5$) | [`Papers/arxiv_2405_11469/Basic.lean`](Papers/arxiv_2405_11469/Basic.lean): `ruleL`, `ruleQ`, `ruleQ_poly_eq`, `speleersWeights_table`, `speleersWeights_deg_six_seven` |
| §2 (`\eqref{problema1}`, `\eqref{equality}`, Theorem `\ref{prop1}`) | Shifted integrand $f^a$, scaled box kernel $\omega_{h_1}$, cell average $\bar{f}^a$, integral-to-cell-average identities, B-spline cell-average identity, even-$p$ preservation $L_{p+1}(\bar P) = L_p(P)$ for $\deg P \le p+1$ | [`Papers/arxiv_2405_11469/Basic.lean`](Papers/arxiv_2405_11469/Basic.lean): `shiftedFun`, `kernelOmega`, `cellAvg`, `integral_eq_shifted_cellAvg`, `cellAvg_bspline_identity`, `prop1_even_coeff_eq`, `cellAvg_eq_bspline_sum_of_le` |
| §2.1 (`\eqref{polynomial}`–`\eqref{integrationterms}`, Table `\ref{tablaTs}`, Lemma `\ref{lema1}`) | B-integration terms $\tau_{p,j}$, symmetry $\tau_{p,1-j} = \tau_{p,j}$, $\sum \tau_{p,j} = 1$, half-sum $1/2$, single-panel rule, trapezoidal recovery at $p=1$, polynomial exactness ($\deg \le 2\lfloor p/2\rfloor + 1$), tables for $p=1,\dots,7$ | [`Papers/arxiv_2405_11469/Basic.lean`](Papers/arxiv_2405_11469/Basic.lean): `bIntTerm`, `bIntTerm_symm`, `sum_bIntTerm_eq_one`, `sum_bIntTerm_half_eq_half`, `singlePanelRule`, `singlePanelRule_poly_eq_of_le`, `singlePanelRule_p1_eq_trapezoidalRule`, `bIntTerm_table_deg1`–`deg7`, `bIntTerm_table_decimals` |
| §2.2 (`\eqref{problema2}`, `\eqref{aproximacionbuena}`, Table `\ref{tablaXis}`, `\eqref{problema3}`) | Uniform mesh $h_N, x_i$, cumulative weights $\xi_{p,i}$, $\xi_{p,i} = 1 - \xi_{p,-i}$, composite trapezoidal bridge $T_{[a,b],N}$, composite B-spline rule $T^p_{[a,b],N}$, evaluation count $M = N + 1 + 4\lfloor p/2 \rfloor$, cases $p=1,2,3$ | [`Papers/arxiv_2405_11469/Composite.lean`](Papers/arxiv_2405_11469/Composite.lean): `gridStep`, `gridNode`, `bIntCumSum`, `bIntCumSum_symm`, `bIntCumSum_table_*`, `trapezoidRule`, `compositeBSplineRule`, `evalCount`, `sum_singlePanelRule_eq_compositeBSplineRule`, `compositeBSplineRule_p1_eq_trapezoidRule`, `compositeBSplineRule_p2_eq`, `compositeBSplineRule_p3_eq`, `compositeBSplineRule_poly_eq_of_le` |
| §2.2 (Proposition, lines 279–289) | Convergence order $O(h^{p+1})$ (odd $p$) and $O(h^{p+2})$ (even $p$), plus $k$-dimensional tensor-product quadrature rule over coordinate boxes in $\mathbb{R}^k$ | [`Papers/arxiv_2405_11469/Composite.lean`](Papers/arxiv_2405_11469/Composite.lean): `bSplineErrorConst`, `abs_singlePanelRule_sub_integral_le`, `abs_compositeBSplineRule_sub_integral_le`, `compositeBSplineRule_sub_integral_isBigO`, `tensorCompositeBSplineRule`, `tensorCompositeBSplineRule_eq_sum`, `tensorCompositeBSplineRule_prod`, `tensorCompositeBSplineRule_mvPoly_eq` |
| §2.2 Remark 1 (lines 294–322) & §3 (lines 324–331) | Repaired Euler–Maclaurin rule $E^{2p}_{[a,b],N}$, Note 1 counterexample, 4-point derivative approximation $D_\alpha$, family $M^2_{\alpha,[a,b],N}$ specializing to $T^2, T^3$, general $T^p$ Euler–Maclaurin coefficients $c^{\mathrm{EM}}_{p,k}$, Simpson's rule $S_{[a,b],N}$, errors $e^p_N, e^S_N$, order $o_N$ | [`Papers/arxiv_2405_11469/EulerMaclaurin.lean`](Papers/arxiv_2405_11469/EulerMaclaurin.lean): `eulerMaclaurinRule`, `abs_eulerMaclaurinRule_sub_integral_le`, `paperEulerMaclaurinRHS`, `not_paperEulerMaclaurinRHS_sq_unit_isBigO`, `derivApproxAlpha`, `familyM2`, `familyM2_neg_one_div_32_eq`, `familyM2_neg_one_div_12_eq`, `bSplineEMCoeff`, `bSplineEMCoeff_eq_zero`, `simpsonRule`, `simpsonRule_eq_richardson`, `abs_simpsonRule_sub_integral_le`, `quadError`, `simpsonError`, `numOrder` |
| §3.1 (`main.tex` lines 332–359, Table `\ref{tablaerrores}`) | Integrand $f_1(x) = e^{x^2}$ on $[0, 1]$, reference integral enclosure, derivative polynomial formula, $0.5\%$ error bands, $e^{2k}_N < e^{2k+1}_N$, $e^S_N < e^2_N < e^3_N$, order bounds | [`Papers/arxiv_2405_11469/Examples.lean`](Papers/arxiv_2405_11469/Examples.lean): `exampleFun1`, `abs_integral_exampleFun1_sub_approx`, `iteratedDeriv_exampleFun1`, `exampleFun1_bSpline_error_band`, `exampleFun1_simpson_error_band`, `exampleFun1_even_lt_odd`, `exampleFun1_simpson_lt_p2_lt_p3`, `exampleFun1_numOrder_bounds` |
| §3.2 (`main.tex` lines 361–379, Table `\ref{tablaerrores2}`) | Runge integrand $f_2(x) = (1 + 25 x^2)^{-1}$ on $[-1, 1]$, exact integral $(2/5)\arctan 5$, rational evaluation-count table for $M = 15, 25, 45, 85$, Note 2 witnesses and $M = 85$ Simpson comparison | [`Papers/arxiv_2405_11469/Examples.lean`](Papers/arxiv_2405_11469/Examples.lean): `exampleFun2`, `integral_exampleFun2`, `abs_integral_exampleFun2_sub_approx`, `exampleFun2_table_evals`, `exampleFun2_simpson_lt_bSpline_at_85`, `erratum2_M15`–`erratum2_M85` |
| Umbrella re-export | Single-import entry point re-exporting all four paper modules | [`Papers/arxiv_2405_11469.lean`](Papers/arxiv_2405_11469/) |
