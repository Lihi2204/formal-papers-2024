# Formalization of *A new approach to the theory of optimal income tax* (`arXiv:2408.14476v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Vassili N. Kolokoltsov, Egor M. Dranov, and Denis E. Piskun, *"A new approach to the theory of optimal income tax"* (`arXiv:2408.14476v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three discrepancies were identified in the compiled LaTeX source `kolvegaarx24.tex` (`arXiv:2408.14476v1`, *A new approach to the theory of optimal income tax*, by Vassili N. Kolokoltsov, Egor M. Dranov, and Denis E. Piskun). Each discrepancy has a compiling counterexample in `Papers/arxiv_2408_14476/ErrataCounterexamples.lean` and is amended in the main development.

1. **Integration limits in the convex-tax budget-balance equation (Equation (6), Section 2)**
   - **Compiled source**: In the convex-tax regime $\beta_1 \ge \beta_2$, Equation (6) prints
     $$\alpha = \int_0^{n_1} (1-\beta_1)\beta_1 n^2 f(n)\,dn + (1-\beta_1)y_1 \int_{\beta_1}^{\beta_2} f(n)\,dn + \int_{n_2}^{\infty} [(1-\beta_2)\beta_2 n^2 + (\beta_2-\beta_1)y_1] f(n)\,dn.$$
   - **Note**: By Lemma 2.1(ii) (Section 2), the pooled optimal tax payment $t_{\max}(n) = -\alpha + (1-\beta_1)y_1$ occurs on the skill interval $n \in [n_1, n_2]$, where $n_1 = \sqrt{y_1/\beta_1}$ and $n_2 = \sqrt{y_1/\beta_2}$, rather than on $[\beta_1, \beta_2]$ (which has reversed orientation when $\beta_1 > \beta_2$ and does not scale with $y_1$).
   - **Counterexample and formalization**: `erratum1_convexAlphaLiteral_ne_convexAlpha` and `erratum1_expectedTax_convexAlphaLiteral_ne_zero` (`Papers/arxiv_2408_14476/ErrataCounterexamples.lean`) show that for $N \sim \mathrm{Uniform}[0, 10]$ and $(\beta_1, \beta_2, y_1) = (0.8, 0.2, 0.2)$, the printed formula differs from the budget-balancing subsidy by $-11/2500$ and violates $\int_0^\infty t_{\max}(n) f(n)\,dn = 0$. The amended formula (`twoBracketConvexAlpha`) uses $\int_{n_1}^{n_2} f(n)\,dn$ and is proved equivalent to budget balance in `twoBracket_budget_alpha_convex` (`Papers/arxiv_2408_14476/TwoBracketWelfare.lean`).

2. **Extraneous factor of $\frac{1}{2}$ in concave-tax reduced expected utility (Section 4)**
   - **Compiled source**: For $\beta_1 \le \beta_2$, the displayed reduced expected utility formula in Section 4 prints
     $$U = \int_0^{n_3} \frac{1}{2}\left(\beta_1 - \frac{1}{2}\beta_1^2\right) n^2 f(n)\,dn + \int_{n_3}^{\infty} \left(\beta_2 - \frac{1}{2}\beta_2^2\right) n^2 f(n)\,dn.$$
   - **Note**: Substituting the budget-balance identity Equation (5) into the immediately preceding expression for $U$ gives $\int_0^{n_3} (\beta_1 - \frac{1}{2}\beta_1^2) n^2 f(n)\,dn$ without the leading factor of $\frac{1}{2}$ (as correctly stated in Section 2 and required for continuity with the linear case $\beta_1 = \beta_2$).
   - **Counterexample and formalization**: `erratum2_concaveUtilityLiteral_ne_concaveUtility` and `erratum2_concaveUtilityLiteral_eq_half_noTax` (`Papers/arxiv_2408_14476/ErrataCounterexamples.lean`) show that for $N \sim \mathrm{Uniform}[0, 10]$ at the no-tax point $(\beta_1, \beta_2, y_1) = (1, 1, 1)$, the printed formula gives $1999/120$ (and $25/3$ at $y_1 = 100$) instead of the true expected utility $\frac{1}{2}\mathbf{E}[N^2] = 50/3$. The amended identity is proved in `twoBracket_expectedUtility_concave_repaired` (`Papers/arxiv_2408_14476/TwoBracketMeanVariance.lean`).

3. **Placement of the preference weight $A$ in the logarithmic utility function (Equation (11), Section 5)**
   - **Compiled source**: Equation (11) states
     $$u(c, l) = \ln(c) + A \ln(1 - l).$$
   - **Note**: Every subsequent formula in Section 5—including the optimal effort $l_{\max}(n) = \frac{A\beta n - \alpha}{(A+1)\beta n}\mathbf{1}_{[\alpha/(A\beta), \infty)}(n)$, the indirect utility $u_{\max}(n)$ with leading term $A\ln(\alpha)$ and $k(A) = A\ln(A) - (A+1)\ln(A+1)$, the budget-balance equation Equation (14), and Figures 2–4—is derived from $u(c, l) = A\ln(c) + \ln(1 - l)$. Under $u(c, l) = \ln(c) + A\ln(1 - l)$, the role of $A$ is inverted ($A \mapsto 1/A$).
   - **Counterexample and formalization**: `erratum3_logEffortMax_not_isMaxOn_literal` and `erratum3_logEffortMax_isMaxOn_repaired` (`Papers/arxiv_2408_14476/ErrataCounterexamples.lean`) verify that at $(A, \alpha, \beta, n) = (2, 1, 1, 2)$, $l_{\max}(2) = 1/2$ fails to maximize $\ln(1 + 2l) + 2\ln(1 - l)$ on $[0, 1)$ (strictly dominated by $l = 1/4$), whereas it is the unique maximizer of $2\ln(1 + 2l) + \ln(1 - l)$. Section 5 is formalized with `logUtility A c l = A * Real.log c + Real.log (1 - l)` in `Papers/arxiv_2408_14476/LogarithmicUtility.lean` and `Papers/arxiv_2408_14476/LogarithmicOptimal.lean`.

## Source & Attribution

- **Title**: *A new approach to the theory of optimal income tax*
- **Author(s)**: Vassili N. Kolokoltsov, Egor M. Dranov, Denis E. Piskun
- **Copyright**: Copyright © 2024 Vassili N. Kolokoltsov, Egor M. Dranov, Denis E. Piskun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14476 (`arXiv:2408.14476v1`); arXiv econ.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `kolvegaarx24.tex` (`arXiv:2408.14476v1`) and Figures 1–4 (`1.png`–`4.png`).
- **Namespace**: `Papers.arxiv_2408_14476` (exported via `Papers/arxiv_2408_14476.lean`).
- **Source repairs**: Three typographical/formula discrepancies in the compiled preprint (Equation (6) in Section 2, the concave-tax reduced expected utility formula in Section 4, and Equation (11) in Section 5) are documented in `## Formalization Notes`, disproved on genuine probability densities and real numbers in `Papers/arxiv_2408_14476/ErrataCounterexamples.lean`, and formalized in their mathematically consistent forms in the main development.

## Module Map

1. **`Papers/arxiv_2408_14476/TwoBracketOptimal.lean`** (Section 2):
   - Piecewise-linear two-bracket tax schedules `twoBracketTax` (Equation (3)), linear specialization `linearTax` (Equation (4)), after-tax consumption, quasilinear utility $u(c, l) = c - l^2/2$, continuity, monotonicity, and convexity/concavity (`twoBracketTax_convex`, `twoBracketTax_concave`).
   - Agent best-response classification `lemmaonekink_concave` and `lemmaonekink_convex` (Lemma 2.1).
2. **`Papers/arxiv_2408_14476/TwoBracketWelfare.lean`** (Section 2):
   - Balanced-budget subsidy formulas `twoBracket_budget_alpha_concave` (Equation (5)) and `twoBracket_budget_alpha_convex` (repaired Equation (6)), together with reduced expected utility identities and partial derivatives with respect to $\beta_1, \beta_2$.
   - Global optimality of no taxation `thonekink_no_tax_optimal` and `thonekink_isMaxOn` (Theorem 2.1), and equality characterizations (`thonekink_eq_iff_ae`, `thonekink_eq_iff_of_pos`, `thonekink_eq_iff_linear`).
3. **`Papers/arxiv_2408_14476/LinearMeanVariance.lean`** (Section 3):
   - Closed-form optimal effort, expected utility `expectedUtility_linearTax_eq` (Equation (7)), utility variance `variance_linearTax_eq` (Equation (8)), density measure specialization `linearDensityMeasure`, and the expectation–standard-deviation frontier parabola (Equations (9) and (10)).
   - Dual min-variance and max-utility problems, two-criteria optimization $V = U - c\sigma_u$ (`linear_twoCriteria_normalized_max`, `linear_twoCriteria_remark1_max` for Remark 1, and `linear_twoCriteria_general_max`), and limiting behavior as $c \to 0$ and $c \to +\infty$.
4. **`Papers/arxiv_2408_14476/TwoBracketMeanVariance.lean`** (Section 4, Table 1, Figure 1):
   - General two-bracket utility variance (`twoBracketConcaveVariance`, `twoBracketConvexVariance`) and reduced expected utility formulas, plus exact fundamental-theorem-of-calculus evaluation for $N \sim \mathrm{Uniform}[0, 10]$.
   - Certified 4-decimal enclosures for all five rows of Table 1, progressivity (`table1_progressive`), welfare dominance over no taxation (`table1_strictly_improves_noTax`), and Pareto frontier monotonicity and discrete concavity for Figure 1 (`figure1_pareto_monotone`).
5. **`Papers/arxiv_2408_14476/LogarithmicUtility.lean`** (Section 5):
   - Individual optimization under logarithmic utility (`isMaxOn_logUtility`, `eq_logEffortMax_of_isMaxOn`) and general expectation and variance decomposition (`expectedUtility_logTax_eq`, `variance_logTax_eq`, `variance_logTax_eq_Icc`, Equation (12)).
   - `Uniform[0, s]` specialization (Equations (13) and (15)), balanced-budget equation `logUniformBalancedBudget_iff` (Equation (14)), closed-form evaluation `logF₁_eq` of $F_1(A, \sigma)$, and analytic existence and uniqueness of the interior optimal retention rate $\beta^* \in (0, 1)$ (`exists_unique_isMaxOn_logExpectedUtilityCurve`).
6. **`Papers/arxiv_2408_14476/LogarithmicOptimal.lean`** (Section 5, Figures 2–4):
   - Boundary values and strict monotonicity of $\beta \mapsto G_2(1, \beta)$ on $[0, 1]$ (`strictMonoOn_logG₂_one`, Figure 3).
   - Certified enclosure $\beta_{\max} \in (0.6137, 0.6139)$ and $|U(1, 0.6138, 10^{12}) - 25.4788| < 10^{-4}$ (`logExpectedUtilityCurve_one_max_bounds`, Figure 2), and certified two-criteria benchmark $|U(1, 0.427, 10^{12}) - 25.428| < 10^{-3}$, $|G_2(1, 0.427) - 0.188| < 10^{-3}$, and $V(1, 1, 10^{12}, 0.6138) < V(1, 1, 10^{12}, 0.427)$ (`logTwoCriteriaObj_one_benchmark`, Figure 4).
7. **`Papers/arxiv_2408_14476/ErrataCounterexamples.lean`**:
   - Formalized counterexamples on genuine probability densities and real numbers for the three compiled-source discrepancies in `## Formalization Notes`.
