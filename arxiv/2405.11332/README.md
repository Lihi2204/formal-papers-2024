# Formalization of `arXiv:2405.11332`

Lean 4 formalization of Ronald Orozco López, *First Order Linear Proportional Difference Equation
with Integration Factor the $(s,t)$-Pantograph Function* (`arXiv:2405.11332`, 2024).

## Scope

- Every compiled definition, proposition, theorem, corollary, and worked example in
  `main.tex` is formalized in Lean 4 inside
  `namespace Papers.arxiv_2405_11332` on top of canonical `PaperLib` carriers
  (`LucasSequence.fibConst`, `LucasSequence.fibConstConj`, `LucasSequence.fibRatio`,
  `LinearRecurrence.lucasU`, `LucasSequence.fibFactorial`, `QCalculus.qDeriv`,
  `QCalculus.jacksonIntegral`, `QCalculus.jacksonIntegralInterval`, `QCalculus.littleQExp`,
  `QCalculus.bigQExp`, `QCalculus.qAddPow`, `QSeries.ramanujanPsiAnalytic`, and
  `TauCeti.qPochhammerInf`).
- All declarations are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with no `sorry`s and no additional axioms.
- Several minor statement discrepancies in `main.tex` (such as $d_q r$ vs. $d_{s,t} r$ in
  Theorem 3, the non-constant-$\alpha$ restriction of Corollary 4, the missing $\beta = \alpha / u$
  hypothesis in Theorem 6, and minor typos in worked examples and Section 4.4 normalizations) are
  documented in `## Formalization Notes`, each accompanied by a formally proved
  counterexample and sharp amended theorem.

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2405_11332/Defs.lean` | §§2.1–2.3, 4.3 | `stNum`, `stFact`, `stDeriv`, `pqDeriv`, `scaleOp`, `IsQPeriodic`, `stIntegral`, FTC, $(s,t)$-integration by parts, `stExp`, `stPantograph`, `partialTheta`, `symPowAt`, `stCompABAt`, `stSubstMono`, `stSubstSeries`. |
| `Papers/arxiv_2405_11332/Preliminaries.lean` | §§2.4–2.5 | Deformed $(s,t)$-exponential identities, Proposition 1 (`prop_exp_prod_deriv`, `prop_exp_prod_antideriv`), pantograph ODE and special values, Theorem 1 (`stDeriv_stPantograph_antideriv`), Corollary 1 (`stDeriv_partialTheta_antideriv`, `stIntegralFromZero_partialTheta`). |
| `Papers/arxiv_2405_11332/ChainRule.lean` | §3 | Symbolic powers `symPowAt` / `symPow`, Definitions 1–3, Proposition 2 (`stDeriv_stCompABAt`), Corollary 2 (`stDeriv_stCompAt`), Theorem 2 (`stIntegral_symPowAt_mul_stDeriv`, `stIntegral_stCompAt_mul_stDeriv`), Example 1 (`example1_ftc`, `example1_subst`). |
| `Papers/arxiv_2405_11332/IntegratingFactor.lean` | §4.1 | Theorem 3 (`theorem3_qPeriodic`, `theorem3_const`, `theorem3_d_q_variant`, `theorem3_symmetric`), Corollaries 3–4, Examples 2–5, and verified counterexamples/repairs. |
| `Papers/arxiv_2405_11332/IntegratingFactorTheta.lean` | §4.1 | Partial theta integrating factor: Corollary 5 (`corollary5_qPeriodic`, `corollary5_const`, `corollary5_literal_counterexample`) and Example 6 (`example6_solution`, `example6_eval`, `example6_eval_literal_counterexample`). |
| `Papers/arxiv_2405_11332/SeriesAndOperator.lean` | §§4.2–4.3 | Theorem 4 (`theorem4_series_solution`, `theorem4_series_solution_of_bound`), Corollaries 6–7, Examples 7–8, Theorem 5 (`theorem5_solution`), Corollaries 8–9, Theorem 6 (`theorem6_solution`, `theorem6_solution_general`), and verified counterexamples/repairs. |
| `Papers/arxiv_2405_11332/Bernoulli.lean` | §4.4 | Infinite-product Bernoulli factor `bernoulliProd` and substitution `bernoulliSub`, linear equivalences (`bernoulli1_iff_linear`, `bernoulli2_iff_linear`), reconstruction formulas (`bernoulli_reconstruct_step`, `bernoulli_reconstruct_tprod`, `bernoulli_reconstruct_case2`, `bernoulli_reconstruct_two`, `bernoulli_reconstruct_at_infty`), Example 9 (`example9_solution`, `example9_solution_two`), and $u$-deformed Bernoulli equations. |
| `Papers/arxiv_2405_11332.lean` | Root | Public re-export umbrella for the paper formalization. |

## Formalization Notes

This file records mathematical discrepancies found in the compiled LaTeX source
`main.tex` of Ronald Orozco López, *First Order Linear Proportional
Difference Equation with Integration Factor the $(s,t)$-Pantograph Function* (`arXiv:2405.11332`,
2024), together with the formal counterexamples and sharp amended statements proved under standard
Lean axioms in `Papers/arxiv_2405_11332/`.

### 1. Section 2.5 — Pantograph $q$-series representations and special values (`main.tex:369–372, 375, 380–383, 395–401`)

- **Deformed power identity (`main.tex:369`)**: Line 369 states $(a \oplus b)_{1,u}^n = a^{\binom{n}{2}} (b/a; u)_n$. The true identity is $(a \oplus b)_{1,u}^n = a^n (-b/a; u)_n$.
  - Counterexample: `Papers.arxiv_2405_11332.stDeformedPow_literal_eq369_counterexample` (`Preliminaries.lean`).
  - Amended identity: `Papers.arxiv_2405_11332.stDeformedPow_eq_pow_mul_qPochhammer` (`Preliminaries.lean`).
- **Pantograph $q$-series representation (`main.tex:370–372`)**: Substituting the inaccurate line 369 gives $\sum_{n=0}^\infty (a/\varphi_{s,t})^{\binom{n}{2}} \frac{(b/a; u)_n}{(q; q)_n} ((1-q) x)^n$. The true representation is $\sum_{n=0}^\infty \varphi_{s,t}^{-\binom{n}{2}} \frac{(-b/a; u)_n}{(q; q)_n} ((1-q) a x)^n$.
  - Counterexample: `Papers.arxiv_2405_11332.stPantograph_eq_qSeries_literal_counterexample` (`Preliminaries.lean`).
  - Amended identity: `Papers.arxiv_2405_11332.stPantograph_eq_qSeries` (`Preliminaries.lean`).
- **Special value $\mathrm{E}_{s,t}(a, -a; x, u)$ (`main.tex:375`)**: Line 375 displays $\mathrm{E}_{s,t}(a, -a; x, u) = 0$. All terms with $n \ge 1$ vanish because the $k = 0$ factor is $a - a = 0$, whereas the $n = 0$ term is $1$, so $\mathrm{E}_{s,t}(a, -a; x, u) = 1 \ne 0$.
  - Counterexample: `Papers.arxiv_2405_11332.stPantograph_self_neg_ne_zero` (`Preliminaries.lean`).
  - Amended identity: `Papers.arxiv_2405_11332.stPantograph_self_neg` (`Preliminaries.lean`).
- **Special value $\mathrm{E}_{s,t}(\varphi_{s,t}, -b; -x, q)$ (`main.tex:380–383`)**: Propagating line 369 cancels $\varphi_{s,t}^{\binom{n}{2}}$ and drops a sign in $-x$, claiming equality with ${}_1\phi_0(b/\varphi_{s,t}; -; q, (1-q) x) = ((b/\varphi_{s,t})(1-q) x; q)_\infty / ((1-q) x; q)_\infty$. The true expansion is $\sum_{n=0}^\infty \varphi_{s,t}^n \varphi_{s,t}^{-\binom{n}{2}} \frac{(b/\varphi_{s,t}; q)_n}{(q; q)_n} (-(1-q) x)^n$.
  - Counterexample: `Papers.arxiv_2405_11332.stPantograph_fibConst_neg_literal_counterexample` (`Preliminaries.lean`).
  - Amended identity: `Papers.arxiv_2405_11332.stPantograph_fibConst_neg` (`Preliminaries.lean`).
- **Specializations $\mathrm{E}_{s,t}(\varphi'_{s,t}, -b; -x, q)$ and $\mathrm{E}_{s,t}(\varphi'_{s,t}, -\varphi'_{s,t} q; -x, q)$ (`main.tex:395–397, 399–401`)**: Propagating line 369 produces $q^{\binom{n}{2}}$ instead of $\varphi'_{s,t}{}^n \varphi_{s,t}^{-\binom{n}{2}}$ (which disagrees whenever $\varphi'_{s,t} \ne 1$, e.g. $(s, t) = (5, -6)$ where $\varphi = 3, \varphi' = 2, q = 2/3$).
  - Counterexample (counterexample to both `main.tex:395–397` at $b = \varphi'_{s,t} q$ and `main.tex:399–401`): `Papers.arxiv_2405_11332.stPantograph_fibConstConj_neg_literal_counterexample` (`Preliminaries.lean`).
  - Amended identities: `Papers.arxiv_2405_11332.stPantograph_fibConstConj_neg` and `Papers.arxiv_2405_11332.stPantograph_fibConstConj_neg_q` (`Preliminaries.lean`).

### 2. Section 3 — Typo in Proposition 2 (`main.tex:486, 571–572`)

- **Compiled statement**: Line 486 writes $(\mathbf{D}_{s,t} g_{s,t})[a,b; u g(x), u]$ instead of $(\mathbf{D}_{s,t} g_{s,t})[a,b; u f(x), u]$ (and lines 571–572 similarly write $g(x)$ for $f(x)$).
- **Resolution**: The paper's own proof (`main.tex:496`) uses $u f(x)$, which is formalized in `Papers.arxiv_2405_11332.stDeriv_stCompABAt` and `Papers.arxiv_2405_11332.stDeriv_stPantographCompAt` (`ChainRule.lean`).

### 3. Section 4.1 — Theorem 3 (`main.tex:594, 608`)

- **Discrepancy (a) — $d_q r$ vs. $d_{s,t} r$ in $A(x)$ (`main.tex:594`)**: Line 594 defines $A(x) = \int_\eta^x \alpha(r)\, d_q r$, which satisfies $(\mathbf{D}_{s,t} A)(x) = (D_q A)(\varphi_{s,t} x) = \alpha(\varphi_{s,t} x)$ rather than $\alpha(x)$. The proof (`main.tex:622`) uses $(\mathbf{D}_{s,t} A)(x) = \alpha(x)$, which holds for $A(x) = \int_\eta^x \alpha(r)\, d_{s,t} r$.
  - Counterexample to the literal $d_q r$ statement: `Papers.arxiv_2405_11332.theorem3_literal_dq_counterexample` (`IntegratingFactor.lean`).
  - Amended theorem with $A(x) = \int_\eta^x \alpha(r)\, d_{s,t} r$: `Papers.arxiv_2405_11332.theorem3_qPeriodic` and `Papers.arxiv_2405_11332.theorem3_const` (`IntegratingFactor.lean`).
  - Exact $d_q r$ variant with coefficient $\alpha(\varphi_{s,t} x)$: `Papers.arxiv_2405_11332.theorem3_d_q_variant` (`IntegratingFactor.lean`).
- **Discrepancy (b) — Missing $+\xi$ in Eq. (16) (`main.tex:608`)**: Line 608 omits the additive initial-value constant $\xi$ inside the parentheses (which is present in the proof at `main.tex:639` and in Corollaries 3–5), so the literal expression satisfies $y(\eta) = 0 \ne \xi$ for $\xi \ne 0$.
  - Counterexample: `Papers.arxiv_2405_11332.theorem3_literal_eq16_missing_xi_counterexample` (`IntegratingFactor.lean`).
  - Amended statement: `Papers.arxiv_2405_11332.theorem3_const` (`IntegratingFactor.lean`).

### 4. Section 4.1 — Corollary 3 and Example 2 (`main.tex:651, 673–679`)

- **Corollary 3 (`main.tex:651`)**: Inherits the $A(x) = \int_\eta^x \alpha(r)\, d_q r$ vs. $d_{s,t} r$ discrepancy from Theorem 3 (refuted at $(a, b) = (0, 1)$ by `Papers.arxiv_2405_11332.theorem3_literal_dq_counterexample` in `IntegratingFactor.lean`). Amended in `Papers.arxiv_2405_11332.corollary3_qPeriodic` and `Papers.arxiv_2405_11332.corollary3_const` (`IntegratingFactor.lean`).
- **Example 2 (`main.tex:673–679`)**: Since $\mathbf{D}_{s,t}(x^n) = \{n\}_{s,t} x^{n-1}$, taking $A(x) = x^n$ produces the factor $\{n\}_{s,t} x^{n-1}$ on the left-hand side of `main.tex:673`, and the closed-form solution on `main.tex:679` requires the right-hand side to carry the ratio $\exp_{s,t}[u x^n, u] / \exp_{s,t}[\varphi_{s,t}^n x^n, u]$ (which equals $1$ when $u = \varphi_{s,t}^n$).
  - Counterexample to the literal equation: `Papers.arxiv_2405_11332.example2_literal_counterexample` (`IntegratingFactor.lean`).
  - Amended theorem: `Papers.arxiv_2405_11332.example2_repaired` (`IntegratingFactor.lean`).

### 5. Section 4.1 — Corollary 4 (`main.tex:685–703`)

- **Compiled statement**: Corollary 4 claims that for arbitrary continuous $\alpha$ and $\beta$, $y(x) = \mathrm{Exp}_{s,t}[A(x)]^{-1}(\int_\eta^x \beta(r)\mathrm{Exp}_{s,t}[A(\varphi_{s,t} r)]\, d_{s,t} r + G(\log_q x))$ solves $\mathbf{D}_{s,t} y + \alpha(x) y(\varphi'_{s,t} x) = \beta(x)$.
- **Note**: Dropping the exponential ratio $\exp_{s,t}[\varphi_{s,t} A(x), \varphi_{s,t}] / \exp_{s,t}[A(\varphi_{s,t} x), \varphi_{s,t}]$ from Corollary 3 requires $A^{[k]}(\varphi_{s,t} x) = \varphi_{s,t}^k A^{[k]}(x)$ for all $k$, which holds for constant $\alpha$ (with $\eta = 0$) but fails for non-constant $\alpha$ such as $\alpha(x) = x$ (whether $A$ is defined with $d_q r$ or $d_{s,t} r$).
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2405_11332.corollary4_nonconst_counterexample` (even with $d_{s,t} r$) and `Papers.arxiv_2405_11332.corollary4_literal_dq_counterexample` (literal $d_q r$) (`IntegratingFactor.lean`).
  - Adjusted formulation for constant $\alpha$ (covering Examples 3–5): `Papers.arxiv_2405_11332.corollary4_const_alpha_qPeriodic` and `Papers.arxiv_2405_11332.corollary4_const_alpha_const` (`IntegratingFactor.lean`).

### 6. Section 4.1 — Examples 4 and 5 (`main.tex:734, 747`)

- **Compiled statements**: Both `main.tex:734` and `main.tex:747` write $\mathbf{D}_{s,t} y(x) + y(\varphi_{s,t} x) = \dots$ while deriving the solutions from Corollary 4 (Eq. (44)), which solves $\mathbf{D}_{s,t} y(x) + y(\varphi'_{s,t} x) = \dots$.
- **Formalization**:
  - Counterexamples to the literal $y(\varphi_{s,t} x)$ equations: `Papers.arxiv_2405_11332.example4_literal_counterexample` and `Papers.arxiv_2405_11332.example5_literal_counterexample` (`IntegratingFactor.lean`).
  - Amended theorems with $y(\varphi'_{s,t} x)$: `Papers.arxiv_2405_11332.example4_repaired` and `Papers.arxiv_2405_11332.example5_repaired` (`IntegratingFactor.lean`).

### 7. Section 4.1 — Corollary 5 and Example 6 (`main.tex:768, 777, 794`)

- **Corollary 5 (`main.tex:768, 777`)**: Because $(D_q h)(x) = (\mathbf{D}_{s,t} h)(x / \varphi_{s,t})$, the true chain-rule numerator in Corollary 5 is $(\mathbf{D}_{s,t}\Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(x) = (D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square (\varphi_{s,t} A(x)) = \Theta_0[(1-q)A(x), \varphi_{s,t}^{-1}] - q \Theta_0[(1-q) q A(x), \varphi_{s,t}^{-1}]$. The literal numerator $(D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(\varphi_{s,t} x)$ written on lines 768 and 777 disagrees with this whenever $A(\varphi_{s,t} x) \ne \varphi_{s,t} A(x)$ (non-constant $\alpha$).
  - Counterexample: `Papers.arxiv_2405_11332.corollary5_literal_counterexample` (`IntegratingFactorTheta.lean`).
  - Amended theorems: `Papers.arxiv_2405_11332.corollary5_qPeriodic` and `Papers.arxiv_2405_11332.corollary5_const` (`IntegratingFactorTheta.lean`).
- **Example 6 evaluation (`main.tex:794`)**: Line 790 correctly has the prefactor $\frac{1}{\varphi_{s,t}}$ in front of the sum, which is inadvertently omitted when evaluating at $x = \varphi_{s,t}^{-1} / (1 - q)$ on line 794.
  - Counterexample to the literal line 794 evaluation: `Papers.arxiv_2405_11332.example6_eval_literal_counterexample` (`IntegratingFactorTheta.lean`).
  - Repaired evaluation: `Papers.arxiv_2405_11332.example6_eval` (`IntegratingFactorTheta.lean`).

### 8. Section 4.2 — Example 7 (`main.tex:874`)

- **Compiled statement**: Line 874 omits the linear subtraction term $-\frac{\epsilon}{\alpha(a + b u)} x$ corresponding to the $n = 1$ term of the $\epsilon$-contribution in Theorem 4.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2405_11332.example7_literal_counterexample` (`SeriesAndOperator.lean`).
  - Repaired solution: `Papers.arxiv_2405_11332.example7_repaired` (`SeriesAndOperator.lean`).

### 9. Section 4.3 — Theorem 6 (`main.tex:961–970`)

- **Compiled statement**: Theorem 6 omits the parameter constraint $\beta = \alpha / u$ (or more generally $a(\alpha - u \beta) = 0$), which the paper's own proof explicitly imposes at `main.tex:980` ("taking $\beta = \alpha / u$"). Without $a(\alpha - u \beta) = 0$, the claimed particular solution leaves a nonzero residual $\frac{u \delta a (\alpha / u - \beta)}{b \alpha - u \gamma} \mathrm{E}_{s,t}(a,b; \alpha x / u, u)$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2405_11332.theorem6_literal_counterexample` (`SeriesAndOperator.lean`).
  - Amended theorems: `Papers.arxiv_2405_11332.theorem6_solution` (under $\beta = \alpha / u$) and `Papers.arxiv_2405_11332.theorem6_solution_general` (under sharp condition $a(\alpha - u \beta) = 0$) (`SeriesAndOperator.lean`).

### 10. Section 4.4 — Bernoulli transformation factor $y(0)$ and $u$-deformed scaling (`main.tex:1019–1029, 1064–1068, 1074–1091`)

- **Normalization factor $y(0)$ (`main.tex:1019–1029`)**: When $0 < |q| < 1$ and $y$ is continuous at $0$ with $y(0) \ne 0$, the telescoping infinite products satisfy $P(x) = \prod_{j=0}^\infty \frac{y(q^j \varphi^{n-1} x)}{y(q^{n+j} \varphi^{n-1} x)} = y(0)^{-n} \prod_{j=0}^{n-1} y(q^j \varphi^{n-1} x)$ and $z(x) = y(0)^{n-1} / \prod_{j=0}^{n-2} y(q^j \varphi^{n-2} x)$ (in particular, $z(x) = y(0) / y(x)$ for $n = 2$). Consequently, dividing Eqs. (26)–(27) by $P(x)$ yields a factor of $y(0)$ multiplying the left-hand side of Eqs. (28)–(29), which equals Eqs. (28)–(29) literally when $y(0) = 1$.
  - Counterexample when $y(0) \ne 1$: `Papers.arxiv_2405_11332.bernoulli1_y0_ne_one_counterexample` (`Bernoulli.lean`).
  - Exact general and $y(0) = 1$ equivalences: `Papers.arxiv_2405_11332.bernoulli1_iff_linear`, `Papers.arxiv_2405_11332.bernoulli1_iff_linear_of_zero_eq_one`, `Papers.arxiv_2405_11332.bernoulli2_iff_linear`, and `Papers.arxiv_2405_11332.bernoulli2_iff_linear_of_zero_eq_one` (`Bernoulli.lean`).
- **Example 9 exponent typo (`main.tex:1060, 1064, 1068`)**: Line 1060 states the equation with $x^2$, while lines 1064 and 1068 write $x^m$; `Bernoulli.lean` proves both the general-$m$ form (`example9_solution`) and the $m = 2$ specialization (`example9_solution_two`).
- **$u$-deformed Bernoulli equations (`main.tex:1074–1091`)**:
  - Differentiating $z(x) = \prod_{j=0}^\infty \frac{y(q^{n-1+j}\varphi^{n-2} u x)}{y(q^j \varphi^{n-2} u x)}$ (`main.tex:1082`) introduces the chain-rule scaling $D_{\varphi^{n-1}, \varphi'^{n-1}}(T_u y)(x) = u (D_{\varphi^{n-1}, \varphi'^{n-1}} y)(u x)$ rather than $D_{\varphi^{n-1}, \varphi'^{n-1}} y(x)$ when $u \ne 1$.
    - Counterexample for $u \ne 1$ without $T_u$: `Papers.arxiv_2405_11332.uBernoulli1_literal_counterexample` (`Bernoulli.lean`).
  - Moreover, because $z(x)$ already incorporates the factor $u$ (`main.tex:1082`), the algebraic term in the transformed equations (`main.tex:1086, 1090`) is $\alpha z(\varphi'_{s,t} x)$ (respectively $\alpha z(\varphi_{s,t} x)$), whereas lines 1086 and 1090 write $\alpha z(\varphi'_{s,t} u x)$ and $\alpha z(\varphi_{s,t} u x)$, which double-scales $x$ by $u^2$ when $\alpha \ne 0$ and $u \ne 1$.
    - Counterexample for $\alpha \ne 0, u \ne 1$: `Papers.arxiv_2405_11332.uBernoulli1_double_u_counterexample` (`Bernoulli.lean`).
  - Exact repaired equivalences: `Papers.arxiv_2405_11332.uBernoulli1_iff_linear`, `Papers.arxiv_2405_11332.uBernoulli1_iff_linear_of_zero_eq_one`, `Papers.arxiv_2405_11332.uBernoulli2_iff_linear`, and `Papers.arxiv_2405_11332.uBernoulli2_iff_linear_of_zero_eq_one` (`Bernoulli.lean`).

## Source & Attribution

- **Title**: *First Order Linear Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2024 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11332 (`arXiv:2405.11332`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
