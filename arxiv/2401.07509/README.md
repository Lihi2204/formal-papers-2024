# On the Discrete Analogues of Appell Function $F_3$ (`arXiv:2401.07509`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_3$*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero additional axioms. All Lean declarations are isolated inside `namespace Papers.arxiv_2401_07509`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX source `main.tex` (`arXiv:2401.07509`, submitted `2024-01-15`) and valid Lean 4 statements. Each entry cites the exact compiled source location, describes the discrepancy concisely, and points to both a compiling Lean counterexample on genuine intended-domain inputs and the repaired Lean theorem (all inside `namespace Papers.arxiv_2401_07509`).

---

### 1. Convergence of $\mathcal{F}_3^{(1)}$ and $\mathcal{F}_3^{(2)}$ for $k_1 \ge 1$ or $k \ge 1$

- **Source location**: Section 2, eqs. (2.6)–(2.8) (`main.tex` lines 122–139), and carried forward into Section 6 (`main.tex` lines 643, 695).
- **Note**: The preprint states that for every $k \in \mathbb{N}$ (or $k_1, k_2 \in \mathbb{N}$), arbitrary $t_1, t_2 \in \mathbb{C}$, and $|x| < 1$, $|y| < 1$, the general term $\mathcal{A}_{m,n} x^m y^n$ of $\mathcal{F}_3^{(1)}$ tends to $0$ and the double series converges absolutely. However, in eq. (2.8) (line 137) the factor $(mk_1)^{mk_1}$ appears in the numerator without a balancing denominator factorial, so the series fails to converge whenever it does not terminate. Specifically, when $k_1 = 1, k_2 = 0$, $t_1 = -1$, and $a_1 = a_2 = b_1 = b_2 = c = 1$ (satisfying $\operatorname{Re}(c) = 1 \notin \{0, -1, \dots\}$), the $n = 0$ slice is $\sum_{m \ge 0} (-1)^m m! (-x)^m = \sum_{m \ge 0} m! x^m$, whose term norm $m! |x|^m$ tends to $\infty$ for every $x \neq 0$. The same divergence holds for $\mathcal{F}_3^{(1)}$ with both $x, y \neq 0$ and for $\mathcal{F}_3^{(2)}$ at $k = 1, t = -1$.
- **Compiling counterexamples** (`Papers/arxiv_2401_07509/Foundations.lean`):
  - `not_summable_discreteF3FirstTerm_one_zero` ($k_1 = 1, k_2 = 0, t_1 = -1, x = 1/2, y = 0$),
  - `not_summable_discreteF3FirstTerm_one_one` ($k_1 = k_2 = 1, t_1 = t_2 = -1, x = y = 1/2$),
  - `not_summable_discreteF3SecondTerm_one` ($k = 1, t = -1, x = 1/2, y = 0$),
  - `not_summable_discreteF3SecondTerm_one_nonzero` ($k = 1, t = -1, x = y = 1/2$).
- **Amended scope**: Absolute convergence holds for $k_1 = k_2 = 0$ on $\|x\| < 1, \|y\| < 1$ (`summable_appellF3Term`, `summable_discreteF3FirstTerm_zero_zero`), and in the terminating discrete regimes $t_1 = N_1 \in \mathbb{N}$, $t_2 = N_2 \in \mathbb{N}$ (`summable_discreteF3FirstTerm_of_nat`, `discreteF3First_eq_sum_of_nat`) and $t = N \in \mathbb{N}$ (`summable_discreteF3SecondTerm_of_nat`, `discreteF3Second_eq_sum_of_nat`). Downstream theorems in Sections 2–6 are formalized in these terminating discrete regimes.

---

### 2. Iterated Euler Operators $\theta^r, \phi^r$ vs. $x^r \partial_x^r, y^r \partial_y^r$ for $r \ge 2$

- **Source location**: Section 3, Theorem 3.1, eqs. (3.3)–(3.4) (`main.tex` lines 304–309), and Section 6, eq. (6.8) together with its companion $\phi^r$ display (`main.tex` lines 739–742).
- **Note**: For $\theta = x \frac{\partial}{\partial x}$ and $\phi = y \frac{\partial}{\partial y}$, the preprint states
  $$(\theta)^r \mathcal{F}_3^{(1)} = \frac{(-1)^{r k_1} (a_1)_r (b_1)_r (-t_1)_{r k_1} x^r}{(c)_r} \mathcal{F}_3^{(1)}(a_1 + r, \dots; t_1 - r k_1, \dots)$$
  (and similarly for $(\phi)^r$ and $\mathcal{F}_3^{(2)}$). This holds for $r = 0, 1$ (since $\theta = x \partial_x$), but fails for $r \ge 2$ because $\theta^r \neq x^r \partial_x^r$ (e.g., $\theta^2 = x \partial_x + x^2 \partial_x^2$). At $r = 2$, $a_1 = a_2 = b_1 = b_2 = c = 1$, $t_1 = t_2 = t = 1$, $k_1 = k_2 = k = 1$, $x = y = 1/2$, the factor $(-1)_2 = 0$ makes every right-hand side vanish, whereas $\theta^2 \mathcal{F}_3^{(1)} = 5/8 \neq 0$ and $\theta^2 \mathcal{F}_3^{(2)} = 1/2 \neq 0$.
- **Compiling counterexamples**:
  - `eulerOp_sq_x_discreteF3First_ne`, `eulerOp_sq_y_discreteF3First_ne` (`Papers/arxiv_2401_07509/FirstDiffAndSums.lean`),
  - `eulerOp_sq_x_discreteF3Second_ne`, `eulerOp_sq_y_discreteF3Second_ne` (`Papers/arxiv_2401_07509/SecondDiffAndSums.lean`).
- **Amended theorems**:
  - `iteratedDeriv_x_discreteF3First`, `x_pow_mul_iteratedDeriv_x_discreteF3First`, `iteratedDeriv_y_discreteF3First`, `y_pow_mul_iteratedDeriv_y_discreteF3First` (`FirstDiffAndSums.lean`),
  - `iteratedDeriv_x_discreteF3Second`, `x_pow_mul_iteratedDeriv_x_discreteF3Second`, `iteratedDeriv_y_discreteF3Second`, `y_pow_mul_iteratedDeriv_y_discreteF3Second` (`SecondDiffAndSums.lean`).

---

### 3. Scalar Factor $a_2$ vs. $(a_2 - 1)$ in Difference Recursion #17

- **Source location**: Section 5, eq. (5.92) (`main.tex` lines 599–600).
- **Note**: The 17th second-order difference recursion writes
  $$a_2 \left(a_1 + \frac{1}{k_1}\Theta_{t_1} - 1\right)\mathcal{F}_3^{(1)}(a_1 - 1) - (a_1 - 1)\left(a_2 + \frac{1}{k_2}\Theta_{t_2} - 1\right)\mathcal{F}_3^{(1)}(a_2 - 1) = 0.$$
  Eliminating $\mathcal{F}_3^{(1)}$ between the two first-order contiguous relations $(a_1 + \frac{1}{k_1}\Theta_{t_1} - 1)\mathcal{F}_3^{(1)}(a_1 - 1) = (a_1 - 1)\mathcal{F}_3^{(1)}$ and $(a_2 + \frac{1}{k_2}\Theta_{t_2} - 1)\mathcal{F}_3^{(1)}(a_2 - 1) = (a_2 - 1)\mathcal{F}_3^{(1)}$ yields the factor $(a_2 - 1)$, not $a_2$, on the first term. At $a_1 = a_2 = 2$, $b_1 = b_2 = c = 1$, $t_1 = t_2 = 1$, $k_1 = k_2 = 1$, $x = y = 1$, the literal left-hand side equals $7 \neq 0$.
- **Compiling counterexample**: `discreteF3First_thetaDiff_rec17_literal_ne` (`Papers/arxiv_2401_07509/FirstThetaRecursions.lean`).
- **Formalized statement**: `discreteF3First_thetaDiff_rec17` (`Papers/arxiv_2401_07509/FirstThetaRecursions.lean`).

---

### 4. Undefined Shared Step $k$ in Difference Recursion #42

- **Source location**: Section 5, eq. (5.117) (`main.tex` line 635).
- **Note**: The 42nd second-order difference recursion writes
  $$c \left(b_1 + \frac{1}{k_1}\Theta_{t_1} - 1\right)\mathcal{F}_3^{(1)}(b_1 - 1) - (b_1 - 1)\left(c + \frac{1}{k}(\Theta_{t_1} + \Theta_{t_2})\right)\mathcal{F}_3^{(1)}(c + 1) = 0,$$
  combining $\Theta_{t_1}$ and $\Theta_{t_2}$ with an undefined shared parameter $1/k$ rather than $\frac{1}{k_1}\Theta_{t_1} + \frac{1}{k_2}\Theta_{t_2}$. When $k_1 \neq k_2$, the literal formula fails for every $k \in \mathbb{C}$ (for example at $a_1 = a_2 = 1$, $b_1 = 2$, $b_2 = 1$, $c = 1$, $N_1 = 1$, $N_2 = 2$, $k_1 = 1$, $k_2 = 2$, $x = -2$, $y = -1$, where $\Theta_{t_1}\mathcal{F}_3^{(1)}(c+1) + \Theta_{t_2}\mathcal{F}_3^{(1)}(c+1) = 0$ and the literal left-hand side evaluates to $-1/3 \neq 0$ independently of $k$).
- **Compiling counterexample**: `discreteF3First_thetaDiff_rec42_literal_ne` (`Papers/arxiv_2401_07509/FirstThetaRecursions.lean`).
- **Formalized statement**: `discreteF3First_thetaDiff_rec42` (`Papers/arxiv_2401_07509/FirstThetaRecursions.lean`).

---

### 5. Omitted Minus Signs in the $k = 1$ Kampé de Fériet Specialization of $\mathcal{F}_3^{(2)}$

- **Source location**: Section 6, eq. (6.2) (`main.tex` lines 655–662).
- **Note**: For $k = 1$, the preprint writes
  $$\mathcal{F}_3^{(2)}(a_1, a_2, b_1, b_2; c; t, 1, x, y) = F_{1:0,0}^{1:2,2}\!\left(\begin{matrix} -t : & a_1, b_1; & a_2, b_2 \\ c : & - ; & - \end{matrix}; x, y\right).$$
  Because the series definition of $\mathcal{F}_3^{(2)}$ at $k = 1$ carries the sign factor $(-1)^{m + n}$, the arguments of $F_{1:0,0}^{1:2,2}$ must be $-x$ and $-y$ rather than $+x$ and $+y$. At $a_1 = a_2 = b_1 = b_2 = c = 1$, $t = 1$, $x = 1/2$, $y = 0$, $\mathcal{F}_3^{(2)} = 3/2$ whereas the right-hand side with $(x, y)$ evaluates to $1/2$.
- **Compiling counterexample**: `discreteF3Second_one_ne_kampeDeFeriet_pos` (`Papers/arxiv_2401_07509/Foundations.lean`).
- **Formalized statement**: `discreteF3Second_one` (`Papers/arxiv_2401_07509/Foundations.lean`).

## Source & Attribution

- **Title**: *On the discrete analogues of Appell function $F_3$*
- **Author(s)**: Ravi Dwivedi, Vivek Sahai
- **Copyright**: Copyright © 2024 Ravi Dwivedi, Vivek Sahai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07509 (`arXiv:2401.07509v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–6 of `main.tex` (`arXiv:2401.07509`, submitted `2024-01-15`) under **standard Lean axioms**:

- **Convergence scope**: Because the series defining $\mathcal{F}_3^{(1)}$ and $\mathcal{F}_3^{(2)}$ diverge whenever $k_1 \ge 1$ (or $k \ge 1$) with non-terminating complex parameters (explicitly proved in `Foundations.lean`), the analytic, difference, differential, integral, summation, and recursion results of Sections 2–6 are formalized faithfully in the terminating discrete regimes ($t_1 = N_1 \in \mathbb{N}$, $t_2 = N_2 \in \mathbb{N}$, $t = N \in \mathbb{N}$ with $k_1, k_2, k \neq 0$, or nonpositive-integer parameters $a_i = -M_i$), alongside the classical convergence theorem for $F_3$ on $|x|, |y| < 1$, non-pole hypotheses $c \notin -\mathbb{N}$ (`NonPosIntFree c`), and standard Beta/Gamma integral half-plane conditions ($\operatorname{Re} b_1, \operatorname{Re} b_2, \operatorname{Re}(c - b_1 - b_2) > 0$, $\operatorname{Re} a_i > 0$, $\operatorname{Re}(-t_i) > 0$).
- **Statement discrepancies**: Five mathematical discrepancies in the compiled preprint—including the non-terminating convergence claim, $\theta^r/\phi^r$ vs. $x^r \partial_x^r / y^r \partial_y^r$ for $r \ge 2$, two difference recursion typos (#17 and #42), and omitted minus signs in eq. (6.2)—have compiling Lean counterexamples and sharp amended theorems documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

Root import file: [`Papers/arxiv_2401_07509.lean`](Papers/arxiv_2401_07509/)

| Module | Source Section(s) | Contents |
|:--- |:--- |:--- |
| [`Foundations.lean`](Papers/arxiv_2401_07509/Foundations.lean) | Sec. 1 (eqs. 1.1–1.6), Sec. 2 (2.1–2.8, 2.23–2.24), Sec. 6 (6.1–6.4) | Pochhammer API, Gauss multiplication `(1.6)`, `F₃`, `Ξ₁`, `Ξ₂`, Kampé de Fériet `F`, `₁ℱ₀`, `ℱ₃⁽¹⁾`, `ℱ₃⁽²⁾`, discrete Humbert functions, specializations `(2.1)–(2.5)` & `(6.1)–(6.2)`, termination reductions, `F₃` convergence on `‖x‖ < 1, ‖y‖ < 1`, divergence counterexamples, `(6.2)` disproof |
| [`Operators.lean`](Papers/arxiv_2401_07509/Operators.lean) | Sec. 2.1 (2.9), Sec. 2.2 (2.20, 2.22), Sec. 3 | Difference operators `Δ`, `ρ`, `Θ`, Euler operator `θ`, monomial actions, Gamma integral, 2D simplex Beta integral, generalized binomial series |
| [`FirstDifferenceEqs.lean`](Papers/arxiv_2401_07509/FirstDifferenceEqs.lean) | Sec. 2.1 Thm. 2.1 (2.10–2.11), Sec. 2.2 (2.25–2.26) | Coupled difference equations and discrete Humbert limits for `ℱ₃⁽¹⁾` |
| [`FirstIntegrals.lean`](Papers/arxiv_2401_07509/FirstIntegrals.lean) | Sec. 2.2 Thm. 2.2 (2.13–2.19) | Simplex double Beta integral and all six Gamma–Laplace integral representations in `a₁, a₂, b₁, b₂, -t₁, -t₂` for `ℱ₃⁽¹⁾` |
| [`FirstDiffAndSums.lean`](Papers/arxiv_2401_07509/FirstDiffAndSums.lean) | Sec. 3 Thm. 3.1 (3.1–3.4) & (3.8–3.13), Sec. 4 Thm. 4.1 (4.1–4.3) | Iterated forward differences (`\label{4.1}`–`\label{4.2}`), repaired `∂_x^r`/`x^r ∂_x^r` formulas + `θ^2`/`φ^2` counterexamples, 6 power-weighted derivatives on `Complex.slitPlane`, finite and infinite sums (`\label{5.1}`–`\label{5.3}`) |
| [`FirstRecursions.lean`](Papers/arxiv_2401_07509/FirstRecursions.lean) | Sec. 5 Thm. 5.1 (5.1–5.7) | All 7 integer parameter-shift recursions for `ℱ₃⁽¹⁾` and first-order contiguous operator elimination algebra |
| [`FirstDiffRecursions.lean`](Papers/arxiv_2401_07509/FirstDiffRecursions.lean) | Sec. 5 (5.10–5.19, 5.21–5.65) | All 10 first-order and 45 second-order Euler differential recursions for `ℱ₃⁽¹⁾` |
| [`FirstThetaRecursions.lean`](Papers/arxiv_2401_07509/FirstThetaRecursions.lean) | Sec. 5 (5.66–5.120) | All 10 first-order and 45 second-order `Θ_{t₁}, Θ_{t₂}` difference recursions for `ℱ₃⁽¹⁾`, plus compiling counterexamples & adjusted formulations for #17 (`5.92`) and #42 (`5.117`) |
| [`SecondBasicsAndIntegrals.lean`](Papers/arxiv_2401_07509/SecondBasicsAndIntegrals.lean) | Sec. 6 (6.3–6.7) | Symmetries, operator actions, Humbert limits, difference–differential equations, and all 5 integral representations (Thm. 6.1) for `ℱ₃⁽²⁾` |
| [`SecondDiffAndSums.lean`](Papers/arxiv_2401_07509/SecondDiffAndSums.lean) | Sec. 6 (6.8–6.17) | Repaired `∂_x^r`/`x^r ∂_x^r` formulas + `θ^2`/`φ^2` counterexamples, 6 power-weighted derivatives, Thm. 6.2 finite sums, and infinite generating series for `ℱ₃⁽²⁾` |
| [`SecondParamRecursions.lean`](Papers/arxiv_2401_07509/SecondParamRecursions.lean) | Sec. 6 (6.18–6.34, 6.80–6.89) | Seven integer parameter-shift recursions, 10 Euler differential relations, and 2 `Θ_t` relations for `ℱ₃⁽²⁾` |
| [`SecondEulerRecursions.lean`](Papers/arxiv_2401_07509/SecondEulerRecursions.lean) | Sec. 6 (6.35–6.79, 6.90–6.106) | All 45 second-order differential recursions and 17 second-order difference–differential recursions for `ℱ₃⁽²⁾` |

## Verification

Build and check the full formalization from the repository root with:

```bash
lake build
```
