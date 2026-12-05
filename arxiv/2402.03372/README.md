# Formalization of *On a Simple Continuation for Partial Sums* (`arXiv:2402.03372v1`)

This directory contains a complete Lean 4 formalization of Kamal Saleh's paper *On a Simple Continuation for Partial Sums* (`arXiv:2402.03372v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line citations below refer to the compiled source `ref.tex` in `arXiv:2402.03372v1` (Kamal Saleh, *On a Simple Continuation for Partial Sums*). Each discrepancy is amended in the main theorems and accompanied by a compiling counterexample on genuine real-valued functions in `Papers/arxiv_2402_03372/CalculusAndPDE.lean` or `Papers/arxiv_2402_03372/ErrataExamples.lean`.

### 1. Lower Summation Limit in the Alternating Monotone Decomposition (Section 2.1, `ref.tex:65`)

- **Source statement**: For $f(x) = \cos(\pi x) g(x)$ with $g$ monotonic, the paper writes
  $$\sum_{k=1}^x f(k) = \sum_{k=0}^{\lfloor x/2 \rfloor} g(2k) - \sum_{k=1}^{\lfloor (x+1)/2 \rfloor} g(2k-1).$$
- **Note**: The even-index sum starts at $k = 0$ rather than $k = 1$, which includes $g(0)$ even though the left-hand sum starts at $k = 1$ (and $g$ need only be defined on the positive integers).
- **Counterexample (`erratum_alternating_even_start_counterexample`)**: Taking $g(t) = (t + 1)^{-1}$ (strictly decreasing on $[0, \infty)$ with $\lim_{k \to \infty} g(k) = 0$) at $x = 1$, the left-hand side is $\cos(\pi) g(1) = -1/2$, whereas the right-hand side is $g(0) - g(1) = 1 - 1/2 = 1/2 \ne -1/2$.
- **Amended statement (`alternating_sum_even_odd`)**:
  $$\sum_{k=1}^n \cos(\pi k) g(k) = \sum_{k=1}^{\lfloor n/2 \rfloor} g(2k) - \sum_{k=1}^{\lfloor (n+1)/2 \rfloor} g(2k-1).$$

### 2. Factorial Denominator in the Power Series of $H_x^{(m)}$ (Section 3.2.1, `ref.tex:89`)

- **Source statement**: For the generalized harmonic continuation $H_x^{(m)}$, the paper writes
  $$H_x^{(m)} = \sum_{n=1}^\infty \frac{(-1)^{n+1}(m+n-1)_{m-1}\zeta(m+n)x^n}{n!}.$$
- **Note**: Since $(m+n-1)_{m-1} = (m+n-1)! / n!$, the binomial coefficient arising from $(1 + x/k)^{-m}$ is $\binom{m+n-1}{m-1} = \frac{(m+n-1)_{m-1}}{(m-1)!}$ rather than $\frac{(m+n-1)_{m-1}}{n!}$ (the two denominators $(m - 1)!$ and $n!$ agree only when $n = m - 1$, not for all $n$ when $m = 2$).
- **Counterexample (`genHarmonicCont_powerSeries_source_erratum`)**: For $m = 3$ and $x = 1/4$, $H_{1/4}^{(3)} \le 3/4$, whereas the literal series with denominator $(n + 1)!$ (in zero-based indexing) strictly exceeds $3/4$.
- **Amended statement (`genHarmonicCont_powerSeries`)**: For $m \ge 2$ and $|x| < 1$,
  $$H_x^{(m)} = \sum_{n=0}^\infty (-1)^{n+2} \frac{(m + n)_{m - 1}}{(m - 1)!} \zeta(m + n + 1) x^{n + 1}.$$

### 3. Lower-Bound Taylor Series Around $y = x + 1$ (Section 3.2.2, `ref.tex:94`)

- **Source statement**: Expanding $\sum_{k=y}^x f(k)$ with respect to $y$ around $x + 1$, the paper writes
  $$\sum_{k=y}^x f(k) = L(y - x + 1) + f(x) + \sum_{k=1}^\infty \frac{(y - x - 1)^k}{k!} \sum_{n=0}^\infty f^{(k)}(n + x).$$
- **Note**: Evaluating at $y = x + 1$ should give $0$ by the empty-sum rule, whereas the linear term $L(y - x + 1)$ has the opposite sign and offset from $-L(y - x - 1) = L(x - y + 1)$, and the inner derivative sums are shifted by $1$ ($f^{(k)}(n + x + 1)$ rather than $f^{(k)}(n + x)$, with no isolated $f(x)$ term).
- **Counterexample (`erratum_lower_taylor_counterexample`)**: Taking $f(t) = 1/t$ ($L = 0$, smooth and strictly decreasing on $(0, \infty)$) at $x = 1$ and $y = 2$, `contSum f 0 2 1 = 0`, whereas the literal right-hand side evaluates to $f(1) = 1 \ne 0$.
- **Amended statement (`contSum_taylor_lower`)**:
  $$\mathrm{contSum}(f, L, y, x) = L(x - y + 1) + \sum_{k=1}^\infty \frac{(y - x - 1)^k}{k!} \sum_{n=0}^\infty f^{(k)}(n + x + 1).$$

### 4. Signs of the Integral Terms When Integrating Continued Sums (Section 3.3, `ref.tex:100, 102`)

- **Source statements**:
  - Upper-bound integral (`ref.tex:100`):
    $$\int_a^x \sum_{k=y}^t f(k)\,dt = \frac{L((x-y+1)^2-(a-y+1)^2)}{2} + \sum_{k=1}^\infty \left(f(k+y-1)(x-a) + \int_{k+a}^{k+x} f(t)\,dt\right).$$
  - Lower-bound integral (`ref.tex:102`):
    $$\int_a^y \sum_{k=t}^x f(k)\,dt = \frac{L((x-a+1)^2-(x-y+1)^2)}{2} - \sum_{k=0}^\infty \left(\int_{k+a}^{k+y} f(t)\,dt + f(k+x+1)(y-a)\right).$$
- **Note**: Integrating $f(k + y - 1) - f(k + t)$ with respect to $t$ yields $-\int_{k+a}^{k+x} f(t)\,dt$ (opposite sign in line 100), and integrating $f(k + t) - f(k + x + 1)$ with respect to $t$ yields $+\sum_{k=0}^\infty (\int_{k+a}^{k+y} f(t)\,dt - f(k+x+1)(y-a))$ (opposite sign before the sum in line 102).
- **Counterexamples (`erratum_integral_upper_sign_counterexample`, `erratum_integral_lower_sign_counterexample`)**: For $f(t) = 1/t$ ($L = 0$, smooth and strictly decreasing on $(0, \infty)$):
  - With $y = 1, a = 0, x = 1$, $\int_0^1 H_t\,dt = \gamma > 0$, whereas the literal series $\sum_{k=1}^\infty (1/k + \ln((k+1)/k))$ diverges (its `tsum` in Lean is $0 \ne \gamma$).
  - With $x = 1, a = 1, y = 2$, $\int_1^2 \mathrm{contSum}(1/\cdot, 0, t, 1)\,dt = 1 - \gamma > 0$, whereas the literal series $-\sum_{k=0}^\infty (\ln((k+2)/(k+1)) + 1/(k+2))$ diverges (its `tsum` in Lean is $0$).
- **Amended statements (`integral_contSum_upper`, `integral_contSum_lower`)**:
  $$\int_a^x \mathrm{contSum}(f, L, y, t)\,dt = \frac{L((x-y+1)^2-(a-y+1)^2)}{2} + \sum_{k=1}^\infty \left(f(k+y-1)(x-a) - \int_{k+a}^{k+x} f(t)\,dt\right),$$
  $$\int_a^y \mathrm{contSum}(f, L, t, x)\,dt = \frac{L((x-a+1)^2-(x-y+1)^2)}{2} + \sum_{k=0}^\infty \left(\int_{k+a}^{k+y} f(t)\,dt - f(k+x+1)(y-a)\right).$$

### 5. Unit Integral, Alternating Zeta Series, and Antiderivative Coefficient for $H_x^{(m)}$ (Sections 3.3 & 4.3, `ref.tex:104, 106, 149`)

- **Source statements**:
  - Unit integral (`ref.tex:104`): $\int_0^1 H_x^{(m)}\,dx = \zeta(m) - m + 1$.
  - Alternating zeta series (`ref.tex:106`): $\sum_{n=2}^\infty \frac{(-1)^n (k+n-2)_{k-1} \zeta(k+n-1)}{n!} = \zeta(k) - k + 1$.
  - Antiderivative identity (`ref.tex:149`): $-(m - 1) H_x^{(m - 1)} = \int_0^x H_t^{(m)}\,dt - \zeta(m) x$.
- **Note**: Integrating $H_x^{(m)} = \sum_{k=1}^\infty (k^{-m} - (k+x)^{-m})$ from $0$ to $1$ produces $\zeta(m) - \frac{1}{m - 1}$ rather than $\zeta(m) - m + 1$, and an antiderivative of $t^{-m}$ is $-\frac{1}{(m - 1) t^{m - 1}}$ rather than $-(m - 1) t^{-(m - 1)}$. The first and third formulas (`ref.tex:104` and `ref.tex:149`) hold for $m = 2$ (where $m - 1 = \frac{1}{m - 1} = 1$) but fail for $m \ge 3$. By contrast, the alternating zeta series (`ref.tex:106`) inherits the denominator $n!$ from `ref.tex:89` instead of $(k - 1)!\,n$ (in addition to having $\zeta(k) - k + 1$ rather than $\zeta(k) - \frac{1}{k - 1}$ on the right-hand side), and therefore already fails at $k = 2$ as well as for $k \ge 3$. Moreover, for $k = 2$, even with the repaired denominator $(k - 1)!\,n$, the integrated zeta series does not converge unconditionally and holds instead as an Abel limit $b \to 1^-$.
- **Counterexamples (`integral_genHarmonicCont_zero_one_source_erratum`, `tsum_descFactorial_zeta_source_erratum`, `erratum_genHarmonic_antidiff_coeff_counterexample`)**: At $m = 3$, $\int_0^1 H_x^{(3)}\,dx = \zeta(3) - 1/2 \ne \zeta(3) - 2$, and at $x = 2$, $-2 H_2^{(2)} = -5/2 \ne \int_0^2 H_t^{(3)}\,dt - 2\zeta(3) = -11/4$; at $k = 2$, `tsum_descFactorial_zeta_source_erratum` shows that the series with denominator $(2 - 1)!\,(n + 2)$ is not unconditionally summable, while `tsum_descFactorial_zeta_eq` proves the repaired Abel-limit evaluation.
- **Amended statements (`integral_genHarmonicCont_zero_one`, `tsum_descFactorial_zeta_eq`, `antidiffContSum_inv_pow_eq`)**: For integers $m \ge 2$ and $x > -1$,
  $$\int_0^1 H_x^{(m)}\,dx = \zeta(m) - \frac{1}{m - 1}, \qquad -\frac{1}{m - 1} H_x^{(m - 1)} = \int_0^x H_t^{(m)}\,dt - \zeta(m) x.$$

### 6. Theorem 4.1: Root-Selector Hypothesis and Fractional-Part Convention (Section 4.1, Theorem 4.1)

- **Source statement**: Theorem 4.1 states that if $x_n$ denotes the $n$-th largest root of $\bar{H}_x$, then $\lim_{n \to \infty} \{x_n\} = -\frac{1}{\pi}\arctan\left(\frac{\pi}{\ln 2}\right)$, where $\{x\}$ is the fractional part of $x$.
- **Note**:
  - **Root-selector hypothesis**: In `Papers/arxiv_2402_03372/ApplicationsAndErrata.lean`, `exists_altHarmonicCont_root_in_Ioo` proves that $\bar{H}_x$ has at least one root in $(-n - 1, -n)$ for every integer $n \ge 1$. The asymptotic theorems `theorem_4_1_altHarmonicCont_root_asymptotics` and `theorem_4_1_altHarmonicCont_root_fract` quantify over any root selector $r : \mathbb{N} \to \mathbb{R}$ satisfying $r(n) \in (-n - 1, -n)$ and $\bar{H}_{r(n)} = 0$ (for all sufficiently large $n$), rather than constructing the $n$-th largest root $x_n$ via uniqueness of the root in $(-n - 1, -n)$ for large $n$ and finiteness of roots in $[-N, \infty)$.
  - **Fractional-part convention**: The paper writes $\{x_n\} \to -\frac{1}{\pi}\arctan\left(\frac{\pi}{\ln 2}\right)$, corresponding to the signed offset $x_n + n \in (-1, 0)$ from $-n$. In Lean, `theorem_4_1_altHarmonicCont_root_asymptotics` proves $\lim_{n \to \infty} (r(n) + n) = -\frac{1}{\pi}\arctan\left(\frac{\pi}{\ln 2}\right)$, whereas `theorem_4_1_altHarmonicCont_root_fract` uses Mathlib's `Int.fract` convention ($\operatorname{Int.fract}(x) = x - \lfloor x \rfloor \in [0, 1)$) and proves $\lim_{n \to \infty} \operatorname{Int.fract}(r(n)) = 1 - \frac{1}{\pi}\arctan\left(\frac{\pi}{\ln 2}\right)$.

### 7. Minor Typographical Notes

- `ref.tex:67`: missing closing parenthesis in $f(k+x)$.
- `ref.tex:94`: $f'(k+m)$ is written for $f'(k+y)$ in the lower-bound derivative formula.
- `ref.tex:149`: the derivation of $\sum_{k=1}^x \frac{k^2}{2} = \frac{x(x+1)(2x+1)}{12}$ is printed twice consecutively.

## Source & Attribution

- **Title**: *On a Simple Continuation for Partial Sums* (arXiv metadata title: *A Simple Continuation for Partial Sums*)
- **Author(s)**: Kamal Saleh
- **Copyright**: Copyright © 2024 Kamal Saleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03372 (`arXiv:2402.03372v1`); arXiv `math.GM` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable definition, lemma, proposition, theorem, formula, and example in the compiled source `ref.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated inside `namespace Papers.arxiv_2402_03372`:

1. **Core Operators (`Papers/arxiv_2402_03372/Defs.lean`)**:
   - Generalized continued sum `contSum f L y x` and base continued sum `contSumOne f L x`.
   - Generalized continued product `contProd f L y x` and base continued product `contProdOne f L x`.
   - Continued harmonic numbers `harmonicCont x`, generalized harmonic numbers `genHarmonicCont m x`, and alternating harmonic numbers `altHarmonicCont x`.
   - Euler–Maclaurin derivative approximation `derivApprox f L x` and antiderivative summation operators `antidiffContSum f F L y x` and `antidiffContSumLower f F L y x`.
   - Empty-range rules (`contSum_self_sub_one`, `contProd_self_sub_one`) and reflection identities (`contSum_reflection`, `contProd_reflection_inv_fun`, `contProd_reflection`).

2. **Base Formula, Product Formula & Algebraic Properties (`Papers/arxiv_2402_03372/ContinuationAndAlgebra.lean`)**:
   - **Section 2.1**: Lemma 2.1 (`tendsto_partialSum_sub_shift_nat`, `hasSum_contSumOne_nat`, `contSumOne_nat_eq_sum`, `contSumOne_int_eq_sum`), monotonicity convergence and floor/ceiling sandwich bounds (`summable_sub_shift_of_antitone`, `contSum_antitone_sandwich`, `contSum_monotone_sandwich`), telescoping series at $x = 1$ (`contSum_telescoping_one`), and alternating monotone decomposition (`alternating_sum_even_odd`, `summable_paired_alternating_sub_shift`).
   - **Section 2.2**: General lower- and upper-bound formula (`contSum_eq_contSumOne_sub`, `contSum_int_interval`).
   - **Section 2.3**: Continued product formula (`contProd_eq_exp_contSum_log`, `contProd_int_interval`), the $f(t) = (1 + 1/t)^t$ identity (`contProdOne_example_one_add_inv_pow`), and divergence when $L = 0$ (`tendsto_partialProd_atTop_of_tendsto_zero`).
   - **Section 3.1**: Recurrence relations (`contSum_recurrence_left`, `contSum_recurrence_right`, `contProd_recurrence_left`, `contProd_recurrence_right`) and arbitrary-split Chasles identities (`contSum_split`, `contProd_split`).

3. **Differentiation, PDEs & Integration of Sums (`Papers/arxiv_2402_03372/CalculusAndPDE.lean`)**:
   - **Section 3.2.1**: Upper-bound derivatives (`hasDerivAt_contSum_upper`, `deriv_contSum_upper`, `iteratedDeriv_contSum_upper`), Taylor series around $y - 1$ (`contSum_taylor_upper`, `contSum_taylor_upper_of_analyticOn`), power series for $H_x$ and $H_x^{(m)}$ (`harmonicCont_powerSeries`, `genHarmonicCont_powerSeries`), and upper-bound product derivatives (`hasDerivAt_contProd_upper`, `deriv_contProd_upper`).
   - **Section 3.2.2**: Lower-bound derivatives (`hasDerivAt_contSum_lower`, `deriv_contSum_lower`, `hasDerivAt_contProd_lower`, `deriv_contProd_lower`) and repaired lower-bound Taylor series around $x + 1$ (`contSum_taylor_lower`).
   - **Section 3.2.3**: Boundary transport equations, first-order transport PDEs (`contSum_transport_pde`, `contProd_transport_pde`), mixed second-order linear PDE (`contSum_mixed_second_deriv_pde`), and nonlinear second-order product PDE (`contProd_nonlinear_second_deriv_pde`).
   - **Section 3.3**: Repaired upper- and lower-bound integral formulas (`integral_contSum_upper`, `integral_contSum_lower`), unit integrals $\int_0^1 H_x\,dx = \gamma$ (`integral_harmonicCont_zero_one`) and $\int_0^1 H_x^{(m)}\,dx = \zeta(m) - \frac{1}{m - 1}$ (`integral_genHarmonicCont_zero_one`), and alternating zeta series evaluations (`tsum_zeta_div_eq_eulerMascheroni`, `tsum_descFactorial_zeta_eq`).

4. **Applications & Source Discrepancy Counterexamples (`Papers/arxiv_2402_03372/ApplicationsAndErrata.lean`, `Papers/arxiv_2402_03372/ErrataExamples.lean`)**:
   - **Section 4.1**: Series and special-function representations for $H_x$, $H_x^{(m)}$ (via `riemannZeta` and `HurwitzZeta.hurwitzZeta`), and $\bar{H}_x$ (via `Real.digamma`), half-integer values $\bar{H}_{k + 1/2} = \ln 2$ (`altHarmonicCont_half_int`), reflection identity (`altHarmonicCont_reflection`), and Theorem 4.1 on the asymptotic fractional parts of roots of $\bar{H}_x$ (`exists_altHarmonicCont_root_in_Ioo`, `theorem_4_1_altHarmonicCont_root_asymptotics`, `theorem_4_1_altHarmonicCont_root_fract`).
   - **Section 4.2**: First-order Euler–Maclaurin formula (`euler_maclaurin_first_order_int`) and exact integral preservation $\int_a^b A_f(x)\,dx = \int_a^b f(x)\,dx$ on integer intervals (`integral_derivApprox_eq_integral`).
   - **Section 4.3**: Upper- and lower-bound antiderivative summation identities (`antidiffContSum_int_interval`, `antidiffContSumLower_eq_antidiffContSum`), concrete evaluations for $1$, $t$, $1/t$ ($\sum_{k=1}^x \ln k = \int_0^x H_t\,dt - \gamma x$ and $\psi(x+1) + \gamma = H_x$), and $1/t^m$, and Bernoulli/Faulhaber power-series continuations (`bernoulli_powerSeries_contSum`, `bernoulli_shifted_powerSeries_contSum`).
   - **Formalization Notes Counterexamples (`ErrataExamples.lean`)**: Formal Lean disproofs of the literal unadjusted formulas noted in `## Formalization Notes`.
