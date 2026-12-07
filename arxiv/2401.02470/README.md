# Combinatorial sums, series and integrals involving odd harmonic numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Kunle Adegoke, Robert Frontczak, and Taras Goy,
> *Combinatorial sums, series and integrals involving odd harmonic numbers*,
> [`arXiv:2401.02470v1`](https://arxiv.org/abs/2401.02470) (January 2024).

All declarations live strictly in `namespace Papers.arxiv_2401_02470`, export through the root
module [`Papers/arxiv_2401_02470.lean`](Papers/arxiv_2401_02470/), and are proved with zero
`sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All counterexamples, divergence proofs, and amended statements below are formalized strictly in
`namespace Papers.arxiv_2401_02470` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Line citations refer to
`main.tex` (`arXiv:2401.02470v1`).

### 1. Proof of Theorem 1: Convergence Interval of $\sum \binom{2n}{n} x^n$ (`main.tex:217`)

- **Printed text**: In the proof of Theorem 1 (`main.tex:217`), the series
  $\sum_{n=0}^{\infty} \binom{2n}{n} x^n = \frac{1}{\sqrt{1 - 4x}}$ is stated for
  $x \in (-1/4, 1/4]$.
- **Note**: At $x = 1/4$, the terms satisfy $\binom{2n}{n} 4^{-n} \sim (\pi n)^{-1/2}$, so
  the series diverges to $+\infty$; at $x = -1/4$, it converges conditionally to $1/\sqrt{2}$. The
  actual domain of convergence is $[-1/4, 1/4)$, which agrees with the domain stated in Theorem 1
  itself (`main.tex:209`).
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2401_02470.not_summable_centralBinom_mul_one_fourth_pow` and
    `Papers.arxiv_2401_02470.not_tendsto_sum_centralBinom_one_fourth`
    (`Papers/arxiv_2401_02470/CombinatorialSums.lean`).
  - Amended statement: `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_pow` (`|x| < 1 / 4`) and
    `Papers.arxiv_2401_02470.tendsto_sum_centralBinom_neg_one_fourth` (`x = -1 / 4`)
    (`Papers/arxiv_2401_02470/SeriesTools.lean`).

### 2. Section 4 Parameter Range for $s$ (`main.tex:517`)

- **Printed text**: `main.tex:517` states $s < \frac{1}{4\alpha} \approx 0.155$ when substituting
  $x = s\alpha$ and $x = s\beta$ into `\eqref{chen_id}`.
- **Note**: Substituting $x = s\alpha$ into `\eqref{chen_id}` (`x \in [-1/4, 1/4)`) requires
  $-1/(4\alpha) \le s < 1/(4\alpha)$ (and $|s| < 1/(4\alpha)$ ensures absolute convergence of both
  $\alpha$ and $\beta$ series). Without a lower bound, $s = -1$ satisfies $s < 1/(4\alpha)$, yet the
  $n$-th term $\binom{2n}{n} (-1)^n O_n L_{n+t}$ does not tend to $0$, so the series diverges.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2401_02470.not_sec4_printed_s_lt`
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).
  - Amended statements: `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_lucas`,
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_fib`, and
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_gibonacci` for
    `|s| < 1 / (4 * φ)` (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).

### 3. Theorem 14: Fibonacci/Lucas Index Shift (`main.tex:559,560,564`)

- **Printed text**: The three left-hand sides print $L_{n+t}$, $F_{n+t}$, and $G_{n+t}$ with
  denominators $16^n$.
- **Note**: Setting $x = \alpha^2/16$ and $x = \beta^2/16$ in `\eqref{chen_id}` yields
  $L_{2n+t}$, $F_{2n+t}$, and $G_{2n+t}$ on the left-hand side; at $t = 0$, the printed $L_n$ series
  is strictly smaller termwise (for $n \ge 2$) than the $L_{2n}$ series, which equals the printed
  right-hand side.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2401_02470.not_thm14_printed_lucas`
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).
  - Amended statements (for all $t \in \mathbb{Z}$):
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_lucas_two_mul_add`,
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add`,
    and
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_gibonacci_two_mul_add`
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).

### 4. Lemma 5: Sign Factor in Subtraction Identities (`main.tex:606–607`)

- **Printed text**: Lemma 5 (`\label{lem.rsoebsn}`, `main.tex:606–607`) writes
  $\sqrt{\alpha^r} - \sqrt{\beta^r} = \sqrt{L_r - 2}$ (for even $r \in \mathbb{Z}$) and
  $\sqrt{\alpha^r} - \sqrt{-\beta^r} = \sqrt{\sqrt{5}\,F_r - 2}$ (for odd $r \in \mathbb{Z}$).
- **Note**: For $r < 0$, $\alpha^r < 1 < \beta^r$ (even $r$) or $\alpha^r < 1 < -\beta^r$
  (odd $r$), so the left-hand side is strictly negative. The correct identities carry $\mathrm{sgn}(r)$
  on the right-hand side (positive for $r \ge 0$, negative for $r < 0$).
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2401_02470.not_lem5_printed_even_sub` ($r = -2$) and
    `Papers.arxiv_2401_02470.not_lem5_printed_odd_sub` ($r = -1$)
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).
  - Amended statements: `Papers.arxiv_2401_02470.sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow`
    and `Papers.arxiv_2401_02470.sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow` (together
    with explicit non-negative and negative corollaries)
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).

### 5. Theorem 18: Extraneous Factor and Sign Factor (`main.tex:617,619`)

- **Printed text**: For even $r$ and $t \in \mathbb{Z}$, Theorem 18 (`main.tex:617,619`) prints
  $\sqrt{L_r L_{r+2t} + (-1)^t 2}$ in the Lucas formula (`main.tex:617`) and omits
  $\mathrm{sgn}(r + 2t)$ in front of the $\sqrt{L_{r+2t} - 2}$ radical — namely
  $\sqrt{L_{r+2t} - (-1)^t 2}$ when $t$ is even (`main.tex:617` second term, `main.tex:619` first
  term) and $\sqrt{L_{r+2t} + (-1)^t 2}$ when $t$ is odd (`main.tex:617` first term, `main.tex:619`
  second term).
- **Note**:
  1. The factor $L_r$ inside $\sqrt{L_r L_{r+2t} + (-1)^t 2}$ is extraneous (contradicting the
     paper's own specialization `main.tex:629` at $(r, t) = (2, 0)$, where $L_2 = 3$ would give
     $\sqrt{3 \cdot 3 + 2} = \sqrt{11}$ instead of $\sqrt{3 + 2} = \sqrt{5}$).
  2. By Lemma 5 applied at $r + 2t$, when $t$ is even the radical $\sqrt{L_{r+2t} - (-1)^t 2} =
     \sqrt{L_{r+2t} - 2}$ carries the sign factor $\mathrm{sgn}(r + 2t)$ (which equals $-1$ when
     $r + 2t < 0$, e.g., at $(r, t) = (2, -2)$), while $\sqrt{L_{r+2t} + (-1)^t 2} =
     \sqrt{L_{r+2t} + 2}$ carries $+1$. When $t$ is odd, $(-1)^t = -1$ swaps which printed
     radical equals $\sqrt{L_{r+2t} - 2}$: the $\ln L_r$ term of `main.tex:617` and the
     $r \ln \alpha$ term of `main.tex:619` contain $\sqrt{L_{r+2t} + (-1)^t 2} =
     \sqrt{L_{r+2t} - 2}$ and carry $\mathrm{sgn}(r + 2t)$ (equal to $-1$ when $r + 2t < 0$, e.g.,
     at $(r, t) = (2, -3)$), whereas $\sqrt{L_{r+2t} - (-1)^t 2} = \sqrt{L_{r+2t} + 2}$ carries
     $+1$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2401_02470.not_thm18_printed_lucas_two_zero` at $(r, t) = (2, 0)$,
    `Papers.arxiv_2401_02470.not_thm18_printed_lucas_two_neg_two` at $(r, t) = (2, -2)$, and
    `Papers.arxiv_2401_02470.not_thm18_printed_fib_two_neg_two` at $(r, t) = (2, -2)$
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).
  - Amended statements: `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even`,
    `..._of_odd`, `..._fib_div_pow_of_even`, and `..._of_odd`
    (`Papers/arxiv_2401_02470/FibonacciSeries.lean`).

### 6. Corollary 23 Specializations (`main.tex:770–776`)

- **Printed text**: `main.tex:770–776` prints alternating series with $(-1)^n$ on the left-hand side
  and free summation variable $n$ in $F_{n-2}$ and $L_{n-2}$ on the right-hand side.
- **Note**: Substituting $x = \alpha/8$ and $x = \beta/8$ (without a minus sign) into
  Corollary 23 (`main.tex:760`) produces the non-alternating series (without $(-1)^n$) and evaluates
  to the stated right-hand side once $n - 2$ is replaced by $t - 2$. With $(-1)^n$ retained and
  $n \mapsto t$, both identities fail at $t = 0$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2401_02470.not_cor23_printed_lucas_zero` and
    `Papers.arxiv_2401_02470.not_cor23_printed_fib_zero`
    (`Papers/arxiv_2401_02470/OddHarmonicShiftSeries.lean`).
  - Amended statements (for all $t \in \mathbb{Z}$):
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_add_two_mul_eight_pow`
    and
    `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_add_two_mul_eight_pow`
    (`Papers/arxiv_2401_02470/OddHarmonicShiftSeries.lean`).

### 7. Theorem 25 (`main.tex:793–844`)

- **Printed text**: Theorem 25 (`\label{th17}`, `main.tex:793`) is stated for all nonnegative
  integers $t \ge 0$.
- **Note**: The algebraic identity `main.tex:838–843`,
  $\sqrt{\alpha}\alpha^t \pm \sqrt{-\beta}\beta^t$, is invoked in the proof at shifted exponent
  $t - 1$. At $t = 0$, $t - 1 = -1 < 0$, so $\sqrt{\alpha}\alpha^{-1} - \sqrt{-\beta}\beta^{-1} < 0$
  and equals $-\sqrt{\sqrt{5}\,F_{-1} - 2}$ rather than $+\sqrt{\sqrt{5}\,F_{-1} - 2}$. Consequently,
  both formulas in Theorem 25 hold for all $t \ge 1$ and fail at $t = 0$. (In addition, the proof
  display `main.tex:834` prints an extraneous $1/\sqrt{\alpha}$ on the first term and $\beta^{t-2}$
  instead of $\sqrt{-\beta}\,\beta^{t-1}$ on the second; this typo does not affect the $t \ge 1$
  statement.)
- **Formalization**:
  - Counterexamples at $t = 0$: `Papers.arxiv_2401_02470.not_thm25_printed_fib_zero` and
    `Papers.arxiv_2401_02470.not_thm25_printed_lucas_zero`
    (`Papers/arxiv_2401_02470/EvenOddHarmonicSeries.lean`).
  - Amended statements: unified signed identities for all $t \in \mathbb{Z}$
    (`hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_even`, `..._of_odd`,
    `..._lucas_...`) and the exact printed formulas for $t \in \mathbb{N}$ with $1 \le t$
    (`..._nat_of_even`, `..._nat_of_odd`) (`Papers/arxiv_2401_02470/EvenOddHarmonicSeries.lean`).

### 8. Section 6 Special Integral Identity (`main.tex:889`)

- **Printed text**: `main.tex:889` prints
  $\int_0^\infty \frac{x^2}{x^4 + L_{4m}x^2 + 1} \ln x\,dx = -\frac{m\pi}{\sqrt{5}\,F_{2m}}\ln\alpha$.
- **Note**: Substituting `main.tex:884–885` into
  $\frac{1}{2}\big((2x^2 + L_{4m}) - L_{4m}\big)/(x^4 + L_{4m}x^2 + 1)$ and applying
  $L_{4m} - 5F_{2m}^2 = 2$ gives a positive right-hand side $+\frac{m\pi}{\sqrt{5}\,F_{2m}}\ln\alpha$
  for every $m \ge 1$.
- **Formalization**:
  - Counterexample at $m = 1$: `Papers.arxiv_2401_02470.not_integral_sq_div_quartic_lucas_mul_log_printed`
    (`Papers/arxiv_2401_02470/FibonacciIntegrals.lean`).
  - Amended statement (for all $m \ge 1$):
    `Papers.arxiv_2401_02470.integral_sq_div_quartic_lucas_mul_log`
    (`Papers/arxiv_2401_02470/FibonacciIntegrals.lean`).

## Source & Attribution

- **Title**: *Combinatorial sums, series and integrals involving odd harmonic numbers*
- **Author(s)**: Kunle Adegoke, Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2024 Kunle Adegoke, Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02470 (`arXiv:2401.02470v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, lemma, proposition, theorem, corollary, and proof in
`main.tex` (`arXiv:2401.02470v1`) is formalized under standard Lean
axioms. During formalization, eight statement discrepancies in `main.tex` were identified; for each
one, the formalization provides a proved counterexample/divergence theorem under standard Lean
axioms together with the sharp amended theorem (all downstream results are proved on the repaired
statements). Full details appear in `## Formalization Notes`:

1. Proof of Theorem 1 (`main.tex:217`): domain of $\sum \binom{2n}{n} x^n$ is $[-1/4, 1/4)$, not
   $(-1/4, 1/4]$.
2. Section 4 parameter range (`main.tex:517`): $|s| < 1/(4\alpha)$, not $s < 1/(4\alpha)$ (diverges
   at $s = -1$).
3. Theorem 14 (`main.tex:559,560,564`): left-hand side indices are $L_{2n+t}, F_{2n+t}, G_{2n+t}$,
   not $L_{n+t}, F_{n+t}, G_{n+t}$.
4. Lemma 5 (`main.tex:606–607`): subtraction identities require the sign factor $\mathrm{sgn}(r)$.
5. Theorem 18 (`main.tex:617,619`): extraneous factor $L_r$ in $\sqrt{L_r L_{r+2t} + (-1)^t 2}$
   and missing sign factor $\mathrm{sgn}(r + 2t)$ on $\sqrt{L_{r+2t} - 2}$ (i.e., on
   $\sqrt{L_{r+2t} - (-1)^t 2}$ for even $t$ and on $\sqrt{L_{r+2t} + (-1)^t 2}$ for odd $t$).
6. Corollary 23 special cases (`main.tex:770–776`): extraneous $(-1)^n$ on the left-hand side and
   free index $n - 2$ instead of $t - 2$ on the right-hand side.
7. Theorem 25 (`main.tex:793–844`): holds for all $t \ge 1$ and fails at $t = 0$ (plus minor proof
   display typos at `main.tex:834`).
8. Section 6 special integral (`main.tex:889`): sign is $+\frac{m\pi}{\sqrt{5} F_{2m}}\ln\alpha$,
   not $-\frac{m\pi}{\sqrt{5} F_{2m}}\ln\alpha$.

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Sequences.lean`](Papers/arxiv_2401_02470/Sequences.lean) | Sec 1 (`L101–135`), Sec 2 (`L255`), Sec 6 (`L887`) | `Int.lucas` Binet/positivity helpers, `gibonacci` sequences, `catalanExt` ($C_{-1} = -1/2$), dyadic harmonic–odd-harmonic relations |
| [`SeriesTools.lean`](Papers/arxiv_2401_02470/SeriesTools.lean) | Sec 1–2 background (`L217`, `L243`, `L246`) | Leibniz alternating test & Abel endpoint limit, central-binomial/harmonic decay, power-series uniqueness, Cauchy products, $\sum \binom{2n}{n} x^n$ (`|x| < 1/4` and `-1/4`) |
| [`BoyadzhievSeries.lean`](Papers/arxiv_2401_02470/BoyadzhievSeries.lean) | Sec 1 (`\eqref{eq.royfy2s}`), Sec 2 (`\eqref{eq.rqnwwad}`) | Boyadzhiev shifted-binomial and central-binomial harmonic generating series (incl. endpoints) |
| [`SpecialGeneratingSeries.lean`](Papers/arxiv_2401_02470/SpecialGeneratingSeries.lean) | Sec 2 (`\eqref{Sn_id}`, `L302`), Sec 5 (`L693–694`) | Logarithmic-square series, Furdui dilogarithm series, `arcsinSqrtRatio`, $\sum \binom{2n}{n} \frac{x^n}{2n+1}$ |
| [`LogIntegral.lean`](Papers/arxiv_2401_02470/LogIntegral.lean) | Sec 2 Lemma 1, Lemma 2, 7 cases, Theorem 1 (`L160–228`) | Fundamental log-integral $\int_0^\infty \frac{\ln x}{(a^2+x^2)^{n+1}}\,dx$, Lemma 2, all 7 specializations, Chen generating functions on $[-1/4, 1/4)$ and $(-1/4, 1/4]$ |
| [`CatalanHarmonicSums.lean`](Papers/arxiv_2401_02470/CatalanHarmonicSums.lean) | Sec 2 Corollaries 2–5, Remarks 1–2 (`L231–313`) | Catalan–harmonic and central-binomial odd-harmonic convolution sums (including Carlitz Fibonacci–Lucas extension) |
| [`CombinatorialSums.lean`](Papers/arxiv_2401_02470/CombinatorialSums.lean) | Sec 2 `L217`, Theorems 6–9, Remark 3, Corollary 10 (`L316–437`) | Endpoint divergence at $x = 1/4$, hyperharmonic–binomial sums, $S_n$ identities, Spieß harmonic convolution, second-order harmonic sum |
| [`DerivativeIdentities.lean`](Papers/arxiv_2401_02470/DerivativeIdentities.lean) | Sec 3 Lemmas 3–4, Theorem 11 (`L440–509`) | Iterated derivatives of $\frac{\ln a}{a}$ and $\frac{1}{x^2+a^2}$, differentiation under $\int_0^\infty$, Pochhammer–binomial sums |
| [`FibonacciSeries.lean`](Papers/arxiv_2401_02470/FibonacciSeries.lean) | Sec 4 Theorems 12–18, Lemma 5, `12^{-n}` cases (`L512–636`) | General `s`-identities, $s$-range counterexample, Theorems 12–17 (with amended Theorem 14), signed Lemma 5, amended Theorem 18 and specializations |
| [`ShiftedFibonacciSeries.lean`](Papers/arxiv_2401_02470/ShiftedFibonacciSeries.lean) | Sec 5 Theorems 19–20, Corollary 21 (`L639–708`) | Shifted-binomial harmonic gibonacci series, Chen Theorem 6, Theorem 20 ($H_{2n+1}$ generating functions), Corollary 21 |
| [`OddHarmonicShiftSeries.lean`](Papers/arxiv_2401_02470/OddHarmonicShiftSeries.lean) | Sec 5 Chen Cor 9, Theorem 22, Corollary 23 (`L710–776`) | $\sum \binom{2n}{n} \frac{O_n}{n+m+1} x^n$, Catalan–odd-harmonic series, $x = \pm 1/8$ specializations, amended Corollary 23 $L_{n+t}/F_{n+t}$ series + formalization notes |
| [`EvenOddHarmonicSeries.lean`](Papers/arxiv_2401_02470/EvenOddHarmonicSeries.lean) | Sec 5 Theorems 24–25 (`L777–858`) | Even/odd-indexed $\binom{4n}{2n} O_{2n}$ generating series, $t = 0$ counterexamples, signed Theorem 25 ($t \in \mathbb{Z}$), $t \ge 1$ & $t = 1$ evaluations |
| [`FibonacciIntegrals.lean`](Papers/arxiv_2401_02470/FibonacciIntegrals.lean) | Sec 6 Theorem 26 (`L862–890`), Sec 7 (`L893–927`) | Fibonacci/Lucas quartic log-integrals, repaired `L889` integral, reformulated Chen series, 4 trigonometric series, 4 numerical series |
