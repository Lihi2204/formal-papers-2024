# Formalization of *On a closed formula for a log-sine integral* (`arXiv:2403.14644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of J. S. Dowker, *"On a closed formula for
a log-sine integral"* (`arXiv:2403.14644v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem or conjecture
assumptions. All paper-specific definitions, lemmas, and theorems reside in
`namespace Papers.arxiv_2403_14644` and are exported through the umbrella module
[`Papers/arxiv-2403.14644.lean`](Papers/arxiv_2403_14644/).

## Formalization Notes

The notes below record minor typographical and sign discrepancies identified in displayed equations of
the compiled preprint `arXiv:2403.14644v1` (J. S. Dowker, *On a closed formula for a log-sine
integral*, `main.tex`). None of these slips affects the paper's
overall method: Newman's repeated-integral formula (`\eql{newman}`), the integration-by-parts
sum (`\eql{combi}`), and the reciprocal-Gamma / Kronecker-delta reduction (`\eql{zeterm}`) hold as
stated and directly yield the amended formulas below. For each item, the formalization provides
both a Lean disproof of the literal printed expression at an interior parameter point and a proof
of the amended statement.

---

### 1. Odd-Power Log-Sine Integral Display (`\eql{choi}`, Section 1, lines 2414–2417)

- **Compiled source (`arXiv:2403.14644v1`, `main.tex` lines 2414–2417)**:
  $$\int_0^z dx\, x^{2p-1}\log(2\sin x/2)
    = (-1)^{p+1}(2p-1)!\,\zeta(2p+1)
      + (2p-1)!\sum_{i=0}^{2p} \frac{(-1)^{i + \lfloor(i+1)/2\rfloor}}{(2p - i)!}
        \mathrm{Cl}_{i+2}(z)\,z^{2p - i}.$$
- **Note**: In the Clausen summation on the right-hand side, the leading `+` sign, the
  upper summation limit $2p$, and the index shift $2p - i$ in $(2p - i)!$ and $z^{2p - i}$ were
  carried over from the preceding even-power display `\eql{choi2}` ($M = 2p$). Carrying out the
  substitution of Section 2 (`\eql{combi}` and `\eql{newman}`) at odd exponent $M = 2p - 1$ gives
  a leading `-` sign, upper summation limit $2p - 1$, and shift $2p - 1 - i$ in $(2p - 1 - i)!$
  and $z^{2p - 1 - i}$ (matching Section 4 of Choi, Cho, and Srivastava, *Math. Scand.* **105**
  (2009), 199–217):
  $$\int_0^z x^{2p-1}\log\left(2\sin\frac{x}{2}\right)dx
    = (-1)^{p+1}(2p-1)!\,\zeta(2p+1)
      - (2p-1)!\sum_{i=0}^{2p-1} \frac{(-1)^{i + \lfloor(i+1)/2\rfloor}}{(2p - 1 - i)!}
        \mathrm{Cl}_{i+2}(z)\,z^{2p - 1 - i}.$$
  At $p = 1$ and $z = \pi \in (0, 2\pi)$, the integral equals $\frac{7}{4}\zeta(3) > 0$, whereas
  the printed right-hand side evaluates to $(1 - \frac{3\pi}{4})\zeta(3) < 0$.
- **Lean counterexample**: `Papers.arxiv_2403_14644.not_choi_odd_printed_at_one_pi`
  (`Papers/arxiv-2403.14644/NewmanCalculation.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2403_14644.integral_odd_pow_mul_log_two_sin_half` (for $p \ge 1$ and
  $z \in [0, 2\pi]$) and `Papers.arxiv_2403_14644.integral_odd_pow_mul_log_abs_two_sin_half`
  (for $p \ge 1$ and all $z \in \mathbb{R}$).

---

### 2. Special Value Display for $I(1, \pi/2)$ (Section 3, line 2500)

- **Compiled source (`arXiv:2403.14644v1`, `main.tex` line 2500)**:
  $$I(1, \pi/2) = -\frac{\pi^3}{24}\log 2 + \frac{3\pi}{16}S_3, \qquad S_3 = \zeta(3).$$
- **Note**: Under the paper's definition $I(M, x) = \int_0^x t^M \log|\sin t|\,dt$, the
  printed right-hand side is the value of the second moment $I(2, \pi/2)$, whereas the first
  moment is
  $$I(1, \pi/2) = -\frac{\pi^2}{8}\log 2 + \frac{7}{16}\zeta(3)$$
  (which equals $-\Upsilon^3(\pi/2) + \frac{\pi}{2}\Upsilon^2(\pi/2)$ by `\eql{combi}` and the
  preceding Newman values on lines 2490–2491).
- **Lean counterexample**: `Papers.arxiv_2403_14644.not_logSineMoment_one_pi_div_two_printed`
  (`Papers/arxiv-2403.14644/SpecialValuesAndMultipleSine.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2403_14644.logSineMoment_one_pi_div_two` and
  `Papers.arxiv_2403_14644.logSineMoment_two_pi_div_two`.

---

### 3. Sign in the Cotangent Integration-by-Parts Relation (Section 3, line 2506)

- **Compiled source (`arXiv:2403.14644v1`, `main.tex` line 2506)**:
  $$\int_0 dx\, x^{M+1}\cot x = x^{M+1}\log\sin x + (M + 1)I(M, x).$$
- **Note**: Differentiating $x^{M+1}\log(\sin x)$ on $(0, \pi)$ gives
  $x^{M+1}\cot x + (M + 1)x^M\log(\sin x)$, so rearranging yields a minus sign before
  $(M + 1)I(M, x)$:
  $$\int_0^x t^{M+1}\cot t\,dt = x^{M+1}\log(\sin x) - (M + 1)I(M, x) \qquad (x \in [0, \pi)).$$
  At $M = 0$ and $x = \pi / 2 \in (0, \pi)$, $\int_0^{\pi/2} t\cot t\,dt = \frac{\pi}{2}\log 2 > 0$,
  whereas $(\pi / 2)\log(\sin(\pi / 2)) + I(0, \pi / 2) = -\frac{\pi}{2}\log 2 < 0$.
- **Lean counterexample**: `Papers.arxiv_2403_14644.not_integral_pow_mul_cot_printed_sign`
  (`Papers/arxiv-2403.14644/SpecialValuesAndMultipleSine.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2403_14644.integral_pow_mul_cot_eq_sub` and
  `Papers.arxiv_2403_14644.integral_pow_mul_cot_eq_of_Icc`.

---

### 4. Upper Integration Limit in Kurokawa's Primitive Multiple Sine (Section 3, line 2510)

- **Compiled source (`arXiv:2403.14644v1`, `main.tex` line 2510)**:
  $$\log\mathcal{S}_r(z) \equiv \int_0^r dy\, y^{r-1}\pi\cot\pi y.$$
- **Note**: The upper limit of integration is printed as the integer order $r$ rather than
  the argument $z$ of $\log\mathcal{S}_r(z)$ (evaluated at $z = 1/2$ four lines later). For every
  integer $r \ge 2$, the integrand $y \mapsto y^{r-1}\pi\cot(\pi y)$ has a non-integrable simple
  pole at $y = 1 \in (0, r]$. Replacing the upper limit by $z \in (-1, 1)$ matches Kurokawa and
  Koyama, *Forum Math.* **15** (2003), 839–876:
  $$\log\mathcal{S}_r(z) = \int_0^z y^{r-1}\pi\cot(\pi y)\,dy \qquad (r \ge 2,\; z \in (-1, 1)).$$
- **Lean pole-obstruction theorem**:
  `Papers.arxiv_2403_14644.not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le`
  (`Papers/arxiv-2403.14644/SpecialValuesAndMultipleSine.lean`).
- **Amended Lean declarations**:
  `Papers.arxiv_2403_14644.logPrimitiveMultipleSine`,
  `Papers.arxiv_2403_14644.logPrimitiveMultipleSine_eq_sub`,
  `Papers.arxiv_2403_14644.exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo`,
  `Papers.arxiv_2403_14644.logPrimitiveMultipleSine_even_half`, and
  `Papers.arxiv_2403_14644.logPrimitiveMultipleSine_odd_half`.

---

### 5. Sign and Factorial Shift in Cauchy's Repeated Integral for $\Upsilon^n(x)$ (Section 3, line 2519)

- **Compiled source (`arXiv:2403.14644v1`, `main.tex` line 2519)**:
  $$\Upsilon^n(x) = \frac{1}{(n - 1)!}\int_0^x dy\,(x - y)^{n - 2}\log|\sin y|.$$
- **Note**: Because $\Upsilon^2(x) = \Upsilon(x) = -\int_0^x \log|\sin y|\,dy$ (`main.tex`
  lines 2438 and 2448) is already the first antiderivative of $-\log|\sin y|$, $\Upsilon^n(x)$ for
  $n \ge 2$ is the $(n - 1)$-fold repeated integral of $-\log|\sin y|$ from $0$ to $x$. By
  Cauchy's repeated-integral formula, the kernel has a leading minus sign and denominator
  $(n - 2)!$ rather than $+\frac{1}{(n - 1)!}$:
  $$\Upsilon^n(x) = -\frac{1}{(n - 2)!}\int_0^x (x - y)^{n - 2}\log|\sin y|\,dy \qquad (n \ge 2).$$
  At $x = \pi / 2 \in (0, \pi)$, the literal printed expression is negative for $n = 2, 3$ whereas
  $\Upsilon^n(\pi / 2) > 0$; moreover, even after restoring the leading minus sign, the $(n - 1)!$
  denominator yields $\frac{1}{n - 1}\Upsilon^n(\pi / 2) \ne \Upsilon^n(\pi / 2)$ for $n \ge 3$.
- **Lean counterexamples**:
  `Papers.arxiv_2403_14644.not_upsilon_two_printed_cauchy_at_pi_div_two`,
  `Papers.arxiv_2403_14644.not_upsilon_three_printed_cauchy_at_pi_div_two`,
  `Papers.arxiv_2403_14644.not_upsilon_three_neg_printed_cauchy_at_pi_div_two`, and
  `Papers.arxiv_2403_14644.not_upsilon_four_neg_printed_cauchy_at_pi_div_two`
  (`Papers/arxiv-2403.14644/SpecialValuesAndMultipleSine.lean`).
- **Amended Lean theorems**:
  `Papers.arxiv_2403_14644.upsilon_eq_cauchy_integral`,
  `Papers.arxiv_2403_14644.upsilon_eq_alt_sum_logSineMoment`, and
  `Papers.arxiv_2403_14644.logSineMoment_eq_sum_upsilon_of_cauchy`.

## Source & Attribution

- **Title**: *On a closed formula for a log-sine integral*
- **Author(s)**: J. S. Dowker
- **Copyright**: Copyright © 2024 J. S. Dowker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14644 (`arXiv:2403.14644v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Dowker's note gives a short, direct derivation of the Choi–Cho–Srivastava closed formulas for the
even and odd log-sine integrals
$$\int_0^z x^{2p}\log\left(2\sin\frac{x}{2}\right)dx \quad\text{and}\quad
  \int_0^z x^{2p-1}\log\left(2\sin\frac{x}{2}\right)dx$$
in terms of Riemann zeta values $\zeta(2p+1)$ and depth-$1$ Clausen functions
$\mathrm{Cl}_{i+2}(z)$ (`Real.multipleClausen [i + 2] z`), avoiding Hurwitz zeta derivatives by
combining:

1. Repeated integration by parts of $I(M, x) = \int_0^x t^M \log|\sin t|\,dt$ against Newman's
   1847 sequence of iterated integrals $\Upsilon^n(x)$ ($\Upsilon^2(x) = -\int_0^x \log|\sin t|\,dt$,
   $\Upsilon^n(x) = \int_0^x \Upsilon^{n-1}(t)\,dt$ for $n \ge 3$);
2. Newman's closed formula for $\Upsilon^i(x)$ obtained by integrating the classical Fourier
   cosine expansion of $-\log|2\sin(z/2)|$; and
3. The alternating factorial / reciprocal-Gamma identity
   $$\sum_{i=0}^M \frac{(-1)^i}{(M - i)!\,\Gamma(i + 3 - k)}
     = \frac{1}{(M + 2 - k)\,\Gamma(2 - k)\,M!},$$
   which forces all odd-zeta contributions to vanish when $M$ is even and to collapse to the
   single term $k = M + 2$ when $M$ is odd.

Section 3 records Newman's explicit evaluations $\Upsilon^2(\pi/2), \dots, \Upsilon^5(\pi/2)$,
log-sine moment values at $\pi / 2$, the cotangent integration-by-parts bridge to Kurokawa's
primitive multiple sine function $\log\mathcal{S}_r(z) = \int_0^z y^{r-1}\pi\cot(\pi y)\,dy$
(alongside Crandall–Buhler closed evaluations at $z = 1/2$ and a direct identification of
$\exp(-\log\mathcal{S}_2(z))$ with the normalized double sine `Complex.normSineTwo (1 + z)`), and
Cauchy's single-integral kernel representation of $\Upsilon^n(x)$ together with its alternating
moment expansion and two-sided binomial inversion. Section 4 is a short concluding summary with no
additional theorems.

Five minor typographical/sign discrepancies in displayed equations of `arXiv:2403.14644v1` are
documented in `## Formalization Notes`, each paired with a compiling Lean counterexample to the
printed display and a proof of the amended theorem.

## Module-to-Section Mapping

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`NewmanCalculation.lean`](Papers/arxiv_2403_14644/NewmanCalculation.lean) | Sections 1–2 | `logSineMoment`, `upsilonBase`, `upsilon`, `upsilon_succ` (`\eql{upn}`), piecewise FTC across $\mathbb{Z}\pi$, `logSineMoment_eq_sum_upsilon` (`\eql{combi}`), conditional Fourier cosine convergence `tendsto_sum_cos_div_neg_log_abs_two_sin_half`, Clausen integral/derivative recurrences, `upsilon_eq_newman` (`\eql{newman}`), `sum_alt_inv_factorial_mul_inv_gamma`, `sum_alt_inv_factorial_odd_eq_ite`, `zetaContribution` (`\eql{zeterm}`), `integral_even_pow_mul_log_two_sin_half` (`\eql{choi2}`), repaired `integral_odd_pow_mul_log_two_sin_half` (`\eql{choi}`), and `not_choi_odd_printed_at_one_pi`. |
| [`SpecialValuesAndMultipleSine.lean`](Papers/arxiv_2403_14644/SpecialValuesAndMultipleSine.lean) | Section 3 | Clausen values at $\pi$, Newman's `upsilon_two_pi_div_two`..`upsilon_five_pi_div_two`, `logSineMoment_zero_pi_div_two`..`logSineMoment_two_pi_div_two` and `not_logSineMoment_one_pi_div_two_printed`, `integral_pow_mul_cot_eq_sub` and `not_integral_pow_mul_cot_printed_sign`, Kurokawa's `logPrimitiveMultipleSine`, `not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le`, `exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo`, Crandall–Buhler closed evaluations `logPrimitiveMultipleSine_even_half` / `logPrimitiveMultipleSine_odd_half`, repaired `upsilon_eq_cauchy_integral` + counterexamples, `upsilon_eq_alt_sum_logSineMoment`, and `logSineMoment_eq_sum_upsilon_of_cauchy`. |
| [`../arxiv-2403.14644.lean`](Papers/arxiv_2403_14644/) | Umbrella (Sections 1–4) | Re-exports `NewmanCalculation` and `SpecialValuesAndMultipleSine`. |
