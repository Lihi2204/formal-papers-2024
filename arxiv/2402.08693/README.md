# Formalization of `arXiv:2402.08693v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies found in the compiled TeX source `main.tex` (`arXiv:2402.08693v1`, Cetin Hakimoglu, *"Accelerating the Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and Values of the Gamma Function"*), together with their formal counterexamples and sharp amended theorems in `namespace Papers.arxiv_2402_08693`.

---

### 1. Section 2.1, Equation (2.10) — Coupled sign and exponent misprints (`PiFormulas.lean`)

- **Printed statement (`main.tex`, line 231)**:
  $$\frac{w^2}{1 - w^2 x} = \frac{x^2 + x(1/w^2 - 1) + (1 - w^2)/w^4}{(w^2 - 1)/w^6 - x^2(1 - x)}.$$
- **Note**: Three coupled misprints appear relative to the polynomial division of $\frac{w^2 - 1}{w^6} - x(1 - x)^2$ by $w^2 - 1 - w^2 x$ used to derive `(2.9)` (and specialized at $w = 1/2$ in `(2.8)`):
  1. The left-hand denominator is printed as $1 - w^2 x$ instead of $w^2 - 1 - w^2 x$;
  2. The right-hand numerator is printed as $x^2 + x(1/w^2 - 1) + (1 - w^2)/w^4$ instead of $x^2 - (1/w^2 + 1)x + 1/w^4$;
  3. The right-hand denominator is printed as $(w^2 - 1)/w^6 - x^2(1 - x)$ instead of $(w^2 - 1)/w^6 - x(1 - x)^2$.
  Multiplying $(w^2 - 1 - w^2 x)$ by $\bigl(x^2 - (1/w^2 + 1)x + 1/w^4\bigr)$ yields $w^2 \bigl((w^2 - 1)/w^6 - x(1 - x)^2\bigr)$.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_2_10_counterexample` (`PiFormulas.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.rational_identity_arcsin_accel_repaired` (`PiFormulas.lean`)

---

### 2. Section 3, Equation (3.4) — First rational numerator $4$ vs. $w^2$ (`MultivariableBinomial.lean`)

- **Printed statement (`main.tex`, lines 300–306)**:
  $$\sum_{n=0}^{\infty} \frac{w^{2n}}{\binom{2n}{n}} = \frac{w^2}{4 - w^2} + \frac{4 w \tan^{-1}\!\bigl(w / \sqrt{4 - w^2}\bigr)}{(4 - w^2)^{3/2}}.$$
- **Note**: Differentiating $\sum_{n=0}^{\infty} \frac{w^{2n+1}}{\binom{2n}{n}(2n+1)} = \frac{4 \tan^{-1}(w/\sqrt{4-w^2})}{\sqrt{4-w^2}}$ with respect to $w$ yields $\frac{4}{4 - w^2}$ rather than $\frac{w^2}{4 - w^2}$ as the first rational term (for example, at $w = 0$ the left-hand side equals $1$ whereas $\frac{w^2}{4 - w^2} = 0$, and at $w = 1$ the left-hand side equals $\frac{4}{3} + \frac{2\pi}{9\sqrt{3}}$ whereas the printed right-hand side equals $\frac{1}{3} + \frac{2\pi}{9\sqrt{3}}$).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_3_4_counterexample` (`MultivariableBinomial.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.tsum_pow_div_centralBinom_repaired` (`MultivariableBinomial.lean`)

---

### 3. Section 3, Equation (3.5) — Leading $n = 1$ boundary term (`MultivariableBinomial.lean`)

- **Printed statement (`main.tex`, lines 316–325)**:
  $$4 \sum_{n=1}^{\infty} \frac{w^n}{\binom{2n}{n} n^r} = 2 w^2 + \frac{2 w^2}{3 \cdot 2^r} + \sum_{n=1}^{\infty} \frac{w^{3n}}{\binom{6n}{3n}} \left( \frac{w^2(9n^2 + 9n + 2)}{(3n+2)^r(6n+3)(6n+1)} + \frac{2w(3n+1)}{(6n+1)(3n+1)^r} + \frac{4}{(3n)^r} \right).$$
- **Note**: Splitting the left-hand side into residue classes modulo $3$ separates the $n = 1$ and $n = 2$ terms, which equal $4 \bigl(\frac{w}{\binom{2}{1} 1^r} + \frac{w^2}{\binom{4}{2} 2^r}\bigr) = 2 w + \frac{2 w^2}{3 \cdot 2^r}$. The first term was printed as $2 w^2$ instead of $2 w$.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_3_5_counterexample` (`MultivariableBinomial.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.tsum_centralBinom_trisection_repaired` (`MultivariableBinomial.lean`)

---

### 4. Section 5, Equation (5.7) — Lower summation limit and missing $z^{2n}$ factor (`HigherOrderAcceleration.lean`)

- **Printed statement (`main.tex`, line 524)**:
  $${}_{q+1}F_q\{1, x_1, \ldots, x_q; y_1, \ldots, y_q; z\} = \sum_{n=1}^{\infty} \left(\left(\left(z \prod_{g=1}^{q} \frac{x_g + 2n}{y_g + 2n}\right) + 1\right) \prod_{g=1}^{q} \frac{(x_g)_{2n}}{(y_g)_{2n}}\right).$$
- **Note**: Pairing the $2n$ and $2n+1$ terms of ${}_{q+1}F_q\{1, x_1, \ldots, x_q; y_1, \ldots, y_q; z\}$ requires summing from $n = 0$ (not $n = 1$) and multiplying each $n$-th term by $z^{2n}$ (compare `(5.6)` immediately above `(5.7)` for $q = 2$).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_5_7_counterexample` (`HigherOrderAcceleration.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.generalizedHypergeometric_one_even_odd_accel_repaired` (`HigherOrderAcceleration.lean`)

---

### 5. Section 5, Equation (5.9) — Missing factor of $2$ in the denominator (`CatalanFormulas.lean`)

- **Printed statement (`main.tex`, lines 539–545)**:
  $$\sum_{n=0}^{\infty} \frac{1}{(2n+1)^2 \binom{2n}{n}} = \sum_{n=0}^{\infty} \frac{40 n^2 + 54 n + 19}{((4n+1)(4n+3))^2 \binom{4n}{2n}}.$$
- **Note**: Combining the $2n$ and $2n+1$ terms of $\sum_{n=0}^{\infty} \frac{1}{(2n+1)^2 \binom{2n}{n}}$ gives
  $$\frac{1}{(4n+1)^2 \binom{4n}{2n}} + \frac{1}{(4n+3)^2 \binom{4n+2}{2n+1}} = \frac{40 n^2 + 54 n + 19}{2 ((4n+1)(4n+3))^2 \binom{4n}{2n}},$$
  so the printed right-hand side omits a factor of $2$ in the denominator (for example, the $n = 0$ partial sum on the left-hand side is $1 + \frac{1}{18} = \frac{19}{18}$, whereas the printed $n = 0$ term is $\frac{19}{9}$).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_5_9_counterexample` (`CatalanFormulas.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.catalan_series_bisection_repaired` (`CatalanFormulas.lean`)

---

### 6. Section 5, Equation (5.14) — Linear numerator coefficient $448 n$ vs. $496 n$ (`GammaQuarterFormulas.lean`)

- **Printed statement (`main.tex`, line 578)**:
  $$\frac{128 \pi^{1/2}}{2^{1/4} [\Gamma(3/4)]^2} = \sum_{n=0}^{\infty} (448 n^2 + 448 n + 127) \left(\frac{(1/8)_n (5/8)_n}{2^n (2n+1)!}\right)^2.$$
- **Note**: Applying the pairwise acceleration formula `(5.6)` to $128 \cdot {}_3F_2\{1, 1/4, 1/4; 1, 1; -1/8\}$ yields
  $$128 \left(1 - \frac{(2n + 1/4)^2}{8 (2n + 1)^2}\right) = \frac{448 n^2 + 496 n + 127}{(2n + 1)^2},$$
  so the linear numerator coefficient is $496 n$ rather than $448 n$.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_08693.eq_5_14_counterexample` (`GammaQuarterFormulas.lean`)
  - Adjusted formulation: `Papers.arxiv_2402_08693.gamma_one_fourth_sq_series_eighth_repaired` (`GammaQuarterFormulas.lean`)

## Source & Attribution

- **Title**: *Accelerating the Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and Values of the Gamma Function*
- **Author(s)**: Cetin Hakimoglu (listed as Cetin Hakimoglu-Brown in the TeX source)
- **Copyright**: Copyright © 2024 Cetin Hakimoglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08693 (`arXiv:2402.08693v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, identity, and theorem in `main.tex` (`arXiv:2402.08693v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2402_08693` and are re-exported by [`Papers/arxiv_2402_08693.lean`](Papers/arxiv_2402_08693/).

## Module Map

| Module | Source Equations | Main Formalized Results |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2402_08693/Basic.lean) | (2.4)–(2.6), (5.1)–(5.2) | `realBetaIntegral_eq_gamma`, `integral_rpow_mul_one_sub_rpow`, `ascPochhammer_eval_shift_prod`, `ascPochhammer_eval_mul_nat`, `generalizedHypergeometric`, `hypergeometric3F2`, `ordinaryHypergeometric_one_eq_euler_integral`, `hypergeometric3F2_one_eq_euler_integral` |
| [`BetaAcceleration.lean`](Papers/arxiv_2402_08693/BetaAcceleration.lean) | (1.3)–(1.4), (2.0)–(2.3) | `gamma_beta_pochhammer_identity`, `hasSum_beta_geometric_series`, `beta_geometric_series_integral`, `betaAccelWeight`, `hasSum_beta_polynomial_acceleration`, `beta_polynomial_acceleration` |
| [`PiFormulas.lean`](Papers/arxiv_2402_08693/PiFormulas.lean) | (1.1), (2.7)–(2.13) | `arcsin_hypergeometric_integral`, `integral_pi_324_seed`, `pi_eq_tsum_324`, `rational_identity_arcsin_accel_repaired`, `eq_2_10_counterexample`, `arcsin_accelerated_series`, `integral_pi_five_digits_seed`, `pi_eq_tsum_five_digits`, `pi_mul_pow_two_sqrt_three_eq_tsum` |
| [`MultivariableBinomial.lean`](Papers/arxiv_2402_08693/MultivariableBinomial.lean) | (3.1)–(3.9) | `integral_inv_sub_mul_one_sub`, `tsum_inv_pow_centralBinom`, `integral_cubic_accel_seed`, `tsum_pow_div_centralBinom_repaired`, `eq_3_4_counterexample`, `tsum_centralBinom_trisection_repaired`, `eq_3_5_counterexample`, `tsum_centralBinom_6n_identity`, `tsum_centralBinom_6n_closed_form`, `integral_quintic_accel_seed`, `tsum_centralBinom_10n_identity`, `tsum_centralBinom_10n_closed_form` |
| [`GammaFormulas.lean`](Papers/arxiv_2402_08693/GammaFormulas.lean) | (1.2), (4.1)–(4.5) | `kummer_hypergeometric_neg_one`, `integral_kummer_accel_seed`, `gamma_sq_div_gamma_two_mul_series`, `gamma_one_third_cubed_series`, `hypergeometric_two_thirds_seven_sixths`, `integral_gamma_one_third_seed`, `gamma_one_third_cubed_accelerated` |
| [`HigherOrderAcceleration.lean`](Papers/arxiv_2402_08693/HigherOrderAcceleration.lean) | (5.3)–(5.7) | `beta_accel_inner_integral_5_3`, `hypergeometric3F2_one_even_odd_accel`, `generalizedHypergeometric_one_even_odd_accel_repaired`, `eq_5_7_counterexample` |
| [`CatalanFormulas.lean`](Papers/arxiv_2402_08693/CatalanFormulas.lean) | (5.8)–(5.10) | `catalan_series_3F2_eq_centralBinom`, `catalan_series_centralBinom_eq_catalan`, `catalan_series_3F2`, `catalan_series_bisection_repaired`, `eq_5_9_counterexample`, `catalan_series_trisection` |
| [`GammaQuarterFormulas.lean`](Papers/arxiv_2402_08693/GammaQuarterFormulas.lean) | (5.11)–(5.14) | `hypergeometric_quarter_quarter_neg_eighth`, `hypergeometric_quarter_three_quarters_ninth`, `gamma_one_fourth_sq_series_ninth`, `gamma_one_fourth_sq_series_eighth_repaired`, `eq_5_14_counterexample` |

## Scope & Notes

- **Axioms**: Every theorem in this formalization is proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Open Remark in Section 2.1**: Section 2.1 includes an informal remark conjecturing that `(1.1)` achieves the fastest convergence rate among rational `${}_3F_2`-type series for $\pi$; this remark is not stated as a theorem in the paper and is not formalized here.
- **Formalization notes**: Six printed equations in `main.tex` — `(2.10)`, `(3.4)`, `(3.5)`, `(5.7)`, `(5.9)`, and `(5.14)` — contain minor algebraic or typographical misprints in the source LaTeX. Each misprint is documented in `## Formalization Notes` with both a formal counterexample to the literal printed formula and a proof of the sharp corrected identity.
