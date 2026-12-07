# Formalization of *Probabilistic central Bell polynomials* (`arXiv:2403.00468`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Probabilistic central Bell polynomials*
- **Author(s)**: Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras (`S. Boulaars` in arXiv metadata)
- **Copyright**: Copyright © 2024 the author(s) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00468 (`arXiv:2403.00468v1`); arXiv `math.NT` (submitted March 1, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` guide are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This directory contains a complete Lean 4 formalization of `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. All declarations live in `namespace Papers.arxiv_2403_00468` and reuse existing `Mathlib`, `TauCeti`, and `PaperLib` combinatorics and probability infrastructure (`Combinatorics.incompleteBellPoly`, `Combinatorics.completeBellPoly`, `Combinatorics.touchardBellPoly`, `centralFactorialSecond`, `Nat.stirlingSecond`, `ProbabilityTheory.mgf`, `ProbabilityTheory.moment`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.poissonMeasure`, and `ProbabilityTheory.bernoulliMeasure`).

| Module | Summary |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2403_00468/Defs.lean) | Central factorials $x^{[n]}$, classical central Bell polynomials $B_n^{(c)}(x)$ and numbers $B_n^{(c)}$, formal moment generating series `mgfSeries`, partial sums $S_k$, probabilistic Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$, probabilistic Bell polynomials $\phi_n^Y(x)$, probabilistic central factorial numbers $T^Y(n, k)$, probabilistic central Bell polynomials $B_n^{(c, Y)}(x)$ (both function and `ℝ[X]` carriers) and numbers $B_n^{(c, Y)}$, probabilistic central Fubini polynomials $F_n^{(c, Y)}(x)$ and numbers $F_n^{(c, Y)}$, formal generating series, boundary values, and unit-constant ($Y = 1$) specializations |
| [`GeneratingSeries.lean`](Papers/arxiv_2403_00468/GeneratingSeries.lean) | Convergent real exponential generating functions for $x^{[n]}$, $B_n^{(c)}(x)$, raw moments $E[Y^n]$, $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$, $\phi_n^Y(x)$, $T^Y(n, k)$, $B_n^{(c, Y)}(x)$ (`Theorem 2.2`), and local convergent generating series for $F_n^{(c, Y)}(x)$ |
| [`ExplicitFormulas.lean`](Papers/arxiv_2403_00468/ExplicitFormulas.lean) | i.i.d. partial-sum moment generating identities, explicit partial-sum expansion of $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$, `Theorem 2.1`, `Theorem 2.3` (including inner/outer summability) and classical specialization `(7)`, `Theorem 2.4` (both convolution and Stirling forms), `Theorem 2.5`, and `Theorem 2.6` |
| [`BellIdentities.lean`](Papers/arxiv_2403_00468/BellIdentities.lean) | Odd-moment incomplete-Bell and complete-Bell bridges `(41)` and `Theorem 2.7`, odd-moment recurrence `Theorem 2.8`, binomial convolution `Theorem 2.9`, binomial-Bell expansion `Theorem 2.10`, power-shift incomplete-Bell identity `Theorem 2.11`, Stirling composition `Theorem 2.12`, $k$-th derivative formulas `Theorem 2.13`, and even-index specialization `Theorem 2.14` |
| [`Specializations.lean`](Papers/arxiv_2403_00468/Specializations.lean) | `HasLaw` invariance, Poisson($\alpha$) generating series `(43)` and moments/Bell expansions, sharp repaired `Theorem 2.15` and machine-checked counterexample to the printed binomial transcription, Bernoulli($p$) moments `(46)` and $T^Y(2n, 2k)$ formulas, Fubini/Bell number corollaries, polynomial degree formulas, and infinite i.i.d. Poisson witness |
| [`../arxiv_2403_00468.lean`](Papers/arxiv_2403_00468/) | Top-level umbrella module re-exporting all five modules |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2403_00468`) |
| :--- | :--- |
| Section 1, Eq. `(1)` (`main.tex:85`): $x^{[n]}$ and binomial-factorial form | `centralFactorial`, `centralFactorial_zero`, `centralFactorial_succ`, `centralFactorial_eq_mul_choose_mul_factorial` |
| Section 1, Eq. `(2)` (`main.tex:89`): EGF of $x^{[n]}$ | `hasSum_centralFactorial_div_factorial`, `hasSum_centralFactorial_div_factorial_arsinh` |
| Section 1, Eqs. `(3)`–`(4)` (`main.tex:93-97`): $T(n, k)$ EGF and $x^n = \sum_{k=0}^n T(n, k) x^{[k]}$ | `PowerSeries.exp_half_sub_exp_neg_half_pow` (reused from `PaperLib`), `pow_eq_sum_centralFactorialSecond_mul_centralFactorial` |
| Section 1, Eqs. `(5)`–`(6)` (`main.tex:101-105`): $B_n^{(c)}(x)$, $B_n^{(c)}$, and EGF | `centralBellPoly`, `centralBellNumber`, `subst_exp_centralBellPoly`, `hasSum_centralBellPoly_div_factorial`, `hasSum_centralBellNumber_div_factorial` |
| Section 1, Eq. `(7)` (`main.tex:111`) and line `239`: double series for $B_n^{(c)}(x)$ | `centralBellPoly_eq_tsum` |
| Section 1, Eqs. `(8)`–`(15)` (`main.tex:116-152`): Stirling numbers, $\phi_n(x)$, $B_{n, k}$, $B_n$ | Reused from `Mathlib` (`Nat.stirlingSecond`) and `PaperLib.Combinatorics.Enumerative.ExponentialBell` (`Combinatorics.touchardBellPoly`, `Combinatorics.incompleteBellPoly`, `Combinatorics.completeBellPoly`), plus `pow_eq_sum_stirlingSecond_descPochhammer` |
| Section 2, Eq. `(15-1)` (`main.tex:158`): Taylor series of $E[e^{tY}]$ | `mgfSeries`, `hasSum_moment_div_factorial_mgf` |
| Section 2, Eqs. `(16)`–`(17)` & line `172` (`main.tex:161-172`): $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$, partial-sum formula, $Y = 1$ | `partialSum`, `probStirlingSecond`, `hasSum_probStirlingSecond_div_factorial`, `probStirlingSecond_eq_sum_partialSum`, `probStirlingSecond_const_one` |
| Section 2, Eq. `(18)` & lines `175`, `177` (`main.tex:174-177`): $\phi_n^Y(x)$, EGF, $Y = 1$ | `probBellPoly`, `subst_exp_probBellPoly`, `hasSum_probBellPoly_div_factorial`, `probBellPoly_const_one` |
| Section 2, Eq. `(19)` & line `189` (`main.tex:187-189`): $T^Y(n, k)$, EGF, $Y = 1$ | `probCentralFactorialSecond`, `inv_factorial_smul_centralDiff_mgfSeries_pow`, `hasSum_probCentralFactorialSecond_div_factorial`, `probCentralFactorialSecond_const_one` |
| **Theorem 2.1** (`main.tex:198-202`): explicit partial-sum formula for $2^n T^Y(n, k)$ | `two_pow_mul_probCentralFactorialSecond` |
| Section 2, Eq. `(22)` & line `207` (`main.tex:205-207`): $B_n^{(c, Y)}(x)$, $B_n^{(c, Y)}$, $Y = 1$ | `probCentralBellPoly`, `probCentralBellPolynomial`, `probCentralBellNumber`, `probCentralBellPoly_const_one`, `probCentralBellNumber_const_one` |
| **Theorem 2.2** (`main.tex:216-221`): EGF of $B_n^{(c, Y)}(x)$ | `subst_exp_probCentralBellPoly`, `hasSum_probCentralBellPoly_div_factorial`, `tsum_probCentralBellPoly_div_factorial` |
| **Theorem 2.3** (`main.tex:233-238`): double infinite-series expansion of $B_n^{(c, Y)}(x)$ | `summable_probCentralBellPoly_inner`, `summable_probCentralBellPoly_outer`, `probCentralBellPoly_eq_tsum_partialSum` |
| **Theorem 2.4** (`main.tex:250-256`): convolution with $\phi_k^Y$ and expansion via $\genfrac{\{}{\}}{0pt}{}{m}{r}_Y$ | `probCentralBellPoly_eq_sum_probBellPoly`, `probCentralBellPoly_eq_sum_probStirlingSecond` |
| Section 2, Eq. `(28)` & line `260` (`main.tex:258-260`): $F_n^{(c, Y)}(x)$ and $F_n^{(c, Y)}$ | `probCentralFubiniPoly`, `probCentralFubiniNumber`, `invOfUnit_one_sub_centralDiff_mgfSeries`, `exists_hasSum_probCentralFubiniPoly_div_factorial`, `exists_hasSum_probCentralFubiniNumber_div_factorial` |
| **Theorem 2.5** (`main.tex:268-272`): $F_n^{(c, Y)}(x) = \sum_{k=0}^n k! T^Y(n, k) x^k$ | `probCentralFubiniPoly_eq_sum_probCentralFactorialSecond`, `probCentralFubiniNumber_eq_sum_probCentralFactorialSecond` |
| **Theorem 2.6** (`main.tex:282-286`): explicit expansion of $F_n^{(c, Y)}(x)$ via $\genfrac{\{}{\}}{0pt}{}{m}{r}_Y$ | `probCentralFubiniPoly_eq_sum_probStirlingSecond`, `probCentralFubiniNumber_eq_sum_probStirlingSecond` |
| **Theorem 2.7** (`main.tex:296-301`): incomplete-Bell and complete-Bell formulas for $B_n^{(c, Y)}(x)$ | `probCentralBellPoly_eq_sum_incompleteBellPoly`, `probCentralBellPoly_eq_completeBellPoly` |
| **Theorem 2.8** (`main.tex:310-315`): odd-moment recurrence for $B_{n + 1}^{(c, Y)}(x)$ | `probCentralBellPoly_succ` |
| **Theorem 2.9** (`main.tex:324-329`): binomial convolution for $B_n^{(c, Y)}(x + y)$ | `probCentralBellPoly_add` |
| **Theorem 2.10** (`main.tex:338-343`): falling-binomial expansion via $B_{n, k}(B_1^{(c, Y)}, \dots)$ | `probCentralBellPoly_eq_sum_choose_incompleteBellPoly` |
| **Theorem 2.11** (`main.tex:361-366`): identity with $B_{n, k}(B_0^{(c, Y)}(x), 2 B_1^{(c, Y)}(x), \dots)$ | `sum_choose_mul_pow_probCentralFactorialSecond_eq_incompleteBellPoly` |
| **Theorem 2.12** (`main.tex:374-379`): Stirling expansion of $B_{n, k}(B_1^{(c, Y)}(x), \dots)$ | `incompleteBellPoly_probCentralBellPoly_eq_sum_stirlingSecond` |
| **Theorem 2.13** (`main.tex:386-391`): $k$-th derivative formula for $B_n^{(c, Y)}(x)$ | `eval_iterate_derivative_probCentralBellPolynomial`, `iteratedDeriv_probCentralBellPoly` |
| Section 2, Eq. `(41)` & **Theorem 2.14** (`main.tex:400-415`): odd-moment $B_{n, k}$ and $T^Y(2n, 2k)$ | `probCentralFactorialSecond_eq_incompleteBellPoly`, `probCentralFactorialSecond_eq_incompleteBellPoly_odd`, `probCentralFactorialSecond_eq_incompleteBellPoly_cutoff`, `probCentralFactorialSecond_two_mul`, `probCentralFactorialSecond_two_mul_odd` |
| Section 2, Eq. `(43)` & line `422` (`main.tex:418-423`): Poisson($\alpha$) central MGF series | `mgf_poisson_half`, `mgf_poisson_neg_half`, `hasSum_poisson_mgf_half`, `hasSum_poisson_mgf_neg_half` |
| **Theorem 2.15** (`main.tex:435-440`): Poisson($\alpha$) formula for $B_n^{(c, Y)}(x)$ | `probCentralBellPoly_poisson` (sharp repaired identity), `probCentralBellPoly_poisson_one_ne_printed`, `counterexample_probCentralBellPoly_poisson_printed`, `not_probCentralBellPoly_poisson_printed` |
| Section 2, Eq. `(46)` & lines `446`–`450` (`main.tex:442-451`): Bernoulli($p$) moments and $T^Y(2n, 2k)$ | `moment_bernoulli_of_pos`, `moment_bernoulli_zero`, `probCentralFactorialSecond_two_mul_bernoulli_incompleteBellPoly`, `probCentralFactorialSecond_bernoulli`, `probCentralFactorialSecond_two_mul_bernoulli` |

## Formalization Notes

### Stirling Factor in the Poisson Central Bell Formula

In the derivation preceding Theorem 2.15 (`main.tex:431`), the first exponential generating factor is expanded accurately with the Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{i}{j}$:
$$\sum_{i=0}^{\infty} \sum_{j=0}^{i} \phi_j(x) \alpha^j \genfrac{\{}{\}}{0pt}{}{i}{j} \left(\frac{1}{2}\right)^i \frac{t^i}{i!}.$$
When collecting the Cauchy product at $i = n - l$ on the next line (`main.tex:432`) and stating Theorem 2.15 (`main.tex:438`), $\genfrac{\{}{\}}{0pt}{}{n - l}{j}$ was written as the binomial coefficient $\binom{n - l}{j}$. At $n = 1$, because $\binom{1}{0} = 1 \ne 0 = \genfrac{\{}{\}}{0pt}{}{1}{0}$, the printed sum includes an extra $l = 0, k = 0, j = 0$ term equal to $1 / 2$, giving $\frac{1}{2} + \alpha x$ instead of $B_1^{(c, Y)}(x) = \alpha x$. In [`Specializations.lean`](Papers/arxiv_2403_00468/Specializations.lean), we formalize both:
- `probCentralBellPoly_poisson_one_ne_printed`, `counterexample_probCentralBellPoly_poisson_printed`, and `not_probCentralBellPoly_poisson_printed` on `(poissonMeasure α.toNNReal).map Nat.cast`, certifying the discrepancy at $n = 1$ (e.g. $1 \ne 3 / 2$ for $\alpha = 1, x = 1$); and
- `probCentralBellPoly_poisson`, which restores `Nat.stirlingSecond (n - l) j` and holds for all $n \ge 0$, $\alpha > 0$, and $x \in \mathbb{R}$.

### Subscript Notation in the Central Fubini Expansion

In the display of Theorem 2.5 (`main.tex:270`), the coefficient is typeset as $T_n^Y(n, k)$, whereas the derivation immediately above (`main.tex:265`) writes $T^Y(n, k)$ matching Equation `(19)`. We define `probCentralFubiniPoly` directly from its reciprocal formal generating series in Equation `(28)` (`invOfUnit_one_sub_centralDiff_mgfSeries`) and prove $F_n^{(c, Y)}(x) = \sum_{k=0}^n k!\, T^Y(n, k)\, x^k$ as `probCentralFubiniPoly_eq_sum_probCentralFactorialSecond`.

### Positive-Exponent Convention for Bernoulli Moments

Equation `(46)` (`main.tex:443`) states $E[Y^n] = 0^n p(0) + 1^n p(1) = p$ for $(n \in \mathbb{N})$ using the positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$, which covers all indices $m \ge 1$ entering $B_{2n, 2k}$ on lines `448`–`449`. In Lean, where `0 : ℕ` satisfies `0 ^ 0 = 1`, we formalize $E[Y^n] = p$ for `1 ≤ n` as `moment_bernoulli_of_pos` alongside $E[Y^0] = 1$ as `moment_bernoulli_zero`.
