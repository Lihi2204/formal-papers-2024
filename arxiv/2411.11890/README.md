# Formalization of `arXiv:2411.11890v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some asymptotic formulae involving Cohen-Ramanujan expansions*
- **Author(s)**: Arya Chandran, Vishnu Namboothiri K
- **Copyright**: Copyright © 2024 Arya Chandran, Vishnu Namboothiri K (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11890 (`arXiv:2411.11890v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This project formalizes all definitions, intermediate lemmas, propositions, theorems, and corollaries of Chandran and Namboothiri (`arXiv:2411.11890v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Foundational arithmetic theories** (`PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic`, `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums`, `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.DirichletSeries`): generalized $s$-th power greatest common divisors $(m, n)_s$, power-divisor counts $\tau_s$ and sums $\sigma_{w, s}$, Klee's totient $\Phi_s(n)$ and its identification $\Phi_s(n^s) = J_s(n)$ with Jordan's totient, Cohen–Ramanujan exponential sums $c_r^s(n)$, Kluyver–Möbius divisor-sum identities, Cohen's finite orthogonality relation modulo $r^s$, and modulus-variable Dirichlet series $\sum_{r=1}^\infty c_r^s(n) / r^{ws} = \sigma_{1 - w, s}(n) / \zeta(ws)$.
- **Paper-specific correlation and asymptotic theorems** (`Papers.arxiv_2411_11890.*`):
  - Harmonic asymptotic (Theorem 2.1) and common-divisor counting bounds (Lemma 2.2).
  - Bilinear moment bounds (Lemmas 3.1, 3.3, and 3.5) and shifted asymptotic orthogonality (Lemma 3.2).
  - Unshifted and shifted product asymptotics (Theorems 1.1 and 1.2), proved both as unconditional mean-value limits $\lim_{N \to \infty} \frac{1}{N} \sum_{n \le N} f(n)g(n+h) = L$ and as `Asymptotics.IsEquivalent` (`~`) equivalences when $L \neq 0$.
  - Normalized divisor-sum correlation asymptotic (Corollary 3.4) for all $a, b > 1/2$, $s \ge 1$, and $h \ge 1$, specializing to the paper's formula at $s = 1$.
  - Mean-value projection formula, absolute convergence, and support-divisibility expansion for shifted functions $f_h(n) = f(n + h)$ (Theorem 1.3).
  - Three statement discrepancies in `arXiv:2411.11890v1` (an index typo in Theorem 1.1's summability hypothesis, the $s \ge 2$ scaling in Corollary 3.4, and the missing periodicity/evenness hypothesis for pointwise reconstruction of $f_h$ in Theorem 1.3) are documented with compiling counterexamples and sharp statements in [Formalization Notes](#formalization-notes).

## Module Map

| Source Section / Label | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1–2: Generalized GCD, $\tau_s$, $\Phi_s$ (upstream `PaperLib`) | `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic` | `Nat.genGcd`, `ArithmeticFunction.powDivisorCount`, `ArithmeticFunction.kleeTotient`, `ArithmeticFunction.kleeTotient_pow_eq_jordanTotient` |
| Sec. 1–2: $c_r^s(n)$, Kluyver–Möbius, orthogonality (upstream `PaperLib`) | `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums` | `Complex.cohenRamanujanSum`, `Complex.cohenRamanujanSum_eq_int`, `Complex.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul` |
| Sec. 1–2: $\sigma_{w,s}$ and Cohen–Ramanujan Dirichlet series | `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.DirichletSeries` | `Nat.powDivisors`, `ArithmeticFunction.powerSigma`, `ArithmeticFunction.realPowerSigma`, `Complex.LSeries_cohenRamanujanSum`, `Complex.tsum_cohenRamanujanSum_div_rpow` |
| Sec. 1–2: Expansions, mean values, Theorem 2.1, Lemma 2.2 | `Papers.arxiv_2411_11890.Defs` | `HasCohenRamanujanExpansion`, `HasAbsConvCohenRamanujanExpansion`, `shiftedFun`, `HasArithMeanValue`, `harmonic_floor_sub_log_sub_eulerMascheroni_abs_le`, `card_Icc_dvd_and_dvd_eq`, `card_Icc_dvd_and_dvd_add_le` |
| Sec. 3: Lemma 3.1, Lemma 3.3, Lemma 3.5 | `Papers.arxiv_2411_11890.MomentEstimates` | `sum_cohenRamanujanSum_mul_self_le`, `norm_sum_cohenRamanujanSum_mul_shift_le_sqrt`, `norm_sum_cohenRamanujanSum_mul_shift_le_two_mul` |
| Sec. 3: Lemma 3.2 | `Papers.arxiv_2411_11890.CorrelationEstimates` | `norm_sum_cohenRamanujanSum_mul_shift_sub_le` |
| Sec. 1 & 3: Theorem 1.1, Theorem 1.2 | `Papers.arxiv_2411_11890.Asymptotics` | `tendsto_inv_mul_sum_mul_self`, `isEquivalent_sum_mul_self`, `const_one_theo1_repaired_hyp_holds`, `tendsto_inv_mul_sum_mul_shift`, `isEquivalent_sum_mul_shift` |
| Sec. 3: Corollary 3.4 | `Papers.arxiv_2411_11890.Corollaries` | `realPowerSigma_neg_one_eq_div_rpow`, `hasAbsConvCohenRamanujanExpansion_realPowerSigma_div_rpow`, `tendsto_inv_mul_sum_sigma_div_rpow_mul_shift`, `isEquivalent_sum_sigma_div_rpow_mul_shift`, `tendsto_inv_mul_sum_sigma_div_rpow_mul_shift_one`, `not_isEquivalent_coro_3_4_claimed_at_s_eq_two` |
| Sec. 1 & 3: Theorem 1.3 | `Papers.arxiv_2411_11890.ShiftExpansion` | `hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum`, `summable_norm_shiftCoeff_mul_cohenRamanujanSum`, `hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd`, `not_hasAbsConvCohenRamanujanExpansion_shiftedFun_at_prime_three` |

## Formalization Notes

The following notes record three statement discrepancies identified while formalizing Arya Chandran and Vishnu Namboothiri K, *Some asymptotic formulae involving Cohen-Ramanujan expansions* (`arXiv:2411.11890v1`), together with compiling Lean counterexamples and repaired statements.

---

### 1. Index Typo in the Summability Hypothesis of Theorem 1.1 (`main.tex:130`)

- **Source statement (`arXiv:2411.11890v1`, `main.tex:130`)**: The double-summability hypothesis is written as
  $$\sum_{r, k} |\widehat{f}(k) \widehat{g}(k)| (r^s, k^s)_s \tau_s(r^s) \tau_s(k^s) < \infty,$$
  with $\widehat{f}(k)$ in place of $\widehat{f}(r)$.
- **Discrepancy**: For $s = 1$ and the constant arithmetical functions $f(n) = g(n) = 1$ (where $\widehat{f}(1) = \widehat{g}(1) = 1$ and $\widehat{f}(q) = \widehat{g}(q) = 0$ for $q \ge 2$), the $k = 1$ slice of the printed double series is $\sum_{r=1}^\infty \tau(r)$, which diverges (`not_summable_literal_theo1_hyp_const_one` in `Papers/arxiv_2411_11890/Asymptotics.lean`), whereas the repaired symmetric hypothesis holds (`const_one_theo1_repaired_hyp_holds`).
- **Repaired statement**: The proof (`main.tex:373, 390`) uses the symmetric summability condition $\sum_{r, k} |\widehat{f}(r) \widehat{g}(k)| (r^s, k^s)_s \tau_s(r^s) \tau_s(k^s) < \infty$, under which `tendsto_inv_mul_sum_mul_self` and `isEquivalent_sum_mul_self` hold.

---

### 2. Scaling of Parameters for $s \ge 2$ in Corollary 3.4 (`main.tex:444–450`)

- **Source statement (`arXiv:2411.11890v1`, `main.tex:444–450`)**: For $a, b > 1 + 1/2$, $s \ge 1$, and $h = m^s k$ with $k$ $s$-th power free, Corollary 3.4 states
  $$\sum_{n \le N} \frac{\sigma_{as}(n)}{n^{as}} \frac{\sigma_{bs}(n + h)}{(n + h)^{bs}} \sim N \frac{\zeta(a + 1) \zeta(b + 1)}{\zeta(a + b + 2)} \sigma_{-(a + b + 1)s}(m).$$
- **Discrepancy**: Because $\sigma_{as}(n) / n^{as} = \sigma_{-as, 1}(n) = \zeta(as + 1) \sum_{r=1}^\infty c_r^1(n) / r^{as + 1}$ (`realPowerSigma_neg_one_eq_div_rpow`), applying Theorem 1.2 at order $1$ together with the divisor bound $\tau(r) \ll_\delta r^\delta$ yields the asymptotic limit
  $$N \frac{\zeta(as + 1) \zeta(bs + 1)}{\zeta((a + b)s + 2)} \sigma_{-(a + b)s - 1}(h)$$
  for all $a, b > 1/2$, $s \ge 1$, and $h \ge 1$ (`tendsto_inv_mul_sum_sigma_div_rpow_mul_shift` in `Papers/arxiv_2411_11890/Corollaries.lean`), strictly generalizing the paper's $a, b > 1 + 1/2$ assumption. At $s = 1$ (where $h = m$), this coincides with the paper's expression (`tendsto_inv_mul_sum_sigma_div_rpow_mul_shift_one`). For $s \ge 2$, using $\zeta(k + 1)$ instead of $\zeta((k + 1)s)$ in the expansion of $\sigma_{ks}(n) / n^{ks}$ (`main.tex:442`) and substituting $c_r^s(n^s)$ into Theorem 1.2 (`main.tex:460`) shifts the zeta arguments: at $s = 2$, $a = 2$, $b = 2$, and $h = 1 = 1^2 \cdot 1$ ($m = 1$, $k = 1$), the actual limit $\zeta(5)^2 / \zeta(10)$ differs strictly from the stated constant $\zeta(3)^2 / \zeta(6)$ (`coro_3_4_claimed_constant_ne_actual_at_s_eq_two`), refuting the printed asymptotic (`not_isEquivalent_coro_3_4_claimed_at_s_eq_two`).

---

### 3. Pointwise Reconstruction of Shifted Functions in Theorem 1.3 (`main.tex:145–147`)

- **Source statement (`arXiv:2411.11890v1`, `main.tex:145–147`)**: Suppose $f$ has an absolutely convergent Cohen–Ramanujan expansion with coefficients $\widehat{f}(q)$ satisfying $\sum_{q=1}^\infty |\widehat{f}(q)| \tau(q) < \infty$. Theorem 1.3 states that $f_h(n) := f(n + h)$ has an absolutely convergent Cohen–Ramanujan expansion with coefficients $\widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$.
- **Discrepancy**: The proof (`main.tex:502–529`) computes the orthogonal projection coefficients $M(f_h c_r^s) / \Phi_s(r^s) = \widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$ (`hasArithMeanValue_shiftedFun_mul_cohenRamanujanSum` and `arithMeanValue_shiftedFun_mul_cohenRamanujanSum_div_kleeTotient` in `Papers/arxiv_2411_11890/ShiftExpansion.lean`), and the resulting series converges absolutely for every $h \in \mathbb{N}$ and $n \ge 1$ (`summable_norm_shiftCoeff_mul_cohenRamanujanSum`). However, because Cohen–Ramanujan sums $c_r^s(n)$ are even modulo $r^s$, the projected series recovers $f_h$ only when $f_h$ lies in the closed span of $\{c_r^s\}$ (for example, when $r^s \mid h$ for all $r$ with $\widehat{f}(r) \neq 0$, proved in `hasAbsConvCohenRamanujanExpansion_shiftedFun_of_dvd`). For $s = 1$, $f(n) = c_3^1(n)$ ($\widehat{f}(3) = 1$ and $\widehat{f}(q) = 0$ for $q \neq 3$), and $h = 1$, all hypotheses of Theorem 1.3 hold, yet at $n = 1$ the projected series sums to $1/2$ whereas $f_1(1) = c_3^1(2) = -1$ (`shiftedFun_cohenRamanujan_series_ne_at_prime_three`, `not_hasAbsConvCohenRamanujanExpansion_shiftedFun_at_prime_three`).
