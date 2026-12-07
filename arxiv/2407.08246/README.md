# Formalization of *Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies observed while formalizing José A. Adell's preprint *Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`, compiled source `AdellARXIV2024.tex`, lines 1–806 prior to `\end{document}`), together with formal Lean counterexamples and amended statements.

---

### 1. Strict Inequality $m < n$ in Saddle-Point Equation `(4.15)`

- **Source location**: `arXiv:2407.08246`, `AdellARXIV2024.tex`, Section 2 (line 172) and Section 4, Equation `(4.15)` (lines 386–390).
- **Note**: Section 2 sets the standing assumption $n, m \in \mathbb{N}$ with $m \le n$, and Section 4 assumes $m \ge 2$ while asserting that `(4.15)`,
  $$n - m = \mathbb{E}W_m(q) = \sum_{j=1}^m \frac{qj/m}{1 - qj/m},$$
  has a unique solution $q = q(n, m) \in (0, 1)$. At the boundary $n = m$, the left-hand side vanishes ($n - m = 0$), whereas $\mathbb{E}W_m(q) > 0$ for every $q \in (0, 1)$ and $m \ge 1$. Thus no solution $q \in (0, 1)$ exists when $n = m$; strict inequality $m < n$ is required.
- **Lean counterexample**: `Papers.arxiv_2407_08246.not_exists_adellQParam_of_eq` in [`CentralParam.lean`](Papers/arxiv_2407_08246/CentralParam.lean) proves for every $m \ge 1$ that $\neg \exists q \in (0, 1),\; \mathrm{adellMean}\, q\, m = m - m$.
- **Formalized statement**: `existsUnique_adellQParam` (assuming `1 ≤ m` and `m < n`) and `adellQParam_mem_Ioo` / `adellMean_adellQParam` in [`CentralParam.lean`](Papers/arxiv_2407_08246/CentralParam.lean).

---

### 2. Placement of $q^{n-m}$ in Theorem 4.1 and Display `(5.37)`

- **Source location**: `arXiv:2407.08246`, `AdellARXIV2024.tex`, Section 4, Theorem 4.1 (lines 405–410) and Section 5, Equation `(5.37)` (lines 664–667).
- **Note**: Both Theorem 4.1 and `(5.37)` write $q^{n-m}$ in the denominator of the normalized Stirling prefactor:
  $$\left| \frac{\prod_{j=1}^m (m - qj)}{m^n q^{n-m}} S(n, m) - \frac{1}{\sigma_m \sqrt{2\pi}} \right| \le \frac{2 + 9\sqrt{2\pi}}{2\pi p \sigma_m^2} + \frac{6\sqrt{2}}{\pi p \sigma_{m-1}\sigma_m}.$$
  However, the second equality in Theorem 2.2 (line 227) is
  $$S(n, m) = \frac{m^n q^{m-n}}{\prod_{j=1}^m (m - qj)} \frac{1}{2\pi} \int_{-\pi}^{\pi} \mathbb{E}e^{i\theta(W_m(q) - n + m)}\,\mathrm{d}\theta,$$
  so solving for the Fourier integral places $q^{n-m} = (q^{m-n})^{-1}$ in the **numerator**:
  $$\frac{q^{n-m} \prod_{j=1}^m (m - qj)}{m^n} S(n, m).$$
  Placing $q^{n-m}$ in the denominator multiplies the target quantity by $q^{-2(n-m)}$, so the printed inequality fails at central-region values.
- **Lean counterexample**: `Papers.arxiv_2407_08246.literal_th5_false_at_5_10` in [`Central.lean`](Papers/arxiv_2407_08246/Central.lean) proves that at $(m, n) = (5, 10)$ with the unique saddle-point parameter $q = \mathrm{adellQParam}\, 10\, 5 \in (0, 1)$, the printed left-hand side with $q^{n-m}$ in the denominator strictly exceeds the printed right-hand side ($> 3.15$ vs. $< 2.51$).
- **Formalized statement**: `stirlingSecond_central_estimate` and `stirlingSecond_central_estimate_of_lt` in [`Central.lean`](Papers/arxiv_2407_08246/Central.lean) (witnessed jointly at $(m, n) = (5, 10)$ by `th5_lemma9_witness_5_10` in [`DiscussionCase4.lean`](Papers/arxiv_2407_08246/DiscussionCase4.lean)).

---

### 3. Direction of the Case 2 Bound `(5.33.2)`

- **Source location**: `arXiv:2407.08246`, `AdellARXIV2024.tex`, Section 5, Case 2 (lines 628–632).
- **Note**: Under $n - m \ge m \log(m R_m)$ with $R_m \to \infty$ as $m \to \infty$, line 632 states: *"Since $H_m \sim \log m$, the order of magnitude of `(5.33.2)` [namely $(m / (n - m H_m))^2$] is at least $(\log R_m)^{-2}$."* Because $H_m < 1 + \log m$ for $m \ge 2$, the hypothesis $n - m \ge m \log m + m \log R_m$ implies $n - m H_m > m \log R_m$, which forces the reverse inequality:
  $$\left( \frac{m}{n - m H_m} \right)^2 < (\log R_m)^{-2}.$$
  Thus Theorem 3.2 gives a remainder bound of *at most* $2(\log R_m)^{-2}$, not *at least* $(\log R_m)^{-2}$.
- **Lean counterexample**: `Papers.arxiv_2407_08246.case2_lower_bound_counterexample` in [`Discussion.lean`](Papers/arxiv_2407_08246/Discussion.lean) takes $R_m = m$ and $n_m = m^2 + m$, proves $R_m \to \infty$ and $n_m - m \ge m \log(m R_m)$ eventually, and proves that the ratio $(m / (n_m - m H_m))^2 / (\log R_m)^{-2} \to 0$ (hence no $c > 0$ can satisfy $c (\log R_m)^{-2} \le (m / (n_m - m H_m))^2$ eventually).
- **Formalized statement**: `case2_noncentral_large_estimate` in [`Discussion.lean`](Papers/arxiv_2407_08246/Discussion.lean) establishes $n_m > m H_m$, $(m / (n_m - m H_m))^2 < (\log R_m)^{-2}$, and $|(m!/m^{n_m}) S(n_m, m) - 1| \le 2 (\log R_m)^{-2}$ eventually.

---

### 4. Low-End Variance and Remainder Orders in Case 3

- **Source location**: `arXiv:2407.08246`, `AdellARXIV2024.tex`, Section 5, Case 3 (lines 672–680).
- **Note**: For the low-end parameter scaling in `(5.36)`, written $p_m \sim 1 - 2 / m^{1 - \alpha}$ ($0 < \alpha < 1/2$, corresponding to $q_m = 1 - p_m \sim 2 / m^{1 - \alpha}$), lines 672–679 state $\sigma_m^2 \sim \sigma_{m-1}^2 \sim m$, main term $1 / \sigma_m \sim 1 / \sqrt{m}$, and remainder terms $1 / (p_m \sigma_m^2) \sim 1 / (p_m \sigma_m \sigma_{m-1}) \sim 1 / m$, and line 680 concludes that across all of `(5.36)` *"the remainder term has always the order of magnitude of $1 / m$."* However, when $q_m \sim m^{\alpha - 1}$ and $p_m = 1 - q_m \to 1$, each term $\frac{q_m j / m}{(1 - q_m j / m)^2}$ in `(4.18)` has size $\Theta(q_m j / m)$, so summing over $1 \le j \le m$ yields
  $$\sigma_{m-1}^2 \sim \sigma_m^2 \sim m q_m \sim m^\alpha, \qquad \frac{1}{\sigma_m} \sim m^{-\alpha / 2}, \qquad \frac{1}{p_m \sigma_m^2} \sim \frac{1}{p_m \sigma_{m-1} \sigma_m} \sim m^{-\alpha}.$$
  Because $0 < \alpha < 1/2$, $m^\alpha$ and $m^{-\alpha}$ strictly differ in order from $m$ and $m^{-1}$; globally across Case 3 ($m^\alpha \le n_m - m \le m \log(m r_m)$), the Theorem 4.1 remainder is $O(m^{-\alpha})$ rather than $\Theta(1 / m)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_08246.case3_low_end_erratum_counterexample` in [`DiscussionLowEnd.lean`](Papers/arxiv_2407_08246/DiscussionLowEnd.lean) disproves all five claimed orders ($\sigma_m^2 \sim m$, $\sigma_{m-1}^2 \sim m$, $1/\sigma_m \sim 1/\sqrt{m}$, $1/(p_m \sigma_m^2) \sim 1/m$, $1/(p_m \sigma_{m-1} \sigma_m) \sim 1/m$) at the explicit boundary $q_m = 2 / m^{1 - \alpha}$.
  - `Papers.arxiv_2407_08246.case3_n_low_end_erratum_counterexample` in [`DiscussionLowEnd.lean`](Papers/arxiv_2407_08246/DiscussionLowEnd.lean) realizes an actual Case 3 sequence $r_m = 1 / \sqrt{m}$, $n_m = m + \lceil m^\alpha \rceil$ satisfying every Case 3 assumption ($r_m > 0$, $r_m \to 0$, $m r_m \to \infty$, $m^\alpha \le n_m - m \le m \log(m r_m)$ eventually) and proves $1 / (p_m \sigma_m^2) \sim m^{-\alpha}$ while disproving $1 / (p_m \sigma_m^2) \sim 1 / m$ and $1 / (p_m \sigma_{m-1} \sigma_m) \sim 1 / m$.
- **Amended statements**: `case3_low_end_orders` and `case3_remainder_isBigO` in [`DiscussionLowEnd.lean`](Papers/arxiv_2407_08246/DiscussionLowEnd.lean), complementing `case3_p_bounds` and `case3_high_end_orders` in [`DiscussionCase3.lean`](Papers/arxiv_2407_08246/DiscussionCase3.lean).

---

### 5. Boundary-Matching Condition in Case 4

- **Source location**: `arXiv:2407.08246`, `AdellARXIV2024.tex`, Section 5, Case 4 (lines 603–606 and 682–689).
- **Note**: Section 5 defines $x_m \sim y_m$ to mean $0 < \varliminf_{m \to \infty} (x_m / y_m) \le \varlimsup_{m \to \infty} (x_m / y_m) < \infty$ (lines 603–606), and Case 4 (line 682) assumes $n_m - m \sim m \log(m r_m)$ with $r_m \sim r \in (0, \infty)$, concluding $p_m \sim 1 / m$ and $\sigma_m^2 \sim \sigma_{m-1}^2 \sim m^2$. Under the multiplicative `~` equivalence, scaling $n_m - m$ by a constant factor $c \ne 1$ alters $m p_m$ polynomially because $\varphi(1 - p) \sim \frac{1}{mp} - \log p$ relates $(n_m - m)/m$ additively to $-\log p_m$. For instance, taking $r_m = 1$ and $n_m - m = \lceil 2 m \log m \rceil$ gives $n_m - m \sim m \log(m r_m)$, yet $m p_m \to 0$. The stated orders hold once $(n_m - m)/m - \log(m r_m) = O(1)$ (equivalently $n_m - m = m \log(m r'_m)$ with $r'_m \sim r$).
- **Lean counterexample**: `Papers.arxiv_2407_08246.case4_literal_theta_counterexample` in [`DiscussionCase4.lean`](Papers/arxiv_2407_08246/DiscussionCase4.lean) takes $r_m = 1$ and $n_m = m + \lceil 2 m \log m \rceil$, proves $r_m \sim 1$ and $n_m - m \sim m \log(m r_m)$ in the sense of `adellTheta` / `Asymptotics.IsTheta`, and proves $m p_m \to 0$ and $\neg (p_m \sim 1 / m)$.
- **Formalized statement**: `case4_central_orders` in [`DiscussionCase4.lean`](Papers/arxiv_2407_08246/DiscussionCase4.lean) proves $p_m \sim 1 / m$, $\sigma_{m-1}^2 \sim \sigma_m^2 \sim m^2$, and $1/\sigma_m \sim 1/\sigma_{m-1} \sim 1/(p_m \sigma_m^2) \sim 1/(p_m \sigma_{m-1}\sigma_m) \sim 1/m$ under `(fun m ↦ ((n m : ℝ) - m) / m - Real.log (m * r m)) =O[atTop] 1`.

---

### Formalization Notes (Benign Source Typo)

- **Section 5, Proof of Lemma 5.1, line 591**: The upper integral $\int_1^m g(x)\,\mathrm{d}x$ evaluates to
  $$\frac{m(m - 1)}{(m - q)p} + \frac{m}{q} \log\left(1 - q\frac{m - 1}{m - q}\right),$$
  which is printed in line 591 with $n(m - 1)$ in place of $m(m - 1)$ in the first numerator. The statement `(5.31)` of Lemma 5.1 on line 563 is unaffected and holds as stated (`lemma9_sigmaPrevSq_bounds` in [`Discussion.lean`](Papers/arxiv_2407_08246/Discussion.lean)).

## Source & Attribution

- **Title**: *Explicit estimates for the Stirling numbers of the second kind*
- **Author(s)**: José A. Adell
- **Copyright**: Copyright © 2024 José A. Adell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08246v1 (`arXiv:2407.08246v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes José A. Adell's preprint *Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`), based on `AdellARXIV2024.tex` (compiled lines 1–806 prior to `\end{document}`).

- **Axioms and completeness**: Every formalizable statement across Sections 1–5 of the compiled preprint is proved **in Lean with standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra or external axioms.
- **Discrepancies and repairs**: Five statement/scaling discrepancies in the preprint (the missing $m < n$ hypothesis in `(4.15)`, the $q^{n-m}$ exponent placement in Theorem 4.1 and `(5.37)`, the inequality direction in Case 2 `(5.33.2)`, the low-end variance and remainder orders in Case 3, and the literal `~` assumption in Case 4) plus one benign proof typo in Lemma 5.1 are documented with formal Lean counterexamples and amended theorems in `## Formalization Notes`.

All paper-local definitions, theorems, and instances are placed in `namespace Papers.arxiv_2407_08246`.

## Mathematical Objects & Canonical Carriers

The formalization models Adell's combinatorial and probabilistic constructions directly on standard Mathlib and TauCeti objects:

- **Stirling and harmonic numbers**: `Nat.stirlingSecond`, `harmonic`, and `Harmonic.genHarmonic`.
- **Distributions and product spaces**:
  - `expMeasure (1 : ℝ)` on `Fin m → ℝ` with product measure `expProdMeasure m` (`Measure.pi`) for the weighted exponential sum $S_m = \sum_{j=1}^m j T_j$ (`expWeightedSum`).
  - `geometricMeasure (geomFailProb q)` (`geomFailMeasure q`) on `Fin m → ℕ` and `Fin (m - 1) → ℕ` with product measures `adellProdMeasure m q` and `adellVProdMeasure m` for $W_m(q) = \sum_{j=1}^m X(qj/m)$ and $V_{m-1} = \sum_{j=1}^{m-1} X(j/m)$ (`geomSum`).
  - `betaMeasure 1 (k : ℝ)` for the integral Taylor remainder `(4.19)` and `gaussianReal 0 1` for the Gaussian integral approximation in Lemma 4.3.
  - Abstract-probability corollaries stated via `iIndepFun` and `HasLaw`, alongside `charFun` and `variance`.

## Section-to-Module Map

| Source section / label | Mathematical content | Lean module & key declarations |
|:--- |:--- |:--- |
| Umbrella module | Re-exports all 9 modules in `Papers.arxiv_2407_08246` | [`Papers/arxiv-2407.08246.lean`](Papers/arxiv_2407_08246/) |
| §1 `(1.i)`, §2 `(2.1)`–`(2.6)`, §4 `(4.19)` | Exponential sum $S_m$, shifted geometric sums $Y_m$, $W_m(q)$, $V_{m-1}$, OGF `(1.i)`, Beta Taylor remainder `(4.19)` | [`Basic.lean`](Papers/arxiv_2407_08246/Basic.lean): `expProdMeasure`, `expWeightedSum`, `geomFailMeasure`, `geomProdMeasure`, `geomSum`, `adellProdMeasure`, `adellVProdMeasure`, `hasSum_stirlingSecond_ogf`, `cexp_eq_sum_add_integral_betaMeasure` |
| §2 Lemma 2.1, Theorem 2.2, `(2.7)`–`(2.8)` | Tilted geometric expectation identity and all three probabilistic representations of $S(n, m)$ | [`Representations.lean`](Papers/arxiv_2407_08246/Representations.lean): `integral_pow_mul_geomSum`, `stirlingSecond_eq_integral_expWeightedSum_div_factorial`, `stirlingSecond_eq_integral_char`, `stirlingSecond_eq_prob_le` (plus `_of_iIndepFun` variants) |
| §3 `(3.9)`–`(3.14*)`, Theorems 3.1–3.2, $n - m \in \{1, 2\}$ | Non-central estimate for small $n - m$, exact $n - m \in \{1, 2\}$ identities, upper bound $m^n / m!$, and small-$m$ Chebyshev estimate | [`NonCentral.lean`](Papers/arxiv_2407_08246/NonCentral.lean): `nu`, `tauSq`, `tau`, `standardizedExpWeightedSum`, `abs_integral_pow_standardizedExpWeightedSum_le`, `stirlingSecond_noncentral_small_estimate`, `stirlingSecond_div_nu_eq_one`, `two_div_nu_sq_mul_stirlingSecond_eq`, `stirlingSecond_le_pow_div_factorial`, `stirlingSecond_noncentral_large_estimate` |
| §4 `(4.15)`–`(4.22)`, Lemma 4.2 | Saddle-point parameter $q(n, m) \in (0, 1)$, $n = m$ counterexample, variances $\sigma_m^2$ / $\sigma_{m-1}^2$, cubic characteristic-function expansion | [`CentralParam.lean`](Papers/arxiv_2407_08246/CentralParam.lean): `adellMean`, `existsUnique_adellQParam`, `adellQParam`, `not_exists_adellQParam_of_eq`, `adellSigmaSq`, `adellSigmaPrevSq`, `norm_adellErrorCoeff_le`, `integral_cexp_sub_adellMean` |
| §4 `(4.23)`–`(4.29)`, Lemmas 4.3–4.4, Theorem 4.1 | Gaussian central approximation, tail estimate, repaired central estimate, $(5, 10)$ counterexample | [`Central.lean`](Papers/arxiv_2407_08246/Central.lean): `integral_gaussianReal_even_pow`, `lemma7_char_approx`, `sq_div_twelve_le_one_sub_cos`, `norm_integral_cexp_sub_adellMean`, `lemma8_char_tail`, `stirlingSecond_central_estimate`, `stirlingSecond_central_estimate_of_lt`, `literal_th5_false_at_5_10` |
| §5 Lemma 5.1, `(5.30)`–`(5.33.3)`, Cases 1–2 | Integral enclosures for mean & partial variance, bounded-$m$ $O(1/n^2)$ estimate, `adellTheta`, Case 1 (`(5.33.3)`), Case 2 upper bound & counterexample | [`Discussion.lean`](Papers/arxiv_2407_08246/Discussion.lean): `lemma9_mean_bounds`, `lemma9_sigmaPrevSq_bounds`, `isBigO_factorial_mul_stirlingSecond_div_pow_sub_one`, `adellTheta_iff_isTheta`, `case1_noncentral_small_estimate`, `case1_exact_expansion`, `case1_moser_wyman_term_isBigO`, `case2_noncentral_large_estimate`, `case2_lower_bound_counterexample` |
| §5 Case 3 `(5.34)`–`(5.36)` and high-end regime | Monotonicity of `adellPhi` and Lemma 9 lower bound, endpoint equivalences `(5.35)`, parameter bounds `(5.36)`, high-end orders | [`DiscussionCase3.lean`](Papers/arxiv_2407_08246/DiscussionCase3.lean): `adellPhi`, `strictMonoOn_adellPhi`, `case3_ratio_iff`, `isEquivalent_adellPhi_lo`, `isEquivalent_adellPhi_hi`, `case3_p_bounds`, `case3_high_end_orders` |
| §5 Case 3 low-end regime & global remainder | Low-end variance/remainder orders ($m^\alpha$, $m^{-\alpha}$), counterexamples to claimed $m$ and $1/m$ rates, global $O(m^{-\alpha})$ remainder bound | [`DiscussionLowEnd.lean`](Papers/arxiv_2407_08246/DiscussionLowEnd.lean): `case3_low_end_orders`, `case3_low_end_erratum_counterexample`, `case3_n_low_end_erratum_counterexample`, `case3_remainder_isBigO` |
| §5 Case 4 & intended-domain witnesses | Boundary orders under $(n_m - m)/m - \log(m r_m) = O(1)$, literal-$\Theta$ counterexample, and explicit joint parameter witnesses | [`DiscussionCase4.lean`](Papers/arxiv_2407_08246/DiscussionCase4.lean): `case4_central_orders`, `case4_literal_theta_counterexample`, `th3_witness_48_51`, `th4_witness_3_8`, `th4_witness_2_5`, `th5_lemma9_witness_5_10` |

## Intended-Domain Witnesses & Verification

Joint satisfiability of all hypotheses for the main theorems and lemmas is explicitly verified on non-degenerate parameter tuples in [`DiscussionCase4.lean`](Papers/arxiv_2407_08246/DiscussionCase4.lean):

- `th3_witness_48_51`: $(m, n) = (48, 51)$ for Theorem 3.1 (`stirlingSecond_noncentral_small_estimate`).
- `th4_witness_3_8` and `th4_witness_2_5`: $(m, n) = (3, 8)$ and $(2, 5)$ for Theorem 3.2 (`stirlingSecond_noncentral_large_estimate`).
- `th5_lemma9_witness_5_10`: $(m, n) = (5, 10)$ for Theorem 4.1 (`stirlingSecond_central_estimate_of_lt`) and Lemma 5.1 (`lemma9_mean_bounds_adellQParam`, `lemma9_sigmaPrevSq_bounds_adellQParam`).

To build the umbrella target locally:

```bash
lake build
```
