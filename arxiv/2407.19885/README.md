# Explicit Formulas Related to Euler's Product Expansion for the Cosine Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Taekyun Kim and Dae San Kim, *Explicit formulas related to Euler's product expansion for cosine function* (`arXiv:2407.19885v1`, `main.tex`).

### 1. Radius of convergence in Theorem 2.7 (`arXiv:2407.19885v1`, `main.tex:413–423`)

#### Source statement
Theorem 2.7 (`main.tex:413–423`) states that for all $x \in \mathbb{R}$,
$$\log \cosh x = \sum_{k=1}^{\infty} \log\left(1 + \left(\frac{2x}{(2k-1)\pi}\right)^2\right) = -\sum_{k=1}^{\infty} E_{2k-1}\frac{2^{2k-1}}{(2k-1)!\,2k} x^{2k} = \sum_{k=1}^{\infty}\left(\frac{2x}{\pi}\right)^{2k}\frac{(-1)^{k-1}}{k}\left(1 - \frac{1}{4^k}\right)\zeta(2k),$$
and in particular,
$$\tanh x = -\sum_{k=1}^{\infty} E_{2k-1}\frac{2^{2k-1}}{(2k-1)!} x^{2k-1}.$$

#### Note
The first identity, $\log \cosh x = \sum_{k=1}^\infty \log\bigl(1 + (2x / ((2k-1)\pi))^2\bigr)$, holds for every $x \in \mathbb{R}$. However, the Euler-number and Riemann-zeta power series are derived from the generating function $2/(e^{2x}+1) = \sum_{n=0}^\infty E_n (2x)^n / n!$, whose nearest complex singularities lie at $2x = \pm i\pi$. Consequently, these power series have radius of convergence $|x| = \pi / 2$:

- Using equation `(10)`, the $k$-th term of the power series for $\log \cosh x$ has magnitude
  $$\left|\left(\frac{2x}{\pi}\right)^{2k} \frac{(-1)^{k-1}}{k}\left(1 - \frac{1}{4^k}\right)\zeta(2k)\right| \ge \frac{3}{4k}\left(\frac{2|x|}{\pi}\right)^{2k},$$
  which diverges to $+\infty$ as $k \to \infty$ whenever $|x| > \pi / 2$. Hence the partial sums do not converge to any real limit for $|x| > \pi / 2$ (for example at $x = \pi$).
- Similarly, the $k$-th term of the power series for $\tanh x$ has magnitude
  $$\frac{4}{\pi}\left(\frac{2|x|}{\pi}\right)^{2k-1}\left(1 - \frac{1}{4^k}\right)\zeta(2k) \ge \frac{3}{\pi}$$
  whenever $|x| \ge \pi / 2$. Thus its partial sums do not converge to any real limit for $|x| \ge \pi / 2$ (already at $x = \pi / 2$).
- At the boundary $|x| = \pi / 2$, the power series for $\log \cosh x$ is not absolutely summable, but its partial sums converge conditionally to $\log \cosh(\pi / 2)$.

#### Formalized counterexamples and sharp amended statements
All proofs live in `Papers/arxiv_2407_19885/LogCosh.lean` (`namespace Papers.arxiv_2407_19885`):

- **Counterexamples**:
  - `not_tendsto_logCoshEulerPartialSum_of_pi_div_two_lt` and `counterexample_theorem_2_7_log_cosh_pi`: for every $x \in \mathbb{R}$ with $\pi / 2 < |x|$ (and specifically at $x = \pi$), the partial sums of the Euler-number / Riemann-zeta series for $\log \cosh x$ fail to converge to any real limit, and the unconditional `tsum` does not equal $\log \cosh \pi$.
  - `not_tendsto_tanhEulerPartialSum_of_pi_div_two_le` and `counterexample_theorem_2_7_tanh_pi_div_two`: for every $x \in \mathbb{R}$ with $\pi / 2 \le |x|$ (and specifically at $x = \pi / 2$), the partial sums of the Euler-number series for $\tanh x$ fail to converge to any real limit, and the unconditional `tsum` does not equal $\tanh(\pi / 2)$.
- **Sharp amended statements**:
  - `theorem_2_7_log_cosh_product`: proves the first identity for all $x \in \mathbb{R}$.
  - `theorem_2_7_log_cosh` (and `hasSum_log_cosh_eulerZero`, `hasSum_log_cosh_zeta`): proves all three identities of Theorem 2.7 for all $x \in \mathbb{R}$ with $|x| < \pi / 2$.
  - `theorem_2_7_tanh` (and `hasSum_tanh_eulerZero`): proves the $\tanh x$ expansion for all $x \in \mathbb{R}$ with $|x| < \pi / 2$.
  - `tendsto_logCoshEulerPartialSum_boundary` and `not_summable_log_cosh_eulerZero_boundary`: establishes conditional partial-sum convergence (and failure of unconditional summability) of the $\log \cosh x$ power series at $|x| = \pi / 2$.

## Source & Attribution

- **Title**: *Explicit formulas related to Euler's product expansion for cosine function*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19885 (`arXiv:2407.19885v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all numbered theorems, corollaries, and core Section 1–2 identities of `arXiv:2407.19885v1`, proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All declarations live inside `namespace Papers.arxiv_2407_19885` and are stated on canonical library types (`bernoulli`, `Polynomial.euler`, `riemannZeta`, `HurwitzZeta.hurwitzZeta`, `GenContFract`, `HasSum`, `HasProd`, `iteratedDeriv`).

The logarithmic product identity in Theorem 2.7 holds for all $x \in \mathbb{R}$, whereas the accompanying Euler-number and Riemann-zeta power series for $\log \cosh x$ and $\tanh x$ have radius of convergence $|x| < \pi / 2$. Both the sharp amended statements (including conditional partial-sum convergence of the $\log \cosh x$ series at $|x| = \pi / 2$) and compiling divergence counterexamples outside the radius of convergence are formalized; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source (`arXiv:2407.19885v1`, `main.tex`) | Module | Main Lean declarations (`Papers.arxiv_2407_19885`) |
|:--- |:--- |:--- |
| Section 1, eqs. `(7)`–`(11)` (Euler numbers $E_n = E_n(0)$, Bernoulli & zeta formulas) | `EulerTangent.lean` | `eulerZero`, `eulerZero_recurrence`, `eulerZero_eq_bernoulli`, `eulerZero_two_mul_sub_one_eq_tsum`, `eulerZero_two_mul_sub_one_eq_zeta`, `eulerZero_eq_tsum_int` |
| Section 1–2, eqs. `(0)`, `(12)`–`(13)`, `(16)`–`(23)` ($\tan x$ series, $\cos x$ product, $x = \pi$ and $x = \pi/4$) | `EulerTangent.lean` | `hasSum_tan_eulerZero`, `hasSum_tan_partialFrac`, `tan_eq_tsum_scaled_partialFrac`, `tan_eq_eight_mul_split`, `tan_div_eight_mul_eq`, `hasProd_cos`, `tsum_inv_odd_product_eq_one_third`, `tsum_leibniz_tail` |
| Section 2, eqs. `(37)`–`(42)` ($\cosh x$, $\cosh x \cos x$ products, $\tanh x - \tan x$ series) | `EulerTangent.lean` | `hasProd_cos_complex`, `hasProd_cosh`, `hasProd_cosh_mul_cos`, `hasSum_tanh_partialFrac`, `tanh_sub_tan_div_eight_mul_eq` |
| Section 2, eq. `(24)` and Theorem 2.1 (continued fraction for $\pi / 4$) | `ContinuedFractions.lean` | `altRecipGCF`, `piDivFourGCF`, `eq_24_tendsto_convs`, `theorem_2_1_tendsto_convs`, `theorem_2_1_tendsto_convs'` |
| Section 2, eqs. `(43)`–`(45)` and Theorem 2.6 (continued fraction family for $n \ge 1$) | `ContinuedFractions.lean` | `eq_43_tanh_sub_tan_series`, `eq_44_tanh_sub_tan_series`, `tanhSubTanGCF`, `theorem_2_6_tendsto_convs`, `eq_45_tendsto_convs` |
| Section 2, eq. `(26)` and Theorem 2.2 (iterated differential operator on $\frac{\tan x}{8x} + \frac{1}{4x^2 - \pi^2}$) | `TangentDerivatives.lean` | `scaledDerivOp`, `hasSum_scaledDerivOp_tan`, `theorem_2_2`, `theorem_2_2_at_pi_div_four` |
| Section 2, eqs. `(27)`–`(31)` and Theorem 2.3 (higher derivatives of $\tan x$ and Hurwitz zeta values) | `TangentDerivatives.lean` | `iteratedDeriv_tan_eq_tsum`, `eq_28_iteratedDeriv_tan`, `leibniz_pi_div_four`, `theorem_2_3_tsum`, `theorem_2_3_hurwitzZeta`, `theorem_2_3_hurwitzZeta_re` |
| Section 2, eqs. `(32)`–`(36)`, Theorem 2.4, and Corollary 2.5 ($\pi^2$ and $\pi/2$ series) | `TangentDerivatives.lean` | `eq_32_deriv_tan`, `eq_33_sec_sq_div_eight`, `theorem_2_4`, `corollary_2_5` |
| Section 2, eqs. `(48)`–`(50)` and Theorem 2.7 ($\log \cosh x$ and $\tanh x$ series, boundary & counterexamples) | `LogCosh.lean` | `theorem_2_7_log_cosh_product`, `theorem_2_7_log_cosh`, `theorem_2_7_tanh`, `tendsto_logCoshEulerPartialSum_boundary`, `counterexample_theorem_2_7_log_cosh_pi`, `counterexample_theorem_2_7_tanh_pi_div_two` |

## Building

```bash
lake build
```
