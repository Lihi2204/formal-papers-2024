# Formalization of `arXiv:2402.16160v1` — *The Hankel determinants for the generalized derangement polynomials of order $r$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Factual statement discrepancies noted while formalizing Ghania Guettai, Diffalah Laissaoui, and Mourad Rahmani, *The Hankel determinants for the generalized derangement polynomials of order $r$* (`arXiv:2402.16160v1`, `main.tex`). All other definitions, lemmas, theorems, remarks, and corollaries in the compiled source hold as stated.

### 1. Section 3, Lemma 3.1 (`arXiv:2402.16160v1`, `main.tex` lines 234–240)

- **Compiled statement**:
  > Let $Y \sim \Gamma(1, 1)$. Then, for all $x < 1$, we have
  > $$e^z \phi_Y(z) = \sum_{n \ge 0} D_n \frac{z^n}{n!},$$
  > where $\phi_Y$ is the moment generating function of random variable $Y$.
- **Note**:
  1. *Variable name and exponential sign / sequence mismatch*: Besides writing `x < 1` in the quantifier while the identity is in `z`, for $Y \sim \Gamma(1, 1)$ the moment generating function on $z < 1$ is $\phi_Y(z) = (1 - z)^{-1}$ (`Papers.arxiv_2402_16160.ProbabilityTheory.mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one`). Multiplying by $e^z$ gives
     $$e^z \phi_Y(z) = \frac{e^z}{1 - z} = \sum_{n \ge 0} \mathbb{D}_n^{(1)}(1) \frac{z^n}{n!},$$
     whereas by Eq. (1.2) (`main.tex` line 60) the exponential generating function of the classical derangement numbers $D_n$ is
     $$\sum_{n \ge 0} D_n \frac{z^n}{n!} = \frac{e^{-z}}{1 - z} = e^{-z} \phi_Y(z).$$
     For example, at $z = 1 / 2 < 1$ (`|1 / 2| < 1`), the series $\sum_{n = 0}^\infty D_n (1 / 2)^n / n!$ converges to $2 e^{-1 / 2}$, whereas $e^{1 / 2} \phi_Y(1 / 2) = 2 e^{1 / 2} \ne 2 e^{-1 / 2}$.
  2. *Analytic convergence radius ($|z| < 1$ vs. $z < 1$)*: Although $\phi_Y(z) = (1 - z)^{-1}$ is finite for all $z < 1$, both power series $\sum_{n \ge 0} D_n z^n / n!$ and $\sum_{n \ge 0} \mathbb{D}_n^{(1)}(1) z^n / n!$ have radius of convergence $1$ around $z = 0$ and diverge for $z \le -1$ (since $D_n / n! \to e^{-1} \ne 0$ and $\mathbb{D}_n^{(1)}(1) / n! \to e \ne 0$, the general terms do not tend to $0$ at $z = -1 < 1$).
- **Lean counterexamples (on `ProbabilityTheory.gammaMeasure 1 1` in [`Probabilistic.lean`](Papers/arxiv_2402_16160/Probabilistic.lean))**:
  - `Papers.arxiv_2402_16160.ProbabilityTheory.summable_and_not_hasSum_numDerangements_exp_mul_mgf_half` and `Papers.arxiv_2402_16160.ProbabilityTheory.not_hasSum_numDerangements_exp_mul_mgf_id_half`: for $Y \sim \Gamma(1, 1)$ at $z = 1 / 2 < 1$, the series $\sum_{n \ge 0} D_n (1 / 2)^n / n!$ is summable, yet does not sum to $e^{1 / 2} \phi_Y(1 / 2)$.
  - `Papers.arxiv_2402_16160.ProbabilityTheory.not_summable_numDerangements_neg_one`, `Papers.arxiv_2402_16160.ProbabilityTheory.not_hasSum_numDerangements_neg_one`, and `Papers.arxiv_2402_16160.ProbabilityTheory.not_summable_genDerangementPoly_one_one_neg_one`: at $z = -1 < 1$, neither $\sum_{n \ge 0} D_n (-1)^n / n!$ nor $\sum_{n \ge 0} \mathbb{D}_n^{(1)}(1) (-1)^n / n!$ converges to any real limit.
- **Amended Lean statements ([`Probabilistic.lean`](Papers/arxiv_2402_16160/Probabilistic.lean))**:
  - `Papers.arxiv_2402_16160.ProbabilityTheory.hasSum_numDerangements_eq_exp_neg_mul_mgf` and `Papers.arxiv_2402_16160.ProbabilityTheory.exp_neg_mul_mgf_eq_tsum_numDerangements`: for $Y \sim \Gamma(1, 1)$ and $|z| < 1$, $e^{-z} \phi_Y(z) = \sum_{n = 0}^\infty D_n z^n / n!$.
  - `Papers.arxiv_2402_16160.ProbabilityTheory.hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf` and `Papers.arxiv_2402_16160.ProbabilityTheory.exp_mul_mgf_eq_tsum_genDerangementPoly_one_one`: for $Y \sim \Gamma(1, 1)$ and $|z| < 1$, $e^z \phi_Y(z) = \sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) z^n / n!$.

### 2. Section 3, Corollary 3.2 (`arXiv:2402.16160v1`, `main.tex` lines 241–249)

- **Compiled statement**:
  > Let $X_1, X_2, \dots, X_r$ be independent and identically distributed gamma random variables with shape $\alpha = 1$ and rate $\beta = 1$, we assume $Y_r = \sum_{l = 1}^r X_l$, then
  > $$e^z \phi_{Y_r}(x z) = \sum_{n \ge 0} \mathbb{D}_n^{(r)}(x) \frac{z^n}{n!},$$
  > where $\phi_{Y_r}$ is the moment generating function of random variable $Y_r$.
- **Note**:
  - Viewed analytically over $\mathbb{R}$, when $r \ge 1$ the moment generating function $\phi_{Y_r}(t) = (1 - t)^{-r}$ requires $t = x z < 1$, and the Taylor series $\sum_{n \ge 0} \mathbb{D}_n^{(r)}(x) z^n / n!$ converges in $\mathbb{R}$ only when $|x z| < 1$ (for $r = 0$, $Y_0 = 0$ and the series reduces to $\sum_{n \ge 0} z^n / n! = e^z$ for all $x, z \in \mathbb{R}$). In particular, at $r = 1, x = 1, z = 1$ (and at $r = 1, x = 1, z = -1$, where $x z = -1 < 1$), the series diverges.
- **Domain-sharpness witnesses ([`Probabilistic.lean`](Papers/arxiv_2402_16160/Probabilistic.lean))**:
  - `Papers.arxiv_2402_16160.ProbabilityTheory.not_summable_genDerangementPoly_one_one_one` and `Papers.arxiv_2402_16160.ProbabilityTheory.not_hasSum_genDerangementPoly_one_one_one` (divergence at $r = 1, x = 1, z = 1$), together with `Papers.arxiv_2402_16160.ProbabilityTheory.not_hasSum_genDerangementPoly_one_one_neg_one` (divergence at $r = 1, x = 1, z = -1$).
- **Amended Lean statements ([`Probabilistic.lean`](Papers/arxiv_2402_16160/Probabilistic.lean))**:
  - Analytic real series on the sharp domain $r = 0 \lor |x z| < 1$ (and $|x z| < 1$): `Papers.arxiv_2402_16160.ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum`, `Papers.arxiv_2402_16160.ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum_of_abs_lt_one`, and `Papers.arxiv_2402_16160.ProbabilityTheory.exp_mul_mgf_sum_eq_tsum_genDerangementPoly`.
  - Unconditional formal moment-generating power series identity valid for all $r \in \mathbb{N}$ and $x \in \mathbb{R}$: `Papers.arxiv_2402_16160.ProbabilityTheory.exp_mul_rescale_formalMGFSeries_sum_eq_genDerangementEGF`.

## Source & Attribution

- **Title**: *The Hankel determinants for the generalized derangement polynomials of order $r$*
- **Author(s)**: Ghania Guettai, Diffalah Laissaoui, and Mourad Rahmani
- **Source**: https://arxiv.org/abs/2402.16160 (`arXiv:2402.16160v1`, 25 February 2024; `main.tex`)
- **Copyright**: Copyright © 2024 Ghania Guettai, Diffalah Laissaoui, and Mourad Rahmani, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` on an "as-is" and "as-available" basis without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2402_16160.lean` and `Papers/arxiv_2402_16160/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and verifying its mathematical definitions, identities, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2402_16160.lean` (`Papers.arxiv_2402_16160`)
- **Mathematical scope**: Covers all four sections of `arXiv:2402.16160v1` (`main.tex`), including all exponential generating functions and combinatorial enumerations in Section 1, the generalized and order-$r$ derangement polynomials and their recurrences in Section 2, the Gamma-distribution probabilistic representations in Section 3 (with amended statements and counterexamples / domain-sharpness witnesses for Lemma 3.1 and Corollary 3.2 recorded in `## Formalization Notes`), and all iterated-derivative and Hankel determinant formulas in Section 4. All paper declarations reside in `namespace Papers.arxiv_2402_16160` and depend only on standard Lean axioms.

## Mathematical Overview

1. **Exponential Generating Functions, Polynomial Families, and Colored Derangements ([`Defs.lean`](Papers/arxiv_2402_16160/Defs.lean))**:
   - Formalizes the classical derangement alternating sum and exponential generating function $\frac{e^{-z}}{1 - z}$ (`Papers.arxiv_2402_16160.PowerSeries.derangementEGF`, `Papers.arxiv_2402_16160.Nat.hasSum_numDerangements_mul_pow_div_factorial`), order-$r$ derangement numbers $d_n^{(r)}$ (`Papers.arxiv_2402_16160.Nat.orderDerangementNum`), $r$-derangement polynomials $D_n^{(r)}(x)$ (`Papers.arxiv_2402_16160.Polynomial.rDerangementPoly`), order-$r$ derangement polynomials $d_n^{(r)}(x)$ (`Papers.arxiv_2402_16160.Polynomial.orderDerangementPoly`), cyclic derangement numbers $d_{n, r}$ (`Papers.arxiv_2402_16160.Nat.cyclicDerangementNum`) together with their combinatorial enumeration on fixed-point-free colored permutations in $\mathrm{Perm}(\mathrm{Fin}\ n) \times (\mathrm{Fin}\ n \to \mathrm{Fin}\ r)$ (`Papers.arxiv_2402_16160.Nat.cyclicDerangementNum_eq_card_filter_coloredDerangements`), and the generalized derangement polynomials $\mathbb{D}_n^{(r)}(x)$ defined directly from $\frac{e^z}{(1 - x z)^r}$ (`Papers.arxiv_2402_16160.PowerSeries.genDerangementEGF`, `Papers.arxiv_2402_16160.Polynomial.genDerangementPoly`).
   - Derives the explicit rising-factorial expansions $\mathbb{D}_n^{(r)}(x) = \sum_{k=0}^n \binom{n}{k} r^{\overline{k}} x^k$ (`Papers.arxiv_2402_16160.Polynomial.eval_genDerangementPoly_eq_sum`) and $d_n^{(r)}(x) = \sum_{k=0}^n \binom{n}{k} r^{\overline{k}} x^{n-k}$ (`Papers.arxiv_2402_16160.Polynomial.eval_orderDerangementPoly_eq_sum`) from Cauchy products of formal power series, and defines sequence Hankel matrices (`Papers.arxiv_2402_16160.Matrix.seqHankelMatrix`).
2. **Fixed-Point-Free $r$-Permutations ([`RDerangements.lean`](Papers/arxiv_2402_16160/RDerangements.lean))**:
   - Models fixed-point-free $r$-permutations combinatorially on `Equiv.Perm (Fin (n + r))` as derangements whose first $r$ elements lie in pairwise distinct cycles (`Papers.arxiv_2402_16160.Equiv.Perm.IsFixedPointFreeRPerm`, `Papers.arxiv_2402_16160.Equiv.Perm.rDerangements`, `Papers.arxiv_2402_16160.Nat.rDerangementNum`).
   - Proves the binomial convolution $\sum_{k=0}^n \binom{n}{k} D_k^{(r)} = \binom{n}{r} n!$ (`Papers.arxiv_2402_16160.Nat.sum_choose_mul_rDerangementNum`) by cycle-splicing induction and deduces both the formal and analytic exponential generating function identities $\frac{z^r e^{-z}}{(1 - z)^{r + 1}} = \sum_{n \ge 0} D_n^{(r)} \frac{z^n}{n!}$ (`Papers.arxiv_2402_16160.PowerSeries.coeff_rDerangementNumEGF`, `Papers.arxiv_2402_16160.Nat.hasSum_rDerangementNum_mul_pow_div_factorial`).
3. **Differential and Convolution Recurrences and Reciprocal Duality ([`Identities.lean`](Papers/arxiv_2402_16160/Identities.lean))**:
   - Differentiates the formal exponential generating functions to establish $\mathbb{D}_{n+1}^{(r)}(x) = \mathbb{D}_n^{(r)}(x) + r x \mathbb{D}_n^{(r+1)}(x)$ (`Papers.arxiv_2402_16160.Polynomial.eval_genDerangementPoly_succ`) and the factorial convolution recurrence (`Papers.arxiv_2402_16160.Polynomial.eval_genDerangementPoly_succ_eq_add_sum`).
   - Proves the reciprocal identity $x^n \mathbb{D}_n^{(r)}(1 / x) = d_n^{(r)}(x)$ for $x \ne 0$ (`Papers.arxiv_2402_16160.Polynomial.pow_mul_eval_genDerangementPoly_one_div`), the polynomial recurrences for $d_n^{(r)}(x)$ valid for all $x$ (`Papers.arxiv_2402_16160.Polynomial.eval_orderDerangementPoly_succ`, `Papers.arxiv_2402_16160.Polynomial.eval_orderDerangementPoly_succ_eq_add_sum`), and the cyclic-derangement specialization $(-1)^n \mathbb{D}_n^{(1)}(-r) = d_{n, r}$ (`Papers.arxiv_2402_16160.Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast`).
4. **Probabilistic Gamma Representations ([`Probabilistic.lean`](Papers/arxiv_2402_16160/Probabilistic.lean))**:
   - Connects `ProbabilityTheory.gammaPDFReal` and `ProbabilityTheory.gammaMeasure` to expectation integrals on $\mathbb{R}$, proves both sharp $|z| < 1$ generating-series identities for $Y \sim \Gamma(1, 1)$ alongside counterexamples at $z = 1 / 2$ and $z = -1$, proves $\mathbb{E}[(X_1 + \cdots + X_r)^k] = r^{\overline{k}}$ (`Papers.arxiv_2402_16160.ProbabilityTheory.integral_sum_pow_eq_ascFactorial`), derives the expectation expansions of $\mathbb{D}_n^{(r)}(x)$ and $d_n^{(r)}(x)$ and both analytic and formal generating-series identities for $Y_r = \sum_{l=1}^r X_l$, and instantiates the hypotheses concretely on the product measure `Papers.arxiv_2402_16160.ProbabilityTheory.gammaOneOnePiMeasure`.
5. **Hankel Determinants ([`Hankel.lean`](Papers/arxiv_2402_16160/Hankel.lean))**:
   - Proves the iterated-derivative formula $\mathbb{D}_n^{(r)}(1 / (1 - z)) = (1 - z)^r e^{-z} \frac{d^n}{dz^n}(e^z / (1 - z)^r)$ for $z \ne 1$ (`Papers.arxiv_2402_16160.Polynomial.eval_genDerangementPoly_one_div_one_sub`).
   - Evaluates the rising-factorial Hankel determinant $\det(r^{\overline{i+j}})_{0 \le i, j \le n} = r^{\overline{n}} \prod_{k=1}^n r^{\overline{k-1}} k!$ over any commutative ring via monic Laguerre-type orthogonal polynomials and Gram–Hankel congruence (`Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_ascFactorial`), and deduces the closed-form Hankel determinants for $\mathbb{D}_m^{(r)}(z)$ (`Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_genDerangementPoly`), iterated derivatives of $e^z / (1 - z)^r$ (`Papers.arxiv_2402_16160.Matrix.det_iteratedDeriv_exp_div_one_sub_pow`), factorials and classical derangements (`Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_factorial`, `Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_numDerangements`), $d_m^{(r)}(z)$ (`Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_orderDerangementPoly`), and cyclic derangements $d_{m, r}$ (`Papers.arxiv_2402_16160.Matrix.det_seqHankelMatrix_cyclicDerangementNum`).

## Source-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_2402_16160`.

| Paper Item (`main.tex`) | Lean Module | Key Declarations (under `Papers.arxiv_2402_16160.`) |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (1.1)–(1.2) (lines 55–61) | `Defs.lean` | `Nat.cast_numDerangements_eq_factorial_mul_sum`, `PowerSeries.derangementEGF`, `PowerSeries.coeff_derangementEGF`, `Nat.hasSum_numDerangements_mul_pow_div_factorial` |
| Sec. 1, $D_n^{(r)}$ & Eq. (1.3) (lines 63–66) | `RDerangements.lean` | `Equiv.Perm.IsFixedPointFreeRPerm`, `Equiv.Perm.rDerangements`, `Nat.rDerangementNum`, `Nat.sum_choose_mul_rDerangementNum`, `PowerSeries.rDerangementNumEGF`, `PowerSeries.coeff_rDerangementNumEGF`, `Nat.hasSum_rDerangementNum_mul_pow_div_factorial` |
| Sec. 1, Eqs. (1.4)–(1.7) (lines 68–84) | `Defs.lean`, `Hankel.lean` | `Nat.orderDerangementNum`, `PowerSeries.coeff_orderDerangementNumEGF`, `Polynomial.rDerangementPoly`, `Polynomial.eval_rDerangementPoly_neg_one`, `Polynomial.orderDerangementPoly`, `Nat.cyclicDerangementNum`, `Nat.cyclicDerangementNum_eq_card_filter_coloredDerangements` |
| Sec. 2, Def. 2.1 (lines 88–94) | `Defs.lean` | `PowerSeries.genDerangementEGF`, `PowerSeries.one_sub_C_mul_X_pow_mul_genDerangementEGF`, `Polynomial.genDerangementPoly`, `PowerSeries.coeff_genDerangementEGF` |
| Sec. 2, Thm. 2.2 (lines 95–118) | `Defs.lean` | `Polynomial.genDerangementPoly_eq_sum`, `Polynomial.eval_genDerangementPoly_eq_sum` |
| Sec. 2, Thm. 2.3 (lines 120–147) | `Identities.lean` | `PowerSeries.derivative_genDerangementEGF`, `Polynomial.genDerangementPoly_succ`, `Polynomial.eval_genDerangementPoly_succ` |
| Sec. 2, Thm. 2.4 (lines 148–175) | `Identities.lean` | `Polynomial.genDerangementPoly_succ_eq_add_sum`, `Polynomial.eval_genDerangementPoly_succ_eq_add_sum` |
| Sec. 2, Thm. 2.5 (lines 177–200) | `Defs.lean` | `Polynomial.orderDerangementPoly_eq_sum`, `Polynomial.eval_orderDerangementPoly_eq_sum` |
| Sec. 2, Eq. (2.6) (lines 201–204) | `Identities.lean` | `Polynomial.pow_mul_eval_genDerangementPoly_one_div`, `Polynomial.units_pow_mul_eval_genDerangementPoly_inv` |
| Sec. 2, Cor. 2.6 (lines 206–214) | `Identities.lean` | `Polynomial.orderDerangementPoly_succ`, `Polynomial.eval_orderDerangementPoly_succ` |
| Sec. 2, Cor. 2.7 (lines 215–221) | `Identities.lean` | `Polynomial.orderDerangementPoly_succ_eq_add_sum`, `Polynomial.eval_orderDerangementPoly_succ_eq_add_sum` |
| Sec. 3, Expectation & $\Gamma(\alpha, \beta)$ PDF (lines 223–233) | `Probabilistic.lean` | `ProbabilityTheory.gammaPDFReal_eq_piecewise`, `ProbabilityTheory.integral_comp_eq_integral_mul_gammaPDFReal` |
| Sec. 3, Lemma 3.1 (lines 234–240) | `Probabilistic.lean` | `ProbabilityTheory.hasSum_numDerangements_eq_exp_neg_mul_mgf`, `ProbabilityTheory.hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf`, `ProbabilityTheory.summable_and_not_hasSum_numDerangements_exp_mul_mgf_half`, `ProbabilityTheory.not_summable_numDerangements_neg_one` |
| Sec. 3, Cor. 3.2 (lines 241–249) | `Probabilistic.lean` | `ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum`, `ProbabilityTheory.exp_mul_mgf_sum_eq_tsum_genDerangementPoly`, `ProbabilityTheory.exp_mul_rescale_formalMGFSeries_sum_eq_genDerangementEGF`, `ProbabilityTheory.not_hasSum_genDerangementPoly_one_one_one` |
| Sec. 3, Cor. 3.3 (lines 250–264) | `Probabilistic.lean` | `ProbabilityTheory.eval_genDerangementPoly_eq_sum_expectation`, `ProbabilityTheory.eval_orderDerangementPoly_eq_sum_expectation` |
| Sec. 3, Cor. 3.4 (lines 265–270) | `Probabilistic.lean` | `ProbabilityTheory.integral_sum_pow_eq_ascFactorial` |
| Sec. 4, Hankel matrix & Lemma 4.1 (lines 272–307) | `Defs.lean`, `Hankel.lean` | `Matrix.seqHankelMatrix`, `Real.iteratedDeriv_exp_div_one_sub_pow`, `Polynomial.eval_genDerangementPoly_one_div_one_sub` |
| Sec. 4, Thm. 4.2 (lines 308–480) | `Hankel.lean` | `Matrix.det_iteratedDeriv_exp_div_one_sub_pow` |
| Sec. 4, Lemma 4.3 (lines 481–490) | `Hankel.lean` | `Matrix.det_exp_div_one_sub_pow_mul_genDerangementPoly`, `Matrix.det_iteratedDeriv_exp_div_one_sub_pow_succ_eq` |
| Sec. 4, Thm. 4.4 (lines 491–532) | `Hankel.lean` | `Matrix.det_seqHankelMatrix_ascFactorial`, `Matrix.det_seqHankelMatrix_genDerangementPoly` |
| Sec. 4, Remark 4.5 (lines 533–541) | `Hankel.lean` | `Matrix.det_seqHankelMatrix_factorial`, `Matrix.det_seqHankelMatrix_numDerangements`, `Matrix.det_seqHankelMatrix_factorial_eq_numDerangements` |
| Sec. 4, Thm. 4.6 (lines 542–589) | `Hankel.lean` | `Matrix.det_seqHankelMatrix_orderDerangementPoly` |
| Sec. 4, Eq. (4.2) & Cor. 4.7 (lines 590–603) | `Identities.lean`, `Hankel.lean` | `Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast`, `Matrix.det_seqHankelMatrix_cyclicDerangementNum_int`, `Matrix.det_seqHankelMatrix_cyclicDerangementNum` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2402_16160/Defs.lean` | Exponential generating functions, generalized & order-$r$ derangement polynomials, explicit rising-factorial sums, colored cyclic derangements, and sequence Hankel matrices |
| `Papers/arxiv_2402_16160/RDerangements.lean` | Combinatorial fixed-point-free $r$-permutations on `Fin (n + r)`, binomial convolution, and exponential generating function identity |
| `Papers/arxiv_2402_16160/Identities.lean` | Power-series derivative recurrences, factorial convolution identities, and reciprocal polynomial duality |
| `Papers/arxiv_2402_16160/Probabilistic.lean` | Gamma-distribution density/expectation bridges, moment-generating series, amended identities, counterexamples, and product-measure witness |
| `Papers/arxiv_2402_16160/Hankel.lean` | Iterated-derivative identity and closed-form Hankel determinants via orthogonal polynomial congruence |
| `Papers/arxiv_2402_16160.lean` | Top-level paper umbrella re-exporting all modules |
