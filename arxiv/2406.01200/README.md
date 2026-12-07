# Probabilistic Lah Numbers and Lah–Bell Polynomials (`arXiv:2406.01200v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *"Probabilistic Lah numbers and Lah-Bell polynomials"*
by Yuankui Ma, Taekyun Kim, and Dae San Kim (`arXiv:2406.01200v1`).

## Source & Attribution

- **Title**: *Probabilistic Lah numbers and Lah-Bell polynomials*
- **Authors**: Yuankui Ma, Taekyun Kim, and Dae San Kim
- **Copyright**: Copyright © 2024 Yuankui Ma, Taekyun Kim, and Dae San Kim (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2406.01200 (`arXiv:2406.01200v1`, posted 2024-06-03; compiled TeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv_2406_01200.lean` and `Papers/arxiv_2406_01200/*.lean`) and companion markdown files (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2406.01200v1`. All mathematical definitions, identities, theorems, and proofs were translated into Lean 4 and verified mechanically. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, preliminary identity, and theorem in Sections 1 and 2 of `arXiv:2406.01200v1` (Theorems 2.1–2.14 and Equations (1)–(41)) is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized pillars, and zero open-conjecture hypotheses.

### Canonical Mathematical Carriers

- **Moment-generating neighborhood (`0 ∈ interior (integrableExpSet Y P)`)**: A real-valued random variable $Y : \Omega \to \mathbb{R}$ on a probability space $(\Omega, P)$ whose moment generating function $\mathbb{E}[e^{tY}] = \sum_{n=0}^{\infty} \mathbb{E}[Y^n] \frac{t^n}{n!}$ exists on $(-r, r)$ for some $r > 0$ is modeled by Mathlib's `0 ∈ interior (integrableExpSet Y P)` (`Papers.arxiv_2406_01200.mem_interior_integrableExpSet_zero_iff` proves exact equivalence with convergent raw-moment power-series expansion on $(-r, r)$).
- **Mutually independent copies and partial sums**: Sequences $(Y_j)_{j \ge 1}$ of mutually independent copies of $Y$ are represented by `Y_seq : ℕ → Ω → ℝ` satisfying `iIndepFun Y_seq P` and `∀ j, IdentDistrib (Y_seq j) Y P P`, with partial sums $S_k = \sum_{j < k} Y_j$.
- **Probabilistic Lah numbers and Lah–Bell polynomials**: `Papers.arxiv_2406_01200.probLahNumber Y P n k` ($L_Y(n, k)$) is defined as the $n$-th iterated derivative at $t = 0$ of $\frac{1}{k!} (\mathbb{E}[((1 - t)^{-1})^Y] - 1)^k$ and proved equal to both the formal Taylor series coefficients (`probLahNumber_egf_eq_taylorSeries`) and the convergent real exponential generating series (`hasSum_probLahNumber_add_div_factorial`). `Papers.arxiv_2406_01200.probLahBellPoly Y P n` ($B_n^{(L, Y)}(X) \in \mathbb{R}[X]$) is defined as $\sum_{k=0}^n L_Y(n, k) X^k$.
- **Poisson and Bernoulli distributions**: Modeled via Mathlib's `HasLaw Y Po(ℝ, α) P` (`α : ℝ≥0`, generalizing $\alpha > 0$ to include $\alpha = 0$) and `HasLaw Y Ber((1 : ℝ), 0, p) P` (`p : unitInterval`), with exponential integrability around $0$ derived automatically from the law rather than assumed as an extra hypothesis.

## Module & Theorem Mapping

### Preliminaries (`PaperLib.Combinatorics.Enumerative.Stirling`, `PaperLib.Combinatorics.Enumerative.LahBell`)

| Source item (`main.tex`) | Mathematical content | Lean declaration(s) |
|:--- |:--- |:--- |
| Eqs. (1)–(5), (7) | Falling/rising factorials, unsigned Lah numbers $L(n, k)$, Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n}{k}$, formal & real Lah EGFs | `descPochhammer`, `ascPochhammer`, `Nat.lahNumber`, `ascPochhammer_eq_sum_lahNumber_descPochhammer`, `Nat.factorial_mul_lahNumber`, `X_pow_eq_sum_stirlingSecond_descPochhammer`, `PowerSeries.lahPow_eq_inv_factorial_smul_pow`, `Real.hasSum_lahNumber_div_factorial` |
| Eqs. (6), (8)–(9) | Touchard polynomials $\phi_n(x)$ and Lah–Bell numbers/polynomials $B_n^L(x)$ with EGFs | `Polynomial.bellPoly`, `Polynomial.eval_one_bellPoly`, `Nat.lahBell`, `Polynomial.lahBellPoly`, `Polynomial.eval_one_lahBellPoly`, `PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one`, `Real.hasSum_lahBellPoly_div_factorial` |
| Eqs. (10)–(13) | Exponential partial Bell polynomials $B_{n, k}$ and complete Bell polynomials $B_n$ | `Combinatorics.expPartialBellPoly`, `PowerSeries.coeff_pow_eq_expPartialBellPoly`, `Combinatorics.expPartialBellPoly_eq_sum_multinomial`, `Combinatorics.expCompleteBellPoly`, `PowerSeries.coeff_subst_exp_eq_expCompleteBellPoly`, `Combinatorics.expPartialBellPoly_factorial` |
| Eqs. (18)–(19) | Multi-step forward differences $\Delta_{y_1, \dots, y_m}$ and rising-factorial series | `Combinatorics.multiFwdDiff`, `Combinatorics.multiFwdDiff_apply_eq_sum_powerset`, `Combinatorics.multiFwdDiff_inv_one_sub_rpow`, `Real.hasSum_multiFwdDiff_ascPochhammer_div_factorial` |

### Section 2 Main Results (`Papers/arxiv_2406_01200/`)

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Standing MGF assumption & Eq. (15) | `Basic.lean` | `Papers.arxiv_2406_01200.mem_interior_integrableExpSet_zero_iff`, `Papers.arxiv_2406_01200.analyticAt_integral_inv_one_sub_rpow_sub_one`, `Papers.arxiv_2406_01200.taylorSeries_integral_inv_one_sub_rpow_sub_one` |
| Eq. (16) & $Y = 1$ reduction | `Basic.lean`, `Identities.lean` | `Papers.arxiv_2406_01200.probLahNumber`, `Papers.arxiv_2406_01200.probLahNumber_egf_eq_taylorSeries`, `Papers.arxiv_2406_01200.hasSum_probLahNumber_add_div_factorial`, `Papers.arxiv_2406_01200.probLahNumber_const_one` |
| Theorem 2.1 (Eq. (17)) | `Basic.lean` | `Papers.arxiv_2406_01200.probLahNumber_eq_sum_ascPochhammer_partialSum`, `Papers.arxiv_2406_01200.probLahNumber_eq_sum_ascPochhammer_partialSum_all` |
| Theorem 2.2 (Eq. (20)) | `Identities.lean` | `Papers.arxiv_2406_01200.probLahNumber_eq_integral_multiFwdDiff`, `Papers.arxiv_2406_01200.probLahNumber_eq_integral_multiFwdDiff_all` |
| Eq. (21) & $Y = 1$ reduction | `Basic.lean`, `Identities.lean` | `Papers.arxiv_2406_01200.probLahBellPoly`, `Papers.arxiv_2406_01200.eval_probLahBellPoly`, `Papers.arxiv_2406_01200.probLahBellPoly_const_one`, `Papers.arxiv_2406_01200.eval_probLahBellPoly_const_one` |
| Theorem 2.3 (Eqs. (22)–(23)) | `Basic.lean` | `Papers.arxiv_2406_01200.probLahBellPoly_egf_eq_subst_exp`, `Papers.arxiv_2406_01200.hasSum_probLahBellPoly_div_factorial`, `Papers.arxiv_2406_01200.tsum_probLahBellPoly_div_factorial` |
| Theorem 2.4 (Eq. (24)) | `Basic.lean` | `Papers.arxiv_2406_01200.hasSum_ascPochhammer_partialSum_div_factorial`, `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_exp_neg_mul_tsum` |
| Theorem 2.5 (Eq. (25)) | `Identities.lean` | `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_expPartialBellPoly`, `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_expCompleteBellPoly` *(in Theorem 2.5 of `main.tex`, `k` in the prose header is the bound summation index of $\sum_{k=0}^n$)* |
| Theorem 2.6 (Eq. (26)) | `Basic.lean` | `Papers.arxiv_2406_01200.eval_probLahBellPoly_succ` |
| Theorem 2.7 (Eq. (27)) | `Basic.lean` | `Papers.arxiv_2406_01200.eval_probLahBellPoly_add` |
| Theorem 2.8 (Eq. (28)) | `Identities.lean` | `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_choose_mul_expPartialBellPoly`, `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_descPochhammer_mul_expPartialBellPoly` |
| Theorem 2.9 (Eqs. (29)–(31)) | `Identities.lean` | `Papers.arxiv_2406_01200.sum_choose_mul_pow_probLahNumber_eq_expPartialBellPoly` |
| Theorem 2.10 (Eq. (32)) | `Identities.lean` | `Papers.arxiv_2406_01200.expPartialBellPoly_probLahBellPoly_eq_sum_stirlingSecond` |
| Theorem 2.11 (Eqs. (33)–(34)) | `Basic.lean` | `Papers.arxiv_2406_01200.iteratedDeriv_eval_probLahBellPoly`, `Papers.arxiv_2406_01200.deriv_eval_probLahBellPoly` |
| Eq. (35) | `Identities.lean` | `Papers.arxiv_2406_01200.probLahNumber_eq_expPartialBellPoly` |
| Theorem 2.12 (Eq. (36)) | `SpecialDistributions.lean` | `Papers.arxiv_2406_01200.integral_ascPochhammer_partialSum_of_hasLaw_poissonMeasure` |
| Theorem 2.13 (Eq. (38)) | `SpecialDistributions.lean` | `Papers.arxiv_2406_01200.eval_probLahBellPoly_of_hasLaw_poissonMeasure`, `Papers.arxiv_2406_01200.probLahBellPoly_of_hasLaw_poissonMeasure`, `Papers.arxiv_2406_01200.probLahNumber_of_hasLaw_poissonMeasure` |
| Theorem 2.14 (Eqs. (39)–(41)) | `SpecialDistributions.lean` | `Papers.arxiv_2406_01200.integral_ascPochhammer_of_hasLaw_bernoulliMeasure`, `Papers.arxiv_2406_01200.probLahNumber_of_hasLaw_bernoulliMeasure`, `Papers.arxiv_2406_01200.eval_probLahBellPoly_of_hasLaw_bernoulliMeasure`, `Papers.arxiv_2406_01200.probLahBellPoly_of_hasLaw_bernoulliMeasure` |
| Concrete i.i.d. probability-space witnesses | `SpecialDistributions.lean` | `Papers.arxiv_2406_01200.exists_iid_poisson_probLah_witness`, `Papers.arxiv_2406_01200.exists_iid_bernoulli_probLah_witness` |

## Verification

```bash
lake build --no-ansi -q PaperLib.Combinatorics.Enumerative.LahBell 'Papers.arxiv_2406_01200'
lake exe runLinter --no-build PaperLib.Combinatorics.Enumerative.LahBell 'Papers.arxiv_2406_01200'
lake exe module-system PaperLib.Combinatorics.Enumerative.LahBell 'Papers.arxiv_2406_01200'
lake exe axioms --module PaperLib.Combinatorics.Enumerative.LahBell 'Papers.arxiv_2406_01200'
```
