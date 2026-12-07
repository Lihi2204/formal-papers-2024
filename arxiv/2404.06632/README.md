# Formalization of `arxiv-2404.06632`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Relative entropy bounds for sampling with and without replacement*
**Authors**: Oliver Johnson, Lampros Gavalakis, Ioannis Kontoyiannis
**Source**: `main.tex` (`arXiv:2404.06632v1`)
**Umbrella module**: `Papers.arxiv_2404_06632` (`Papers/arxiv_2404_06632.lean`)

All paper declarations reside inside `namespace Papers.arxiv_2404_06632`.

## Formalization Notes

Source: `main.tex` (*Relative entropy bounds for sampling with and without replacement*, Oliver Johnson, Lampros Gavalakis, Ioannis Kontoyiannis, `arXiv:2404.06632v1`).

Every item below documents either a boundary or domain adjustment to a stated lemma or remark (including exact source location, counterexample explanation, compiling Lean counterexample, and sharp amended theorem) or a minor denominator guard or proof-step note handled without weakening valid general cases.

### 1. Lemma A.3: degenerate interval `m = y`

1. **Source location**: `main.tex`, Appendix A.3, Lemma A.3.
2. **Counterexample explanation**: Lemma A.3 states that for positive integers $k, m, y$ with $f^{(k+1)}(z) < 0$ on $[m, y]$ and any integer $x$ with $m \le x \le y$, there exists $\xi \in (m, y)$ satisfying the Newton forward-difference remainder identity. When $m = y$ (e.g., $k = 1$, $m = y = x = 1$, $f(z) = -z^2$, where $f''(z) = -2 < 0$ everywhere), the open interval $(m, y) = (1, 1)$ is empty, so no $\xi \in (m, y)$ exists.
3. **Compiling Lean counterexample**: `Papers.arxiv_2404_06632.not_exists_mem_Ioo_newton_fwdDiff_at_eq` in `Papers/arxiv_2404_06632/GammaBounds.lean` proves that $f(z) = -z^2$ satisfies all original hypotheses at $k = 1, m = 1, y = 1, x = 1$ while no $\xi \in \mathrm{Set.Ioo}\,(1 : \mathbb{R})\,1$ satisfies the remainder formula.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2404_06632.exists_mem_Ioo_newton_fwdDiff_remainder` (`GammaBounds.lean`) adds the sharp hypothesis `m < y` to restore the open-interval existence $\xi \in (m, y)$.
   - `Papers.arxiv_2404_06632.exists_mem_Icc_newton_fwdDiff_remainder` and `Papers.arxiv_2404_06632.le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos` (`GammaBounds.lean`) hold for all $m \le x \le y$ (including $m = y$) using the closed interval $[m, y]$ and yielding the unrestricted upper bound.

### 2. Remark 1 (Equation (12)): unbalanced $\Sigma_1$ numerator typo

1. **Source location**: `main.tex`, Section 1.2, Remark 1.
2. **Counterexample explanation**: For $\ell = (1, \dots, 1, n - c + 1)$ with $\sum_{r=1}^c \ell_r = n$, Remark 1 writes $\Sigma_1(n, c, \ell) = (c - 1)n + 1/(n - c + 1)$. By definition (Equation (12)), $\Sigma_1(n, c, \ell) = \sum_{r=1}^c n/\ell_r = (c - 1)n + n/(n - c + 1)$, which differs from $(c - 1)n + 1/(n - c + 1)$ whenever $n \ge 2$ (e.g., for $c = 2, n = 3$, $\ell = (1, 2)$ gives $\Sigma_1 = 3/1 + 3/2 = 9/2 \ne 7/2 = 3 + 1/2$).
3. **Compiling Lean counterexample / exact identity**: `Papers.arxiv_2404_06632.invCountSum1_unbalanced_ne_typographical` (`Papers/arxiv_2404_06632/UnbalancedBinary.lean`) verifies at $c = 2, n = 3, \ell = (1, 2)$ that all hypotheses hold while $\Sigma_1(3, 2, (1, 2)) \ne (2 - 1) \cdot 3 + 1 / (3 - 2 + 1)$, and `Papers.arxiv_2404_06632.invCountSum1_unbalanced` proves the exact identity $\Sigma_1(n, c, \ell) = (c - 1)n + n/(n - c + 1)$ for all $c \le n$.
4. **Sharp amended theorems**: `Papers.arxiv_2404_06632.invCountSum1_unbalanced` and `Papers.arxiv_2404_06632.invCountSum3_unbalanced` (`UnbalancedBinary.lean`).

### 3. Denominator boundary guards (`n = 1` and `n = 2`) and proof-step notes

These are minor boundary-denominator omissions or proof-text typos in `main.tex` where the intended mathematical results hold with explicit guards and exact boundary theorems:

- **Equations (25) and (26)**: denominators $n - 1$ and $n - 2$ require $2 \le n$ and $3 \le n$ respectively (`Papers.arxiv_2404_06632.hypergeomCenteredMoment_two`, `Papers.arxiv_2404_06632.hypergeomCenteredMoment_three`), while the boundary $n = 2, k = 1$ is handled separately by `Papers.arxiv_2404_06632.hypergeomCenteredMoment_two_three` (`SamplingDistributions.lean`).
- **Stam's bound (Equation (6)) and Corollary 1.4 (Equation (18))**: the denominator $2(n-1)(n-k+1)$ vanishes at $n = 1$. Divided forms require $2 \le n$ (`Papers.arxiv_2404_06632.samplingRelEntropy_le_stam`, `Papers.arxiv_2404_06632.toReal_klDiv_prefixLaw_iidMixture_le_stam`), while cleared-denominator forms (`Papers.arxiv_2404_06632.mul_samplingRelEntropy_le_stam`, `Papers.arxiv_2404_06632.mul_toReal_klDiv_prefixLaw_iidMixture_le_stam`) and exact $k \in \{0, 1\}$ zero identities (`samplingRelEntropy_zero`, `samplingRelEntropy_one`, `klDiv_prefixLaw_iidMixture_zero`, `klDiv_prefixLaw_iidMixture_one`) cover all $n \ge 1$.
- **Pinsker corollary display (Section 1.3, following Corollary 1.4)**: writes denominator $2$ inside $\sqrt{\cdot}$ rather than $4$ obtained from $2\|P - Q\|^2 \le D(P \| Q)$ (Equation (5)). Both the sharp denominator-$4$ bound (`Papers.arxiv_2404_06632.abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp`) and the stated denominator-$2$ bound (`Papers.arxiv_2404_06632.abs_measureReal_sub_prefixLaw_iidMixture_le_stam`) are true and proved in `FiniteDeFinetti.lean`.
- **Proposition 2.3 (Equation (28))**: states $0 \le b \le a - 1$, which excludes $(\ell_i, \ell_i k / n)$ when $\ell_i = 1, k > 0$ in the proof of Lemma 2.4. Our `Papers.arxiv_2404_06632.gammaFallLog_bounds` (`GammaBounds.lean`) proves the sharper domain $0 \le b < a$ (and derives `Papers.arxiv_2404_06632.gammaFallLog_bounds_of_le_sub_one` as a specialization).
- **Proposition 1.2 and its proof (Appendix A.3)**:
  - At the boundary $n = 2, k = 1, \ell = 1$, the fourth term divides by $n - 2 = 0$ while $k - 1 = \ell - 1 = 0$. `Papers.arxiv_2404_06632.samplingRelEntropy_fin_two_le_alt` (`UpperBounds.lean`) proves the general guarded bound for $3 \le n$ using `smallCountBracket1`/`smallCountBracket2`, `Papers.arxiv_2404_06632.samplingRelEntropy_fin_two_le_alt_of_three_le` proves the verbatim raw-$\log$ form for $3 \le \ell$, and `Papers.arxiv_2404_06632.samplingRelEntropy_fin_two_le_alt_two` proves the $n = 2, k = 1, \ell = 1$ boundary without dividing by $n - 2$.
  - In the proof of Proposition 1.2, Equation (41) writes $A(n, k) - U(n - \ell, (n - \ell)k/n)$ instead of $A(n, k) - A(n - \ell, (n - \ell)k/n)$ before expanding the $A - A$ difference; the derivation of Equation (44) asserts $1/(1+x)^2 + 2/(1+x)^3 \le 3/x^3$ (false for $x > 1$; $3/x^2$ holds) and omits the $1/6$ factor in the intermediate step. Using `Papers.arxiv_2404_06632.neg_polygamma_two_add_one_le_inv_sq` ($-\psi''(x + 1) \le 1/x^2$ for $x \ge 1/2$) gives an even cleaner and sharper derivation of Equation (44).

## Source & Attribution

- **Title**: *Relative entropy bounds for sampling with and without replacement*
- **Author(s)**: Oliver Johnson, Lampros Gavalakis, Ioannis Kontoyiannis
- **Copyright**: Copyright © 2024 Oliver Johnson, Lampros Gavalakis, Ioannis Kontoyiannis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06632v1 (`arXiv:2404.06632v1`); DOI: https://doi.org/10.1017/jpr.2025.27; J. Appl. Probab. 62 (2025) 1578-1593
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2404_06632/GammaBounds.lean` | Alzer polygamma/digamma bounds (Lemma A.1, Equations (31)–(32)), falling-Gamma Stirling bounds (Definition 2.2, Proposition 2.3), Newton forward-difference expansion & counterexample (Lemma A.3), guarded small-count brackets & Topsøe bounds (Remarks A.5–A.6, Equation (45)) |
| `Papers/arxiv_2404_06632/SamplingDistributions.lean` | Canonical hypergeometric/multinomial sampling measures (Equations (1)–(2)), relative entropy `D(n, k, ℓ)` (Equation (4)), Pinsker (Equation (5)) & Bretagnolle–Huber bounds, symmetries (Equations (23)–(24)), falling-factorial & centered moments (Lemma 2.1, Equations (25)–(26)) |
| `Papers/arxiv_2404_06632/TupleStam.lean` | Empirical count vector `colorCount`, ordered-tuple p.m.f. & pushforward bridges to `TauCeti.Probability.sampleWithoutReplacement`/`sampleWithReplacement`, unconditional proof (under standard Lean axioms) of Stam's bound (Equation (6)) |
| `Papers/arxiv_2404_06632/UnbalancedBinary.lean` | Inverse-count sums $\Sigma_1, \Sigma_2$ (Equation (12), Remark 1: Jensen, bounded proportions, strict Schur convexity, unbalanced evaluation & counterexample), exact binary $(1, n - 1)$ relative entropy, scaling limit (Equation (13), Remark 3), and unique crossover $s^* \in (0.883, 0.884)$ (Remark 4) |
| `Papers/arxiv_2404_06632/UpperBounds.lean` | Relative entropy decomposition (Equations (29)–(30)), Lemmas 2.4, 2.5, A.2, A.4, Remark A.5, Theorem 1.1 (Equation (11)) with balanced asymptotic recovery (Remark 2), Proposition 1.2, and Figure 1 Stam-beating comparison witnesses |
| `Papers/arxiv_2404_06632/FiniteDeFinetti.lean` | Empirical count/type laws (Equation (14)), i.i.d. mixtures (Equation (15)), exact multinomial representations (Equations (16)–(17)), Proposition 1.3, Corollary 1.4 (Equation (18)), Pinsker TV bounds, monotonicity in $k$, and `Fin 2` equality/strictness witnesses |
| `Papers/arxiv_2404_06632.lean` | Public umbrella module re-exporting all six paper modules |

## Source Correspondence

All Lean declarations listed below reside in `namespace Papers.arxiv_2404_06632`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Equations (1)–(2), mean identity | `prod_choose_div_choose_eq_multinomial`, `multivariateHypergeometricMeasure_real_singleton_eq_multinomial`, `urnWithReplacementMeasure_real_singleton`, `integral_cast_apply_multivariateHypergeometric_eq_urnWithReplacement` | `SamplingDistributions.lean` |
| Equations (4)–(5), Bretagnolle–Huber | `samplingKLDiv`, `samplingRelEntropy`, `samplingRelEntropy_eq_sum`, `etvDist_sq_le_two_mul_samplingKLDiv`, `sq_measureReal_sub_le_half_samplingRelEntropy`, `tvDist_sq_le_four_mul_one_sub_exp_neg_samplingRelEntropy`, `sq_measureReal_sub_le_one_sub_exp_neg_samplingRelEntropy` | `SamplingDistributions.lean` |
| Stam's bound (Equation (6)) | `samplingRelEntropy_le_stam`, `mul_samplingRelEntropy_le_stam` | `TupleStam.lean` |
| Theorem 1.1 (Equation (11)) & Remark 2 | `samplingRelEntropy_le_main`, `samplingRelEntropy_le_main_invCountSum`, `tendsto_samplingRelEntropy_mainBound`, `eventually_samplingRelEntropy_le_asymptotic_add` | `UpperBounds.lean` |
| Proposition 1.2 & Figure 1 | `samplingRelEntropy_fin_two_le_alt`, `samplingRelEntropy_fin_two_le_alt_of_three_le`, `samplingRelEntropy_fin_two_le_alt_two`, `samplingRelEntropy_fin_two_hundred_thirty_one_witness`, `samplingRelEntropy_fin_two_hundred_thirty_three_witness` | `UpperBounds.lean` |
| Remarks 1, 3, 4 (Equations (12)–(13)) | `invCountSum1`, `invCountSum3`, `card_sq_le_invCountSum1`, `invCountSum1_lt_of_robinHood`, `invCountSum3_lt_of_robinHood`, `invCountSum1_unbalanced`, `invCountSum1_unbalanced_ne_typographical`, `samplingRelEntropy_fin_two_one`, `tendsto_samplingRelEntropy_fin_two_one`, `existsUnique_binaryCrossoverPoint`, `binaryCrossoverPoint_bounds` | `UnbalancedBinary.lean` |
| Equations (14)–(17) | `empiricalCountLaw`, `empiricalTypeLaw`, `iidMixtureMeasure`, `iidMixtureMeasure_real_singleton`, `iidMixtureMeasure_empiricalTypeLaw`, `prefixLaw_real_singleton_eq_sum`, `iidMixtureMeasure_empiricalTypeLaw_real_singleton_eq_sum` | `FiniteDeFinetti.lean` |
| Proposition 1.3 | `klDiv_prefixLaw_iidMixture_le`, `toReal_klDiv_prefixLaw_iidMixture_le_sum`, `toReal_klDiv_prefixLaw_iidMixture_le_sup'` | `FiniteDeFinetti.lean` |
| Corollary 1.4 (Equation (18)) & Pinsker TV | `toReal_klDiv_prefixLaw_iidMixture_le_stam`, `mul_toReal_klDiv_prefixLaw_iidMixture_le_stam`, `abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp`, `abs_measureReal_sub_prefixLaw_iidMixture_le_stam`, `tvDist_prefixLaw_iidMixture_le_stam` | `FiniteDeFinetti.lean` |
| Monotonicity in $k$ (Section 1.3) | `klDiv_prefixLaw_iidMixture_mono`, `toReal_klDiv_prefixLaw_iidMixture_mono`, `etvDist_prefixLaw_iidMixture_mono`, `tvDist_prefixLaw_iidMixture_mono` | `FiniteDeFinetti.lean` |
| Equations (23)–(26), Lemma 2.1 | `samplingRelEntropy_comp_equiv`, `multivariateHypergeometricMeasure_real_singleton_sub`, `integral_descFactorial_multivariateHypergeometricMeasure`, `hypergeomCenteredMoment_two`, `hypergeomCenteredMoment_three` | `SamplingDistributions.lean` |
| Definition 2.2 (Equation (27)), Proposition 2.3 (Equation (28)), Lemma A.1 | `gammaFallLog`, `stirlingFallApprox`, `stirlingFallError`, `gammaFallLog_bounds`, `digamma_sub_log_bounds` | `GammaBounds.lean` |
| Equations (29)–(30), Lemmas 2.4, 2.5, A.2 | `samplingRelEntropy_eq_gammaFallLog_sub_sum`, `samplingRelEntropy_eq_split`, `gammaFallLog_sub_sum_le`, `neg_integral_gammaFallLog_add_le`, `sum_neg_integral_gammaFallLog_add_le` | `UpperBounds.lean` |
| Lemma A.3 | `exists_mem_Ioo_newton_fwdDiff_remainder`, `exists_mem_Icc_newton_fwdDiff_remainder`, `le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos`, `not_exists_mem_Ioo_newton_fwdDiff_at_eq` | `GammaBounds.lean` |
| Lemma A.4 (Equation (39)), Remarks A.5–A.6 (Equation (45)) | `neg_integral_gammaFallLog_le_of_three_le`, `neg_integral_gammaFallLog_le_smallCountBracket`, `smallCountBracket1_bounds`, `smallCountBracket2_bounds`, `two_mul_div_two_add_le_log_one_add`, `log_one_add_le_mul_two_add_div` | `UpperBounds.lean`, `GammaBounds.lean` |

## Canonical Carriers

- **Canonical carrier reuse**: built directly on `TauCeti.Probability.multivariateHypergeometricMeasure`, `multinomialMeasure`, `hypergeometricMeasure`, `sampleWithoutReplacement`, `sampleWithReplacement`, `ExchangeableAt`, `prefixLaw`, `empiricalMeasureOfFintype`, `InformationTheory.klDiv`, `MeasureTheory.etvDist`/`tvDist`, `PaperLib.InformationTheory.KullbackLeibler.{DivergenceBounds,JointConvexity}`, and `PaperLib.Analysis.SpecialFunctions.{Polygamma,StirlingBinet}`.
- **Formalization notes**: documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
