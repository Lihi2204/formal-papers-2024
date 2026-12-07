# Hypergeometric Distribution Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anne-Marie George, *Hypergeometric Distribution Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes* (`arXiv:2405.06722v1`, 2024).

## Source & Attribution

- **Title**: *Hypergeometric Distribution Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes*
- **Author(s)**: Anne-Marie George
- **Copyright**: Copyright © 2024 Anne-Marie George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06722 (`arXiv:2405.06722v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, symmetries, tail bounds, concentration inequalities, tightness comparisons, confidence interval bounds, necessary sample-size formulas, and worked numerical examples from `main.tex` (`arXiv:2405.06722v1`) are formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `TauCeti.Probability.hypergeometricMeasure` and `PaperLib` concentration inequalities.

## Module Structure

- [`Papers/arxiv_2405_06722.lean`](Papers/arxiv_2405_06722/): root export module re-exporting all formalization modules.
- [`Papers/arxiv_2405_06722/TailInequalities.lean`](Papers/arxiv_2405_06722/TailInequalities.lean): hypergeometric probability mass function (`hypergeomPMF`), worked Examples 1–2 (Sections 2–3), two-sided deviation decomposition, Chvátal–Hoeffding and Serfling upper-tail bounds (Lemmas 1–2), Skala's complement symmetry and upper/lower tail transfer principle (Lemma 3, Remark 1, Corollaries 1–2), Dybdahl Ahle's unsampled-set symmetry and refined tail bounds (Lemmas 4–6), two-sided concentration inequalities `(B1)`–`(B4)` (Corollary 3), and regime comparisons (Corollary 4).
- [`Papers/arxiv_2405_06722/ConfidenceAndSampleSize.lean`](Papers/arxiv_2405_06722/ConfidenceAndSampleSize.lean): confidence interval half-widths `(C1)`–`(C2)` for given error probability `δ` (Section 4, Lemma 7), confidence error bounds `(D1)`–`(D2)` for given approximation radius `c` (Corollary 5), necessary sample-size thresholds `(S1)`–`(S2)` and regime comparison `N ≤ c ^ 2 / y - 2` (Section 5, Lemma 8), and the extended Scandinavian health survey example (Section 6).

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declaration(s) in `Papers.arxiv_2405_06722` |
|:--- |:--- |
| Section 2 (Preliminaries) | `hypergeomPMF`, `hypergeomPMF_def`, `hypergeomPMF_eq_choose` |
| Example 1 | `ex1_h_zero`, `ex1_h_one`, `ex1_h_two`, `ex1_h_three`, `ex1_h_four`, `ex1_h_five` |
| Section 3 two-sided split | `prob_abs_dev_ge_eq_lower_add_upper` |
| Example 2 | `ex2_expected_value`, `ex2_two_sided_tail` |
| Lemma 1 | `chvatal_hoeffding_upper_tail_kl`, `chvatal_hoeffding_upper_tail` |
| Lemma 2 | `serfling_upper_tail` |
| Lemma 3 | `upper_lower_tail_complement_nat`, `upper_lower_tail_complement_real` |
| Remark 1 | `lower_tail_bound_of_upper_tail_bound`, `upper_tail_bound_of_lower_tail_bound` |
| Corollary 1 | `skala_hoeffding_lower_tail` |
| Corollary 2 | `serfling_lower_tail` |
| Lemma 4 | `upper_lower_tail_unsampled_nat`, `upper_lower_tail_unsampled_real` |
| Lemma 5 | `ahle_hoeffding_lower_tail`, `ahle_hoeffding_upper_tail` |
| Lemma 6 | `ahle_serfling_lower_tail`, `ahle_serfling_upper_tail` |
| Corollary 3 | `concentrationBoundB1`–`B4`, `concentration_bound_B1`–`B4` |
| Corollary 4 | `bound_B2_lt_B1`, `bound_B4_le_B3`, `bound_B4_lt_B3`, `bound_B3_lt_B1_iff`, `bound_B4_lt_B2_iff` |
| Lemma 7 | `confRadiusC1`, `confRadiusC2`, `confRadius`, `confidence_interval_given_delta_C1`, `confidence_interval_given_delta_C2`, `confidence_interval_given_delta` |
| Corollary 5 | `confTailProbD1`, `confTailProbD2`, `confTailProb`, `confidence_interval_given_bound_D1`, `confidence_interval_given_bound_D2`, `confidence_interval_given_bound` |
| Lemma 8 | `sampleSizeBoundS1`, `sampleSizeBoundS2`, `sampleSizeSimpleBoundS2`, `sample_size_S1`, `sample_size_S2`, `sampleSizeSimpleBoundS2_lt_sampleSizeBoundS2`, `sampleSizeBoundS1_le_sampleSizeBoundS2_iff` |
| Section 6 (Extended Example) | `scand_sample_fraction`, `scand_estimated_total`, `scand_confRadius_C1_lt_B1`, `scand_confRadius_C1_bounds`, `scand_confTailProb_D1_lt_B1`, `scand_confTailProb_D1_bounds`, `scand_sampleSize_regime_and_bounds` |
