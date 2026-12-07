# Formalization of *Some differential inequalities and criteria for univalency in the unit disk*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Converse direction in Remark 2 (Section 2, line 269)

- **Source location**: `main.tex` (`arXiv:2406.04044`), Section 2, Remark 2, line 269:
  \[
  \left| z p'(z) + 3 p(z) - 2 p(z)^2 - 1 \right| < \frac{1}{4} \,\, (z \in \mathbb{D}) \quad \Leftrightarrow \quad \mathrm{Re}\, p(z) > \frac{1}{2} \,\, (z \in \mathbb{D}).
  \]
- **Note**: The forward implication ($\Rightarrow$) holds as a special case of Theorem 4 at $\alpha = 1/2$ (`re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt` in `Papers/arxiv_2406_04044/Remarks.lean`), whereas the reverse implication ($\Leftarrow$) does not hold in general.
- **Counterexample**: Consider $p(z) = 1 + \frac{1}{2} z$. This function is holomorphic on $\mathbb{D}$ (`DifferentiableOn ℂ p (Metric.ball 0 1)`), normalized with $p(0) = 1$, and satisfies $\mathrm{Re}\, p(z) = 1 + \frac{1}{2}\mathrm{Re}\, z > 1 - \frac{1}{2} = \frac{1}{2}$ throughout $\mathbb{D}$. However, at $z = \frac{4}{5} \in \mathbb{D}$,
  \[
  z p'(z) + 3 p(z) - 2 p(z)^2 - 1 = -2\left(\frac{1}{2} z\right)^2 = -\frac{8}{25},
  \]
  whose modulus $\frac{8}{25} = 0.32$ exceeds $\frac{1}{4}$.
- **Formalization & proof**: Disproved in `Papers.arxiv_2406_04044.not_remark2_converse`, with the valid forward direction proved in `Papers.arxiv_2406_04044.re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt` and applied to obtain the starlike-of-order-$1/2$ criterion in `Papers.arxiv_2406_04044.isStarlikeOfOrder_half_of_remark2`.

## Source & Attribution

- **Title**: *Some differential inequalities and criteria for univalency in the unit disk*
- **Author(s)**: M. Obradović, N. Tuneski
- **Copyright**: Copyright © 2024 M. Obradović, N. Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04044 (`arXiv:2406.04044v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, differential inequalities, univalency/starlikeness/convexity criteria, identities, and remarks from `main.tex` (`arXiv:2406.04044`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical unit-disc function classes (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsStarlikeOfOrder`, `Complex.IsStarlikeUnivalent`, `Complex.IsConvexAnalytic`, `Complex.IsNoshiroWarschawski`).

Notable mathematical precision details reflected in the formalized statements:

- **Theorem 4**: proved for every real `α < 1` (removing the unused `0 ≤ α` restriction in the proof).
- **Nonvanishing in Corollaries 1–2, Theorem 3, and Remark 2**: rather than adding extraneous global nonvanishing hypotheses (`f(z)/z ≠ 0` or `f'(z) ≠ 0`), nonvanishing on `Metric.ball (0 : ℂ) 1` is deduced directly from each bounded differential expression via minimal-modulus zero extraction, maximum-modulus extension, Theorems 1, 2, and 4, and pole exclusion; pointwise guards (`z ≠ 0`, `f z ≠ 0`, `deriv f z ≠ 0`) guard only against totalized division by zero in Lean.
- **Remark 2 converse**: the forward implication `‖z p'(z) + 3 p(z) - 2 p(z)^2 - 1‖ < 1/4 ⇒ Re p(z) > 1/2` and its `S*(1/2)` starlikeness criterion are formalized, while the reverse implication written in Remark 2 (line 269) is shown not to hold as stated by an explicit holomorphic counterexample (`not_remark2_converse`); see `## Formalization Notes`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Equations (1)–(3), Lemma 1 / Jack's lemma) | `Papers/arxiv_2406_04044/Preliminaries.lean` | `jacks_lemma_sphere`, `exists_min_norm_re_nonpos_of_not_re_pos`, `exists_min_zero_and_re_mul_deriv_div_le`, `norm_lt_of_dense_ball_zero_lt` |
| Theorems 1, 2, and 4 | `Papers/arxiv_2406_04044/Inequalities.lean` | `re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt`, `re_pos_of_norm_mul_deriv_add_sub_sq_lt`, `re_gt_of_norm_mul_deriv_add_sub_sq_lt` |
| Corollaries 1–2, line-232 identity, Theorem 3 | `Papers/arxiv_2406_04044/Criteria.lean` | `isStarlikeUnivalent_of_cor1_i`, `isConvexAnalytic_of_cor1_ii`, `isNoshiroWarschawski_of_cor1_iii`, `re_dslope_pos_of_cor1_iv`, `isStarlikeUnivalent_of_cor2_i`, `isConvexAnalytic_of_cor2_ii`, `isNoshiroWarschawski_of_cor2_iii`, `re_dslope_pos_of_cor2_iv`, `mul_deriv_div_add_sub_sq_eq_neg_mul_second_deriv_div`, `isStarlikeUnivalent_of_norm_mul_second_deriv_div_le_half` |
| Remarks 1–2, counterexample, witnesses | `Papers/arxiv_2406_04044/Remarks.lean` | `norm_mul_deriv_id_div_lt_one_iff`, `isStarlikeUnivalent_of_norm_mul_deriv_id_div_lt_one`, `re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt`, `isStarlikeOfOrder_half_of_remark2`, `not_remark2_converse`, `witness_poly_satisfies_criteria` |
| Public umbrella | `Papers/arxiv_2406_04044.lean` | Re-exports all four modules |
