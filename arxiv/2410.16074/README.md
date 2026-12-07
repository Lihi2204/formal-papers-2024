# Equality of Generalized Bajraktarević Means under First-Order Differentiability Assumptions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the paper *On the equality of generalized Bajraktarević means under first-order differentiability assumptions* by Zsolt Páles and Amr Zakaria (`arXiv:2410.16074v1`).

## Source & Attribution

- **Title**: *On the equality of generalized Bajraktarević means under first-order differentiability assumptions*
- **Author(s)**: Zsolt Páles, Amr Zakaria
- **Copyright**: Copyright © 2024 Zsolt Páles, Amr Zakaria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16074 (`arXiv:2410.16074v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every definition, auxiliary lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2410.16074v1`) is formalized in `namespace Papers.arxiv_2410_16074` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2410_16074.lean`](Papers/arxiv_2410_16074/): top-level export module importing all formalization leaves.
- [`Papers/arxiv_2410_16074/Defs.lean`](Papers/arxiv_2410_16074/Defs.lean): generalized left inverses (`genInv`), $n$-variable generalized Bajraktarević means (`bajraktarevicMean`), local/global equality, and preliminary properties.
- [`Papers/arxiv_2410_16074/Aull.lean`](Papers/arxiv_2410_16074/Aull.lean): Aull's quasi-mean value theorem for symmetric derivatives, quasi-Rolle sharpness witness, constant/affine rigidity, and symmetric integral limits for $1 / r^2$.
- [`Papers/arxiv_2410_16074/Auxiliary.lean`](Papers/arxiv_2410_16074/Auxiliary.lean): diagonal first-order partial derivatives, regularity transfer, subinterval-to-global extension of the canonical relation, descendant variable reduction, and three-to-two weight coalescing.
- [`Papers/arxiv_2410_16074/Reduction.lean`](Papers/arxiv_2410_16074/Reduction.lean): generator-inversion reduction, first-order necessary conditions, fractional-linear sufficiency, and the cross-multiplied two-variable equation.
- [`Papers/arxiv_2410_16074/AffineRigidity.lean`](Papers/arxiv_2410_16074/AffineRigidity.lean): second-order generator regularity and affine rigidity of the proportionality factor.
- [`Papers/arxiv_2410_16074/MainResults.lean`](Papers/arxiv_2410_16074/MainResults.lean): main characterizations under first-order differentiability and an intended-domain non-vacuity benchmark.

## Theorem Correspondence

| Source Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2410_16074`) |
|:--- |:--- |
| Lemma 1 | `existsUnique_monotone_leftInv`, `genInv_mem`, `genInv_apply_self`, `continuousOn_genInv`, `liminf_nhdsNE_le_and_le_limsup_nhdsNE_genInv` |
| Theorem 2 | `bajraktarevicMean_mem`, `inf_le_bajraktarevicMean_and_le_sup` |
| Theorem 3 | `eq_bajraktarevicMean_iff_of_strictMonoOn`, `eq_bajraktarevicMean_iff_of_strictAntiOn` |
| Corollary 4 | `existsUnique_mem_sum_mul_sub_eq_zero`, `eq_bajraktarevicMean_iff_sum_eq_zero` |
| Theorem 5 | `hasPartialDerivAt_bajraktarevicMean_diagVec`, `diagOf_partialDeriv_bajraktarevicMean` |
| Theorem 6 | `globallyEqualOn_of_isCanonicalRelOn` |
| Lemma 7 | `continuousOn_weight_iff_of_locallyEqualOn`, `differentiableOn_weight_iff_of_locallyEqualOn`, `contDiffOn_one_weight_iff_of_locallyEqualOn` |
| Theorem 8 | `isCanonicalRelOn_of_subinterval` |
| Theorem 9 | `locallyEqualOn_descendant`, `globallyEqualOn_descendant` |
| Corollary 10 | `locallyEqualOn_pair_of_lt`, `globallyEqualOn_pair_of_lt` |
| Theorem 11 | `locallyEqualOn_iff_reduced`, `globallyEqualOn_iff_reduced` |
| Theorem 12 | `weight_div_weightSum_eq_of_locallyEqualOn` |
| Corollary 13 | `exists_pos_ratio_and_locallyEqualOn_eq3` |
| Theorem 14 | `globallyEqualOn_eq3_of_affine_div`, `globallyEqualOn_eq3_of_moebius` |
| Proposition 15 | `contDiffOn_one_and_pairCross_of_locallyEqualOn_eq3` |
| Proposition 16 | `const_deriv_mul_sq_and_contDiffOn_two_of_pairCross` |
| Proposition 17 | `exists_affine_of_intDiff`, `aull_quasi_mean_value` |
| Theorem 18 | `equality_iff_isCanonicalRelOn_of_two_distinct_weights` |
| Theorem 19 | `equality_iff_isCanonicalRelOn_of_three_smooth_weights` |
