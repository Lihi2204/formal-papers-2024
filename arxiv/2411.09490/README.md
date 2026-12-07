# Formalization of arXiv:2411.09490 — *Proof of Frankl's conjecture on cross-intersecting families*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

`None.` (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Proof of Frankl's conjecture on cross-intersecting families*
- **Author(s)**: Yongjiang Wu, Lihua Feng, Yongtao Li
- **Copyright**: Copyright © 2025 Yongjiang Wu, Lihua Feng, Yongtao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09490 (`arXiv:2411.09490v2`); DOI: https://doi.org/10.1016/j.jcta.2025.106062; Journal of Combinatorial Theory, Series A 216 (2025), 106062
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source**: `main.tex` (`arXiv:2411.09490`)
- **Root module**: `Papers/arxiv_2411_09490.lean` (`Papers.arxiv_2411_09490`)
- **Reusable `PaperLib` modules**:
  - `PaperLib.Combinatorics.SetFamily.FranklCrossIntersecting`
  - `PaperLib.Combinatorics.SetFamily.FranklTokushige`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Highlights & Mathematical Structure

1. **Shifted Trace & Cross-Intersecting Sum Infrastructure (`PaperLib.Combinatorics.SetFamily.FranklCrossIntersecting`, `PaperLib.Combinatorics.SetFamily.FranklTokushige`)**:
   - Invariant-preserving simultaneous pair left-compression (`Finset.exists_pair_isLeftCompressed_of_invariant`), preservation of prefix-intersection lower bounds and initial-segment cliques under coordinate shifts and last-coordinate trace projections, initial-segment clique containment in left-compressed non-star uniform families (`Finset.powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily`), Frankl's 1987 unequal-uniformity cross-intersecting sum theorem (`Finset.card_add_card_le_choose_of_sized_crossIntersecting`), the 1992 Frankl–Tokushige nonempty unequal-uniformity cross-intersecting sum theorem (`Finset.card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting`) with singleton-family attainment (`Finset.extremal_singleton_sized_crossIntersecting`), and Frankl's 2016 $t$-intersecting cross-intersecting sum theorem (`Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting`).
2. **Restricted-Universe $t$-Intersecting Sum Theorem & Frankl's Conjecture (`Papers/arxiv_2411_09490/RestrictedUniverse.lean`)**:
   - Defines `Papers.arxiv_2411_09490.restrictedCrossFamily M k r` over arbitrary finite types `α` with Vandermonde complement-sum cardinality identities, last-coordinate trace splits, and an explicit bijection bridge `Papers.arxiv_2411_09490.exists_equiv_fin_map_eq_finInitialSegment` mapping any `M : Finset α` onto `finInitialSegment (Fintype.card α) #M`.
   - Proves the restricted-universe $t$-intersecting cross-intersecting sum theorem, the clique-forced prefix-intersection lower bounds, Frankl's 2016 clique conjecture on `Fin n`, on arbitrary `[Fintype α] [DecidableEq α]`, and in `[DecidableEq α]`-free `Set α` form, Frankl's nonempty $(t + 1)$-intersecting sum theorem (`\label{F16}`(ii)) via $s = 0$, exact extremal attainment by $(\mathcal{F}_0, \mathcal{G}_0)$, and `[Nontrivial]` sharpness counterexamples.
3. **Unequal-Uniformity Restricted-Universe & Intersecting-Clique Theorems (`Papers/arxiv_2411_09490/UnequalUniformity.lean`)**:
   - Proves the restricted-universe cross-intersecting bounds at $\ell = s + 1$ and for general $s + 1 \le \ell \le k$, the unequal-uniformity intersecting-clique theorem on `Fin n`, `[Fintype α] [DecidableEq α]`, and `[DecidableEq α]`-free `Set α` families, its $s = 0$ nonempty intersecting specialization without requiring $\mathcal{F}$ to be nonempty (`lines 185–186`), and the shifted non-star intersecting corollary on `Fin n` and general finite linearly ordered types `[LinearOrder α] [Fintype α]`, together with extremal attainments and `[Nontrivial]` star counterexamples.

## Source-to-Lean Correspondence

Paper-specific declarations live inside `namespace Papers.arxiv_2411_09490`.

| Paper Item (`arXiv:2411.09490`) | Primary Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Eq. (1) (`\label{f11}`, Hilton–Milner sum) | `PaperLib/.../HiltonMilner.lean` | `Finset.card_add_card_le_of_sized_crossIntersecting_fin`, `Finset.card_add_card_le_of_sized_crossIntersecting` |
| Eq. (2) (`\label{f12}`, Frankl–Tokushige 1992 sum & singleton attainment) | `PaperLib/.../FranklTokushige.lean` | `Finset.card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting_fin`, `Finset.card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting`, `Finset.card_add_card_le_choose_sub_add_one_of_sized_of_crossIntersecting_coe`, `Finset.extremal_singleton_sized_crossIntersecting`, `Finset.exists_frankl_tokushige_sum_attainment` |
| Theorem 1.1(i) (`\label{F16}`(i)) | `PaperLib/.../FranklCrossIntersecting.lean` | `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin`, `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting`, `Finset.card_add_card_le_choose_of_sized_isTIntersecting_of_crossIntersecting_coe` |
| Theorem 1.1(ii) (`\label{F16}`(ii)) | `RestrictedUniverse.lean` | `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ_fin` |
| Conjecture 2.1 & $(\mathcal{F}_0, \mathcal{G}_0)$ (`lines 165–167`) | `RestrictedUniverse.lean` | `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin`, `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset`, `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_coe`, `Papers.arxiv_2411_09490.extremal_powersetCard_restrictedCrossFamily` |
| Theorem 2.2 & $s = 0$ remark (`lines 185–186`) | `UnequalUniformity.lean` | `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset_fin`, `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset`, `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset_coe`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_intersecting_nonempty`, `Papers.arxiv_2411_09490.extremal_restrictedCrossFamily_powersetCard` |
| Corollary 2.3 | `FranklCrossIntersecting.lean`, `UnequalUniformity.lean` | `Finset.powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily`, `Finset.isStarFamily_of_sized_one_intersecting`, `Papers.arxiv_2411_09490.card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin`, `Papers.arxiv_2411_09490.card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily` |
| Lemma 3.1 | `PaperLib/.../Shifting.lean` | `Set.CrossIntersecting.coordShift`, `Set.IsTIntersecting.coordShift` |
| Lemma 3.2 | `PaperLib/.../FranklCrossIntersecting.lean` | `Finset.crossIntersecting_finTraceMemLast_of_isLeftCompressed`, `Finset.isTIntersecting_finTraceMemLast_of_isLeftCompressed`, `Finset.isTIntersecting_finTraceMemLast_of_sized_add` |
| Theorem 3.3 | `RestrictedUniverse.lean` | `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_of_isTIntersecting_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_of_isTIntersecting` |
| Claim 3.1 | `RestrictedUniverse.lean` | `Papers.arxiv_2411_09490.le_card_inter_of_isTIntersecting_succ_powersetCard_subset`, `Papers.arxiv_2411_09490.le_card_inter_of_crossIntersecting_powersetCard_subset`, `Papers.arxiv_2411_09490.le_card_inter_finInitialSegment_of_powersetCard_subset` |
| Lemma 4.1 | `PaperLib/.../FranklCrossIntersecting.lean` | `Finset.card_add_card_le_choose_of_sized_crossIntersecting_fin`, `Finset.card_add_card_le_choose_of_sized_crossIntersecting`, `Finset.card_add_card_le_choose_of_sized_of_crossIntersecting_coe` |
| Lemma 4.2 | `UnequalUniformity.lean` | `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_succ_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_succ_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_succ` |
| Theorem 4.3 | `UnequalUniformity.lean` | `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_unequal_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_unequal_fin`, `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_unequal` |
