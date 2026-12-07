# A note on Erdős's mysterious remark (`arXiv:2412.05190v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zoltán Kovács, *"A note on Erdős's mysterious remark"*, `arXiv:2412.05190v2` (2024), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on Erdős's mysterious remark*
- **Author(s)**: Zoltán Kovács
- **Copyright**: Copyright © 2024 Zoltán Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05190 (`arXiv:2412.05190v2`); arXiv cs.CG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All mathematical definitions, polynomial systems, configurations, intermediate lemmas, and main theorems from Sections 1–5 of `Erdos91.tex` (including the configurations depicted in Figures `fig:33p`, `fig:dice5`, and `fig:6sets`) are formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2412_05190`, building on canonical `PaperLib` carriers (`Set.IsIsoscelesTriple`, `Set.IsIsoscelesSet`, `Set.IsDistanceSet`, `Set.AreSimilar`, `Polygon.regular`, and `EuclideanGeometry.IsRegularPolygonVertexSet`):

1. **Five-point planar isosceles classification** (`normalized_five_point_classification`): every $5$-point subset $S' \subset \mathbb{R}^2$ containing $(-1, 0)$ and $(1, 0)$ in which every triple of distinct points forms an isosceles triangle is either one of the five normalized dice-$5$ (centered square) configurations `diceFiveConfigs i` ($i \in \mathrm{Fin}\,5$) or a $5$-point subset of one of the six normalized regular-pentagon-with-center configurations `pentagonCenterConfigs j` ($j \in \mathrm{Fin}\,6$).
2. **Six-point planar isosceles existence and uniqueness — Erdős Problem E735** (`exists_six_point_isosceles_set`, `six_point_isosceles_areSimilar_regularPentagonWithCenter`): there exists a $6$-point planar isosceles set (`regularPentagonWithCenterSet`), and every $6$-point subset $S \subset \mathbb{R}^2$ in which every triple of distinct points forms an isosceles triangle is similar (`Set.AreSimilar`) to the regular pentagon together with its center (`regularPentagonWithCenterSet`).
3. **Seven-point planar isosceles impossibility — Erdős Problem E735** (`no_seven_point_isosceles_set`): no $7$-point subset of $\mathbb{R}^2$ has the property that every triple of distinct points forms an isosceles triangle.
4. **Erdős's remark on Problem #91 — uniqueness of the regular pentagon** (`not_exists_five_point_sqDistances_ncard_le_one`, `regularPentagonSet_min_sqDistances`, `five_point_two_distance_areSimilar_regularPentagon`, `five_point_min_distances_areSimilar_regularPentagon`): no $5$-point subset of $\mathbb{R}^2$ determines fewer than $2$ distinct pairwise distances, `regularPentagonSet` achieves the minimum of $2$ distinct pairwise distances, and every $5$-point subset of $\mathbb{R}^2$ determining $2$ (or the minimum possible number of) distinct pairwise distances (`Set.IsDistanceSet 2`) is similar (`Set.AreSimilar`) to the regular pentagon (`regularPentagonSet`).

## Section-to-Module Mapping

| Source Location (`Erdos91.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Root re-export | `Papers/arxiv_2412_05190.lean` | Re-exports all submodules below |
| Shared isosceles-set foundation | `PaperLib/Geometry/Euclidean/DistanceSet/Isosceles.lean` | `Set.IsIsoscelesTriple`, `Set.IsIsoscelesSet`, `Set.IsIsoscelesSet.of_areSimilar`, `Set.IsIsoscelesSet.of_sqDistances_ncard_le_two`, `Set.IsIsoscelesSet.of_isDistanceSet_two` |
| Section 1 (`lines 12--31`) & normalization (`line 35`) | `Papers/arxiv_2412_05190/Defs.lean` | `pt`, `tripleIsoscelesPoly`, `IsIsoscelesTriple`, `IsIsoscelesSet`, `IsIsoscelesSet.of_areSimilar`, `exists_similar_normalized_pair`, `diceFiveSet`, `regularPentagonVertex`, `regularPentagonSet`, `isRegularPolygonVertexSet_regularPentagonSet`, `regularPentagonSet_ncard`, `regularPentagonWithCenterSet` |
| Sections 2–3 (`lines 32--145`) & Section 4 (`lines 184--250`) | `Papers/arxiv_2412_05190/EliminationIdeal.lean` | `triplePolyCoords`, `tripleMvPoly`, `fivePtGenerators`, `isIsoscelesSet_fivePt_iff_exists_zero`, `elimPoly1`–`elimPoly4`, `thirtyThreePoints`, `thirtyThreePoints_ncard`, `mem_thirtyThreePoints_iff_elimPoly`, `diceFiveExtGenerators`, `diceFiveExtSystem_no_real_zero` |
| Section 3.1 (`lines 146--177`, Figures `fig:33p`, `fig:dice5`, `fig:6sets`) | `Papers/arxiv_2412_05190/Configurations.lean` | `diceFiveConfigs`, `diceFiveConfigs_ncard`, `areSimilar_diceFiveConfigs`, `isIsoscelesSet_diceFiveSet`, `pentagonCenterConfigs`, `pentagonCenterConfigs_ncard`, `regularPentagonWithCenterSet_ncard`, `areSimilar_pentagonCenterConfigs`, `isIsoscelesSet_regularPentagonWithCenterSet` |
| Section 3 (`lines 60--177`) | `Papers/arxiv_2412_05190/LocusAnalysis.lean` | `onBisectorLocus`, `onLeftStrict`, `onRightStrict`, `locus_of_isosceles_base`, `triple_on_bisector`, `triple_on_leftCircle`, `leftCircle_bisector_prop`, `leftCircle_rightCircle_prop` |
| Section 3 (`line 177`) | `Papers/arxiv_2412_05190/FivePointClassification.lean` | `normalized_five_point_classification` |
| Section 3 & Subsection 3.1 (`lines 107--177`, Figures `fig:33p`, `fig:dice5`, `fig:6sets`) | `Papers/arxiv_2412_05190/VarietyBridge.lean` | `diceFivePoints`, `pentagonConfigPoints`, `diceFivePoints_ncard`, `pentagonConfigPoints_ncard`, `disjoint_diceFivePoints_pentagonConfigPoints`, `thirtyThreePoints_eq_diceFivePoints_union_pentagonConfigPoints`, `elimPoly_of_mem_fivePtIsosceles`, `mem_thirtyThreePoints_of_fivePtGenerators_zero`, `elimPoly_of_fivePtGenerators_zero`, `mem_thirtyThreePoints_iff_exists_fivePtGenerators_zero` |
| Section 4 (`lines 179--255`) | `Papers/arxiv_2412_05190/SixSevenPoints.lean` | `not_exists_diceFive_extension_coords`, `not_exists_six_point_superset_diceFiveSet`, `not_exists_six_point_superset_diceFiveConfigs`, `normalized_six_point_classification`, `exists_six_point_isosceles_set`, `six_point_isosceles_areSimilar_regularPentagonWithCenter`, `no_seven_point_isosceles_set` |
| Section 5 (`lines 256--273`) | `Papers/arxiv_2412_05190/MysteriousRemark.lean` | `IsIsoscelesSet.of_sqDistances_ncard_le_two`, `IsIsoscelesSet.of_isDistanceSet_two`, `diceFiveSet_sqDistances`, `isDistanceSet_diceFiveSet`, `regularPentagonSet_sqDistances`, `isDistanceSet_regularPentagonSet`, `isDistanceSet_regularPentagonWithCenterSet_sdiff_vertex`, `not_exists_five_point_sqDistances_ncard_le_one`, `regularPentagonSet_min_sqDistances`, `five_point_two_distance_areSimilar_regularPentagon`, `five_point_min_distances_areSimilar_regularPentagon` |

## Formalization Notes

None.
