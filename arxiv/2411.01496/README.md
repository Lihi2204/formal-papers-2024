# The Width of Hamming Balls (`arXiv:2411.01496`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kada Kálmán Williams, *"The Width of Hamming Balls"* (`arXiv:2411.01496`, 2024).

## Source & Attribution

- **Title**: *The Width of Hamming Balls*
- **Author(s)**: Kada Williams (Kada Kálmán Williams)
- **Copyright**: Copyright © 2024 Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01496 (`arXiv:2411.01496v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, theorems, propositions, observations, and remarks across Sections 1–3 of the source preprint (`arXiv:2411.01496`), including concrete non-vacuity and sharpness witnesses.

## Source-to-Module Mapping

| Source section | Mathematical content | Lean module & key declarations |
|---|---|---|
| Section 1 (Introduction) | Poset rank, layers, width $w(P)$, largest layer $\ell(P)$, $w(P) \ge \ell(P)$, Sperner's theorem, unit flows, LYM posets, YMBL theorem, Kleitman's two-layer LYM criterion | [`Papers/arxiv_2411_01496/PosetLYM.lean`](Papers/arxiv_2411_01496/PosetLYM.lean): `posetRank`, `rankLayer`, `posetWidth`, `maxLayerSize`, `maxLayerSize_le_posetWidth`, `sperner_finset`, `IsUnitFlow`, `IsLYMPoset`, `IsLYMPoset.isSpernerPoset`, `ymbl_finset_unitFlow`, `ymbl_finset_isLYMPoset`, `HasTwoLayerLYM`, `isUnitFlow_of_twoLayerLYM`, `isLYMPoset_of_twoLayerLYM` |
| Section 2 (Harper's theorem on product posets) | Log-concave posets, arithmetic-progression subposets, product poset $P \times Q$, rank & layer formulas, Harper's theorem with corrected block-interval proof | [`Papers/arxiv_2411_01496/HarperProduct.lean`](Papers/arxiv_2411_01496/HarperProduct.lean): `IsLogConcavePoset`, `ArithProgSubposet`, `IsLogConcavePoset.arithProgSubposet`, `posetRank_prod`, `layerSize_prod`, `harper_block_interval_ineq`, `harper_prod_isLYMPoset`, `IsLogConcavePoset.prod`, `harper_prod_isSpernerPoset` |
| Section 3 (Block decomposition $B_{i,j}$ & rank/layer formulas) | Split-coordinate block parameters $(i,j)$, downward-closed block subposets, exact rank formula, block cardinalities, layer-sum identities | [`Papers/arxiv_2411_01496/BlockDecomposition.lean`](Papers/arxiv_2411_01496/BlockDecomposition.lean): `leftCenter`, `leftPart`, `rightPart`, `remCount`, `addCount`, `IsDownwardClosedBlock`, `BlockSubposet`, `blockSubposet_posetRank`, `bBlock`, `card_bBlock`, `zBlock`, `bBlock_sub_layer_sum`, `bBlock_succ_layer_sum` |
| Section 3 (Capacity inequality & LYM for block subposets) | Block-interval normalized matching inequality, Kleitman two-layer coupling lift, general LYM & Sperner theorems for downward-closed block subposets | [`Papers/arxiv_2411_01496/BlockSubposet.lean`](Papers/arxiv_2411_01496/BlockSubposet.lean): `blockSubposet_interval_ineq`, `blockSubposet_isLYMPoset`, `blockSubposet_isSpernerPoset` |
| Section 3 (Hamming balls & convex hulls) | Hypercube graph bridged to `SimpleGraph.hypercubeGraph`, Hamming ball posets $B_\rho[p,q]$ and `HammingBallSubposet`, Williams's Hamming ball LYM/Sperner theorem, convex subposets (`Set.OrdConnected`), minimal convex hull $\bigcup_{i,j \le \rho} B_{i,j}$, and witnesses | [`Papers/arxiv_2411_01496/HammingBall.lean`](Papers/arxiv_2411_01496/HammingBall.lean): `finsetHypercubeGraph`, `finsetHypercubeGraphIso`, `dist_finsetHypercubeGraph`, `HammingBallSubposet`, `HammingBallPoset`, `hammingBallSubposetOrderIso`, `hammingBallPoset_isLYMPoset`, `hammingBallSubposet_isLYMPoset`, `posetWidth_hammingBallSubposet`, `IsConvexSubposet`, `isConvexSubposet_iff_ordConnected`, `convexHullHammingBallSet_subset_of_isConvexSubposet`, `convexHullHammingBallPoset_isLYMPoset` |
| Umbrella export | Re-exports all paper modules | [`Papers/arxiv_2411_01496.lean`](Papers/arxiv_2411_01496/) |
