# Flip Colouring of Graphs II (`arXiv:2401.02315v3`)

## Source & Attribution

- **Title**: *Flip colouring of graphs II*
- **Author(s)**: Xandru Mifsud
- **Copyright**: Copyright © 2025 Xandru Mifsud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02315 (`arXiv:2401.02315v3`, source date `2025-11-04`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, and Section 5 problem formulations of `flip_graphs_2.tex` (with its `\input`ted sections `section1.tex`–`section5.tex`) under `namespace Papers.arxiv_2401_02315`.

- **Section 5 open problems**: The two `\begin{problem*}` entries in Section 5 are stated as exact mathematical predicates/invariants (`IsPolyBoundedFlipPrefix`, `PolyBoundedFlipOrderPrefixProblem`, and `maxSumFreeInvClosedCard`), accompanied by formal proofs of the paper's negative polynomial-bounding corollaries, the two-colour positive polynomial bound, and general upper/lower bounds on `maxSumFreeInvClosedCard`.
- **Figures & minor indexing conventions**: Empirical comparison plots (`figures/comparison_1.pdf`, `figures/comparison_2.pdf`) and illustrative diagrams are outside the scope of theorem statements; every mathematical definition/proof step illustrated by diagrams is formalized rigorously. Standard positive-integer index conventions in the source (`1 ≤ j < q` in `gapsProp`, `1 ≤ q` in `qKLowerBound`, and both sharp `max 1 (k ⌈/⌉ 4 - 1)` and literal `min 1 (k ⌈/⌉ 4 - 1)` in `qKBound` / `qKBound_literal`) are made explicit in the Lean theorem statements (`QBounds.lean`).

## Module Overview

| Module | Sections | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2401_02315/Defs.lean`](Papers/arxiv_2401_02315/Defs.lean) | Sec. 1 | Color degrees, induced/neighborhood edge counts, `IsFlipColoring`, `IsFlipGraph`, `IsFlipSeq`, `minFlipOrder`, `maxUnboundedFlipPrefix`, Cayley neighborhoods, `SetLt` |
| [`Papers/arxiv_2401_02315/TwoAndThreeColourBounds.lean`](Papers/arxiv_2401_02315/TwoAndThreeColourBounds.lean) | Sec. 1 | 2-flip classification (`isTwoFlipSeq_iff`), `minFlipOrder_twoFlip_le_oldBound`, 3-flip bound `threeFlipSeq_last_lt_two_mul_sq` |
| [`Papers/arxiv_2401_02315/GraphProducts.lean`](Papers/arxiv_2401_02315/GraphProducts.lean) | Sec. 2.1 | Edge-colored strong product `strongProdLabeling` and Cartesian products `boxProdLabeling`, `piBoxProdLabeling` |
| [`Papers/arxiv_2401_02315/PackingAndCayleyUnion.lean`](Papers/arxiv_2401_02315/PackingAndCayleyUnion.lean) | Sec. 2.2 | `GraphPacking`, `GraphsPack`, monochromatic labelings, `cayleyUnionLabeling` counting formulas |
| [`Papers/arxiv_2401_02315/CayleySumset.lean`](Papers/arxiv_2401_02315/CayleySumset.lean) | Sec. 3 | `natInterval`, modular sumset disjointness, even-modulus extensions, `ZMod 2 × ZMod n` lifts |
| [`Papers/arxiv_2401_02315/NewFlipOrderBound.lean`](Papers/arxiv_2401_02315/NewFlipOrderBound.lean) | Sec. 3 | `sumsetLemma`, open-neighborhood edge lower bound, `minFlipOrder_twoFlip_le_newBound` |
| [`Papers/arxiv_2401_02315/QUpperBound.lean`](Papers/arxiv_2401_02315/QUpperBound.lean) | Sec. 4.1 | Colour-merging bounds and `qKUpperBound` (`maxUnboundedFlipPrefix_lt_upperBound`) |
| [`Papers/arxiv_2401_02315/TriangularDecomposition.lean`](Papers/arxiv_2401_02315/TriangularDecomposition.lean) | Sec. 4.2 | `greedyTriangular`, `(sum - 1) ^ 2 ≤ 9 * u`, `greedyTriangular_sum_lt_of_bound`, parameter existence |
| [`Papers/arxiv_2401_02315/FlippingIntervals.lean`](Papers/arxiv_2401_02315/FlippingIntervals.lean) | Sec. 4.2 | `cliqueChainGraph`, `prescribedDegNbhdGraph`, `flippingIntervalCorr`, `isFlipSeq_interval` |
| [`Papers/arxiv_2401_02315/GapProduct.lean`](Papers/arxiv_2401_02315/GapProduct.lean) | Sec. 4.2 | Hypercube-slice sum-free Cayley graph `K`, 1-factorized `K_{ρ,ρ}` `H`, `exists_kFlipSeq_of_gap_base` |
| [`Papers/arxiv_2401_02315/QBounds.lean`](Papers/arxiv_2401_02315/QBounds.lean) | Sec. 1, 4.2, 5 | `gapsProp`, `arbitraryGapsThm_h_1`, `qKLowerBound`, `qKBound`, Section 5 problem definitions and bounds |

## Source-to-Lean Correspondence

- Theorem 1.1 (`RBClassification`, `sections/section1.tex`): `isTwoFlipSeq_iff`, `bounds_of_isTwoFlipSeq`, `exists_twoFlipGraph_of_bounds`
- Theorem 1.2 (`oldBound`, `sections/section1.tex`): `minFlipOrder_twoFlip_le_oldBound`
- Theorem 1.3 (`3colour_bound`, `sections/section1.tex`): `threeFlipSeq_last_lt_two_mul_sq`
- Theorem 1.4 (`arbitraryGapsThm_h_1`, `sections/section1.tex`): `arbitraryGapsThm_h_1`, `isUnboundedFlipPrefix_one`
- Lemma 2.1 (`SPColourLemma`, `sections/section2.tex`): `strongProdLabeling`, `labelDegree_strongProdLabeling`, `closedNbhdColorCount_strongProdLabeling`
- Lemma 2.2 (`CPColourLemma`, `sections/section2.tex`): `boxProdLabeling`, `labelDegree_boxProdLabeling`, `closedNbhdColorCount_boxProdLabeling`
- Definition (Packing) & Proposition 2.3 (`cayley_union_counting`, `sections/section2.tex`): `GraphPacking`, `GraphsPack`, `addCayley_graphPacking`, `labelDegree_cayleyUnionLabeling_zero`, `labelDegree_cayleyUnionLabeling_one`, `closedNbhdColorCount_cayleyUnionLabeling_diff`, `closedNbhdColorCount_cayleyUnionLabeling_lt`
- Lemma 3.2 (`sumsetLemma`, `sections/section3.tex`): `sumsetLemma`
- Theorem 3.1 (`newBound`, `sections/section3.tex`): `exists_cayley_twoFlipGraph_of_newBound`, `minFlipOrder_twoFlip_le_newBound`
- Equation (1) (`qKBound`, `sections/section1.tex`, `sections/section4.tex`): `qKBound`, `qKBound_literal`, `qKBound_natCeil`
- Theorem 4.1 (`qKUpperBound`, `sections/section4.tex`): `qKUpperBound`, `maxUnboundedFlipPrefix_lt_upperBound`
- Theorem 4.2 (`flippingIntervalCorr`, `sections/section4.tex`): `flippingIntervalCorr`, `exists_flippingInterval_const_closedNbhd`, `isFlipSeq_interval`
- Lemma 4.3 (`GapsProp`, `sections/section4.tex`): `gapsProp`
- Theorem 4.4 (`qKLowerBound`, `sections/section4.tex`): `qKLowerBound`, `isUnboundedFlipPrefix_of_lt_quarter`
- Section 5 (`sections/section5.tex`): `not_poly_bounded_minFlipOrder_of_lt_quarter`, `IsPolyBoundedFlipPrefix`, `PolyBoundedFlipOrderPrefixProblem`, `isPolyBoundedFlipPrefix_two_one`, `maxSumFreeInvClosedCard`, `two_mul_maxSumFreeInvClosedCard_le_card`, `zmod_maxSumFreeInvClosedCard_ge`
