# A Complete Classification of Perfect Unitary Cayley Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ján Mináč, Tung T. Nguyen, and Nguyễn Duy Tân, *"A complete classification of perfect unitary Cayley graphs"* (`arXiv:2409.01922`, `math.CO`).

## Source & Attribution

- **Title**: *A complete classification of perfect unitary Cayley graphs*
- **Author(s)**: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân
- **Copyright**: Copyright © 2024 Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01922 (`arXiv:2409.01922v1`, submitted 2024-09-03); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a finite unital associative ring `R`, the **unitary Cayley graph** `G_R` (`unitaryCayleyGraph R`) has vertex set `R` and edges joining distinct elements `a ≠ b` whose difference `a - b` is a two-sided unit in `R`. This formalization proves the complete classification of finite rings `R` whose unitary Cayley graph `G_R` is Berge-perfect (every finite induced subgraph has chromatic number equal to its clique number), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without assuming the Strong Perfect Graph Theorem.

Specifically, if `R ⧸ Ring.jacobson R ≃+* ∏_{i=1}^s R_i × ∏_{j=1}^r M_{d_j}(F_j)` is a sorted Artin–Wedderburn decomposition of the semisimplification of `R` into finite fields `R_i` (`2 ≤ |R_1| ≤ ... ≤ |R_s|`) and matrix rings `M_{d_j}(F_j)` (`d_j ≥ 2` over finite fields `F_j`), then `G_R` is perfect if and only if:

1. `|R_1| = 2` (in which case `G_R` is bipartite),
2. `s ≤ 2` and `r = 0` (`R ⧸ Ring.jacobson R` is trivial, a single finite field, or a product of two finite fields), or
3. `R ⧸ Ring.jacobson R ≃+* M_2(𝔽_2)` (`s = 0`, `r = 1`, `d_1 = 2`, and `|F_1| = 2`), in which case `G_{M_2(𝔽_2)} ≃g K_4 □ K_4`.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (Introduction) | `Papers.arxiv_2409_01922.Defs` | `unitaryCayleyGraph`, `unitaryCayleyGraphRingEquivIso`, `unitaryCayleyGraphProdIso`, `unitaryCayleyGraphPiIso`, `SemisimpleWedderburnData`, `SemisimpleWedderburnData.IsPerfectClassification` |
| Section 2 (Reduction to the semisimple case) | `Papers.arxiv_2409_01922.Reduction` | `isUnit_tfae_of_finite` (Proposition 2.1), `isUnit_iff_isUnit_quotient_jacobson`, `unitaryCayleyGraph_iso_quotient_jacobson_lexProd` (Section 2 wreath-product display), `isPerfect_unitaryCayleyGraph_iff_quotient_jacobson` (Proposition 2.4), `nonempty_semisimpleWedderburnData` |
| Section 3 (Matrix rings over finite fields) | `Papers.arxiv_2409_01922.MatrixRing` | `unitaryCayleyGraphDiagonalEmbedding` & `eq_two_or_card_eq_two_of_isPerfect_unitaryCayleyGraph_matrix` (Proposition 3.2), `isBipartite_mulCayley_iff_exists_index_two_of_symmetric` (Lemma 3.3), `exists_isUnit_add_eq_matrix` (Lemma 3.4), `not_isBipartite_unitaryCayleyGraph_matrix` (Proposition 3.5), `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_ne_two` (Proposition 3.6), `hasInducedCycle_five_unitaryCayleyGraph_matrix_two_of_ringChar_eq_two` (Proposition 3.7), `hasInducedCycle_five_unitaryCayleyGraph_matrix_of_three_le` (Proposition 3.8), `unitaryCayleyGraph_matrix_two_zmod_two_iso_boxProd`, `isPerfect_unitaryCayleyGraph_matrix_two_zmod_two`, `isPerfect_unitaryCayleyGraph_matrix_iff` (Theorem 3.9) |
| Section 4 (The general case) | `Papers.arxiv_2409_01922.Classification` | `not_isPerfect_unitaryCayleyGraph_prod_three_fields` (Lemma 4.1), `hasInducedCycle_piTensorProd_of_hom` (Lemma 4.2), `not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_field` (Lemma 4.3), `not_isPerfect_unitaryCayleyGraph_matrix_two_zmod_two_prod_self` (Lemma 4.4), `isPerfect_unitaryCayleyGraph_iff_of_semisimple_decomp` & `exists_semisimple_decomp_and_isPerfect_iff` (Theorem 4.5) |

## Formalization Notes

- **Edge-case refinement in Lemma 3.3**: In `Papers/arxiv_2409_01922/MatrixRing.lean`, `Papers.arxiv_2409_01922.isBipartite_mulCayley_iff_exists_index_two_of_symmetric` adds `[Nontrivial G]` and `(1 : G) ∉ S` (while not requiring `[Finite G]`, which the underlying `PaperLib` lemma does not need). This handles the degenerate trivial-group case `|G| = 1`, where `SimpleGraph.mulCayley S` on one vertex is connected and bipartite even though `G` has no index-`2` subgroup, and makes explicit the loopless convention `(1 : G) ∉ S`. Because `SimpleGraph.mulCayley S` symmetrizes `S` by definition, `_hsym : ∀ s ∈ S, s⁻¹ ∈ S` is retained in the signature to mirror the source statement. Downstream results in Section 3 (such as Proposition 3.5 over `M_d(F)` for `d ≥ 2`) apply directly to nontrivial rings and are unaffected.
- **Unconditional proofs under standard Lean axioms**: Where the source paper appeals to the Strong Perfect Graph Theorem in Sections 2 and 3, this formalization proves perfection directly via lexicographic product invariance (`SimpleGraph.isPerfect_lexProd_bot_iff` in Proposition 2.4) and the explicit graph isomorphism `unitaryCayleyGraph (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≃g K_4 □ K_4` (Theorem 3.9), so every result depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
