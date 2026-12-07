# Nearly Orthogonal Sets over Finite Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dror Chawin and Ishay Haviv**, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v2`).

## Source & Attribution

- **Title**: Nearly Orthogonal Sets over Finite Fields
- **Author(s)**: Dror Chawin, Ishay Haviv
- **Copyright**: Copyright © 2024 Dror Chawin, Ishay Haviv (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2402.08274 (`arXiv:2402.08274v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as described in Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2402_08274.lean` and `Papers/arxiv_2402_08274/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a field $\mathbb{F}$ and integers $d$ and $k$, a subset $\mathcal{G} \subseteq \mathbb{F}^d$ is called **$k$-nearly orthogonal** if all of its members are non-self-orthogonal ($\langle x, x \rangle \neq 0$ under the standard dot product $\langle x, y \rangle = \sum_{i=1}^d x_i y_i$) and every subset of $k + 1$ distinct vectors in $\mathcal{G}$ contains an orthogonal pair. Denote by $\alpha(d, k, \mathbb{F})$ the maximum cardinality of a $k$-nearly orthogonal subset of $\mathbb{F}^d$.

Every definition, claim, lemma, theorem, and remark in `arXiv:2402.08274v2` (Sections 1 through 4 and Appendix A) is formalized in `Papers.arxiv_2402_08274` on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms, with no imported megatheorems or unproven conjecture hypotheses.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source Section (`arXiv:2402.08274v2`) | Lean 4 Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 1 (Introduction: definitions, $k=1$, Ramsey bound Eq. (1), real bound Eq. (2)) | `Papers.arxiv_2402_08274.Preliminaries` | `IsNearlyOrthogonalSet`, `IsNearlyOrthogonalSet.finite`, `IsBipartiteNearlyOrthogonalSet`, `nearlyOrthogonalMaxCard`, `nearlyOrthogonalMaxCard_one`, `nearlyOrthogonalMaxCard_lt_cliqueRamsey`, `nearlyOrthogonalMaxCard_lt_choose`, `mul_le_nearlyOrthogonalMaxCard_real` |
| Section 2 (Preliminaries: tensor products Eq. (4) and Claim 2.1) | `Papers.arxiv_2402_08274.TensorProducts` | `vecTensor`, `piVecTensor`, `vecTensorPow`, `dotProduct_piVecTensor`, `IsFirstNonzeroOne`, `card_finsetVecTensor_eq_prod`, `card_finsetVecTensorPow_eq_pow` |
| Section 3 (Binary field: binary subspace covering Lemma 3.1) | `Papers.arxiv_2402_08274.BinarySubspaces` | `appendOneVec`, `IsTotallyIsotropicSubmodule`, `finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two`, `exists_subspace_collection_zmod_two`, `exists_subspace_collection_zmod_two_rpow` |
| Section 3 (Binary field: binary tensor boxes Eqs. (5)–(8) and Theorem 1.1) | `Papers.arxiv_2402_08274.BinaryField` | `nonSelfOrthogonalFinsetZModTwo`, `boxCollection`, `exists_box_collection_zmod_two`, `exists_const_nearlyOrthogonalMaxCard_zmod_two_ge`, `exists_const_nearlyOrthogonalMaxCard_char_two_ge` |
| Section 4.1 (Pseudo-random graphs) and Appendix A (Theorem 4.2, looped Expander Mixing Lemma) | `PaperLib.Combinatorics.LoopedGraph.ExpanderMixing` | `LoopedGraph.IsNdlGraph`, `LoopedGraph.IsNdlGraph.dotProduct_adjMatrix_mulVec_self_le`, `LoopedGraph.IsNdlGraph.sum_sq_neighborFinsetIn_sub_le`, `LoopedGraph.IsNdlGraph.abs_edgeCountBetween_sub_le` |
| Section 4.1 (Pseudo-random graphs: Theorem 4.2 recall, Vinh's Theorem 4.3, and Theorem 4.4) | `Papers.arxiv_2402_08274.SpectralGraphs` | `looped_expander_mixing_lemma`, `NonzeroVec`, `orthogonalityLoopedGraph`, `isNdlGraph_orthogonalityLoopedGraph`, `card_mul_card_le_of_forall_dotProduct_ne_zero` |
| Section 4.2 (Key Lemma: tensor-lifting map Eq. (9) in the proof of Lemma 4.5, Lemma 4.5, and Remark 4.6 two-squares variant) | `Papers.arxiv_2402_08274.KeyLemma` | `tensorLiftMap`, `dotProduct_tensorLiftMap`, `exists_pair_collection_zmod`, `tensorLiftTwoSqMap`, `exists_pair_collection_zmod_two_sq`, `two_sq_collection_bound_lt` |
| Section 4.2 (Theorem 4.7: $2^{\Theta(p^{t/2})}$ counting estimate) | `Papers.arxiv_2402_08274.Counting` | `exists_isotropic_finset_zmod`, `pairwiseNonOrthogonalFamilyCard`, `pairwiseNonOrthogonalFamilyCard_zero`, `two_rpow_le_pairwiseNonOrthogonalFamilyCard`, `pairwiseNonOrthogonalFamilyCard_le_of_keyLemma`, `exists_consts_pairwiseNonOrthogonalFamilyCard_bounds` |
| Section 4.3 (Normalized set $V$ Eq. (10), tensor power $Q = V^{\otimes m}$ Eq. (11), and box-pair coverings Eqs. (12)–(14)) | `Papers.arxiv_2402_08274.GeneralFieldBoxes` | `firstOneFinset`, `nonSelfOrthogonalFirstOneFinset`, `pow_le_card_nonSelfOrthogonalFirstOneFinset`, `tensorPowerNonSelfOrthogonalFinset`, `pow_le_card_tensorPowerNonSelfOrthogonalFinset`, `tensorBoxPairCollection`, `card_mul_card_le_of_mem_tensorBoxPairCollection` |
| Section 4.3 (Union bound Eq. (15), Theorem 4.1, and Theorem 1.2) | `Papers.arxiv_2402_08274.GeneralFields` | `exists_tensor_box_pair_collection_zmod`, `exists_bipartiteNearlyOrthogonalFinset_of_prob_lt`, `exists_bipartiteNearlyOrthogonalFinset_charP_of_prob_lt`, `exists_bipartiteNearlyOrthogonalFinset_card_ge`, `exists_const_nearlyOrthogonalMaxCard_char_p_ge` |
| Section 4.4 (Erdős 1967 clique cover vs. independence number bound for Remark 4.10) | `Papers.arxiv_2402_08274.ErdosCliqueCover` | `one_le_indepNum_of_nonempty`, `exists_const_cliqueCoverNumber_div_indepNum_le` |
| Section 4.4 (Orthogonal representations: Theorem 4.8, Theorem 4.9, and Remark 4.10) | `Papers.arxiv_2402_08274.OrthogonalRepresentations` | `IsOrthogonalRep`, `orthoDim`, `exists_bicliqueFree_orthoDim_le`, `exists_cliqueCoverNumber_div_orthoDim_ge`, `indepNum_le_orthoDim`, `exists_const_cliqueCoverNumber_div_orthoDim_le`, `exists_consts_char_two_cliqueCoverNumber_div_orthoDim_tight` |
