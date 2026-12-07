# Computing a 3-Role Assignment Is Polynomial-Time Solvable on Complementary Prisms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.06068v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_06068`.

## Source & Attribution

- **Title**: *Computing a 3-role assignment is polynomial-time solvable on complementary prisms*
- **Author(s)**: Diane Castonguay, Elisângela S. Dias, Fernanda N. Mesquita, Julliano R. Nascimento
- **Copyright**: Copyright © 2024 Diane Castonguay, Elisângela S. Dias, Fernanda N. Mesquita, Julliano R. Nascimento (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06068 (`arXiv:2402.06068v1`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, diagram-defined role graphs and witnesses (Figures 1–4), intermediate lemmas,
structural characterizations, and complexity results of `arXiv:2402.06068v1` are formalized under
standard Lean axioms without external megatheorems or unproved hypotheses:

- **Carriers**: Graphs and complements use Mathlib's `SimpleGraph V` and `Gᶜ`, disjoint unions use
  `G ⊕g H`, bipartiteness uses `SimpleGraph.IsBipartite` and `SimpleGraph.IsBipartiteWith`, leaves
  use `SimpleGraph.IsLeaf` and `SimpleGraph.leafSet`, odd cycles use `SimpleGraph.eoddGirth` and
  `SimpleGraph.oddGirth`, role graphs with self-loops use `LoopedGraph W`, and polynomial-time
  decision complexity uses `Computability.InP` over `SimpleGraph.FinGraph` and
  `SimpleGraph.encodeFinGraph`.
- **Standing cardinality convention**: A surjective 3-role assignment onto `Fin 3` on
  `complementaryPrism G` (`V ⊕ V`) requires at least 3 vertices in `V ⊕ V`, i.e., `2 ≤ Fintype.card V`.
  Both the `2 ≤ Fintype.card V` characterization (`hasKRoleAssignment_three_complementaryPrism_iff`)
  and the unrestricted finite-graph characterization
  (`hasKRoleAssignment_three_complementaryPrism_iff_all`, together with
  `not_hasKRoleAssignment_three_of_card_le_one`) are proved, and the decision language
  `threeRoleComplementaryPrismFinGraphLanguage` is defined over all `SimpleGraph.FinGraph`
  instances without cardinality restrictions.

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 & Figures 1–3 (Preliminaries, 3-role graphs, $C_5\overline{C_5}$, $K_2^3\overline{K_2^3}$) | `Papers/arxiv_2402_06068/Defs.lean` | `complementaryPrism`, `IsRoleAssignment`, `HasRoleAssignment`, `HasKRoleAssignment`, `roleGraph3₁` .. `roleGraph3₁₀`, `connected_roleGraph_fin_three_iso`, `hasRoleAssignment_c5_roleGraph3₂`, `hasRoleAssignment_k2_three_roleGraph3₇` |
| Section 3 (Complementary prisms without a 3-role assignment, Lemmas 3.1–3.4) | `Papers/arxiv_2402_06068/NoAssignment.lean` | `not_hasKRoleAssignment_three_complete`, `not_hasKRoleAssignment_three_of_isolated_completeBipartite`, `not_hasKRoleAssignment_three_copiesK2`, `not_hasKRoleAssignment_three_of_stars_ge_two` |
| Section 4 & Figure 4 (General constructions, Lemmas 4.1–4.6) | `Papers/arxiv_2402_06068/GeneralConstructions.lean` | `hasRoleAssignment_clique_union_star`, `hasRoleAssignment_of_maximal_clique`, `hasRoleAssignment_of_leaf_independent_neighborhood`, `hasRoleAssignment_of_nested_independent_neighborhood`, `nestedNeighborhoodWitnessGraph` (7-vertex Figure 4 witness), `hasRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄`, `hasRoleAssignment_of_triangleFree_cover_six`, `hasRoleAssignment_of_triangleFree_six` |
| Section 5 (Complementary prisms of bipartite graphs, Lemmas/Theorems 5.1–5.6) | `Papers/arxiv_2402_06068/Bipartite.lean` | `hasRoleAssignment_connected_bipartite_side_two`, `hasKRoleAssignment_three_of_bipartite_not_completeBipartite`, `hasKRoleAssignment_three_bipartite_with_isolated_iff`, `hasKRoleAssignment_three_of_component_completeBipartite_ge_two`, `hasRoleAssignment_starGraph`, `hasKRoleAssignment_three_bipartite_iff` |
| Section 6 (Non-bipartite graphs: triangle-free and leaf cases, Theorem 6.1, Lemmas 6.2–6.7, Theorem 6.8) | `Papers/arxiv_2402_06068/NonBipartiteLeaf.lean` | `hasKRoleAssignment_three_of_not_isBipartite_cliqueFree`, `hasRoleAssignment_of_triangle_no_leaf_neighbors`, `hasRoleAssignment_of_triangle_two_leaf_neighbors`, `hasRoleAssignment_of_isolated_and_triangle`, `hasRoleAssignment_of_unique_leaf_triangle_case1`, `hasRoleAssignment_of_unique_leaf_triangle_case2`, `hasRoleAssignment_of_leaf_degree_two_support`, `hasKRoleAssignment_three_of_not_isBipartite_with_leaf` |
| Section 6 (Non-bipartite leafless case and general non-bipartite theorem, Lemma 6.9, Theorem 6.10) | `Papers/arxiv_2402_06068/NonBipartite.lean` | `hasRoleAssignment_of_leafless_triangle_domination`, `hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite` |
| Section 7 (Polynomial-time decision algorithm on `SimpleGraph.FinGraph`) | `Papers/arxiv_2402_06068/Complexity.lean` | `isForbiddenPrismGraph`, `isForbiddenPrismGraphBool`, `computableInPolyTime_isForbiddenPrismGraphBool`, `computableInPolyTime_complFinGraph`, `inP_forbiddenPrismFinGraphLanguage`, `inP_threeRolePrismClassFinGraphLanguage` |
| Section 7 (Full characterization and `InP` theorem, Theorems 7.1–7.2) | `Papers/arxiv_2402_06068/Characterization.lean` | `IsForbiddenPrismStructure`, `hasKRoleAssignment_three_complementaryPrism_iff`, `hasKRoleAssignment_three_complementaryPrism_iff_all`, `disconnected_isBipartite_of_not_hasKRoleAssignment_three`, `isForbiddenPrismStructure_iff_isForbiddenPrismGraph`, `threeRoleComplementaryPrismFinGraphLanguage`, `inP_threeRoleComplementaryPrismFinGraphLanguage` |
