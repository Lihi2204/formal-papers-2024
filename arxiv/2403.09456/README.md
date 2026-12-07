# Formalization of `arXiv:2403.09456`: Edge-Apexing in Hereditary Classes of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jagdeep Singh and Vaidy Sivaraman, *"Edge-apexing in hereditary classes of graphs"*, verifying every compiled definition, lemma, proposition, theorem, Algorithm 1, and all 32 minimal forbidden induced subgraphs for edge-apex cographs across orders 5–8 (`Figures 1–4`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Edge-apexing in hereditary classes of graphs*
- **Author(s)**: Jagdeep Singh, Vaidy Sivaraman
- **Copyright**: Copyright © 2025 Jagdeep Singh, Vaidy Sivaraman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09456 (`arXiv:2403.09456v1`); DOI: https://doi.org/10.1016/j.disc.2024.114234; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on Mathlib's `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Embedding`, `SimpleGraph.Iso`, and TauCeti's `TauCeti.Combinatorics.SimpleGraph.PathGraph` (`pathGraph`, `cycleGraph`, `IsCograph`, `IsCotree`, `IsInducedSubgraphFree`, `⊕g`, `join`, `⊴`), reusing `SimpleGraph.FinGraphIso` (`PaperLib.Combinatorics.GraphMinor.ObstructionSet`) with general hereditary-class edge-apex theory in `PaperLib.Combinatorics.HereditaryGraph.EdgeApex`.
- **Compiled source coverage**: Covers all mathematical content compiled in `main.tex` through `\end{document}` (Sections 1–3, Algorithm 1, and Figures `\ref{cograph_5}`–`\ref{cograph_8_3}`).

## Module Map

| Module | Role |
| :--- | :--- |
| `PaperLib/Combinatorics/HereditaryGraph/EdgeApex.lean` | Paper-independent theory of `SimpleGraph.EdgeApexClass`, `IsHereditaryGraphClass.edgeApexClass`, `HasFiniteForbiddenInducedSubgraphs`, general order/pair bounds, and `2K₂` sharpness |
| `Papers/arxiv_2403_09456.lean` | Root umbrella re-exporting the entire `Papers.arxiv_2403_09456` formalization |
| `Papers/arxiv_2403_09456/CographApex.lean` | Recursive $K_1$/complement/union generation (`IsKOneComplSumGenerated`), `CographClass`, `IsEdgeApexCograph`, bridge deletion, and edge-disjoint `P₄` exclusion |
| `Papers/arxiv_2403_09456/OrderBound.lean` | Automatic finiteness, connectedness dichotomy, multiple induced `P₄`s, and sharp bounds `5 ≤ |V(G)| ≤ 8` |
| `Papers/arxiv_2403_09456/SmallObstructions.lean` | Bitmask graph engine, Algorithm 1 (`findEdgeApexCographObstructions`), 29 explicit obstructions (`figFive1`–`figSeven9`), minimality, and pairwise non-isomorphism |
| `Papers/arxiv_2403_09456/ClassificationUtils.lean` | Vertex prefix normalization, one-vertex extension bridges, and kernel-decidable certificate checkers |
| `Papers/arxiv_2403_09456/SmallClassification.lean` | Order-5 (`seeds5`) and order-6 (`seeds6`) seed completeness (`n = 5, 6` classification) |
| `Papers/arxiv_2403_09456/SevenSeeds.lean` | Order-7 canonical seed catalog (`seeds7`, 220 masks extending `P₄`) and completeness proof |
| `Papers/arxiv_2403_09456/SevenClassification.lean` | Kernel-verified order-7 completeness (`isCatalog7Graph_of_isForbiddenInducedSubgraph`) |
| `Papers/arxiv_2403_09456/EightCheckers.lean` | Order-8 extension degree filter and disjoint-`P₄` certificate verifier |
| `Papers/arxiv_2403_09456/EightCertificates1.lean`–`EightCertificates7.lean` | Partitioned kernel-checked certificates ruling out 8-vertex minimal obstructions without two vertex-disjoint `P₄`s |
| `Papers/arxiv_2403_09456/EightVertex.lean` | Three 8-vertex obstructions (`figEightA`, `figEightB`, `figEightC`), `C₅ + e`, `K₃ ∘ K₂`, Sublemmas 1–5, and Proposition `\ref{8_vtx}` |
| `Papers/arxiv_2403_09456/Classification.lean` | Order-8 completeness assembly, full 32-graph catalog (`allCatalogGraphs`), pairwise non-isomorphism, Theorem `\ref{cograph_extension}`, and Algorithm 1 confirmation at `n = 8` |

## Source Correspondence

| Compiled source (`main.tex`) | Formalized Lean declarations |
| :--- | :--- |
| Section 1 (`cographs_characterisation`, lines 113–120) | `IsKOneComplSumGenerated`, `isKOneComplSumGenerated_compl`, `isKOneComplSumGenerated_iff_isCograph`, `isKOneComplSumGenerated_iff_isInducedSubgraphFree_pathGraph_four`, `complPathGraphFourEmbedding` |
| Theorem (`new1`, lines 123–126) | `SimpleGraph.hasFiniteForbiddenInducedSubgraphs_edgeApexClass` (`EdgeApex.lean`), `hasFiniteForbiddenInducedSubgraphs_edgeApexClass_cographClass` |
| Theorem (`cograph_extension`, lines 134–137) | `natCard_and_isCatalogGraph_of_isForbiddenInducedSubgraph`, `isForbiddenInducedSubgraph_edgeApexCograph_iff`, `isEdgeApexCograph_iff_forall_mem_allCatalogGraphs_isInducedSubgraphFree`, `isEdgeApexCograph_iff_forall_isCatalogGraph_isInducedSubgraphFree`, `ncard_forbiddenInducedIsoClasses_edgeApexCograph` (`= 32`) |
| Named small graphs (line 140) | `figFive1_iso_cycleGraph_five` ($C_5$), `figFive2_iso_c5PlusEdgeGraph` ($C_5 + e$), `figSix5_iso_k3CoronaK2Graph` ($K_3 \circ K_2$) |
| Lemma (`hereditary_apex`, lines 149–152) | `SimpleGraph.IsHereditaryGraphClass.edgeApexClass` (`EdgeApex.lean`), `isHereditaryGraphClass_edgeApexClass_cographClass` |
| Proposition (`unique_FIS`, lines 156–159) | `SimpleGraph.natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass`, `SimpleGraph.intCast_natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass` (`EdgeApex.lean`), `natCard_le_ten_of_isForbiddenInducedSubgraph_edgeApexClass_cographClass` |
| Proposition (`main_extension`, lines 177–180) | `SimpleGraph.natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair`, `SimpleGraph.natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq` (`EdgeApex.lean`), `natCard_le_eight_sub_add_two_mul_of_distinct_p4` |
| Lemma (`connected`, lines 202–213) | `disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl`, `disjoint_p4_and_natCard_eq_eight_of_not_preconnected_or_compl` |
| Lemma (`help`, lines 217–220) | `isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle` |
| Proposition (`10_vtx_cographs`, lines 222–231) | `exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph` |
| Order bounds `5 ≤ |V(G)| ≤ 8` (lines 237–248) | `five_le_natCard_of_isForbiddenInducedSubgraph_edgeApexCograph`, `natCard_le_eight_of_isForbiddenInducedSubgraph_edgeApexCograph`, `natCard_mem_Icc_five_eight_of_isForbiddenInducedSubgraph_edgeApexCograph` |
| Lemma (`lemmaA`, lines 253–256) | `eq_univ_of_edgeDisjoint_p4`, `not_exists_edgeDisjoint_p4_of_ne_univ` |
| Proposition (`8_vtx`) & Sublemmas (`sublemma1`–`sublemma5`, lines 263–323) | `adj_all_of_adj_endpoint`, `adj_mid_of_adj_all`, `exists_deg_one_endpoint_of_no_corner_adj`, `other_endpoint_leaf_of_leaf`, `adj_mid_of_adj_mid_in_q`, `iso_figEight_of_disjoint_p4` |
| Algorithm 1 (`pseudocode2`, lines 333–374) | `findEdgeApexCographObstructions`, `findEdgeApexCographObstructions_spec`, `findEdgeApexCographObstructions_catalog_eq` (`n = 5, 6, 7`), `findEdgeApexCographObstructions_eight_eq` (`n = 8`) |
| Figures (`cograph_5`–`cograph_8_3`, lines 380–548) | `figFive1`–`figFive2` (2), `figSix1`–`figSix18` (18), `figSeven1`–`figSeven9` (9), `figEightA`–`figEightC` (3), `allCatalogGraphs` (32), `allCatalogGraphs_pairwise_not_iso` |

## Verification

```bash
lake build PaperLib.Combinatorics.HereditaryGraph.EdgeApex
lake exe runLinter --no-build PaperLib.Combinatorics.HereditaryGraph.EdgeApex
lake exe module-system 'Papers.arxiv_2403_09456' PaperLib.Combinatorics.HereditaryGraph.EdgeApex
lake exe axioms --module 'Papers.arxiv_2403_09456'
lake exe axioms --module PaperLib.Combinatorics.HereditaryGraph.EdgeApex
```

## Formalization Notes

Paper: Jagdeep Singh and Vaidy Sivaraman, *"Edge-apexing in hereditary classes of graphs"*, `arXiv:2403.09456` (DOI `https://doi.org/10.1016/j.disc.2024.114234`, *Discrete Mathematics*, 2025).
