# Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint (`arXiv:2406.04612v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, propositions, complexity bounds, ablation formulations, and worked examples of **Yong-Min Shin, Siqing Li, Xin Cao, and Won-Yong Shin**, *"Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint"* (`arXiv:2406.04612v2`).

## Formalization Notes

- **Title**: *Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint*
- **Authors**: Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong Shin
- **Source Version**: `arXiv:2406.04612v2`

None.

## Source & Attribution

- **Title**: *Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint*
- **Author(s)**: Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong Shin
- **Copyright**: Copyright © 2024 Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04612 (`arXiv:2406.04612v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Graphs, computation trees, directed walks, and attention matrices are formalized directly on upstream `SimpleGraph V`, `Digraph V`, `Digraph.IsStrictRootedInTree`, `Digraph.finsetWalkLength`, `Digraph.arcCount`, `TauCeti.ArrowWalk`, `Matrix V V R`, and `Matrix.entryZeroNorm`.
- **Empirical boundary**: Section 3's trained neural-network dataset benchmark tables (Cora, Citeseer, Pubmed, OGB-Arxiv, Cornell, Texas, Wisconsin, BA-Shapes, and Infection AUROC/correlation tables and case-study plots) report empirical experiments rather than mathematical theorems; the mathematical definitions and structural properties introduced in Section 3 (`AvgAtt`, `GAtt_sim`, `GAtt_avg`, and Table 4's design-principle comparison for `(P1)` and `(P2)`) are formalized in `ComplexityAndAblation.lean` and instantiated on Figure 2 in `InfectionExample.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_04612.lean` | Root umbrella re-exporting all modules of `Papers.arxiv_2406_04612`. |
| `Papers/arxiv_2406_04612/ComputationTree.lean` | Self-looped GAT message-passing digraph (`gatDigraph`), Observation `(O3)` (`gatDigraph_adj_self`, `isSymmetric_gatDigraph`), Definition 2.1 height-$L$ computation tree (`CompTreeNode`, `computationTree`, `isStrictRootedInTree_computationTree`, `inTreeDepth_computationTree`, `depth_eq_succ_of_computationTree_adj`, `computationTree_childrenEquiv`), Observation `(O2)` hop-distance lower bounds (`not_exists_gatCompTreeNode_depth_lt_edist`, `not_exists_gatCompTreeNode_depth_lt_dist`), and walk lifting (`walkEdges`, `CompTreeNode.ofGraphWalk`). |
| `Papers/arxiv_2406_04612/Flows.lean` | Definition 2.2 computation-tree flows $\Lambda_v^m(e_{i,j})$ and $\Lambda_v(e_{i,j})$ (`treeWalkEdges`, `CompTreeNode.walkToRoot`, `flowsOfLength`, `flows`), endpoint theorems (`first_edge_of_mem_flowsOfLength`, `last_edge_of_mem_flowsOfLength`, `first_edge_of_mem_flows`, `last_edge_of_mem_flows`), disjointness across lengths, and Flow--Walk bijection (`flowsOfLength_eq_map_finsetWalkLength`). |
| `Papers/arxiv_2406_04612/Attribution.lean` | Section 2.2 edge-masked attention matrices (`gatLayerMatrix`), Definition 2.3 attention flows (`attentionFlow`, `getElem?_attentionFlow`), Definition 2.4 `GAtt` edge attribution (`contribAdjust`, `firstAttentionWeight`, `gatt`, `gatt_eq_sum_flows`), Section 2.3 cumulative attention products (`cumulAttention`, `cumulAttention_apply_eq_sum_finsetWalkLength`), and Proposition 2.5 (`gatt_eq_sum_cumulAttention`, `gatt_gatLayerMatrix_eq_sum_cumulAttention`, `gatt_gatDigraph_eq_sum_cumulAttention`) plus sharpness (`exists_gatt_ne_sum_cumulAttention_without_support`). |
| `Papers/arxiv_2406_04612/ComplexityAndAblation.lean` | Section 2.3 memory/sparsity bounds via `Matrix.entryZeroNorm` (`entryZeroNorm_le_arcCount`, `sum_entryZeroNorm_layers_le_arcCount`, `entryZeroNorm_cumulAttention_le_adjMatrix_pow`, `entryZeroNorm_adjMatrix_pow_mono_of_selfLoops`, `sum_entryZeroNorm_cumulAttention_add_layers_le`, `sum_entryZeroNorm_gatDigraph_le`), baseline `avgAtt` (Section 3.1) and ablations `gattSim` / `gattAvg` (Section 3.3) (`gattSim_eq_sum_walkCount`, `gatt_eq_gattSim_of_one_layer`, `gatt_nonneg_and_le_gattSim`), and Table 4 design principles `(P1)` and `(P2)`. |
| `Papers/arxiv_2406_04612/InfectionExample.lean` | Concrete `10`-vertex Figure 2 Infection-dataset subgraph (`InfectionNode`, `infectionDigraph`, `arcCount_infectionDigraph`, `card_compTreeNodes_infectionDigraph`) and row-stochastic `2`-layer GAT (`infectionAttention`), proving Observations `(O1)` and `(O2)` (`infection_card_flows_v40_v27`, `infection_obs_o2_v70_counts`, `infection_obs_o2_v40_counts`), Example 1 (`infection_example1_attentionFlows`), Example 2 (`infection_example2_gatt`, $\phi_{40,27}^{27} = 19/40 = 0.475$), non-vacuity of Proposition 2.5 and Section 2.3 complexity bounds (`infection_section35_sparsity_bound`), and strict ordering `gattAvg < gatt < avgAtt < gattSim`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_04612
lake exe axioms --module Papers.arxiv_2406_04612
```
