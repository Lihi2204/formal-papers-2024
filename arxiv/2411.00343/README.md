# Treewidth 2 in the Planar Graph Product Structure Theorem (`arXiv:2411.00343v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, and Jung Hon Yip, *"Treewidth 2 in the Planar Graph Product Structure Theorem"* (`arXiv:2411.00343v3`, published in *Discrete Mathematics & Theoretical Computer Science*, vol. 27:2, Graph Theory, 2025, `dmtcs:14785`).

## Source & Attribution

- **Title**: *Treewidth 2 in the Planar Graph Product Structure Theorem*
- **Author(s)**: Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip
- **Copyright**: Copyright © 2025 Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00343 (`arXiv:2411.00343v3`); DOI: https://doi.org/10.46298/dmtcs.14785; Discrete Mathematics & Theoretical Computer Science, vol. 27:2, Graph Theory (March 17, 2025) dmtcs:14785
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, observation, lemma, corollary, and theorem in `arXiv:2411.00343v3` is formalized inside `namespace Papers.arxiv_2411_00343` on shared `SimpleGraph` carriers (`SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.strongProd`, `SimpleGraph.IsContained`, `SimpleGraph.treewidth`, `SimpleGraph.pathwidth`, `SimpleGraph.coneGraph`, `SimpleGraph.Subgraph.IsMatching`, and `Setoid.IsPartition`):

- **Theorem 1 (`planar_graph_product_structure`)**: classical Planar Graph Product Structure bounds in the introduction (Ueckerdt–Wood–Yi 2022, Theorems 1 and 3; Dujmović–Joret–Micek–Morin–Ueckerdt–Wood 2020, Theorem 15, via `PaperLib.Combinatorics.StructuralDecomposition.PlanarProductStructure`).
- **Upper bound — Lemmas 3–5, Corollary 1, Theorem 6, and Theorem 2**: cone-graph partition containment $G^+ \⊑ G[V_1]^+ \boxtimes G[V_2]^+$ (`coneGraph_contained_strongProd`), triangle-forest matching contraction to a forest (`triangleForest_exists_matching_contractMatching_isAcyclic`), apex-forest treewidth $\le 2$ (`IsApexForest.treewidth_le_two`), planar triangle-forest and matching partitions (`planar_exists_partition_isTriangleForest`, `planar_exists_matching_partition_isAcyclic` via the planar triangle-forest vertex-partition `megatheorem` `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest` in `PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest`), and strong-product containment for $2$-apex/$k$-apex and planar graphs (`twoApex_contained_strongProd_apexForest`, `kApex_contained_strongProd_apexForest`, `planar_contained_strongProd_treewidth_le_two`).
- **Lower bound — Observation 1, Lemmas 7–9 and 12, Theorem 11, and Theorem 3**: partition-quotient characterization of $G \⊑ H_1 \boxtimes H_2 \boxtimes K_c$ (`contained_strongProd_completeGraph_iff_exists_partitions`), pigeonhole forcing on fans, double-fans, and twice-iterated planar distensions (`fan_exists_other_part`, `doubleFan_exists_four_clique_pairwise_ne_parts`, `exists_planar_four_clique_pairwise_ne_parts`, `IsDistension.isTopologicallyPlanar`), finite planar counterexample graphs forcing $K_4 \⊑ H$ and $\mathrm{tw}(H) \ge 3$ in $G \⊑ H \boxtimes T \boxtimes K_c$ (`main_lower_bound`, `planar_lower_bound`), and distension treewidth/pathwidth bounds $\mathrm{tw}(G) \le 3$ and $\mathrm{pw}(G) \le 6$ (`IsDistension.treewidth_and_pathwidth_bounds`, `treewidth_and_pathwidth_of_iterated_distension_of_isFan`).

## Module Structure

- `Papers/arxiv_2411_00343.lean` — Top-level umbrella exporting all formalization modules.
- `Papers/arxiv_2411_00343/MatchingApex.lean` — Planarity minor bridge, cone-graph product embedding (Lemma 3), matching contractions $G / M$, $k$-apex graphs, and apex-forest treewidth.
- `Papers/arxiv_2411_00343/PartitionDefs.lean` — Vertex partitions, quotient graphs $G / \mathcal{P}$, tree-partitions and star-partitions, Observation 1, fans, double-fans, and graph distensions.
- `Papers/arxiv_2411_00343/UpperBound.lean` — Theorem 1, Lemma 4, Lemma 5, Corollary 1, Theorem 6 (plus $k$-apex remark and $K_6$ strict-generalization witness), and Theorem 2.
- `Papers/arxiv_2411_00343/LowerBound.lean` — Lemmas 7–9, planarity of distensions, Theorem 11, and Theorem 3.
- `Papers/arxiv_2411_00343/DistensionBounds.lean` — Lemma 12 and iterated-distension width bounds for fans.
- `## Formalization Notes` — Formalization notes log (`None.`).
