# Lower Bounds on $0$-Extension with Steiner Nodes (`arXiv:2401.09585`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yu Chen and Zihan Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`). All results—including the main `Ω(ε · log log k)` integrality-gap lower bound (Theorem 1.1), the high-girth expander analysis (Sections 3.1–3.2), the tree and continuization metric embeddings (Section 3.3–3.4), and the flow-sparsifier reduction (Appendix A)—are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Lower Bounds on $0$-Extension with Steiner Nodes*
- **Author(s)**: Yu Chen, Zihan Tan
- **Copyright**: Copyright © 2024 Yu Chen, Zihan Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09585 (`arXiv:2401.09585v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2401_09585` and are re-exported by [`Papers/arxiv_2401_09585.lean`](Papers/arxiv_2401_09585/):

- [`Defs.lean`](Papers/arxiv_2401_09585/Defs.lean): `SemiMetric`, `ZeroExtInstance`, `LpMetricSolution`, `lpOpt`, `SteinerSolution`, `steinerOpt`, `integralityGap`, `weightedGirth`, and `weightedDiam`.
- [`MetricGraphGirth.lean`](Papers/arxiv_2401_09585/MetricGraphGirth.lean): `CanonicalSolution`, subdivision girth monotonicity (`weightedGirth_le_subdivide`), and high-girth interval covering (`interval_subset_union_of_perimeter_lt_girth`).
- [`MetricEmbedding.lean`](Papers/arxiv_2401_09585/MetricEmbedding.lean): Lemma 3.14 (`embed_tree`), Lemma 3.13 (`exists_random_embedding_continuization`, `exists_random_embedding_continuization_unweighted`, and the weighted `K₃` counterexample `counterexample_lemma_3_13_unconstrained_weights`), Claims 3.15–3.18, and Section 3.3 rounding (`exists_canonical_of_steinerSolution`).
- [`RandomGraph.lean`](Papers/arxiv_2401_09585/RandomGraph.lean): 6-regular permutation multigraphs/simple graphs (`permMultiGraph`, `permSimpleGraph`, `permConductance`), BFS trees (`bfsTree`), high-girth subgraphs (`highGirthGraph`), and Observations 3.1–3.3.
- [`RandomExpansion.lean`](Papers/arxiv_2401_09585/RandomExpansion.lean): Lemma 3.4 (`prob_permConductance_lt_le`, `tendsto_prob_poor_expansion`) and Corollary 3.5 (`diam_highGirthGraph_le_of_conductance`).
- [`PermCycles.lean`](Papers/arxiv_2401_09585/PermCycles.lean): exact cycle-count expectation `sum_permCycleCount` (`n! · H_n`), `prob_permCycleCount_ge_le`, and Claim 3.8 (`card_bad_pairs_of_cycleCount_le`, `card_bad_pairs_of_hamiltonianCycle`).
- [`SmallClusters.lean`](Papers/arxiv_2401_09585/SmallClusters.lean): Observations 3.10–3.11, Claim 3.9 (`claim_3_9_prob_few_unfriendly_le`), Lemma 3.7 (`lemma_3_7_small_clusters`), and Section 3.2 Case 1 (`canonical_cost_ge_case1`).
- [`LargeClusters.lean`](Papers/arxiv_2401_09585/LargeClusters.lean): Claim 3.12 (`claim_3_12_edgeDisjoint_paths` via Menger's theorem) and Section 3.2 Case 2 / combined canonical lower bound (`canonical_cost_ge_case2`, `canonical_cost_ge`).
- [`MainTheorem.lean`](Papers/arxiv_2401_09585/MainTheorem.lean): discrete intermediate value theorem for `targetK`, good-instance existence (`exists_hard_instance_of_large_n`), Theorem 1.1 (`theorem_1_1_lower_bound`, `theorem_1_1_integralityGap`), and joint non-vacuity witness (`theorem_1_1_nonvacuity_witness`).
- [`MulticommodityFlow.lean`](Papers/arxiv_2401_09585/MulticommodityFlow.lean): `Demand`, `MulticommodityFlow`, `congestion`, weak duality (`weak_duality_congestion`), and exact strong LP duality (`strong_duality_congestion`).
- [`GraphContraction.lean`](Papers/arxiv_2401_09585/GraphContraction.lean): `TerminalPartition`, `contractGraph`, `contractCap`, `commonRefinement`, contraction monotonicity (`congestion_contract_le`), and upper-triangular demand symmetrization (`congestion_eq_upperSymm`).
- [`FlowSparsifier.lean`](Papers/arxiv_2401_09585/FlowSparsifier.lean): `AGKZeroExtSolution` (`0EwSN_AGK`), `FlowSparsifier`, Appendix A Proposition (`appendix_a_proposition_all_k`, `appendix_a_proposition`), Appendix A Corollary (`appendix_a_corollary_all_k`, `appendix_a_corollary`), and joint non-vacuity witness (`appendix_a_nonvacuity_witness`).

## Paper-to-Lean Result Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_09585` |
| :--- | :--- |
| Theorem 1.1 (`thm: 0-ext with Steiner lower`, L237–240) | `theorem_1_1_lower_bound`, `theorem_1_1_integralityGap`, `theorem_1_1_nonvacuity_witness` |
| Observation 3.1 (L360–362) | `permSimpleGraph_edgeFinset_card_le`, `subgraph_permSimpleGraph_edgeFinset_card_le` |
| Observation 3.2 (`obs: girth`, L364–367) | `highGirthGraph_girth_gt`, `highGirthGraph_girth_ge` |
| Observation 3.3 (L369–371) | `prob_shortCycle_or_badMulti_ge_le` |
| Lemma 3.4 (`lem:expansion`, L388–390) | `prob_permConductance_lt_le`, `tendsto_prob_poor_expansion` |
| Corollary 3.5 (`cor: diam`, L392–395) | `diam_permSimpleGraph_le_of_conductance`, `diam_highGirthGraph_le_of_conductance` |
| Lemma 3.7 (`lem:small`, L460–464) | `lemma_3_7_small_clusters` |
| Claim 3.8 (`clm: number of partition`, L470–473) | `card_bad_pairs_of_hamiltonianCycle`, `card_bad_pairs_of_cycleCount_le` |
| Claim 3.9 (`clm: number of permutation`, L509–513) | `claim_3_9_prob_few_unfriendly_le` |
| Observation 3.10 (L518–520) | `obs_3_10_bad_cluster_total_size` |
| Observation 3.11 (L532–534) | Subsumed in `claim_3_9_prob_few_unfriendly_le` (direct permutation counting) |
| Claim 3.12 (`clm:paths`, L558–560) | `claim_3_12_edgeDisjoint_paths` |
| Section 3.2 Case 1, Case 2, combined (L422–604) | `canonical_cost_ge_case1`, `canonical_cost_ge_case2`, `canonical_cost_ge` |
| Section 3.3 Rounding to canonical (L606–678) | `exists_canonical_of_steinerSolution` |
| Lemma 3.13 (`lem:d-g`, L642–644) | `exists_random_embedding_continuization`, `exists_random_embedding_continuization_unweighted`, `counterexample_lemma_3_13_unconstrained_weights` |
| Lemma 3.14 (`lem:embed-tree`, L686–690) | `embed_tree` |
| Claims 3.15–3.18 (`clm:t-mid`, `clm:t-proj`, `clm:g-tree`, `clm:g-proj`, `clm:g-close`, L709–820) | `tree_proj_dist_le`, `girth_proj_ball_bound`, `girth_proj_terminal_dist`, `girth_proj_close_dist` |
| Appendix A Proposition (L868–872) | `appendix_a_proposition`, `appendix_a_proposition_all_k` |
| Appendix A Corollary (L893–897) | `appendix_a_corollary`, `appendix_a_corollary_all_k`, `appendix_a_nonvacuity_witness` |

## Upstream Reuse

This formalization builds directly on Mathlib and `CslibFrontier` carriers and theorems:

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic` (`SimpleGraph.WeightedGraph`, `SimpleGraph.MetricGraph`, `SimpleGraph.vertexDist`, `SimpleGraph.walkLength`) for continuous metric-graph embeddings in `Defs.lean`, `MetricGraphGirth.lean`, `MetricEmbedding.lean`, `MulticommodityFlow.lean`, `GraphContraction.lean`, and `FlowSparsifier.lean`.
- `CslibFrontier.Foundations.Combinatorics.Expander.{Basic,Perm}` (`Cslib.RotationMap.ofPerms`, `Cslib.RotationMap.conductance`) for the 6-regular 3-permutation random multigraph in `RandomGraph.lean`, `RandomExpansion.lean`, and `LargeClusters.lean`.
- `CslibFrontier.Algorithms.Lean.MaxFlow.Menger` (`Cslib.Algorithms.Lean.MaxFlow.isEdgeReachable_iff_exists_edgeDisjoint`) for Claim 3.12 in `LargeClusters.lean`.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` (`Matrix.exists_isGreatest_isLeast_dotProduct`) for exact multicommodity-flow LP duality in `MulticommodityFlow.lean`.

## Formalization Notes

1. **Lemma 3.13 (`lem:d-g`, `main.tex:642`, `arXiv:2401.09585`) — additive constant on arbitrary weighted graphs**:
   In `main.tex:642–651`, Lemma 3.13 states an expected distortion bound $O(\mathrm{diam}(G)/\mathrm{girth}(G))$ for an arbitrary edge-weighted non-tree graph $(G, T, \ell)$. When arbitrary positive edge weights are permitted without restricting the ratio $\mathrm{girth}(G)/\mathrm{diam}(G)$, the triangle $K_3$ on `Fin 3` with edge weights $(1, 1, M)$ ($M = \max(2, 2C + 1)$) satisfies $\mathrm{diam}(W) = 2$ and $\mathrm{girth}(W) = M + 2$, so $C \cdot (\mathrm{diam}(W)/\mathrm{girth}(W)) < 1$; yet for $T = V(K_3)$ and the identity solution $(\mathcal{F}, \delta)$, every terminal-preserving random embedding $\phi$ satisfies $\mathbb{E}[\ell^{\mathrm{con}}(\phi(F_0), \phi(F_1))] = 1 = \delta(F_0, F_1) > C \cdot (\mathrm{diam}(W)/\mathrm{girth}(W)) \cdot \delta(F_0, F_1)$. This counterexample is formalized unconditionally under standard Lean axioms in `counterexample_lemma_3_13_unconstrained_weights`. The sharp general repair (`exists_random_embedding_continuization`) proves expected distortion at most $120 \cdot (\mathrm{diam}(W)/\mathrm{girth}(W)) + 2$ for every positively edge-weighted non-tree graph $W$. For unweighted graphs (where $\mathrm{girth}(G) \le 3\,\mathrm{diam}(G)$), the additive $+ 2$ absorbs into the leading ratio, yielding the exact $126 \cdot (\mathrm{diam}(G)/\mathrm{girth}(G))$ bound in `exists_random_embedding_continuization_unweighted`, which is the case invoked in Section 3.3 (`exists_canonical_of_steinerSolution`) and Theorem 1.1.

## Proof & Implementation Notes

- **Section 3.3 cluster merging (`main.tex:661`)**: When rounding each cluster's embedded image in $\widetilde{G}$ to a nearest vertex $v \in V(G)$, distinct Steiner clusters may round to the same vertex. Merging clusters with identical rounded centers via `SteinerSolution.ofAssignment` preserves terminal separation, cannot increase cluster count or edge cost, and ensures distinct clusters of the resulting `CanonicalSolution` have distinct centers (`CanonicalSolution.center_injective`), matching the Section 3.2 analysis.
- **Unconditional proofs of Lemma 3.4 (`lem:expansion`) and Lemma 3.7 (`lem:small`) (`main.tex:388, 409, 460–545`)**: Rather than axiomatizing external literature citations for Puder's expansion bound (`lem:expansion`) or Frieze's Hamiltonian-cycle theorem (`lem:cycle`), the formalization proves Lemma 3.4 directly via exact permutation-exit counting (`prob_permConductance_lt_le`) and proves Lemma 3.7 directly by combining the exact cycle-count expectation $\mathbb{E}[c(\sigma_1)] = H_n \le 1 + \ln n$ (`sum_permCycleCount`) with an `m`-cycle-cover generalization of Claim 3.8 (`card_bad_pairs_of_cycleCount_le`) and direct permutation counting for Claim 3.9 (`claim_3_9_prob_few_unfriendly_le`). The verbatim Hamiltonian-cycle case ($c(\pi) = 1$) of Claim 3.8 is also proved explicitly as `card_bad_pairs_of_hamiltonianCycle`.
- **Appendix A flow-sparsifier net-size bound (`main.tex:868–897`)**: By exploiting symmetry of undirected multicommodity demands—which depend only on the $k(k-1)/2 \le k^2/2$ unordered terminal pairs—the formalization proves the literal constant-free bound $(f(k))^{(\log_2 k / \varepsilon)^{k^2}}$ for all $k \ge 2^{14}$ and all $\varepsilon \in (0, 1]$ (`appendix_a_proposition`, `appendix_a_corollary`), together with the universal bound $(f(k))^{(6 \log_2 k / \varepsilon)^{k^2}}$ valid for all $k \ge 2$ and all $\varepsilon \in (0, 1]$ (`appendix_a_proposition_all_k`, `appendix_a_corollary_all_k`).
