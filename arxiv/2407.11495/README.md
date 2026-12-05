# Long Cycles in Percolated Expanders (`arXiv:2407.11495`)

## Formalization Notes

- **Rounding regime**: Following Section 2.1 ("For the sake of clarity we omit all rounding signs") and the proofs of Sections 3 and 4, Theorems 2 and 3 carry explicit rounding thresholds `d₀ ≤ d` (depending only on `ε`, and on `c` in Theorem 3) and the non-degeneracy condition `d ≤ c * |V|` ensuring `⌊c * |V| / d⌋₊ ≥ 1`.
- **Minor typographical notes**: In Theorem 2 (`Long_cyles_in_expanders.tex:94`), the sentence "Then $G$ contains a path..." refers to the percolated graph $G_p$ (as stated in the abstract and Section 3). In the informal prose preceding the Introduction Corollary (`Long_cyles_in_expanders.tex:111`), the vertex-expansion factor obtained via Kővári–Sós–Turán scales as $\Theta(\alpha^2 / t)$ rather than $\alpha / (2t)$; `KstExpansion.lean` proves this exact bound (`card_externalNeighborFinset_ge_of_edgeCountBetween`), which still yields the Introduction Corollary with $K = K(\alpha, t)$ independent of $s$.
- **Non-vacuity**: `exists_theorem2_and_theorem3_witness` exhibits cliques $K_n$ satisfying all hypotheses of Theorems 2 and 3 simultaneously for arbitrary parameters, and `exists_kstFree_corollary_witness` constructs arbitrarily large affine-plane incidence graphs over $\mathbb{F}_q$ satisfying all hypotheses of the $K_{s,t}$-free Corollary for $s = t = 2$, $\alpha = 1/3$.

## Source & Attribution

- **Title**: *Long Cycles in Percolated Expanders*
- **Author(s)**: Maurício Collares, Sahar Diskin, Joshua Erde, Michael Krivelevich
- **Copyright**: Copyright © 2025 Maurício Collares, Sahar Diskin, Joshua Erde, Michael Krivelevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11495 (`arXiv:2407.11495`); DOI: https://doi.org/10.37236/13219; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

This directory contains a Lean 4 formalization of *Long Cycles in Percolated Expanders* (`arXiv:2407.11495`, compiled source `Long_cyles_in_expanders.tex`). All declarations live in `namespace Papers.arxiv_2407_11495` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2407_11495.lean` | Top-level entry point re-exporting all six submodules. |
| `Papers/arxiv_2407_11495/Defs.lean` | Core definitions (`IsVertexExpander`, `IsKDExpander`, `HasPathOfLength`, `HasCycleOfLength`, `bondHasPathEvent`, `bondHasCycleEvent`), bridge lemmas for `SimpleGraph.edgeCountBetween`, expander vertex/edge lower bounds, monotonicity under percolation probability and graph embeddings, Lemma 5 (`binomial_abs_sub_gt_lt_two_mul_exp`), and Conjecture 6 (`LongCycleExpanderConjecture`). |
| `Papers/arxiv_2407_11495/DFS.lean` | Depth-First Search state machine (`GraphDFSState`, `dfsStep`, `dfsRun`), deferred-decisions bijection (`dfsTapeEquiv`), measure preservation (`map_dfsTapeEquiv_bernoulliHomMeasure`), and properties (P1) and (P2). |
| `Papers/arxiv_2407_11495/CycleSprinkling.lean` | Path block decomposition (`pathBlock`, `pathBlockUnion`), cycle closing from distant block neighbors (`exists_cycle_of_two_block_neighbors`), good-vertex double counting (`card_goodVertices_ge`), Round-2 success probability (`roundTwo_exists_cycle_prob_ge`), and two-round sprinkling (`twoRound_bondHasCycleEvent_real_ge`). |
| `Papers/arxiv_2407_11495/KstExpansion.lean` | Kővári–Sós–Turán edge bounds (`card_edgeFinset_le_of_free_completeBipartiteGraph`, `edgeCountBetween_le_of_free_completeBipartiteGraph`), large minimum-degree induced subgraphs (`exists_induced_subgraph_minDegree_ge`, `card_minDegree_subgraph_ge`), and vertex expansion (`kstFree_minDegree_subgraph_expander`) for dense $K_{s,t}$-free graphs. |
| `Papers/arxiv_2407_11495/LongPath.lean` | Deterministic DFS contradiction (`dfs_exists_long_path_of_posQueries`) and Theorem 2 (`long_path_percolated_expander_explicit`, `long_path_percolated_expander`). |
| `Papers/arxiv_2407_11495/LongCycle.lean` | Linear-scale cycle engine (`long_cycle_percolated_expander_linear`), Theorem 3 (`long_cycle_percolated_expander`), the Introduction Corollary for dense $K_{s,t}$-free graphs (`kstFree_percolated_long_cycle`, `kstFree_percolated_long_cycle_whp`), and non-vacuity witnesses (`completeGraph_isKDExpander`, `exists_theorem2_and_theorem3_witness`, `exists_kstFree_corollary_witness`). |

## Paper-to-Lean Correspondence

| Paper Claim | Source Location | Lean Declaration (`Papers.arxiv_2407_11495.*`) |
| --- | --- | --- |
| Theorem 1 | Section 1, L81–83 | Cited background from `[DEKK23+, Theorem 4]` (introductory context only; not proved or invoked in the paper). |
| Theorem 2 | Section 1, L93–95; Section 3, L162–184 | `long_path_percolated_expander`, `long_path_percolated_expander_explicit`, `dfs_exists_long_path_of_posQueries` |
| Remark on $K_{k(d+1)}$ | Section 1, L96 | `completeGraph_isKDExpander`, `exists_theorem2_and_theorem3_witness` |
| Theorem 3 | Section 1, L99–101; Section 4, L185–206 | `long_cycle_percolated_expander`, `long_cycle_percolated_expander_linear` |
| Introduction Corollary ($K_{s,t}$-free graphs) | Section 1, L105–114 | `kstFree_percolated_long_cycle`, `kstFree_percolated_long_cycle_whp`, `kstFree_minDegree_subgraph_expander` |
| Notation ($e_H(A,B)$, $N(A)$, $(I,d)$- / $(k,d)$-expander) | Section 2.1, L129–132 | `SimpleGraph.edgeCountBetween`, `SimpleGraph.externalNeighborFinset`, `IsVertexExpander`, `IsKDExpander` |
| DFS algorithm, deferred decisions, (P1) & (P2) | Section 2.2, L135–151 | `dfsRun`, `dfsTapeEquiv`, `map_dfsTapeEquiv_bernoulliHomMeasure`, `dfsRun_active_exists_isPath`, `dfsRun_not_adj_processed_unvisited`, `dfsRun_edgeCountBetween_processed_unvisited_le_queryLog` |
| Lemma 5 | Section 2.3, L155–160 | `binomial_abs_sub_gt_lt_two_mul_exp` |
| Conjecture 6 | Section 5, L211–213 | `LongCycleExpanderConjecture` (formalized as a `Prop` definition) |
