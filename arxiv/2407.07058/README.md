# Formalization of `arXiv:2407.07058`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Gangli Liu**, *"An efficient implementation for solving the all pairs minimax path problem in an undirected dense graph"* (`arXiv:2407.07058`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *An efficient implementation for solving the all pairs minimax path problem in an undirected dense graph*
- **Author(s)**: Gangli Liu
- **Copyright**: \copyrightyear{0000}
- **Source**: https://arxiv.org/abs/2407.07058 (`arXiv:2407.07058`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All new definitions, algorithms, lemmas, and theorems live inside `namespace Papers.arxiv_2407_07058` and are exported via `Papers/arxiv_2407_07058.lean`. The formalization builds directly on canonical upstream carriers and theorems from `Mathlib` and `CslibFrontier`:

- **Graphs, trees, walks, and bridges (`Mathlib`)**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Path`, `SimpleGraph.IsTree`, `SimpleGraph.deleteEdges`, `SimpleGraph.IsBridge`, `SimpleGraph.card_edgeFinset_le_card_choose_two`.
- **Minimum spanning trees & unique tree paths (`CslibFrontier`)**:
  - `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, `SimpleGraph.IsOutgoingEdge`, `SimpleGraph.IsMOE`, `SimpleGraph.exists_isMST`, `SimpleGraph.IsSpanningTree.swap_edge`, `SimpleGraph.IsMST.exists_sup_edge_of_isMOE` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`);
  - `SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.isPath_pathTo`, `SimpleGraph.IsTree.eq_pathTo` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`).
- **Arithmetic-query Floyd–Warshall (`CslibFrontier`)**:
  - `Cslib.Query.floydWarshall`, `Cslib.Query.fwRound`, `Cslib.Query.cost_floydWarshall` (`CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall`);
  - `Cslib.Algorithms.ShortestPaths.withOneDiag` (`CslibFrontier.Algorithms.ShortestPaths.Power`).

## Module Organization

- `Papers/arxiv_2407_07058/Defs.lean`: edge-count bound for undirected graphs, `walkMaxWeight`, minimax path weights and distance (Equations (1)–(2)), `appdMatrix`, widest-path definitions and order/negation duality, `IsMaxST`, `graphBottleneckWeight`, and `IsMBST`.
- `Papers/arxiv_2407_07058/MSTMinimax.lean`: single-edge tree bridge cuts, cut-optimality of MST edges (without distinct-weight assumptions), Hu's (1961) MST minimax-path theorem and widest-path dual, `MST → MBST` inclusion and `MBST ≠ MST` counterexample with inaccurate APPD on `K₄`, and executable `O(n²)` dense-graph Prim's algorithm.
- `Papers/arxiv_2407_07058/Algorithm4.lean`: abstract forest splitting, Section 5 proof of Algorithm 4 (largest-edge property, bridge split into `tree1`/`tree2`, exact minimax distance with ties), computable BFS component traversal, executable Algorithm 4 (`algo4`), widest-path Algorithm 4 (`algo4Widest`), ascending edge-addition variant (`algo4Ascending`), and race-free parallel Algorithm 13 (`algo13ApplyOrder`).
- `Papers/arxiv_2407_07058/Complexity.lean`: exact single-access and pair-sum identities (`n(n - 1)` ordered writes, `n(n - 1) / 2` unordered pairs) for both descending and ascending variants, balanced merge-sort bound `m ⌈log₂ m⌉`, full `O(n²)` complexity of Algorithm 4, `Ω(n²)` output-size lower bound, minimax Floyd–Warshall `O(n³)` correctness and query cost, and concrete non-degenerate intended-domain witnesses on `K₄`.
- `Papers/arxiv_2407_07058.lean`: top-level umbrella module re-exporting all four modules.

## Source Correspondence (`main.tex`)

| Paper item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2407_07058` |
| :--- | :--- |
| Max undirected edges `n(n-1)/2` (§1, `main.tex:68`) | `card_edgeFinset_le_max_undirected`, `card_edgeFinset_top` |
| Equation (1)  (`main.tex:72-75`) | `walkMaxWeight`, `minimaxPathWeights` |
| Equation (2)  & APPD (`main.tex:77-84`) | `minimaxDist`, `appdMatrix`, `minimaxDist_mem`, `minimaxDist_le_walkMaxWeight`, `minimaxDist_comm`, `minimaxDist_triangle` |
| Widest path / minimax duality (§1, `main.tex:92`) | `walkMinWeight`, `widestPathDist`, `widestPathDist_eq_minimaxDist_dual`, `widestPathDist_eq_neg_minimaxDist`, `isMaxST_iff_isMST_neg` |
| Hu (1961) MST minimax-path theorem (§2.1, `main.tex:135, 211, 229`) | `isMST_edge_le_of_not_reachable_deleteEdge`, `walkMaxWeight_treePath_eq_minimaxDist`, `walkMinWeight_maxSTPath_eq_widestPathDist` |
| `MST → MBST`, `MBST ↛ MST`, inaccurate MBST APPD (§2.2, `main.tex:140`) | `isMBST_of_isMST`, `exists_isMBST_not_isMST_and_inaccurate_appd` |
| Modified Floyd–Warshall `O(n³)` APPD (§1 `main.tex:86`, §2.2 `main.tex:140`, Table 1 `main.tex:158`) | `minimaxAdjMatrix`, `mmFwStep`, `minimaxOracle`, `floydWarshall_minimax_correct`, `floydWarshall_minimax_eq_algo4`, `floydWarshall_minimax_cost` |
| Prim's `O(n²)` MST construction (§3, `main.tex:201`) | `primRun`, `primTree`, `primTree_isMST`, `primOps`, `primOps_le_two_sq`, `primOps_isBigO_sq` |
| Algorithm 4 (descending Calculation & Copy) & §5 proof (§3 `main.tex:195-202`, §5 `main.tex:224-232`) | `forest_deleteEdge_split`, `section5_edge_is_largest_in_subtree`, `section5_minimaxDist_eq_removed_edge`, `algo4FromMST_correct`, `algo4_correct` |
| Single cell access & `O(n²)` loop/total complexity (§3, `main.tex:105, 198-202`) | `existsUnique_separatesAt`, `algo4_cell_access_count_eq_one`, `sum_algo4_ordered_writes_eq`, `sum_algo4_unordered_pairs_eq`, `mergeSortCost_le_mul_clog`, `algo4TotalOps_le_seven_sq`, `algo4TotalOps_isBigO_sq` |
| Ascending edge-addition variant (§3, `main.tex:203`) | `algo4Ascending`, `algo4Ascending_correct`, `algo4Ascending_eq_algo4`, `sum_algo4Ascending_ordered_writes_eq`, `sum_algo4Ascending_unordered_pairs_eq` |
| Widest-path revision of Algorithm 4 (§4.2, `main.tex:221-222`) | `algo4Widest`, `algo4Widest_correct` |
| Parallel Algorithm 13 (§6.2, `main.tex:239-242`) | `algo13Tree1`, `algo13Tree2`, `algo13Cells`, `algo13Cells_disjoint`, `algo13Cells_biUnion_eq_offDiag`, `algo13ApplyOrder_correct` |
| `Ω(n²)` output-size remark (§7, `main.tex:246`) | `appd_output_size_eq_sq` |
| Non-degenerate intended-domain witness (`K₄`) | `completeK4_all_algorithms_witness` |

## Modeling Conventions & Scope Notes

1. **Unbundled figure assets and empirical benchmarks**: The staged TeX source `main.tex` does not include the external image files referenced by `\includegraphics` (`./img/algo_4.png`, `./img/algo_4_py1.png`, `./img/floyd`, `./img/mst_short`, `./img/666.pdf`). All mathematical definitions, algorithms, variants, correctness proofs, and complexity bounds are formalized directly from the text of Sections 1, 2, 3, 4.2, 5, 6.2, and 7 of `main.tex`. Empirical runtime timings in Table 2 / Section 4.1 are hardware measurements rather than mathematical theorems and are out of scope.
2. **Order-theoretic diagonal convention**: To avoid nonnegativity restrictions or totalized defaults on arbitrary ordered weight types `W`, `walkMaxWeight` and `minimaxDist` are valued in `WithBot W` (`⊥` on `u = v` and `↑d` for `u ≠ v`), and dually `walkMinWeight` and `widestPathDist` are valued in `WithTop W` (`⊤` on `u = v`).
3. **Tree-size intuition in Section 3 (`main.tex:199`)**: Section 3 informally motivates the `O(n²)` behavior of the three nested for-loops by remarking that `tree1` and `tree2` are `O(n)` for small `i` and `O(1)` for large `i`. While individual steps on skewed trees (such as a path graph with monotone edge weights) can split into sizes `1` and `n - k`, the mathematical conclusions stated in `main.tex:199`—that every off-diagonal APPD cell is written exactly once (`algo4_cell_access_count_eq_one`, `sum_algo4_ordered_writes_eq`) and that the full algorithm runs in `O(n²)` time (`algo4TotalOps_le_seven_sq`, `algo4TotalOps_isBigO_sq`)—hold unconditionally for every spanning tree and every edge ordering.
4. **General edge weights with ties**: Both Hu's theorem (`walkMaxWeight_treePath_eq_minimaxDist`) and Algorithm 4's correctness (`algo4_correct`, `algo4Ascending_correct`, `algo13ApplyOrder_correct`) are proved without assuming distinct edge weights, explicitly verifying the Section 5 remark (`main.tex:227, 229`) that tied maximum-weight edges do not affect correctness.
