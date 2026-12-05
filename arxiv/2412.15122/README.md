# Solving the All Pairs Shortest Path Problem After Minor Update of a Large Dense Graph (`arXiv:2412.15122`)

Lean 4 (`v4.36.0`) formalization of Gangli Liu, *"Solving the all pairs shortest path problem after minor update of a large dense graph"* (`arXiv:2412.15122`), verified under standard Lean axioms with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Solving the all pairs shortest path problem after minor update of a large dense graph*
- **Author(s)**: Gangli Liu
- **Copyright**: Copyright © 2024 Gangli Liu (source LaTeX template carries `\copyrightyear{0000}`; copyright retained by the author under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2412.15122 (`arXiv:2412.15122`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Foundations

Every formal mathematical definition, theorem, corollary, and algorithm in Sections 1–4 of the paper (`main.tex`, excluding the empirical Python runtime tables in Section 5, which report timing measurements rather than mathematical theorems) is formalized inside `namespace Papers.arxiv_2412_15122` directly on top of the canonical tropical shortest-path and arithmetic-query infrastructure in `CslibFrontier` and `Mathlib`:

- `Cslib.Algorithms.ShortestPaths` (`CslibFrontier.Algorithms.ShortestPaths.{Walk,Power,FloydWarshall}`): `walkWeight`, `NoNegCycle`, `IsShortestDistances`, `withOneDiag`, `fwStep`, `isShortestDistances_foldl_fwStep`, `isShortestDistances_one_add_pow`, `exists_nodup_walk`, `isShortestDistances_of_sound_complete`.
- `MinTropical` (`Mathlib.Algebra.Tropical.Basic`, `CslibFrontier.Foundations.Algebra.Tropical`): `(min, +)` semiring over any `[LinearOrderedAddCommMonoidWithTop R]` (strictly generalizing the paper's non-negative weights $w : E \to \mathbb{R}^+ \cup \{0\}$ with $\infty$ for absent edges, covering $\mathbb{R}_{\ge 0}^\infty$, $\mathrm{WithTop}\,\mathbb{R}$, and $\mathbb{N}_\infty$).
- `Cslib.FreeM` / `Cslib.Query.ArithQuery` (`CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall`, `CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate`): exact arithmetic-query cost accounting contrasting $O(n^2)$ warm-start node addition with $O(n^3)$ cold-start Floyd–Warshall (`Cslib.Query.floydWarshall`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2412_15122.lean](Papers/arxiv_2412_15122/) | Root re-export module |
| [Defs.lean](Papers/arxiv_2412_15122/Defs.lean) | Table 1 graph operations (`prefixSubgraph`, `addNodeGraph`, `removeNodeGraph`, `modifyEdgeGraph`, `modifyUndirectedEdgeGraph`, `inducedSubmatrix`), Floyd–Warshall wrappers, and shortest-path API |
| [AddNode.lean](Papers/arxiv_2412_15122/AddNode.lean) | Section 3.1: Theorems 1–4, Corollaries 1–3, warm-start node addition (`apspAddNode`), and exact `3 n^2` arithmetic-query program (`apspAddNodeProgram`) |
| [Dijkstra.lean](Papers/arxiv_2412_15122/Dijkstra.lean) | Executable one-to-all (`dijkstraOneToAll`), early-exit one-to-one (`dijkstraOneToOne`), and simple-path-reconstructing (`dijkstraShortestPath`) Dijkstra algorithms |
| [RemoveAndModify.lean](Papers/arxiv_2412_15122/RemoveAndModify.lean) | Sections 3.2–3.3: `needUpdateSet`, Definition 1 (`phiCount`, `removeNodeCost`, `removeNodeCostReal`), Algorithm 5 (`apspRemoveNode`), Algorithm 6 (`apspModifyEdge`, `apspModifyUndirectedEdge`), and $O(n^2)$ best-case / $O(n^3)$ worst-case work bounds |
| [WarmStartPath.lean](Papers/arxiv_2412_15122/WarmStartPath.lean) | Section 4: `candidateNodeList`, induced small-graph invariance (`spd_smallMatrix_eq`), Algorithm 7 (`warmCalShortestPath`), $O(n + K^2)$ work bound, and concrete witnesses for Figures 1–3, directed asymmetry, and parameterized complexity regimes |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2412_15122.*`) |
| :--- | :--- |
| Table 1 (L157–188): $G_{[1,n]}$, $G + p$, $G - G_k$, $G'$, $SPD(i,j \mid G)$ | `prefixSubgraph`, `addNodeGraph`, `removeNodeGraph`, `modifyEdgeGraph`, `modifyUndirectedEdgeGraph`, `Cslib.Algorithms.ShortestPaths.IsShortestDistances`, `diag_eq_one_of_isShortestDistances` |
| Theorem 1 (L203–218) | `theorem1_spd_from_new_prefix`, `spd_from_added_node` |
| Theorem 2 (L227–242) | `theorem2_spd_to_new_prefix`, `spd_to_added_node` |
| Corollary 1 (L248–261) | `corollary1_spd_from_added_node` |
| Corollary 2 (L268–281) | `corollary2_spd_to_added_node` |
| Theorem 3 (L286–306) | `theorem3_spd_update_prefix`, `spd_between_old_of_add_node` |
| Theorem 4 (L322–345) | `theorem4_unnecessary_node_prefix`, `spd_eq_of_lt_through_added_node` |
| Corollary 3 (L350–370) | `corollary3_unnecessary_removed_node` |
| Warm-start node addition & $O(n^2)$ complexity (L200, L501) | `apspAddNode`, `isShortestDistances_apspAddNode`, `apspAddNodeProgram`, `cost_apspAddNodeProgram`, `isShortestDistances_apspAddNodeProgram` |
| `need_update_list` construction & invariance (L416–427) | `needUpdateSet`, `mem_needUpdateSet_iff_eq`, `spd_eq_of_notMem_needUpdateSet` |
| Definition 1 (L487–497) | `phiCount`, `removeNodeCost`, `removeNodeCostReal`, `removeNodeCost_mem_Icc`, `removeNodeCostReal_mem_Icc` |
| Algorithm 5 (L503–539) & complexity (L501) | `apspRemoveNode`, `apspRemoveNodeFin`, `isShortestDistances_apspRemoveNode`, `apspRemoveNodeWork_best_case`, `apspRemoveNodeWork_le_cubic` |
| Algorithm 6 (L547–574) & complexity (L544) | `apspModifyEdge`, `apspModifyEdgeFin`, `apspModifyUndirectedEdge`, `isShortestDistances_apspModifyEdge`, `isShortestDistances_apspModifyUndirectedEdge`, `apspModifyEdgeWork_best_case`, `apspModifyEdgeWork_le_cubic` |
| Algorithm 7 (L584–625) & complexity (L582) | `candidateNodeList`, `spd_smallMatrix_eq`, `warmCalShortestPath`, `warmCalShortestPathFin`, `warmCalShortestPath_correct`, `warmCalShortestPath_of_some`, `warmCalShortestPath_eq_none_of_unreachable`, `warmCalShortestPathWork_linear_of_bounded` |
| Figures 1–3 examples & complexity regimes (L381–415, L501) | `fig2_remove_C_witness`, `fig3_remove_B_witness`, `fig1_modify_and_warmStart_witness`, `directed_asymmetry_nonvacuity_witness`, `peripheralNodeGraph_best_case`, `starCenterGraph_worst_case` |

## Formalization Notes

- **General weight semiring**: Theorems 1–4 and Corollaries 1–3 are proved over any `MinTropical R` with `[LinearOrderedAddCommMonoidWithTop R]` under the `NoNegCycle` condition, which strictly generalizes the paper's non-negative edge weight assumption $w : E \to \mathbb{R}^+ \cup \{0\}$ (`noNegCycle_of_nonneg` and `noNegCycle_of_canonicallyOrdered`). Dijkstra-based Algorithms 5–7 assume non-negative edge weights (`∀ a b, 1 ≤ W a b`), matching Section 1 (`main.tex:80`).
- **Denominator guard in Definition 1 (Eq. (26))**: In Definition 1 (`main.tex:487–497`), Equation (26) (`main.tex:492`) defines $C(G, \mathbb{M}_G, G_k) = \Phi(\mathbb{M}_G, G_k)/(N - 1)$, which requires $N \ge 2$ (`1 < Fintype.card V`) so that $N - 1 > 0$ and the graph $G - G_k$ is non-empty; this standing hypothesis is made explicit in `removeNodeCost_mem_Icc` and `removeNodeCostReal_mem_Icc`.
- **Self-pairs in `need_update_list`**: Consistent with the illustrative examples in Figures 2 and 3 (`main.tex:383-414`), `needUpdateSet M k i` tests only distinct remaining pairs $j \ne i$, because $SPD(i, i \mid G - G_k) = 0 = SPD(i, i \mid G)$ holds unconditionally (`spd_eq_of_notMem_needUpdateSet`).
- **Empirical section**: Section 5 (`main.tex:629-685`) reports Python timing experiments (Tables 2 and 3) rather than formal mathematical propositions and is therefore outside formal proof scope; the paper's analytical complexity bounds ($O(n^2)$ for node addition, $O(n^2)$ best-case / $O(n^3)$ worst-case for node removal and edge modification, and $O(n)$ when the candidate set has bounded size for Algorithm 7) are formally proved in `AddNode.lean`, `RemoveAndModify.lean`, and `WarmStartPath.lean`.
