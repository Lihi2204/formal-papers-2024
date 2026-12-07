# Components, Large and Small, Are as They Should Be II (`arXiv:2408.04599`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms of Sahar Diskin and Michael Krivelevich, *Components, large and small, are as they should be II: supercritical percolation on regular graphs of constant degree*.

## Source & Attribution

- **Title**: *Components, Large and Small, Are as They Should Be II: Supercritical Percolation on Regular Graphs of Constant Degree*
- **Author(s)**: Sahar Diskin, Michael Krivelevich
- **Copyright**: Copyright © 2025 Sahar Diskin, Michael Krivelevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04599 (`arXiv:2408.04599v2`); DOI: https://doi.org/10.1093/imrn/rnaf167; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization establishes all compiled definitions, branching parameters, probability inequalities, deterministic graph-theoretic lemmas, modified Breadth First Search (BFS) exploration processes, sprinkling lemmas, and the main supercritical percolation theorem of `main.tex` (`arXiv:2408.04599`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated in `namespace Papers.arxiv_2408_04599`:

- **Main Theorem**: For every integer $d \ge 3$, supercritical parameter $1 < \lambda < d - 1$ with $p = \frac{\lambda}{d - 1}$, and constants $b, \alpha > 0$, there exist constants $c, C > 0$ such that for any $d$-regular finite simple graph $G$ on $n$ vertices satisfying global edge expansion $e_G(U, U^c) \ge b|U|$ for all $|U| \le n/2$ (`(P1)`) and local edge sparsity $e_G(U) \le (1 + c)|U|$ for all $|U| \le \log^C n$ (`(P2)`), with probability tending to $1$ as $n \to \infty$, the random bond-percolation subgraph $G_p$ contains a unique giant component $L_1$ satisfying $|L_1| > \frac{5\lambda \log n}{(\lambda - 1)^2}$ and $\left|1 - \frac{|L_1|}{yn}\right| \le \alpha$ (where $y = y(d, p)$ is the root survival probability of $p$-bond percolation on the infinite $d$-regular tree), and every other component of $G_p$ has order at most $\frac{5\lambda \log n}{(\lambda - 1)^2}$.
- **Formalization Note on Local Ball Growth**: In `main.tex` (lines 158–161), the local ball-growth lemma states $0 < c < 1/4$ for all $d \ge 3$, which does not suffice when $d = 3$ (disproved by an explicit cubic graph family in `BallGrowthCounterexample.lean`). Strengthening the local sparsity constant to $0 < c \le 1/9$ restores the polylogarithmic ball lower bound (`BallGrowth.lean`) and leaves the existential conclusion of Theorem `\label{th: main}` unchanged. See [Formalization Notes](#formalization-notes).

## Module Map

| Source item (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2408_04599.*`) |
| :--- | :--- | :--- |
| Root export module | [`Papers/arxiv_2408_04599.lean`](Papers/arxiv_2408_04599/) | Re-exports all 18 submodules below |
| Eqs. `\label{eq: extinction}`; `(P1)`, `(P2)`; Lemmas `\label{l:  chernoff}`, `\label{l: azuma}` | [`Defs.lean`](Papers/arxiv_2408_04599/Defs.lean) | `HasGlobalEdgeExpansion`, `HasLocalEdgeSparsity`, `gwExtinctionProbReg`, `treeSurvivalProb`, `chernoff_binomial_abs_sub_le`, `azuma_hoeffding_bondMeasure` |
| Modified BFS exploration | [`AdaptiveQuery.lean`](Papers/arxiv_2408_04599/AdaptiveQuery.lean), [`BFS.lean`](Papers/arxiv_2408_04599/BFS.lean) | `AdaptiveQueryPolicy`, `measurePreserving_runFromBits`, `bfsStep`, `bfsTrace`, `bfsStopTime`, `bfsFinalState`, `bfsFinalS`, `bfsPolicy`, `measureReal_union_bondCluster_card_eq_le_prefix` |
| Lemma `\label{l: assumption to vtx expanson}` (repaired for $0 < c \le 1/9$) | [`BallGrowth.lean`](Papers/arxiv_2408_04599/BallGrowth.lean) | `local_vertex_expansion_of_local_sparsity` |
| Lemma `\label{l: assumption to vtx expanson}` (counterexample at $d = 3$, $c = 2499/10000$) | [`HighGirthCounterexample.lean`](Papers/arxiv_2408_04599/HighGirthCounterexample.lean), [`NonBacktrackingSparsity.lean`](Papers/arxiv_2408_04599/NonBacktrackingSparsity.lean), [`SlowBallGraph.lean`](Papers/arxiv_2408_04599/SlowBallGraph.lean), [`SlowBallSparsity.lean`](Papers/arxiv_2408_04599/SlowBallSparsity.lean), [`SlowCycleBallGraph.lean`](Papers/arxiv_2408_04599/SlowCycleBallGraph.lean), [`BallGrowthCounterexample.lean`](Papers/arxiv_2408_04599/BallGrowthCounterexample.lean) | `highGirthCubicGraph`, `card_induced_edges_le_of_girth_cubic`, `slowBallGraph`, `slowBallGraph_localSparsity`, `slowCycleBallGraph`, `counterexample_local_vertex_expansion`, `not_ball_growth_for_all_d_and_c` |
| Lemma `\label{l: far from cycles}` | [`ShortCycleSeparation.lean`](Papers/arxiv_2408_04599/ShortCycleSeparation.lean), [`FarFromCycles.lean`](Papers/arxiv_2408_04599/FarFromCycles.lean) | `two_short_cycles_edist_gt`, `disjoint_cycleBall_of_ne`, `exists_large_set_acyclic_metricBall` |
| Lemmas `\label{l: gap statement}`, `\label{l: large components are well spread}` | [`ComponentGap.lean`](Papers/arxiv_2408_04599/ComponentGap.lean) | `bondMeasure_bondClusterCard_eq_le`, `bondMeasure_exists_intermediate_cluster_le`, `sum_bondMeasure_clusterCard_Icc_le`, `large_components_well_spread` |
| Lemma `\label{l: merge}` | [`Merge.lean`](Papers/arxiv_2408_04599/Merge.lean) | `exists_edgeDisjoint_paths_between_wellSpread_partition`, `sprinkling_disconnection_prob_le_of_gap_and_wellSpread`, `large_components_merge` |
| Lemma `\label{l: uniqueness}` (two-stage BFS proof) | [`TwoStageBFS.lean`](Papers/arxiv_2408_04599/TwoStageBFS.lean), [`Uniqueness.lean`](Papers/arxiv_2408_04599/Uniqueness.lean) | `twoStageAccept`, `twoStageBfsPolicy`, `no_large_component_disjoint_W` |
| Proof of Theorem `\label{th: main}` (tree-percolation comparison bounds) | [`TreeCoupling.lean`](Papers/arxiv_2408_04599/TreeCoupling.lean) | `treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic`, `bondMeasure_clusterCard_ge_le_add_eps` |
| Theorem `\label{th: main}` | [`GiantComponent.lean`](Papers/arxiv_2408_04599/GiantComponent.lean) | `exists_unique_giant_component_supercritical` |

## Formalization Notes

### 1. Constant Range in Local Ball Growth

- **Compiled source location**: `main.tex` (`arXiv:2408.04599`), Lemma `\label{l: assumption to vtx expanson}`, lines 158–168.
- **Discrepancy**:
  1. The lemma states that for every integer $d \ge 3$ and every $d$-regular graph $G$ on $n$ vertices satisfying local edge sparsity `(P2)` (`e_G(U) \le (1 + c)|U|` for all $|U| \le \log^C n$) with $C > 1$ and $0 < c < 1/4$, every vertex $v \in V(G)$ satisfies
     $$|B_G(v, 2 \log \log n)| \ge \frac{10\lambda \log n}{(\lambda - 1)^2}.$$
     In the proof (line 163), the true per-step growth factor is $\frac{d - 1 - c}{1 + c}$ (see item 2 below for the display typo in lines 165–167), requiring $\frac{d - 1 - c}{1 + c} > \sqrt{e} \approx 1.6487$ so that $r_0 = \log_{(d - 1 - c)/(1 + c)}\!\left(\frac{10\lambda \log n}{(\lambda - 1)^2}\right) \le 2 \log \log n$. When $d = 3$ and $c = \frac{2499}{10000} < \frac{1}{4}$, the per-step factor is $\frac{2 - c}{1 + c} = \frac{17501}{12499} \approx 1.4002 < \sqrt{e}$, so radius $\lfloor 2 \log \log n \rfloor$ only reaches $O((\log n)^{2 \log(17501/12499)}) = O((\log n)^{0.673}) = o(\log n)$ vertices (while $(2 - c)/(1 + c) > \sqrt{e}$ at $d = 3$ requires $c < \frac{2 - \sqrt{e}}{1 + \sqrt{e}} \approx 0.1326$).
  2. In lines 165–167, the proof writes $1 + \frac{d - 1 - c}{1 + c}$ in the recurrence and logarithm base instead of the growth factor $\frac{d - 1 - c}{1 + c}$ derived on line 163.
- **Formalized counterexample**: `Papers.arxiv_2408_04599.counterexample_local_vertex_expansion` and `Papers.arxiv_2408_04599.not_ball_growth_for_all_d_and_c` in [`BallGrowthCounterexample.lean`](Papers/arxiv_2408_04599/BallGrowthCounterexample.lean) (built on [`HighGirthCounterexample.lean`](Papers/arxiv_2408_04599/HighGirthCounterexample.lean), [`NonBacktrackingSparsity.lean`](Papers/arxiv_2408_04599/NonBacktrackingSparsity.lean), [`SlowBallGraph.lean`](Papers/arxiv_2408_04599/SlowBallGraph.lean), [`SlowBallSparsity.lean`](Papers/arxiv_2408_04599/SlowBallSparsity.lean), and [`SlowCycleBallGraph.lean`](Papers/arxiv_2408_04599/SlowCycleBallGraph.lean)) construct an explicit infinite family of $3$-regular graphs satisfying `(P2)` with $C = 2$ and $c = 2499 / 10000$ for which every sufficiently large graph in the family has a vertex $v_0$ with $|B_G(v_0, \lfloor 2 \log \log n \rfloor)| < \frac{10 \cdot (3/2) \log n}{(3/2 - 1)^2} = 60 \log n$ (corresponding to $\lambda = 3 / 2 \in (1, d - 1)$).
- **Repaired statement**: `Papers.arxiv_2408_04599.local_vertex_expansion_of_local_sparsity` in [`BallGrowth.lean`](Papers/arxiv_2408_04599/BallGrowth.lean) restricts the local sparsity parameter to $0 < c \le 1/9$ (ensuring $\frac{d - 1 - c}{1 + c} \ge \frac{17}{10} > \sqrt{e}$ for all $d \ge 3$), proving the stated polylogarithmic lower bound for all sufficiently large $n$. Because Theorem `\label{th: main}` chooses $c > 0$ existentially small depending on $\lambda$ and $\alpha$, this restriction leaves the main theorem completely unaffected.
