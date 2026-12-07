# On Constrained and $k$ Shortest Paths (`arXiv:2408.00899`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, linear and integer programming
formulations, counterexamples, and optimality theorems in **Sections I–III** of Abderrahim Bendahi
and Adrien Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`). All theorems are
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms.

Five discrepancies in the source preprint's pseudo-code and integer-program constraints (Algorithms
1, 5, 6, 7, and the step-indexed IP of Section III) are documented in
[Formalization Notes](#formalization-notes), each paired with a compiling counterexample theorem
against the literal source text and a proved theorem for the sharp repaired version.

## Source & Attribution

- **Title**: *On Constrained and k Shortest Paths*
- **Author(s)**: Abderrahim Bendahi, Adrien Fradin
- **Copyright**: Copyright © 2024 Abderrahim Bendahi, Adrien Fradin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00899 (`arXiv:2408.00899v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical content of **Notation** and **Sections I–III**
(`main.tex`, lines 319–907). **Section IV (Benchmarks)** and
**Annexes A–B** (`main.tex:908-1153`) report empirical C++ runtime measurements and timing plots
with no mathematical theorems or proofs, and are therefore outside formalization scope.

During formalization, four minor typographical slips in the source LaTeX were normalized directly:
`m = |E|` (printed `m = |m|` at `main.tex:325`), redirecting edges *incoming* to $s$ in the
source-splitting construction (printed "out-neighbors" at `main.tex:608`, while Figure 1 at
`main.tex:610-658` shows the incoming edges), edge-variable notation $x^{(j)}_e$ (printed
$s^{(j)}_e$ at `main.tex:857, 864`), and iterating the `while` loop of Algorithm 8 up to $k + 1$
pop steps (since step 1 pops the zero-length walk $[0, s]$ without appending to $\mathcal{P}$,
while all $k$ extracted positive-length walks satisfy the stated length bound $\le k$ at
`main.tex:849`).

## Module Structure

| Module | Coverage (`main.tex`) |
| :--- | :--- |
| `Papers.arxiv_2408_00899` | Top-level re-export umbrella for all 8 modules |
| `Papers.arxiv_2408_00899.Defs` | Notation (L319–330), Section I setup & simplicity (L359–366), source-splitting reduction $G \mapsto G'$ & Figure 1 (L608–660) |
| `Papers.arxiv_2408_00899.SSSPAlgorithms` | Section I.1 Dijkstra (Alg. 1, L368–405), `Relax` (Alg. 2, L415–432), `Path` (Alg. 3, L438–455); Section I.2 Bellman-Ford (Alg. 4, L458–487) & Yen / Bannister-Eppstein optimization (L489–502) |
| `Papers.arxiv_2408_00899.DeltaStepping` | Section I.3 $\Delta$-stepping (Alg. 5, L504–570) and joint non-degenerate witness for Section I.1–I.3 algorithms |
| `Papers.arxiv_2408_00899.SSSPLinearPrograms` | Section I.4 dual SSSP LP (L574–584), primal SSSP ILP (L586–595), primal cycle ILP (L598–606), source-splitting ILP equivalence, and joint witness |
| `Papers.arxiv_2408_00899.ConstrainedShortestPath` | Section II delayed digraphs (L665–669), Figure 2 counterexample (L670–691), parameterized optimal substructure (L693–695), integer-delay DP recurrence (L697–700), and CSP ILPs (L790–800) |
| `Papers.arxiv_2408_00899.CSPAlgorithms` | Section II constrained Bellman-Ford (Alg. 6, L704–739), constrained Dijkstra (Alg. 7, L745–788), and joint non-degenerate witness |
| `Papers.arxiv_2408_00899.KShortestPaths` | Section III $k$-shortest-walks Dijkstra variant (Alg. 8, L805–849): distinctness, length bound, $O(n k^2)$ copy-work bound, and optimality |
| `Papers.arxiv_2408_00899.KShortestPathsIP` | Section III first edge-multiplicity ILP (L851–865), Figure 3 counterexample (L866–891), step-indexed IP (L893–905), and joint non-degenerate witness |

## Upstream Library Reuse

- **`Mathlib`**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Quiver.Path` weight and vertex API (`Mathlib.Combinatorics.Quiver.Path.Vertices`, `Mathlib.Combinatorics.Quiver.Path.Weight`).
- **`TauCeti`**: `Digraph.AdjHom`, `ArrowWalk`, `ArrowWalk.IsPath`, `ArrowWalk.IsCycle`, `ArrowWalk.vertices_injective`, `ArrowWalk.exists_isPath_arrows_subset`, and `ArrowWalk.exists_isCycle_arrows_subset` (`TauCeti.Combinatorics.Digraph.ArrowWalk`); network flow assignments, excess conservation, `Flow.exists_paths_card_eq_val`, and `nonempty_pathCycleDecomposition` (`TauCeti.Combinatorics.Network.{Basic,Walk,Excess,Flow,Augmentation,Decomposition}`).
- **`CslibFrontier` / `Cslib`**: `Cslib.Algorithms.Dijkstra.Instance` and `dist` (`CslibFrontier.Algorithms.Dijkstra.{Defs,Invariant,ListInstance}`, bridged via `WeightedDigraph.toCslibDijkstraInstance_dist_eq`); `Cslib.Algorithms.Lean.BellmanFord.{bellmanFord,distances,bellmanFord_eq_some,isShortestDist_of_bellmanFord_eq_some}` (`CslibFrontier.Algorithms.Lean.BellmanFord.Basic`, used directly to prove `WeightedDigraph.bellmanFord_correct`).

## Statement Correspondence

All declarations below reside in `namespace Papers.arxiv_2408_00899`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Weighted digraph $G = (V, E, \omega)$, walks, distances (L319–365) | `WeightedDigraph`, `WeightedDigraph.Walk`, `WeightedDigraph.walkWeight`, `WeightedDigraph.dist`, `WeightedDigraph.cycleDist` | `Defs` |
| Non-negative weights imply simple shortest paths & cycles (L366) | `WeightedDigraph.exists_isPath_dist_eq`, `WeightedDigraph.exists_isCycle_cycleDist_eq`, `WeightedDigraph.isPath_of_min_weight_min_length`, `WeightedDigraph.isCycle_of_min_weight_min_length` | `Defs` |
| Source-splitting reduction $G \mapsto G'$, Figure 1 (L608–660) | `WeightedDigraph.splitSource`, `WeightedDigraph.splitSource_inNeighbors_source_empty`, `WeightedDigraph.splitSource_dist_eq_cycleDist` | `Defs` |
| Algorithm 1: Dijkstra's algorithm (L368–405) | `WeightedDigraph.dijkstraRun_correct`, `WeightedDigraph.dijkstra_literal_init_counterexample`, `WeightedDigraph.toCslibDijkstraInstance_dist_eq` | `SSSPAlgorithms` |
| Algorithm 2 & 3: `Relax` & `Path` reconstruction (L415–455) | `WeightedDigraph.relaxWithPred_spec`, `WeightedDigraph.IsShortestPathPredTree`, `WeightedDigraph.exists_isShortestPathPredTree`, `WeightedDigraph.reconstructPath_correct` | `SSSPAlgorithms` |
| Algorithm 4: Bellman-Ford algorithm (L458–487) | `WeightedDigraph.bellmanFord_eq_some`, `WeightedDigraph.bellmanFord_correct` | `SSSPAlgorithms` |
| Yen / Bannister-Eppstein $\lceil |V|/2 \rceil$-pass optimization (L489–502) | `WeightedDigraph.forwardEdges_disjoint_backwardEdges`, `WeightedDigraph.forwardEdges_union_backwardEdges`, `WeightedDigraph.relaxFrom_eq_self_of_inactive`, `WeightedDigraph.yenPass_correct` | `SSSPAlgorithms` |
| Algorithm 5: $\Delta$-stepping algorithm (L504–570) | `WeightedDigraph.exists_deltaInner_empty`, `WeightedDigraph.deltaSteppingRun_correct`, `WeightedDigraph.deltaStepping_literal_nontermination_counterexample`, `ssspAlgorithms_nondegenerate_witness` | `DeltaStepping` |
| Dual SSSP linear program (L574–584) | `WeightedDigraph.IsSSSPLPFeasible`, `WeightedDigraph.ssspLP_opt_eq_dist`, `WeightedDigraph.ssspLP_unique_optimum`, `WeightedDigraph.ssspLP_tight_walk_is_shortest`, `WeightedDigraph.ssspLP_tight_path_exists` | `SSSPLinearPrograms` |
| Primal SSSP ILP for $s \neq t$ (L586–595) | `WeightedDigraph.IsSSSPILPFeasible`, `WeightedDigraph.ssspILP_opt_eq_dist`, `WeightedDigraph.ssspILP_feasible_iff` | `SSSPLinearPrograms` |
| Primal shortest-cycle ILP for $s = t$ & split equivalence (L598–660) | `WeightedDigraph.IsCycleILPFeasible`, `WeightedDigraph.cycleILP_opt_eq_cycleDist`, `WeightedDigraph.cycleILP_feasible_iff`, `WeightedDigraph.cycleILP_eq_splitSource_ssspILP`, `ssspLP_and_ILP_nondegenerate_witness` | `SSSPLinearPrograms` |
| CSP problem, simplicity & source splitting (L665–669) | `DelayedDigraph`, `DelayedDigraph.cspDist`, `DelayedDigraph.cspCycleDist`, `DelayedDigraph.exists_isPath_cspDist_eq`, `DelayedDigraph.exists_isCycle_cspCycleDist_eq`, `DelayedDigraph.splitSource_cspDist_eq_cspCycleDist` | `ConstrainedShortestPath` |
| Figure 2: failure of naive optimal substructure (L670–691) | `fig2Graph`, `fig2_naive_substructure_counterexample` | `ConstrainedShortestPath` |
| Parameterized optimal substructure & integer-delay DP recurrence (L693–700) | `DelayedDigraph.csp_prefix_optimal`, `NatDelayedDigraph.natCspDist_recurrence` | `ConstrainedShortestPath` |
| CSP integer linear programs (L790–800) | `DelayedDigraph.IsCSPCycleILPFeasible`, `DelayedDigraph.cspCycleILP_opt_eq_cspCycleDist`, `DelayedDigraph.IsCSPPathILPFeasible`, `DelayedDigraph.cspPathILP_opt_eq_cspDist` | `ConstrainedShortestPath` |
| Algorithm 6: Constrained Bellman-Ford (L704–739) | `NatDelayedDigraph.cspBellmanFordRun_correct`, `NatDelayedDigraph.cspBellmanFord_literal_counterexample` | `CSPAlgorithms` |
| Algorithm 7: Constrained Dijkstra (L745–788) | `NatDelayedDigraph.delayExpandedGraph_dist_eq`, `NatDelayedDigraph.cspDijkstraRun_correct`, `NatDelayedDigraph.cspDijkstra_earlyBreak_optimal`, `NatDelayedDigraph.cspDijkstra_literal_earlyBreak_counterexample`, `csp_nondegenerate_witness` | `CSPAlgorithms` |
| Algorithm 8: $k$-shortest walks Dijkstra variant (L805–849) | `WeightedDigraph.ksp_distinctness`, `WeightedDigraph.ksp_length_bound`, `WeightedDigraph.ksp_work_bound`, `WeightedDigraph.kspRun_correct`, `WeightedDigraph.kspRun_sum_le_of_injective` | `KShortestPaths` |
| First $k$-shortest-paths ILP & Figure 3 ambiguity (L851–891) | `WeightedDigraph.IsKSPFirstILPFeasible`, `fig3Graph`, `fig3_two_distinct_walks_same_edges` | `KShortestPathsIP` |
| Second step-indexed $k$-shortest-paths IP (L893–905) | `WeightedDigraph.IsKSPSecondIP`, `WeightedDigraph.kspSecondIP_opt_eq_kspSum`, `kspSecondIP_literal_counterexample`, `ksp_nondegenerate_witness` | `KShortestPathsIP` |

## Formalization Notes

Each note below concerns a literal pseudo-code or constraint statement in the compiled source
(`main.tex`, `arXiv:2408.00899`) that does not hold as written; in
every case a minimal repair restores the intended theorem and both the counterexample and the
repaired theorem are proved under standard Lean axioms.

1. **Algorithm 1 initialization (`main.tex:379`, `arXiv:2408.00899`)**: The sketch initializes the
   settled set to $S \gets \{s\}$ before entering the loop `while S ≠ V` that pops a minimum-distance
   vertex from $V \setminus S$. Because $s$ is already in $S$, its outgoing edges are never relaxed
   and all other reachable vertices remain at $+\infty$.
   - Counterexample: `Papers.arxiv_2408_00899.WeightedDigraph.dijkstra_literal_init_counterexample`
     (on the 2-vertex digraph $0 \to 1$ of weight $1$).
   - Repair: initializing $S \gets \emptyset$ yields exact shortest-path distances for all vertices
     (`Papers.arxiv_2408_00899.WeightedDigraph.dijkstraRun_correct`), verified jointly with the
     other Section I algorithms in `Papers.arxiv_2408_00899.ssspAlgorithms_nondegenerate_witness`.

2. **Algorithm 5 ($\Delta$-stepping) `RelaxRequests` guard (`main.tex:528-541`, `arXiv:2408.00899`)**:
   In the literal `RelaxRequests` routine, after assigning `d[v] ← min(d[v], d[u] + ω(u, v))`,
   vertex $v$ is unconditionally removed from its old bucket and inserted into
   $B[\lfloor d[v]/\Delta \rfloor]$ even when `d[v]` did not strictly decrease. On a 2-vertex
   positive-weight cycle with light edges, the inner `while B[i] ≠ ∅` loop re-populates `B[0]` at
   every iteration and never terminates.
   - Counterexample:
     `Papers.arxiv_2408_00899.WeightedDigraph.deltaStepping_literal_nontermination_counterexample`
     (2-vertex cycle $0 \leftrightarrow 1$ with weight $1$ and $\Delta = 2$).
   - Repair: guarding the update and bucket re-insertion with strict improvement
     `d[u] + ω(u, v) < d[v]` (as in Meyer and Sanders 2003) ensures finite inner-loop termination
     (`Papers.arxiv_2408_00899.WeightedDigraph.exists_deltaInner_empty`) and exact correctness for
     every $\Delta > 0$ (`Papers.arxiv_2408_00899.WeightedDigraph.deltaSteppingRun_correct`).

3. **Algorithm 6 (Constrained Bellman-Ford) delay indexing (`main.tex:727-730`, `arXiv:2408.00899`)**:
   In the inner loop over $\ell = 1, \dots, D$, the literal pseudo-code sets
   `delay ← ℓ - d(u, v)` and relaxes into `d[v][delay]` using `d[k][delay]` (where `k` is an
   unbound typo for `u` and the target/source columns `ℓ` and `delay` are swapped relative to the
   recurrence at `main.tex:697-700`). Even after replacing `k` by `u`, updating `d[v][ℓ - d(u,v)]`
   from `d[u][ℓ - d(u,v)]` assigns finite weight to the target at delay budget `0` on a single edge
   of positive delay.
   - Counterexample:
     `Papers.arxiv_2408_00899.NatDelayedDigraph.cspBellmanFord_literal_counterexample` (on the
     2-vertex graph $0 \to 1$ with weight $1$, delay $1$, and budget $D = 1$).
   - Repair: relaxing `d[v][ℓ]` from `d[u][ℓ - d(u, v)] + ω(u, v)` (with $n$ outer rounds per
     column so zero-delay edges are handled uniformly) matches the recurrence
     `NatDelayedDigraph.natCspDist_recurrence` and computes exact constrained shortest-path
     distances (`Papers.arxiv_2408_00899.NatDelayedDigraph.cspBellmanFordRun_correct`).

4. **Algorithm 7 (Constrained Dijkstra) queue order and early exit (`main.tex:753, 769, 774, 781`, `arXiv:2408.00899`)**:
   The literal sketch pops pairs `(delay, u)` from a min-heap ordered primarily by `delay` and
   immediately breaks on the first extraction with `u = s'`, while also repeating the `d[k][delay]`
   typo at `main.tex:781`. On a graph where a heavier low-delay path competes with a lighter
   higher-delay path still within budget $D$, popping by `delay` first causes the algorithm to
   return the suboptimal weight.
   - Counterexample:
     `Papers.arxiv_2408_00899.NatDelayedDigraph.cspDijkstra_literal_earlyBreak_counterexample`
     (on the 3-vertex diamond with paths of `(weight, delay) = (10, 1)` vs `(2, 2)` under $D = 2$).
   - Repair: running standard Dijkstra ordered by path weight on the delay-expanded graph
     `NatDelayedDigraph.delayExpandedGraph` computes exact distances for all $(v, \ell)$ with
     $\ell \le D$ (`Papers.arxiv_2408_00899.NatDelayedDigraph.cspDijkstraRun_correct`), and
     under this weight-first order the first extraction of any state $(s', \ell)$ indeed achieves
     the exact optimal value `G.natCspDist s s' D`
     (`Papers.arxiv_2408_00899.NatDelayedDigraph.cspDijkstra_earlyBreak_optimal`, witnessed
     jointly in `Papers.arxiv_2408_00899.csp_nondegenerate_witness`).

5. **Second $k$-shortest-paths integer program monotonicity constraint (`main.tex:899`, `arXiv:2408.00899`)**:
   In the step-indexed IP for $k$ shortest walks of length at most $k$, the literal constraint
   $\sum_{e \in E} (x^{(i+1,j)}_e - x^{(i,j)}_e) \ge 0$ for all $1 \le i < k$ requires the active
   step count to be non-decreasing with $i$. Together with $\sum_{e \in E} x^{(1,j)}_e = 1$
   (`main.tex:897`), this forces every walk $j$ to take an edge at every step $1, \dots, k$,
   making the IP infeasible whenever fewer than $k$ distinct walks of exact length $k$ exist even
   though $k$ shorter walks of length $\le k$ exist.
   - Counterexample: `Papers.arxiv_2408_00899.kspSecondIP_literal_counterexample` (on the 3-vertex
     fork $0 \to 1$, $0 \to 2$ with $k = 2$, where two length-$1$ walks exist but zero length-$2$
     walks exist).
   - Repair: reversing the monotonicity direction to
     $\sum_{e \in E} (x^{(i,j)}_e - x^{(i+1,j)}_e) \ge 0$ (`WeightedDigraph.IsKSPSecondIP`,
     allowing walks to terminate after any step $1 \le L \le k$) yields exact equivalence between
     the step-indexed IP optimum and the total weight of the $k$ shortest positive-length walks
     computed by Algorithm 8 (`Papers.arxiv_2408_00899.WeightedDigraph.kspSecondIP_opt_eq_kspSum`,
     witnessed jointly in `Papers.arxiv_2408_00899.ksp_nondegenerate_witness`).
