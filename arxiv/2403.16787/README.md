# Local Search and Trajectory Metaheuristics for the Flexible Job Shop Scheduling Problem with Sequencing Flexibility and Position-Based Learning Effect

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kennedy A. G. Araújo, Ernesto G. Birgin, and Débora P. Ronconi**, *"Local search and trajectory metaheuristics for the flexible job shop scheduling problem with sequencing flexibility and position-based learning effect"*, `arXiv:2403.16787v1`.

## Formalization Notes

The notes below record two pseudocode boundary-condition statement discrepancies encountered while
formalizing Kennedy A. G. Araújo, Ernesto G. Birgin, and Débora P. Ronconi, *"Local search and
trajectory metaheuristics for the flexible job shop scheduling problem with sequencing flexibility
and position-based learning effect"*, `arXiv:2403.16787v1`
(`arbro2024.tex`), together with their compiling witnesses on
genuine carriers and the corresponding formal specifications.

### 1. Ready-Operation Domain of `c^{\max}` in Algorithm 11 (`RandomizedECT`)

- **Source location**: Section 3.2, Algorithm 11 (`\label{algo11}`,
  `arbro2024.tex`, lines 524 and 536–543 of `arXiv:2403.16787v1`),
  compared with the prose specification in Section 3.2 (line 431).
- **Note**: Line 524 initializes $r^{\mathrm{op}}_v \gets +\infty$ for every
  operation $v \in \mathcal{O}$, and lines 531–535 finite-update $r^{\mathrm{op}}_v$ only for
  ready operations $v \in \Pi$ whose precedence predecessors have all already been scheduled
  ($\Pi \cap \{i \mid (i, v) \in A\} = \emptyset$). Lines 536–543 then write
  $c_{v,k} \gets \max(r^{\mathrm{op}}_v, r^{\mathrm{mac}}_k) + \psi(p_{v,k}, g_k)$ and
  $c^{\max} \gets \max \{ c_{v,k} \mid v \in \Pi, k \in \mathcal{F}_v \}$ across all unscheduled
  operations $v \in \Pi$. Whenever any unscheduled operation $v \in \Pi$ still has an unscheduled
  precedence predecessor, $r^{\mathrm{op}}_v = +\infty$ gives $c_{v,k} = +\infty$ and hence
  $c^{\max} = +\infty$, collapsing the restricted candidate threshold
  $c^{\min} + \alpha(c^{\max} - c^{\min})$ for $\alpha > 0$.
- **Compiling witness on genuine carriers**: In
  `Papers/arxiv_2403_16787/ConstructiveHeuristics.lean`,
  `Papers.arxiv_2403_16787.sup'_unscheduledPairs_unguardedCandCompTime_eq_top` and
  `Papers.arxiv_2403_16787.sup'_unguardedCandCompTime_exampleDAGInstance` evaluate the literal
  `WithTop ℤ` completion time `unguardedCandCompTime` on the well-formed 3-operation, 2-machine
  instance `exampleDAGInstance` (with precedence arc $0 \to 2$) at the initial dispatch step,
  proving that the supremum over all unscheduled eligible pairs equals `⊤` (`+∞`) whereas the
  ready-pair maximum `ectMaxComp` equals `500`.
- **Formalization resolution**: Following the prose specification of candidate operations that can
  be scheduled next (Section 3.2, line 431, matching `E` in Algorithm 10, lines 489–494),
  `Papers.arxiv_2403_16787.ectMinComp`, `Papers.arxiv_2403_16787.ectMaxComp`, and
  `Papers.arxiv_2403_16787.ectRCL` range over ready eligible operation-machine pairs
  `readyPairs I U`.

### 2. Empty Admissible Move Selection in Algorithm 12 (`Tabu Search`)

- **Source location**: Section 3.3, Algorithm 12 (`\label{algo12}`,
  `arbro2024.tex`, lines 586–629 of `arXiv:2403.16787v1`).
- **Note**: Each outer iteration of Algorithm 12 initializes
  $C'_{\max} \gets +\infty$ (line 586) and updates the candidate solution
  $(G', f', w', \mathcal{P}', C'_{\max})$ and selected pair $(v', k')$ on lines 610–614 only when a
  candidate relocation $(v, k, \gamma)$ in the inspected reduced neighborhood satisfies
  $(C^+_{\max} < C'_{\max} \text{ and } (v, k) \notin \mathcal{T})$ or
  $C^+_{\max} < \min\{C'_{\max}, C^\star_{\max}\}$. Lines 619–629 then unconditionally insert
  $(v', k')$ into $\mathcal{T}$ and assign the next iterate from $(G', f', w', \mathcal{P}')$.
  However, under a positive tabu capacity $t_{\max} \ge 1$, every move $(v, k, \gamma)$ in the
  reduced neighborhood can simultaneously satisfy $(v, k) \in \mathcal{T}$ and
  $C^+_{\max} \ge C^\star_{\max}$, in which case lines 612–613 never execute during that iteration
  and $(G', f', w', Q', \mathcal{P}', v', k')$ remain unassigned ($C'_{\max} = +\infty$).
- **Compiling witness on genuine carriers**: In `Papers/arxiv_2403_16787/TabuSearch.lean`,
  `Papers.arxiv_2403_16787.isWellFormed_tabuExhaustionInstance`,
  `Papers.arxiv_2403_16787.reducedMoves_tabuExhaustionSchedule`,
  `Papers.arxiv_2403_16787.croppedMoves_tabuExhaustionSchedule`, and
  `Papers.arxiv_2403_16787.bestTabuMove_step1_tabuExhaustion_eq_none` construct a well-formed
  2-operation, 2-machine instance `tabuExhaustionInstance` (full routing flexibility, positive
  processing times $p_{0,k} = 1$ and $p_{1,k} = 10$, acyclic precedence $0 \to 1$, and learning
  rate $\alpha = 12$) together with the feasible optimal schedule `tabuExhaustionSchedule`
  ($C_{\max} = 100$) whose reduced and cropped neighborhoods both equal the singleton
  $\{(0, 0, 1)\}$. For every tabu-list capacity $t_{\max} \ge 1$ (including the calibrated value
  $t_{\max} = \lceil (2 + 2) \times 0.9 \rceil = 4$), iteration 1 places $(0, 0)$ in $\mathcal{T}$
  while retaining `tabuExhaustionSchedule` ($C^\star_{\max} = 100$), and at iteration 2
  `bestTabuMove` evaluates to `none`.
- **Formalization resolution**: `Papers.arxiv_2403_16787.bestTabuMove` returns an explicit
  `Option (RelocationMove O F)`, and `Papers.arxiv_2403_16787.tabuSearchStep` updates the
  working schedule, incumbent schedule, and tabu list whenever `bestTabuMove = some m` while
  retaining the current feasible state when `bestTabuMove = none` (and proved in
  `Papers.arxiv_2403_16787.exists_bestTabuMove_eq_some_of_lt` to return `some m_star` whenever
  any neighborhood move is non-tabu or strictly improves $C^\star_{\max}$).

## Source & Attribution

- **Title**: *Local search and trajectory metaheuristics for the flexible job shop scheduling problem with sequencing flexibility and position-based learning effect*
- **Author(s)**: Kennedy A. G. Araújo, Ernesto G. Birgin, Débora P. Ronconi (University of São Paulo, São Paulo, Brazil)
- **Copyright**: Copyright © 2024 Kennedy A. G. Araújo, Ernesto G. Birgin, Débora P. Ronconi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16787 (`arXiv:2403.16787v1`); arXiv `math.OC` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2403_16787.lean` and `Papers/arxiv_2403_16787/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.16787v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, solution-digraph representations, graph algorithms, neighborhood-reduction theorems, zero-learning vs. learning-effect analyses (including the concrete counterexample in Figures 1 and 2), six local-search variations and their exact iterate-equivalence theorems in Sections 2 and 4.1, and constructive heuristics and trajectory metaheuristics in Section 3 (Algorithms 1–13, together with the reduced-neighborhood and cropped-neighborhood specializations in Section 4.2) of `arXiv:2403.16787v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorem axioms or unproved conjecture hypotheses:

- **FJS-SF-LE Model, Solution Digraphs, and Critical-Walk Dynamic Programming**:
  - Rounded position-based learning function $\psi_\alpha(p, r) = \lfloor 100 p / r^\alpha + 1/2 \rfloor$ (`learningTime`) with nonnegativity, processing-time monotonicity, and position antitonicity (`learningTime_antitone_pos`).
  - Problem instances (`FJSInstance`, `FJSInstance.IsWellFormed`) with routing flexibility, arbitrary directed acyclic operation precedences, and position-based learning rate, together with augmented solution digraphs on `Bool ⊕ O` (`baseDigraph`, `machineDigraph`, `solutionDigraph`), schedule feasibility (`Schedule.IsFeasible`), critical paths (`Schedule.IsCriticalPath`), makespan (`Schedule.makespan`), and equivalence with single-pass topological dynamic programming (`Schedule.topoTailLongestDist_sinkNode_eq_makespan`, built on the general vertex-weighted DAG critical-path theory in `PaperLib.Combinatorics.Digraph.CriticalPath`).
- **Operation Removal, DFS/Topological Reachability, and Exact Cycle-Free Reinsertion (Algorithms 1–5)**:
  - Fuel-bounded forward DFS (`dfsReachable`, `mem_dfsReachable_iff`) and simultaneous post-order topological sort with target-ancestor propagation (`dfsTopoAndReaches`, `isTopologicalOrder_dfsTopoAndReaches`, `mem_dfsTopoAndReaches_iff`).
  - Operation removal (`Schedule.removeQueues`, `Schedule.reducedDigraph`, `Schedule.reducedWeight`), reduced critical-walk length $\xi$ (`Schedule.reducedCriticalLength`), last critical queue position $\tau_k$ (`Schedule.lastCriticalPos`, `Schedule.lastCriticalPos_le_iff`), operation reinsertion (`Schedule.insertSchedule`), and the necessary-and-sufficient interval condition $\underline{\gamma} + 1 \le \gamma \le \bar{\gamma}$ for acyclicity and schedule feasibility (`Schedule.lowerGamma_lt_upperGamma`, `Schedule.isAcyclic_insertSchedule_iff`, `Schedule.isFeasible_insertSchedule_iff`).
- **Exact Neighborhood Reduction, Zero-Learning Baseline, and Figures 1–2 Counterexample**:
  - Exact neighborhood reduction theorem (`Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos`, `Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt`): whenever $\xi \ge C_{\max}$ and $\gamma > \tau_\kappa$, reinserting $v$ at $(\kappa, \gamma)$ yields makespan at least $\xi \ge C_{\max}$ and therefore cannot strictly improve the current solution.
  - Classical zero-learning critical-path lower bound (`Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning`): at learning rate $\alpha = 0$, relocating any operation absent from a critical path cannot strictly reduce the makespan.
  - Position-based learning counterexample from Figures 1 and 2 (`fig1Instance`, `fig2aSchedule`, `fig2bSchedule`, `counterexample_learning_noncritical_relocation`): on the 5-operation, 2-machine instance at $\alpha = 1$, relocating non-critical operation $2$ (`1 : Fin 5`) from machine $1$ to position $2$ on machine $2$ produces a feasible schedule and strictly decreases the makespan from $658$ to $528$.
- **Six Local-Search Variations and Exact Reduced-vs.-Full Iterate Equivalence (Algorithm 6 & Section 4.1)**:
  - Full (`Schedule.fullMoves`), reduced (`Schedule.reducedMovesWith`, `Schedule.reducedMoves`), and cropped (`Schedule.croppedMovesWith`, `Schedule.croppedMoves`) relocation neighborhoods, proving that `croppedMovesWith` strictly misses an improving move on `fig2aSchedule` (`croppedMovesWith_misses_improving_move_fig2a`).
  - Best-improvement and first-improvement local search (`bestImprovementLocalSearch`, `firstImprovementLocalSearch`, all six Section 4.1 variations, and `localSearch`), finite convergence to locally optimal schedules, full-neighborhood local optimality of `localSearch` (`isLocallyOptimal_localSearch`), and exact equality of every iterate and active iteration count between reduced and full neighborhoods (`bestImprovementIter_reduced_eq_full`, `firstImprovementIter_reduced_eq_full`, `bestImprovementSteps_reduced_eq_full`, `firstImprovementSteps_reduced_eq_full`).
- **Constructive Dispatching Heuristics and Trajectory Metaheuristics (Algorithms 7–13 & Section 4.2)**:
  - `RandomizedEST`, `EST`, `RandomizedECT`, `ECT`, and `bestConstructiveInit` (Algorithms 10–11; feasibility across all finite acyclic instances with nonempty eligible machine sets, chronological topological ordering, and universal feasibility `exists_isFeasible_schedule`).
  - Random cycle-free relocation perturbation `perturbStep` / `perturbIter` (Algorithm 8) and Simulated Annealing `simulatedAnnealing` (Algorithm 13; Metropolis Boltzmann acceptance probability properties, geometric cooling schedule `saCoolIter`, feasibility invariance, and incumbent makespan antitonicity).
  - Iterated Local Search `iteratedLocalSearch`, `ilsReduced` (`ILS-RN`), `ilsCropped` (`ILS-CN`), and `ilsFull` (Algorithm 7; feasibility, incumbent makespan antitonicity, full-neighborhood local optimality of `ilsReduced` after $\ge 1$ iteration, and exact equivalence `ilsReduced_eq_ilsFull`).
  - Greedy Randomized Adaptive Search Procedure `graspOpt`, `grasp`, `graspReduced` (`GRASP-RN`), `graspCropped` (`GRASP-CN`), and `graspFull` (Algorithm 9; `WithTop ℤ` $+\infty$ initialization, feasibility, exact minimum-over-restarts makespan characterization, full-neighborhood local optimality of `graspReduced`, and exact equivalence `graspReduced_eq_graspFull`).
  - Tabu Search `tabuSearch`, `tsReduced` (`TS-RN`), `tsCropped` (`TS-CN`), and `tsFull` (Algorithm 12; bounded `Nodup` tabu-list invariants for `tabuPush`, algebraic equivalence of the aspiration condition `tabuCondition_iff`, feasibility, incumbent antitonicity, and aspiration improvement `makespan_best_tabuSearchStep_le_of_lt`).

Empirical C++ benchmark tables (Tables 1–17), `irace` parameter-tuning runs, Wilcoxon signed-rank test tables, and CPU-time convergence plots (Figures 3–4) in Section 4 are empirical experimental measurements outside theorem scope; see `## Formalization Notes` for two pseudocode boundary-condition notes in Algorithms 11 and 12.

## Section-to-Module Mapping

| Source Section (`arXiv:2403.16787v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General DAG Critical Walks & Topological DP (Cormen et al. §22.2, §24.2; Algorithm 4 foundation) | `PaperLib/Combinatorics/Digraph/CriticalPath.lean` | `Digraph.walkVertexWeight`, `Digraph.IsCriticalWalk`, `Digraph.IsAcyclic.finite_arrowWalk`, `Digraph.longestWalkWeight`, `Digraph.criticalWalkWeight`, `Digraph.topoLongestDist`, `Digraph.topoTailLongestDist` |
| Section 2 (FJS-SF-LE Instance, Learning Function, Solution Digraph, Makespan) | `Papers/arxiv_2403_16787/Defs.lean` | `learningTime`, `learningTime_antitone_pos`, `FJSInstance`, `FJSInstance.IsWellFormed`, `baseDigraph`, `machineDigraph`, `solutionDigraph`, `Schedule`, `Schedule.IsFeasible`, `Schedule.IsCriticalPath`, `Schedule.makespan`, `Schedule.topoTailLongestDist_sinkNode_eq_makespan` |
| Section 2, Algorithms 1–4 (`RemoveOp`, `TopologicalSort+`, `DFS`, `CriticalPath`) | `Papers/arxiv_2403_16787/OperationRelocation.lean` | `dfsReachable`, `mem_dfsReachable_iff`, `dfsTopoAndReaches`, `isTopologicalOrder_dfsTopoAndReaches`, `mem_dfsTopoAndReaches_iff`, `Schedule.removeQueues`, `Schedule.reducedDigraph`, `Schedule.reducedWeight`, `Schedule.reducedCriticalLength`, `Schedule.lastCriticalPos` |
| Section 2, Algorithm 5 & Cycle-Free Bounds (`InsertOp`, $\underline{\gamma}$, $\bar{\gamma}$) | `Papers/arxiv_2403_16787/CycleFreeInsertion.lean` | `Schedule.insertQueues`, `Schedule.insertSchedule`, `Schedule.lowerGamma`, `Schedule.upperGamma`, `Schedule.lowerGamma_lt_upperGamma`, `Schedule.isAcyclic_insertSchedule_iff`, `Schedule.isFeasible_insertSchedule_iff`, `RelocationMove`, `Schedule.applyMove` |
| Section 2, Exact Neighborhood Reduction, $\alpha = 0$ Baseline & Figures 1–2 | `Papers/arxiv_2403_16787/NeighborhoodReduction.lean` | `Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos`, `Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt`, `Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning`, `fig1Instance`, `fig2aSchedule`, `fig2bSchedule`, `counterexample_learning_noncritical_relocation` |
| Section 2 (Algorithm 6) & Section 4.1 (Six Local Search Variations & Iterate Equivalence) | `Papers/arxiv_2403_16787/LocalSearch.lean` | `Schedule.fullMoves`, `Schedule.reducedMoves`, `Schedule.croppedMoves`, `croppedMovesWith_misses_improving_move_fig2a`, `Schedule.IsLocallyOptimal`, `bestImprovementLocalSearch`, `firstImprovementLocalSearch`, `localSearch`, `isLocallyOptimal_localSearch`, `bestImprovementIter_reduced_eq_full`, `firstImprovementIter_reduced_eq_full` |
| Section 3.2, Algorithms 10–11 (`RandomizedEST`, `RandomizedECT`, `EST`, `ECT`) | `Papers/arxiv_2403_16787/ConstructiveHeuristics.lean` | `readyOps`, `readyPairs`, `estRCL`, `estRCL_nonempty`, `ectRCL`, `ectRCL_nonempty`, `randomizedEST`, `randomizedECT`, `deterministicEST`, `deterministicECT`, `isFeasible_randomizedEST`, `isFeasible_randomizedECT`, `exists_isFeasible_schedule`, `sup'_unguardedCandCompTime_exampleDAGInstance` |
| Section 3.1 (`Perturb`, Algorithm 8) & Section 3.4 (`SA`, Algorithm 13) | `Papers/arxiv_2403_16787/SimulatedAnnealing.lean` | `bestConstructiveInit`, `makespan_bestConstructiveInit_eq_min`, `PerturbChoice`, `perturbStep`, `perturbIter`, `isFeasible_perturbIter`, `saAcceptProb`, `saAcceptProb_strictMono_temp`, `saCoolIter`, `simulatedAnnealing`, `isFeasible_best_simulatedAnnealing`, `makespan_simulatedAnnealing_le_bestConstructiveInit` |
| Section 3.1 (`ILS`, Algorithm 7) & Section 4.2 (`ILS-RN`, `ILS-CN`) | `Papers/arxiv_2403_16787/IteratedLocalSearch.lean` | `ValidPerturbBounds`, `ILSState`, `ilsStep`, `ilsIter`, `iteratedLocalSearch`, `ilsReduced`, `ilsCropped`, `ilsFull`, `isFeasible_best_iteratedLocalSearch`, `isLocallyOptimal_best_iteratedLocalSearch_succ`, `isLocallyOptimal_best_ilsReduced_succ`, `ilsReduced_eq_ilsFull` |
| Section 3.2 (`GRASP`, Algorithm 9) & Section 4.2 (`GRASP-RN`, `GRASP-CN`) | `Papers/arxiv_2403_16787/Grasp.lean` | `graspInitSchedule`, `graspCandidate`, `graspOpt`, `graspOptMakespan`, `grasp`, `graspReduced`, `graspCropped`, `graspFull`, `isFeasible_grasp`, `isLocallyOptimal_graspReduced`, `makespan_grasp_le_graspCandidate`, `graspReduced_eq_graspFull` |
| Section 3.3 (`TS`, Algorithm 12) & Section 4.2 (`TS-RN`, `TS-CN`) | `Papers/arxiv_2403_16787/TabuSearch.lean` | `tabuPush`, `nodup_tabuPush`, `length_tabuPush_le`, `tabuCondition_iff`, `Schedule.IsTabuAdmissible`, `bestTabuMove`, `tabuSearchStep`, `tabuSearch`, `tsReduced`, `tsCropped`, `makespan_best_tabuSearchStep_le_of_lt`, `tabuExhaustionInstance`, `bestTabuMove_step1_tabuExhaustion_eq_none` |
