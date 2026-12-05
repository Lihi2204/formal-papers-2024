# Formalization of *A Matheuristic Multi-Start Algorithm for a Novel Static Repositioning Problem in Public Bike-Sharing Systems* (`arXiv:2407.17635v1`)

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified while formalizing
Julio-Mario Daza-Escorcia and David Álvarez-Martínez, *A Matheuristic Multi-Start Algorithm for a
Novel Static Repositioning Problem in Public Bike-Sharing Systems* (`arXiv:2407.17635v1`,
`MIC2024-JMD.tex`). Each discrepancy cites the exact compiled LaTeX
location, includes a compiling Lean 4 counterexample on genuine domain carriers satisfying all
standing assumptions of the paper, and points to the amended statement proved in
`Papers/arxiv_2407_17635/`.

---

### 1. Phase I Damaged-Bike Lookahead Capacity Overcount Under Retroactive Depot Withdrawal

- **Compiled source location (`arXiv:2407.17635v1`)**: `MIC2024-JMD.tex`, Section 5, lines 214–225 (`\label{eq:b_candidate}` and
  `\label{eq:a_candidate}`) and line 241.
- **Note**:
  For a deficit candidate station $v \in F \cap \bar{V}_{def}$, Equation
  sets $\beta_v = \min\{\bar{p}^l + \min\{\bar{p}^l_0, \bar{k}^l\}, |\bar{d}_v|\}$, where any excess
  $\Delta = \beta_v - \bar{p}^l > 0$ represents operative bikes retroactively picked up at the last
  depot visit and immediately unloaded at $v$ (line 241). After unloading $\beta_v$ operative bikes
  at $v$, the operative load on vehicle $l$ becomes $\bar{p}^l - \min\{\bar{p}^l, \beta_v\} = 0$
  (never negative), freeing $\min\{\bar{p}^l, \beta_v\}$ slots that were occupied on vehicle $l$
  prior to $v$. Equation, however, writes
  $$\alpha_v = \min\{k^l - \bar{p}^l - \bar{a}^l + \beta_v, \; \bar{a}_v\} \qquad (v \in F \cap \bar{V}_{def}),$$
  which adds the full $\beta_v$ rather than $\min\{\bar{p}^l, \beta_v\}$. Whenever
  $\beta_v > \bar{p}^l$ and $\bar{a}_v > k^l - \bar{a}^l$, this formula assigns a damaged-bike
  pickup $\alpha_v$ such that the post-visit vehicle load $\bar{a}^l + \alpha_v$ exceeds the
  vehicle capacity $k^l$.
- **Lean counterexample (`RandomizedMultiStart.lean`)**:
  - `Papers.arxiv_2407_17635.RMSState.literalMoveDam_exceeds_vehicleCap_witness` constructs a well-posed
    3-station, heterogeneous 2-vehicle instance (`Fin 3`, `Fin 2`, capacities `k^0 = 5` and
    `k^1 = 3`, strictly positive off-diagonal travel times, depot initial stock `p_0 = 2`) and
    valid initial state (`\bar{p}^0 = 0`, `\bar{a}^0 = 0`, `\bar{k}^0 = 5`) at deficit station `1`
    (`\bar{d}_1 = -4`, `\bar{a}_1 = 6`, `c_1 = 12`) on which `literalMoveDam` yields
    $\alpha_1 = 6 > 5 = k^0$.
- **Amended statements (`RandomizedMultiStart.lean`)**:
  - `Papers.arxiv_2407_17635.RMSState.moveDam` replaces $+\beta_v$ by $+\min\{\bar{p}^l, \beta_v\}$ on deficit
    stations, agreeing identically with `literalMoveDam` whenever $\beta_v \le \bar{p}^l$
    (`Papers.arxiv_2407_17635.RMSState.literalMoveDam_eq_moveDam_of_le`) and preserving `IsValidState`
    including $\bar{p}^l + \bar{a}^l \le k^l$ (`Papers.arxiv_2407_17635.RMSState.stepStation_isValidState`).

---

### 2. Phase II Variable-Domain Signs and Depot Integrality in Constraints,, and

- **Compiled source location (`arXiv:2407.17635v1`)**: `MIC2024-JMD.tex`, Section 6, lines 271–272 (sign convention: *"taken (+) or
  left (-)"*), line 303, line 311, lines 337–340, lines 345–348, and lines 353–356.
- **Note**:
  1. **Deficit-station operative sign**: Under Section 6's sign convention
     ($x_i^l > 0$ when bikes are loaded onto the vehicle and $x_i^l < 0$ when bikes are unloaded at
     a station) and constraint ($\sum_{l, i \in I_v^l} x_i^l \ge d_v$ for
     $v \in V_{def}$ with $d_v < 0$), delivering operative bikes to a deficit station requires
     $x_i^l \in \mathbb{Z}_{\le 0}$. Constraint instead writes
     $x_i^l \in \mathbb{Z}_+$ for $v \in V_{def}$, preventing any unloading at deficit stations so
     that every deficit station's final imbalance remains at least $|d_v|$.
  2. **Depot damaged-bike sign**: Constraint
     requires $\sum_{i=1}^j y_i^l = 0$ at every depot visit $j \in I_0^l$, while constraints and enforce $y_i^l \ge 0$ at all station visits.
     Unloading collected damaged bikes at the depot therefore requires $y_i^l \in \mathbb{Z}_{\le 0}$
     for $i \in I_0^l$. Constraint instead writes $y_i^l \in \mathbb{Z}_+$ for
     $i \in I_0^l$; because every closed route ends at the depot, a sum of nonnegative integers
     vanishing at the terminal depot stop forces $y_i^l = 0$ identically at every visit along every
     closed active route, preventing any damaged bikes from being collected.
  3. **Depot operative domain**: Constraint specifies
     $x_i^l \in \mathbb{R}$ for depot visits $i \in I_0^l$. When a closed route visits the depot an
     intermediate time (a core feature of the problem), $x_i^l \in \mathbb{R}$ allows fractional
     depot withdrawals and returns (such as $+1/2$ at the initial depot departure and $-1/2$ at an
     intermediate depot visit) even when all station movements are integers.
- **Lean counterexamples (`LoadingModel.lean`, `LoadingExamples.lean`)**:
  - `Papers.arxiv_2407_17635.LoadingPlan.damMove_eq_zero_of_isLiteralFeasible` and
    `Papers.arxiv_2407_17635.LoadingPlan.nodeDamMove_eq_zero_of_isLiteralFeasible` prove that every literally
    feasible plan along closed routes has $y_i^l = 0$ everywhere and removes zero damaged bikes.
  - `Papers.arxiv_2407_17635.LoadingPlan.literal_deficit_no_reduction` proves that every literally feasible
    plan satisfies $|d_v - \sum_{l, i \in I_v^l} x_i^l| \ge |d_v|$ on every $v \in V_{def}$.
  - `Papers.arxiv_2407_17635.LoadingPlan.exists_fractional_depot_isLiteralFeasible_sampleInstance` constructs a
    closed, time-feasible tour on the well-posed 3-station heterogeneous benchmark `sampleInstance`
    with a literally feasible loading plan taking fractional movement $x_0^0 = 1/2 \notin \mathbb{Z}$
    at the depot while all station movements are `0`.
- **Amended statements (`LoadingModel.lean`, `LoadingExamples.lean`)**:
  - `Papers.arxiv_2407_17635.LoadingPlan.IsRepairedDomain` and `Papers.arxiv_2407_17635.LoadingPlan.IsRepairedFeasible`
    set $x_i^l \in \mathbb{Z}_{\le 0}$ on $V_{def}$, $y_i^l \in \mathbb{Z}_{\le 0}$ on $I_0^l$, and
    $x_i^l \in \mathbb{Z}$ on $I_0^l$.
  - `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_isFeasible`,
    `Papers.arxiv_2407_17635.LoadingPlan.loadingObjective_eq_final_l1`,
    `Papers.arxiv_2407_17635.LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine`, and
    `Papers.arxiv_2407_17635.LoadingPlan.exists_optimal_loading` prove lifting to feasible SSBRP solutions,
    exact $\ell^1$ objective equivalence, and existence of an optimal repaired loading plan,
    witnessed on `sampleInstance` by `Papers.arxiv_2407_17635.LoadingPlan.sampleOptimalPlan_beats_trivial`.

---

### 3. Station-Dock Capacity Coupling When Lifting Phase II Loading Plans (`\label{eq:R4}`–`\label{eq:R6}`)

- **Compiled source location (`arXiv:2407.17635v1`)**: `MIC2024-JMD.tex`, Section 3, line 126 (*"Each station $v \in V$ has a capacity (or
  parking docks) $c_v > 0$"*) and Section 6, lines
  306–317 (`\label{eq:R4}`–`\label{eq:R6}`).
- **Note**:
  Section 6's MILP `(6)–(22)` bounds station movements individually via
  ($\sum_{l, i \in I_v^l} x_i^l \le d_v$ on $V_{spl}$),
  ($\sum_{l, i \in I_v^l} x_i^l \ge d_v$ on $V_{def}$), and
  ($\sum_{l, i \in I_v^l} y_i^l \le a_v$ on $V_{dam}$), without a joint dock-capacity constraint
  $(p_v - \sum_{l, i \in I_v^l} x_i^l) + (a_v - \sum_{l, i \in I_v^l} y_i^l) \le c_v$. On a
  deficit station $v \in V_{def}$ where $p_v + a_v \le c_v$ and $q_v \le c_v$ both hold, if
  $q_v + a_v > c_v$ and a vehicle delivers up to $|d_v| = q_v - p_v$ operative bikes without
  removing all $a_v$ damaged bikes, the ending station inventory $\hat{p}_v + \hat{a}_v$ can
  exceed the physical dock capacity $c_v$. Even an optimal `IsRepairedFeasible` minimizer of Phase
  II's objective can exhibit this dock-capacity exceedance when vehicle capacity
  prioritizes operative rebalancing ahead of damaged-bike collection.
- **Lean counterexample (`LoadingExamples.lean`)**:
  - `Papers.arxiv_2407_17635.LoadingPlan.exists_stationCap_violation_of_isRepairedFeasible` constructs a
    well-posed 3-station, heterogeneous 2-vehicle instance (`Fin 3`, `Fin 2`, capacities `k^0 = 6`
    and `k^1 = 3`, strictly positive off-diagonal travel times; station `1` with `c_1 = 10`,
    `p_1 = 2`, `a_1 = 5`, `q_1 = 8`, satisfying `p_1 + a_1 = 7 ≤ 10` and `q_1 = 8 ≤ 10`) and
    closed time-feasible routes (`[none, some 1, some 0, some 2, none]` on vehicle `0`, `[none, none]`
    on vehicle `1`) with an `IsRepairedFeasible` loading plan `P` proved to **globally minimize**
    `loadingObjective` (`obj = 5`) over all `IsRepairedFeasible` plans along those routes while
    yielding $\hat{p}_1 + \hat{a}_1 = 8 + 5 = 13 > 10 = c_1$.
- **Amended statements (`LoadingModel.lean`, `OptimalLoading.lean`, `LoadingExamples.lean`,
  `RMSConstruct.lean`, `Matheuristic.lean`)**:
  - `Papers.arxiv_2407_17635.LoadingPlan.IsCapRepairedFeasible`,
    `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_isFeasible_of_isCapRepairedFeasible`,
    `Papers.arxiv_2407_17635.optimizeSolutionLoading_isFeasible`,
    `Papers.arxiv_2407_17635.rmsConstruct_isFeasible`, and
    `Papers.arxiv_2407_17635.matheuristicRun_ssbrp_optimal_loading_bridge` make the post-repositioning station
    capacity bound `∀ v, finalOper v + finalDam v ≤ stationCap v` explicit when lifting Phase II
    plans to `SSBRPSolution.IsFeasible`.
  - `Papers.arxiv_2407_17635.LoadingPlan.finalOper_add_finalDam_le_stationCap_of_target_add_dam_le` proves that
    whenever `∀ v, stationTarget v + stationInitDam v ≤ stationCap v` holds (as on
    `sampleInstance`), every `IsRepairedFeasible` plan satisfies this bound automatically.

---

### Formalization Notes (Minor Notation Conventions)

- **Damaged station set notation**: Section 3 (`MIC2024-JMD.tex`, line 128) writes
  $V_{ave} = \{v \in V \mid a_v \ge 0\}$ (which equals $V$ since $a_v \ge 0$), whereas Sections 5
  and 6 write $V_{dam} = \{v \in V \mid a_v > 0\}$ (matching constraint `\label{eq:R18b}` on
  $V \setminus V_{dam}$). Both `SSBRPInstance.damagedStations` ($a_v > 0$) and
  `SSBRPInstance.literalDamagedStations` ($a_v \ge 0$, proved equal to `Finset.univ` in
  `literalDamagedStations_eq_univ`) are formalized in `Defs.lean`.
- **Denominator parenthesization in Eq.**: Line 138 writes
  $\sum_{v \in V} w_v |q_v - p_v| + a_v$ in the normalization denominator. Both the parenthesized
  weighted denominator $\sum_{v \in V} w_v (|q_v - p_v| + a_v)$ (`SSBRPSolution.weightedObjective`,
  under which the zero-movement `trivial` baseline normalizes to `1` when $\gamma_d = \gamma_a = 1$,
  proved in `weightedObjective_trivial_eq_one`) and the literal grouping
  $\sum_{v \in V} (w_v |q_v - p_v| + a_v)$ (`SSBRPSolution.literalObjective`, shown to coincide
  when $w_v = 1$ in `weightedObjective_eq_literalObjective_of_weight_one` and to differ for
  non-unit weights in `literalObjective_trivial_ne_one_witness`) are formalized in `Defs.lean`.
- **Reserved depot variable symbol in Section 6**: Line 268 introduces the reserved depot stock
  variable as $b_o^l$ in the bullet list, while constraints,,
  and denote the same variable by $w_0^l$; `LoadingPlan.depotReserved` models
  this single per-vehicle nonnegative integer variable.
- **Table 3 caption wording**: Line 419 captions Table 3 as *"Average
  results from 12 instances for each group of $|V| \in \{10, 20\}$"*, summarizing the 12 parameter
  groups (6 groups for $|V| = 10$ and 6 groups for $|V| = 20$) of 30 instances each ($12 \times 30 =
  360$ instances, line 412).

## Source & Attribution

- **Title**: *A Matheuristic Multi-Start Algorithm for a Novel Static Repositioning Problem in Public Bike-Sharing Systems*
- **Authors**: Julio-Mario Daza-Escorcia and David Álvarez-Martínez
- **Source**: https://arxiv.org/abs/2407.17635 (`arXiv:2407.17635v1`, submitted 2024-07-24; published in *Lecture Notes in Computer Science*, 2024, DOI: `10.1007/978-3-031-62922-8_13`)
- **Copyright**: Copyright © 2024 Julio-Mario Daza-Escorcia and David Álvarez-Martínez, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2407_17635.lean` and `Papers/arxiv_2407_17635/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2407.17635v1` LaTeX manuscript (`MIC2024-JMD.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original authors or licensors.

---

## Scope

Every declaration in `Papers.arxiv_2407_17635` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional
conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 3**: Station-Based Static Bike-sharing
    Repositioning Problem (SSBRP) on the complete directed graph $G_o = (V_o, A_o)$ with node set
    `Option V` (`none` for depot $O$, `some v` for station $v \in V$), heterogeneous fleet $L$,
    depot and station capacities, initial operative and damaged inventories, target ending levels,
    station weights, route time limit $T$, initial imbalance $d_v = p_v - q_v$, disjoint station
    partition $(V_{bal}, V_{pic}, V_{del})$ and damaged station sets, closed routes, loading
    instructions, route/vehicle/inventory feasibility, and the normalized three-term objective under both parenthesized and literal denominators.
  - **Section 4 (`\label{sec:Solution_Methodology}`, Algorithm 1 `\label{alg.Matheuristic}`)**:
    Two-phase matheuristic multi-start state and iteration loop built on
    `Optimization.acceptIfBetter` (`PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch`),
    post-step stopping check `Iter = MaxIter`, monotone objective descent, feasibility preservation,
    end-to-end Phase I/II instantiation with `rmsConstruct` and `optimizeSolutionLoading`, and a
    concrete descent witness on `sampleInstance`.
  - **Section 5 (`\label{sec:Randomized_Multi-Start_Algorithm}`, Algorithm 2 `\label{alg.RMS}`)**:
    Partial route construction state $(\bar{d}_v, \bar{a}_v, \bar{p}^l_0, \bar{p}^l, \bar{a}^l,
    \bar{t}^l, \bar{k}^l)$, residual station subsets $(\bar{V}_{def}, \bar{V}_{spl}, \bar{V}_{bal},
    \bar{V}_{dam})$, time-eligible candidate set $F$, operative and damaged bike movement formulas
    $\beta_v, \alpha_v$ (`\label{eq:b_candidate}`, both literal and
    capacity-safe amended forms), attraction ratio $\rho_v$, restricted
    candidate list $\epsilon \rho_{\max} \le \rho_v \le \rho_{\max}$ nonemptiness, single-vehicle
    loop termination and loading consistency, sequential outer fleet fold `rmsFleetFold` producing
    globally feasible solutions `rmsConstruct`, and concrete verification across all vehicle
    orderings on `sampleInstance`.
  - **Section 6**: Phase II mixed-integer linear
    programming model `(5)–(22)` (`\label{eq:fo}`–`\label{eq:R22}`), structural analysis of the
    literal variable-domain constraints,
    sign-repaired integral formulation `IsRepairedFeasible`, dock-capacity-safe
    `IsCapRepairedFeasible`, automatic nonnegativity of prefix damaged loads between depot visits,
    lifting to globally feasible `SSBRPSolution`s, exact $\ell^1$ reformulation of
    `loadingObjective`, affine equivalence with `weightedObjective`, finite-box existence of optimal
    plans (`exists_optimal_loading`, `exists_optimal_capLoading`), named Phase II solution
    operators (`optimalLoadingPlan`, `optimalCapLoadingPlan`, `optimizeSolutionLoading`), and
    concrete `sampleInstance` witnesses (`sampleOptimalPlan_beats_trivial`).
  - **Section 7**: Parameter grid
    $(\theta, \mu) \in \{0.3, 0.5, 0.8\} \times \{1.0, 1.5, 2.0\}$ with $MaxIter = 500$ and
    $\gamma_d = \gamma_a = \gamma_t = 1$ (Table 2), `timeTerm`
    bounds and objective normalization (`weightedObjective_bounds_of_unit_gammas`), single-bike
    undamaged specialization (`I.IsUndamaged`) matching the Rainer-Harbach et al. (2015) variant,
    relative dual-bound gap `SSBRPSolution.dualGap` (connected to `Optimization.optimalityGap` and
    `Optimization.objectiveRatio`), benchmark difference `SSBRPSolution.benchmarkDiff`, and monotone
    descent under `matheuristicRun`.
- **Outside formalization scope**: C++ and IBM ILOG CPLEX 20.0 empirical runs on the external Palma
  de Mallorca and Vienna benchmark data files cited from Alvarez-Valdes et al. (2016) and
  Rainer-Harbach et al. (2015), which are not included in the `arXiv:2407.17635v1` source archive.

---

## Module Mapping (`MIC2024-JMD.tex` → `Papers/arxiv_2407_17635/`)

| Paper Section / Element | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3, Eq. `\label{FO-SBRP}` | `Papers/arxiv_2407_17635/Defs.lean` | `SSBRPInstance`, `IsWellPosed`, `IsUndamaged`, `initImbalance`, `partition_stations_univ`, `VehicleRoute`, `VehicleLoading`, `SSBRPSolution`, `IsFeasible`, `weightedObjective`, `literalObjective`, `sampleInstance` |
| Section 4, Algorithm 1 | `Papers/arxiv_2407_17635/Matheuristic.lean` | `MatheuristicState`, `matheuristicStep`, `matheuristicRun`, `matheuristicRun_preserves_and_obj_le`, `matheuristicRun_from_empty_feasible_le_first`, `matheuristicRun_ssbrp_optimal_loading_bridge`, `matheuristicRun_sample_witness` |
| Section 5, Algorithm 2, Eqs. `(2)–(4)` | `Papers/arxiv_2407_17635/RandomizedMultiStart.lean` | `RMSState`, `IsValidState`, `moveOper`, `literalMoveDam`, `moveDam`, `ratio`, `filteredCandidates`, `rclCandidates`, `rclCandidates_nonempty_of_filtered_nonempty`, `stepStation_isValidState`, `stepDepot_isValidState`, `closeRoute_isClosed_and_feasible`, `rmsVehicleLoop`, `rmsVehicleLoop_isConsistentLoading` |
| Section 5 Outer Fleet Fold & `sampleInstance` RMS Verification | `Papers/arxiv_2407_17635/RMSConstruct.lean`, `Papers/arxiv_2407_17635/RMSExamples.lean` | `rmsFleetFold`, `rmsVehicleStates`, `rmsRoutes`, `rmsLoadingPlan`, `rmsConstruct`, `rmsRoutes_feasible`, `rmsConstruct_isRouteFeasible`, `rmsLoadingPlan_isRepairedFeasible`, `rmsLoadingPlan_isCapRepairedFeasible`, `rmsConstruct_isFeasible`, `rmsConstruct_sampleInstance_isFeasible` |
| Section 6, MILP `(5)–(22)` | `Papers/arxiv_2407_17635/LoadingModel.lean` | `LoadingPlan`, `loadingObjective`, `IsLiteralFeasible`, `damMove_eq_zero_of_isLiteralFeasible`, `literal_deficit_no_reduction`, `IsRepairedFeasible`, `IsCapRepairedFeasible`, `damLoadAfter_nonneg_of_isRepairedFeasible`, `toSSBRPSolution_isFeasible`, `loadingObjective_eq_final_l1`, `weightedObjective_toSSBRPSolution_eq_affine` |
| Phase II Existence & Solution Refinement Operators | `Papers/arxiv_2407_17635/OptimalLoading.lean` | `exists_optimal_loading`, `optimalLoadingPlan`, `exists_optimal_capLoading`, `optimalCapLoadingPlan`, `damMove_eq_zero_of_isUndamaged`, `optimizeSolutionLoading`, `optimizeSolutionLoading_isFeasible`, `optimizeSolutionLoading_weightedObjective_le_of_plan` |
| Concrete Phase II Counterexamples & Optimal Benchmark Solution | `Papers/arxiv_2407_17635/LoadingExamples.lean` | `exists_fractional_depot_isLiteralFeasible_sampleInstance`, `sampleOptimalPlan`, `sampleOptimalPlan_isRepairedFeasible`, `sampleOptimalPlan_beats_trivial`, `finalOper_add_finalDam_le_stationCap_of_target_add_dam_le`, `exists_stationCap_violation_of_isRepairedFeasible` |
| Section 7, Tables 2 & 3 | `Papers/arxiv_2407_17635/Matheuristic.lean` | `constructionThetaGrid`, `constructionMuGrid`, `card_construction_grid`, `weightedObjective_bounds_of_unit_gammas`, `weightedObjective_eq_of_isUndamaged`, `SSBRPSolution.dualGap`, `SSBRPSolution.benchmarkDiff`, `SSBRPSolution.dualGap_eq_inv_ratio_sub_one`, `SSBRPSolution.dualGap_nonneg_and_mono`, `SSBRPSolution.dualGap_matheuristicRun_le`, `SSBRPSolution.benchmarkDiff_matheuristicRun_le` |
| Paper Umbrella | `Papers/arxiv_2407_17635.lean` | Re-exports all modules above |

See `## Formalization Notes` for compiled-source statement discrepancies and
formalization notes.
