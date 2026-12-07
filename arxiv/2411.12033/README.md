# GO Competition Challenge 3: Problem, Solvers, and Solution Analysis (`arXiv:2411.12033`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the mathematical optimization model,
post-contingency network uniqueness theory, feasibility hierarchy, ensemble scoring, and Market
Clearing Equilibrium relaxation properties from `arXiv:2411.12033`.

## Formalization Notes

Source: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, and HyungSeon Oh,
*GO Competition Challenge 3: Problem, Solvers, and Solution Analysis*, `arXiv:2411.12033`
(`main.tex`; local `SOURCE_LICENSE.txt` records arXiv ID
`2411.12033` and publication date `2024-11-18` without an explicit `vN` revision tag).

Every item below documents a discrepancy in the compiled source LaTeX together with a compiling
Lean 4 counterexample on concrete grid models satisfying all standing assumptions of the
formulation, and the corresponding amended definition or theorem.

---

### 1. Shutdown Ramp-Down Indicator in Section 5.6 (Line 490)

1. **Exact source location**: `main.tex`, Section 5.6
   ("Producing and consuming device real and reactive power and reserves"), lines 489–492.
2. **Note**: The printed ramping lower bound writes
   $$-D_t \left( P^{rd}_j u_{jt} + P^{sd}_j u^{su}_{jt} \right) \le p_{jt} - 1_{t > 0} p_{j,t-1} - 1_{t = 0} P^0_j,$$
   multiplying the shutdown ramp rate $P^{sd}_j$ by the startup indicator $u^{su}_{jt}$ instead of
   the shutdown indicator $u^{sd}_{jt}$. When a producing or consuming device shuts down from an
   online interval ($u_{j,t-1} = 1$, $u_{jt} = 0$) with positive output $p_{j,t-1} > 0$ (forced
   whenever $P^{min}_{j,t-1} > 0$), the discrete transition constraint forces $u^{su}_{jt} = 0$ and
   $u^{sd}_{jt} = 1$, and power bounds force $p_{jt} = 0$. The printed lower bound evaluates to
   $0 \le -p_{j,t-1}$, making every shutdown from strictly positive dispatch infeasible.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2411_12033.exists_shutdown_infeasible_printedRampFeasible`
   (`Papers/arxiv-2411.12033/SchedulingAndBounds.lean`) constructs a 3-bus, 2-period grid with
   $P^{min} = 10 > 0$, $P^{sd} = 20$, and a solution satisfying all standing grid assumptions,
   coordinate, power-flow, discrete, scheduling, device-bound, reserve, and repaired ramping
   constraints where every shutdown from $t = 0$ to $t = 1$ fails `IsPrintedRampFeasible`.
4. **Amended Lean statement**:
   `Papers.arxiv_2411_12033.IsRampFeasible` (`Papers/arxiv-2411.12033/SchedulingAndBounds.lean`)
   replaces $P^{sd}_j u^{su}_{jt}$ with $P^{sd}_j u^{sd}_{jt}$, under which shutting down within
   the shutdown ramp limit $p_{j,t-1} \le D_t P^{sd}_j$ is feasible.

---

### 2. Duplicated Startup Cost Term in Time-Indexed Base Objective (Line 615)

1. **Exact source location**: `main.tex`, Section 5.10
   ("Market Surplus Objective"), lines 614–617.
2. **Note**: The displayed equation on line 615 writes
   $$z^{time}_t = \sum_{j \in J^{cs}} z^{en}_{jt} - \sum_{j \in J^{pr}} z^{en}_{jt} - \sum_{j \in J^{pr} \cup J^{cs}} \left( z^{rsv}_{jt} + z^{su}_{jt} + z^{su}_{jt} + z^{on}_{jt} \right) - \dots,$$
   repeating $z^{su}_{jt}$ twice and omitting the shutdown cost $z^{sd}_{jt}$, even though line 617
   immediately below describes the sum as including $z^{rsv}_{jt}$, $z^{su}_{jt}$, $z^{sd}_{jt}$,
   and $z^{on}_{jt}$ (and line 654 defines $z^{sd}_{jt}$ explicitly).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2411_12033.exists_timeBaseObj_printed_ne_repaired`
   (`Papers/arxiv-2411.12033/ObjectiveAndFeasibility.lean`) exhibits an engineering-feasible
   3-bus, 2-period grid and decision where both producer `0` and consumer `1` shut down at
   $t = 1$ with $C^{sd}_0 = C^{sd}_1 = 50$ (and $C^{su}_0 = C^{su}_1 = 100$ with zero startups
   at $t = 1$). Hence the doubled startup term gives `timeBaseObjPrinted G d 1 = 0`, whereas the
   intended shutdown-inclusive objective gives `timeBaseObj G d 1 = -100`.
4. **Amended Lean statement**:
   `Papers.arxiv_2411_12033.timeBaseObj` (`Papers/arxiv-2411.12033/ObjectiveAndFeasibility.lean`)
   uses `startupCostTerm G d j t + shutdownCostTerm G d j t`, matching line 617.

---

### 3. Omitted Absolute Value in Post-Contingency Reactive Flow Term (Line 717)

1. **Exact source location**: `main.tex`, Section 5.11
   ("Components of objective terms"), lines 715–718.
2. **Note**: Line 717 prints the post-contingency apparent-power overload penalty as
   $$z^s_{jtk} = D_t C^s \max \left( 0, \left( p_{jtk}^2 + \max ( q^{fr}_{jt}, q^{to}_{jt} )^2 \right)^{1/2} - S^{max,ctg}_j \right),$$
   omitting absolute values on $q^{fr}_{jt}$ and $q^{to}_{jt}$ when taking the larger reactive
   magnitude across the two branch terminals (compare the base-case apparent-power penalty on line
   708 using $\max(|s^{fr}_{jt}|, |s^{to}_{jt}|)$). Whenever a branch has capacitive shunt charging
   producing $q^{fr}_{jt} < 0$ and $q^{to}_{jt} = 0$ (or both reactive terminal flows negative),
   $\max(q^{fr}_{jt}, q^{to}_{jt})^2 = 0$ fails to reflect the larger reactive magnitude
   $\max(|q^{fr}_{jt}|, |q^{to}_{jt}|)^2$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2411_12033.exists_ctgOverloadPenalty_printed_lt_baseOverload`
   (`Papers/arxiv-2411.12033/ObjectiveAndFeasibility.lean`) constructs a physically feasible 2-bus
   passive capacitive pi-model branch with $q^{fr}_{2,0} = -2$, $q^{to}_{2,0} = 0$, and
   $S^{max}_2 = S^{max,ctg}_2 = 1$, where both `branchOverloadPenalty` and the repaired
   `ctgOverloadPenalty` are strictly positive while `ctgOverloadPenaltyPrinted = 0`.
4. **Amended Lean statement**:
   `Papers.arxiv_2411_12033.ctgOverloadPenalty` and `Papers.arxiv_2411_12033.sqrt_sq_add_max_abs_sq_eq`
   (`Papers/arxiv-2411.12033/ObjectiveAndFeasibility.lean`) use `max |d.qFr j t| |d.qTo j t|`,
   which equals $\max\bigl((p_{jtk}^2 + (q^{fr}_{jt})^2)^{1/2}, (p_{jtk}^2 + (q^{to}_{jt})^2)^{1/2}\bigr)$.

---

### 4. Connectivity-Implies-Uniqueness Claim in Section 5.9 (Line 590)

1. **Exact source location**: `main.tex`, Section 5.9
   ("Connectivity constraints"), line 590.
2. **Note**: Line 590 asserts that requiring the post-contingency graph
   $(J^{dc} \cap J_k) \cup \{ j \in J^{ac} \cap J_k : u_{jt} = 1 \}$ to be connected on all buses
   ensures, given the base-case solution, a unique post-contingency DC solution up to a
   network-wide shift of voltage angles. Under the stated assumptions alone, this fails in three
   ways: (a) DC branches have fixed base-case flows independent of post-contingency angles
   $\theta_{itk}$, so a network connected via a DC bridge admits independent shifts across AC
   islands; (b) closed AC branches with $B^{sr}_j = 0$ contribute zero linearized flow; and
   (c) parallel closed AC branches with opposite-sign susceptances can cancel.
3. **Compiling Lean counterexamples**:
   In `Papers/arxiv-2411.12033/SecurityDC.lean`, three 2-bus witnesses satisfying uniform slack,
   branch-outage validity, binary discrete status, zero DC losses, and literal `IsConnectedFeasible`
   admit non-shift-equivalent post-contingency voltage-angle solutions:
   - `Papers.arxiv_2411_12033.exists_ctgConnected_dcBridge_nonunique_angles` (DC bridge),
   - `Papers.arxiv_2411_12033.exists_ctgConnected_zeroSusceptance_nonunique_angles` ($B^{sr} = 0$),
   - `Papers.arxiv_2411_12033.exists_ctgConnected_cancelingParallel_nonunique_angles`
     (canceling parallel branches $B^{sr}_0 = -1, B^{sr}_1 = 1$).
4. **Amended Lean statement**:
   `Papers.arxiv_2411_12033.IsACUniformCtgConnected` and
   `Papers.arxiv_2411_12033.existsUniqueShift_postContingencyDC`
   (`Papers/arxiv-2411.12033/SecurityDC.lean`) show that when the nonzero-susceptance closed
   in-service AC subnetwork `ctgActiveACGraph` is connected with uniform nonzero susceptance sign
   (together with uniform slack and lossless DC branches on a nonempty bus set), a post-contingency
   DC solution exists, its bus angles $\theta_{itk}$ are unique up to a global additive shift, and
   all post-contingency AC branch flows $p_{jtk}$ are strictly unique.

## Source & Attribution

- **Title**: *GO Competition Challenge 3: Problem, Solvers, and Solution Analysis*
- **Authors / Creators**: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, and
  HyungSeon Oh
- **Copyright**: Copyright © 2024 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2411.12033> (`arXiv:2411.12033v1`, publication date
  `2024-11-18`; staged locally in the source archive; `SOURCE_LICENSE.txt` records
  `arXiv ID: 2411.12033` without an explicit `vN` revision tag)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Distributed without warranties of any kind under Section 5 of the
  CC BY 4.0 license.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2411.12033/`, the umbrella module
  `Papers/arxiv-2411.12033.lean`, this `README.md` is an AI-generated adapted
  formalization derived from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization or its maintainers by the
  original authors or licensors is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 5 ("Problem Formulation")**: the complete multi-period security-constrained AC
    unit commitment and topology-switching MINLP formulation (index sets, device partition,
    polar/Cartesian coordinates, discrete/scheduling/ramping/reserve constraints, AC branch and
    shunt power flows, nodal complex balance, post-contingency lossless DC security equations,
    connectivity graphs, and the market surplus objective).
  - **Section 5.9 connectivity theorem**: weighted-graph Poisson/Fredholm solvability and
    existence/unique-up-to-shift post-contingency DC angle theorem under uniform-sign AC
    connectivity.
  - **Section 8.1 ("Solution Evaluation and Scoring Procedures")**: evaluation, physical, and engineering
    feasibility hierarchy, penalty-vanishing characterization, and ensemble solver dominance.
  - **Section 8.3 ("Competition Results Over All Solvers")**: single-bus Market Clearing Equilibrium (MCE)
    relaxation bounds under nonnegative producer offer prices and penalty-dominated consumer bids,
    paired with counterexamples when those conditions fail.
  - **Joint non-degenerate witness**: a complete 3-bus, 2-period, 8-device, 1-contingency
    engineering-feasible AC+DC+shunt grid with nonzero angle differences, nonzero resistive losses,
    and active producer startup transitions.
- **Outside formal scope**: Sections 1–4, 6–7, 8.2, 8.4, and 9 of the source manuscript consist of
  expository background, literature survey, confidential qualitative summaries of solver entrants,
  benchmark dimension/score tables, and future research directions without formal theorems.
- **Minor source typographical notes**: In Section 5, `V^{max}_i` is printed twice in the
  parameter list (line 295, intended as `V^{min}_i`, used in Eq. (21)); `z^{su}_{jt}` is printed
  twice in the variable list (line 376, intended as `z^{sd}_{jt}`, used in Eq. (51)); Eqs.
  (18)–(19) omit the `,fr` and `,to` superscripts on `Q^{max}_j`; Nomenclature lines 273–274 use
  `T^{su}_{jt}, T^{sd}_{jt}` while Eqs. (24)–(25) write `T^{dn}_{jt}, T^{up}_{jt}`; line 568
  prints `k ∈ T` (for `k ∈ K`, `j ∈ J^{ac} ∩ J_k`); and line 694 prints `j ∈ T` (for `t ∈ T`).
  Four substantive mathematical statement discrepancies are documented in `## Formalization Notes`.

## Module Architecture

| Module | Scope (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv-2411.12033.lean` | Root umbrella re-exporting all eight modules. |
| `NetworkGrid.lean` | Sections 5.1–5.2 & 5.9: `DeviceKind`, `GridNetwork`, `prevOrInit`, device partition finsets and sum-reindexing identities, standing predicates, base/contingency connectivity `SimpleGraph`s, `ctgACWeight`, and finite connected weighted-graph Poisson/Fredholm solvability (`Papers.arxiv_2411_12033.WeightedGraph.existsUniqueShift_graphLaplacian_eq`). |
| `ACFlow.lean` | Sections 5.3 & 5.7: `polarComplex`, transformer-ratio quotient `polarComplex_div_of_ne_zero`, `acBranchFlow`, global phase-shift invariance, polar active/reactive decompositions, exact two-terminal active loss passivity, `shuntPower`, and concrete inductive/resistive branch witnesses. |
| `PowerBalance.lean` | Sections 5.1, 5.3 & 5.7: `GridDecision`, `IsCoordinateFeasible`, `IsPowerFlowFeasible`, `shiftBaseAngles` gauge invariance, global Kirchhoff complex/real conservation (`sum_pBus_eq_global_real_balance`), passive loss bounds (`sum_producer_sub_consumer_ge_of_passive`), and a 3-bus AC+DC+shunt witness. |
| `SchedulingAndBounds.lean` | Sections 5.4–5.6: `IsDiscreteFeasible` (`Optimization.IsBinary` bridge), `IsScheduleFeasible`, `IsDeviceBoundFeasible`, `IsPrintedRampFeasible` vs repaired `IsRampFeasible`, `IsReserveFeasible`, canonical startup/shutdown indicators (`canonicalSu`, `canonicalSd`), and the Note 1 counterexample (`exists_shutdown_infeasible_printedRampFeasible`). |
| `SecurityDC.lean` | Sections 5.8–5.9: `IsPostContingencyFeasible`, `IsConnectedFeasible`, `IsACUniformCtgConnected`, `shiftCtgAngles` invariance, weighted-graph Laplacian reduction, Section 5.9 existence and shift-uniqueness (`existsUniqueShift_postContingencyDC`), and the three Note 4 counterexamples. |
| `ObjectiveAndFeasibility.lean` | Sections 5.10–5.11 & 8.1: all market surplus objective terms (`marketSurplusObj`), `ctgAvgPenalty_le_ctgWorstPenalty`, angle-shift invariance, `IsEvaluationFeasible`/`IsPhysicallyFeasible`/`IsEngineeringFeasible` hierarchy, `isEngineeringFeasible_iff_penalties_zero`, ensemble scoring (`solverScore_le_ensembleScore`), and Formalization notes 2–3 counterexamples. |
| `MarketRelaxation.lean` | Section 8.3: `IsMCEFeasible`, `mceTotalSurplus`, `IsNoNegProducerOffer`, `IsDominatedConsumerOffer`, MCE relaxation theorems (`exists_mce_ge_marketSurplus_of_physicallyFeasible`, `exists_mce_ge_marketSurplus_of_evaluationFeasible`), positive witness, and negative-offer/small-penalty/negative-shunt counterexamples. |
| `ChallengeWitness.lean` | Joint 3-bus, 2-period, 8-device, 1-contingency witness (`challengeGrid`, `challengeDecision`) satisfying all standing predicates, `IsEngineeringFeasible`, `IsACUniformCtgConnected`, unique post-contingency DC shift, nonzero AC resistive loss, nonzero DC transfer, active shunt steps, and producer startup transitions. |

## Source Correspondence

| Source section (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Sections 5.1–5.2 (lines 236–391): Nomenclature, sets, subsets, and parameters | `NetworkGrid.lean`, `PowerBalance.lean` | `DeviceKind`, `GridNetwork`, `GridDecision`, `GridNetwork.prDevs`..`GridNetwork.toBranches`, `prevOrInit` |
| Section 5.3 (lines 392–418): State variables and complex coordinates | `ACFlow.lean`, `PowerBalance.lean` | `polarComplex`, `polarComplex_div_of_ne_zero`, `IsCoordinateFeasible`, `w_normSq_eq` |
| Sections 5.4–5.6 (lines 419–507): Discrete settings, scheduling, power bounds, ramping, and reserves | `SchedulingAndBounds.lean` | `IsDiscreteFeasible`, `IsScheduleFeasible`, `IsDeviceBoundFeasible`, `IsRampFeasible`, `IsReserveFeasible`, `canonicalSu`, `canonicalSd`, `exists_shutdown_infeasible_printedRampFeasible` |
| Section 5.7 (lines 510–561): AC power flow, shunts, and nodal balance | `ACFlow.lean`, `PowerBalance.lean` | `acBranchFlow`, `acBranchFlow_phase_shift_invariant`, `acBranchFlow_loss_re_eq`, `shuntPower`, `IsPowerFlowFeasible`, `sum_sBus_eq_global_balance`, `sum_producer_sub_consumer_ge_of_passive` |
| Sections 5.8–5.9 (lines 562–591): Security and connectivity constraints | `NetworkGrid.lean`, `SecurityDC.lean` | `Papers.arxiv_2411_12033.WeightedGraph.existsUniqueShift_graphLaplacian_eq`, `IsPostContingencyFeasible`, `IsConnectedFeasible`, `IsACUniformCtgConnected`, `existsUniqueShift_postContingencyDC`, `exists_ctgConnected_dcBridge_nonunique_angles` |
| Sections 5.10–5.11 (lines 592–719): Market surplus objective and component terms | `ObjectiveAndFeasibility.lean` | `marketSurplusObj`, `baseCaseObj`, `timeBaseObj`, `ctgWorstPenalty`, `ctgAvgPenalty`, `ctgOverloadPenalty`, `ctgAvgPenalty_le_ctgWorstPenalty`, `exists_timeBaseObj_printed_ne_repaired`, `exists_ctgOverloadPenalty_printed_lt_baseOverload` |
| Section 8.1 (lines 965–980): Solution evaluation, feasibility hierarchy, and ensemble solver | `ObjectiveAndFeasibility.lean` | `IsEvaluationFeasible`, `IsPhysicallyFeasible`, `IsEngineeringFeasible`, `isEngineeringFeasible_iff_penalties_zero`, `solverScore`, `ensembleObj`, `ensembleScore`, `solverScore_le_ensembleScore`, `exists_ensembleSol_attains` |
| Section 8.3 (lines 1020–1028): Market Clearing Equilibrium relaxation | `MarketRelaxation.lean` | `IsMCEFeasible`, `mceTotalSurplus`, `IsNoNegProducerOffer`, `IsDominatedConsumerOffer`, `exists_mce_ge_marketSurplus_of_physicallyFeasible`, `exists_mce_ge_marketSurplus_of_evaluationFeasible`, `exists_negOffer_physicallyFeasible_gt_all_mce` |
| Full-formulation joint verification | `ChallengeWitness.lean` | `challengeGrid`, `challengeDecision`, `challengeGrid_standing`, `challengeDecision_isEngineeringFeasible`, `challengeDecision_isACUniformCtgConnected`, `challengeWitness_nontrivial_features` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_12033'
```
