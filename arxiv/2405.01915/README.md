# Formalization of `arXiv:2405.01915`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Appendix C, the prose immediately following Table 2 clarifies that in Case 1 and Case 3 the vehicle retains the updated route plan from action $x_k$ ($\theta^x_{k,v}$), and in Case 4 the carried list $\mathcal{C}_{k+1,v}$ removes delivered orders $\mathcal{D}^1_{k,v}$ and appends newly loaded orders $\mathcal{P}^{x,1}_{k,v}$ in loading order (`transitionVehicle` follows this exact semantics and preserves the LIFO stack invariant `transitionVehicle_stack_invariant`).
- In Section 3.2, $\mathcal{O}_{k+1,v} = \emptyset$ refers to the carried list $\mathcal{C}_{k+1,v} = \emptyset$. In addition, both the Section 4.2 prose and the Figure 5 route-diagram node labels (formalized by `figExRoute`) place $o_3$ at $f_6$ and $o_4$ at $f_4$, whereas Figure 4 and Section 3.2 (formalized by `exActionK`) place $o_4$ at $f_6$ and $o_3$ at $f_4$.

**Source:** Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation method for dynamic vehicle routing with docking and LIFO constraints*, `arXiv:2405.01915v1` (`dpdp_arxiv.tex`).

## Source & Attribution

- **Title**: *A cost function approximation method for dynamic vehicle routing with docking and LIFO constraints*
- **Author(s)**: Markó Horváth, Tamás Kis, Péter Györgyi
- **Copyright**: Copyright © 2024 Markó Horváth, Tamás Kis, Péter Györgyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01915 (`arXiv:2405.01915v1`, 2024-05-03; staged LaTeX `dpdp_arxiv.tex`); DOI: https://doi.org/10.1016/j.multra.2025.100194
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

This formalization covers all mathematical models, constraints, combinatorial equivalences, algorithmic procedures, and structural theorems of the paper:
- Problem instances, multi-port FCFS factory docking queues, port monotonicity, and the zero-waiting criterion (`|V| ≤ c`).
- Position-based LIFO constraints, equivalence with deterministic stack execution, balanced-segment splice algebra, block/bridge extraction, and `DyckWord` / `TauCeti.PlanarMatching` correspondence.
- Route-plan order, LIFO, prefix-load capacity, and fundamental routing-time constraints for both states and complete solutions.
- Sequential decision process (epochs, dynamic realizations, state transitions across all five Appendix C cases, original and Cost Function Approximation rewards, committed time, and the Section 3.2 trace example).
- Node-sequence route representation, order insertion, estimated delay and urgent/non-urgent partitioning, blocks, maximal bridges, LIFO-preserving VNS operators (`relocate-block`, `block-exchange`, `relocate-bridge`), and non-cycling / finite-space local-minimum termination of Algorithm 1.
- Appendix E discrete-event simulation procedure (priority queue, termination bound, reservation/queue invariants, routing-constraint soundness, CFA accumulator bridge, and bottleneck waiting witness) and ICAPS 2021 First-Fit Decreasing (FFD) oversize order splitting.

The empirical computational benchmarks on the 64 ICAPS 2021 DPDP competition instances (Sections 5.3–5.4, Tables 1, 3–6, and Figure 7) report runtime and empirical score evaluations and lie outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 3, Appendix A | `OrderSpec`, `RoutingInstance`, `WellPosed`, `FactoryVisit`, `RoutePlan`, `visitServiceTime`, `orderListQuantity` | `Papers.arxiv_2405_01915.ProblemInstance` |
| Section 3 (Figure 2), Appendix A (docking queue example) | FCFS `ReservationEntry`, `dockingWaitingTime`, `dockingDepartureTime`, `insertReservation`, `pruneFinishedReservations`, `arriveAtFactory`, port monotonicity, `dockingWaitingTime_eq_zero_of_card_le_ports`, `figExPorts_arrival_sequence` | `Papers.arxiv_2405_01915.DockingQueue` |
| Section 5.2, Section 5.3.1 (waiting-time evaluation) | `ItemKind`, `icapsVehicleCapacity`, `icapsDockingTime`, `icapsPortCount`, `icapsOrderTimeWindow`, `icapsFactoryCount`, `firstFitInsert`, `firstFitBins`, `sortNonIncreasing`, `ffdSplitQuantities`, `splitOrderCompletionTime`, `splitOrderTardiness`, `icapsOrder_ffdSplit_spec`, `icapsGroup12_dockingWaitingTime_eq_zero` | `Papers.arxiv_2405_01915.ItemSplitting` |
| Section 3 (Figure 1), Appendices B & D | `SignedOrder`, `fullSignedTrace`, `fullUnsignedTrace`, `IsWellFormedSignedTrace`, `posPlus`, `posMinus` | `Papers.arxiv_2405_01915.SignedTrace` |
| Section 3 (Figure 1), Section 4.2.2, Appendices B & D | `IsLifoPosition`, `stepLifoStack`, `runLifoStack`, `isLifoPosition_iff_runLifoStack`, `IsBalancedSignedSeq`, `isBalancedSignedSeq_wrap`, `isBalancedSignedSeq_bridge` | `Papers.arxiv_2405_01915.LifoCombinatorics` |
| Section 3 (Figure 1), Section 4.2.2 | `insert_balanced_isWellFormedSignedTrace`, `insert_balanced_runLifoStack`, `insert_balanced_isLifoPosition`, `extract_block_isBalanced`, `extract_block_isLifoPosition`, `extract_bridge_isBalanced`, `balancedSignedSeqToPlanarMatching`, `toList_toDyckWord_balancedSignedSeqToPlanarMatching`, `figLoadingTrace_isLifoPosition`, `crossingTrace_not_isLifoPosition` | `Papers.arxiv_2405_01915.LifoSplice` |
| Section 3.1.3, Appendices B & D | `RoutePlan.eventsOf`, `RoutePlan.unsignedSeq`, `RoutePlan.IsWellFormedOrders`, `RoutePlan.IsAvailablePickups`, `IsMutuallyCompatiblePlans`, `RoutePlan.isLifoPosition_iff_runLifoStack` | `Papers.arxiv_2405_01915.RoutePlanConstraints` |
| Appendices B & D | `RoutePlan.prefixLoad`, `RoutePlan.prefixLoad_eq_stackLoad`, `RoutePlan.SatisfiesCapacity`, `RoutePlan.SatisfiesTravelTimes`, `RoutePlan.SatisfiesServiceBounds`, `RoutePlan.SatisfiesRoutingConstraints` | `Papers.arxiv_2405_01915.RouteCapacityAndTiming` |
| Sections 3.1.3 & 3.1.7, Appendices B & D | `RoutePlan.IsFeasibleInState`, `IsFeasibleSolution`, `IsFeasibleSolutionWithInitialFactory`, `twoVehicle_feasibleSolution_witness` | `Papers.arxiv_2405_01915.RouteFeasibility` |
| Section 3.1 | `epochTime`, `epochTime_mono`, `epochRealization`, `epochRealization_disjoint`, `VehicleStatus`, `SDPState`, `initialSDPState`, `Action`, `IsFirstVisitCommitted`, `IsFeasibleAction` | `Papers.arxiv_2405_01915.SdpModel` |
| Section 3.1.4 (Eq. 1), Section 3.1.7 (Eq. 2), Section 4.1 (Eq. 3), Section 5.3.1 | `routeChainDistance`, `vehicleActionDistance`, `totalDistance`, `visitTardiness`, `routePlanTardiness`, `totalTardiness`, `totalWaitingTime`, `isIdleVehicle`, `idleVehicleCount`, `reward₀`, `cfaReward`, `solutionCost`, `committedTime`, `cfaReward_zero_penalties`, `reward₀_le_cfaReward` | `Papers.arxiv_2405_01915.CfaObjective` |
| Section 3.1.5, Appendix C (Table 2) | `TransitionCase`, `classifyTransition`, `transitionVehicle`, `vehiclePickedUpAtTransition`, `transitionState`, `transitionVehicle_isWellFormedOrders`, `transitionVehicle_stack_invariant`, `transitionVehicle_isLifoPosition`, `transitionVehicle_satisfiesCapacity`, `transitionState_mutuallyCompatible`, `transitionState_isAvailablePickups` | `Papers.arxiv_2405_01915.StateTransitions` |
| Section 3.2 (Figure 4) | `exInst`, `exStateK`, `exActionK`, `exWaitingK`, `exStateNext`, `exStates_trace_verified` | `Papers.arxiv_2405_01915.SequentialDecision` |
| Section 4.2 (Figure 5), Section 4.2.1 | `RouteNode`, `NodeRoute`, `RoutePlan.toNodeRoute`, `figExRoute`, `insertOrderNodes`, `estimatedDelay`, `urgentOrders`, `nonUrgentOrders`, `reconstructNodes`, `bestCandidateBy` | `Papers.arxiv_2405_01915.NodeRoutes` |
| Section 4.2.2 (Figures 6–8) | `IsRouteBlock`, `IsRouteBridge`, `IsMaximalRouteBridge`, `figExBlock_blocks`, `figExBridge_isMaximal`, `relocateBlockFleet`, `blockExchangeFleet`, `relocateBridgeFleet` | `Papers.arxiv_2405_01915.RouteOperators` |
| Section 4.2.2 (Algorithm 1) | `bestStrictImprover`, `vnsStep`, `IsVnsLocalMin`, `vnsLoop`, `vnsLoop_no_cycling`, `vnsLoop_terminates_localMin_of_finite`, `vns_twoVehicle_localMin_witness` | `Papers.arxiv_2405_01915.VnsProcedure` |
| Appendices A & E | `SimEventKind`, `SimEvent`, `IsSortedEvents`, `SimState`, `initSimState`, `stepDeparture`, `stepArrival`, `stepSimState`, `runSim`, `simWork`, `runSim_terminates` | `Papers.arxiv_2405_01915.SimulationEvents` |
| Appendix E | `stepSimState_preserves_sorted_reservations`, `stepSimState_preserves_sorted_events`, `stepSimState_lastTime_mono`, `SimState.IsQueueConsistent`, `stepSimState_isQueueConsistent`, `runSim_isQueueConsistent`, `initSimState_isQueueConsistent` | `Papers.arxiv_2405_01915.SimulationInvariants` |
| Section 3.1.4, Section 4.1, Appendix E | `RoutePlan.HasExactServiceTimes`, `SimState.IsVehicleConsistent`, `SimState.IsCostConsistent`, `runSim_initSimState_spec`, `runSim_fromInitial_spec`, `runSim_waitingTimes_eq_zero_of_card_le_ports`, `bottleneck_simulation_witness`, `runSim_initSimState_cfa_bridge` | `Papers.arxiv_2405_01915.EventSimulation` |
