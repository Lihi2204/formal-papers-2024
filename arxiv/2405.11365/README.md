# A Position Allocation Approach to the Scheduling of Battery-Electric Bus Charging

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, mixed-integer linear programming (MILP)
formulations, battery state-of-charge (SOC) dynamics, and threshold-heuristic comparisons in
Alexander Brown, Greg Droge, and Jacob Gunther, *"A Position Allocation Approach to the Scheduling
of Battery-Electric Bus Charging"* (`arXiv:2405.11365v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record statement discrepancies observed in the compiled source
(`main.tex`, `arXiv:2405.11365v1`) during formalization, together
with the corresponding Lean definitions and counterexamples in `Papers.arxiv_2405_11365`.

### 1. Sign Reversal in Section 3.1 Eq. `(3a)` vs. Section 3.3 Eq. `(10b)`

- **Source location**: `main.tex`, Section 3.1 (lines 324–325 and Eq. `(3a)`, line 335) vs.
  Section 3.3 Eq. `(10b)` (line 464).
- **Note**: Section 3.1 states in prose that $\psi_{ij} = 1$ places vehicle $j$ in a
  charging queue with a strictly larger index than vehicle $i$ ($v_j > v_i$), and Section 3.3
  Eq. `(10b)` writes $v_j - v_i - (\psi_{ij} - 1) n_Q \ge 1$. However, Section 3.1 Eq. `(3a)`
  prints the reversed difference $v_i - v_j - (\psi_{ij} - 1) n_Q \ge 1$, which forces
  $v_j + 1 \le v_i$ whenever $\psi_{ij} = 1$.
- **Formalization & Counterexample**: Both formulations are formalized side by side in
  [`Papers/arxiv_2405_11365/FleetQueuing.lean`](Papers/arxiv_2405_11365/FleetQueuing.lean) as `IsPrintedQueuingFeasible`
  and `IsDiscreteQueuingFeasible`, accompanied by `printed_eq3a_forces_reverse_order`,
  `discrete_eq10b_forces_prose_order`, the concrete counterexample `printed_eq3a_counterexample`
  (where $v_0 = 1 < 2 = v_1$ and $\psi_{01} = 1$ satisfies Eq. `(10b)` but violates Eq. `(3a)`),
  and the exact transpose equivalence `isPrintedQueuingFeasible_iff_transpose_psi`.

### 2. Upper Spatial Boundary $v_i \in [0, L]$ in Section 2.2 Eq. `(2i)`

- **Source location**: `main.tex`, Section 2.2 (Eq. `(2b)` line 252 and Eq. `(2i)` line 259).
- **Note**: Eq. `(2i)` constrains the vehicle starting coordinate on the continuous charger
  bar $[0, L]$ via $v_i \in [0, L]$ rather than $v_i + l_i \le L$. When a vehicle of positive width
  $l_i > 0$ has $L - l_i < v_i \le L$, its spatial interval $[v_i, v_i + l_i)$ protrudes beyond
  $[0, L]$, and the inactive vertical Big-$M$ inequality `(2b)`
  ($v_j - v_i - l_i - (\psi_{ij} - 1)L \ge 0$ at $\psi_{ij} = 0$) fails even for geometrically
  disjoint vehicles (such as $v_j = 0$).
- **Formalization & Counterexample**: Both `IsPrintedPAPFeasible` (literal Eq. `(2i)`) and
  `IsInscribedPAPFeasible` (strengthened $v_i + l_i \le L$) are formalized in
  [`Papers/arxiv_2405_11365/PositionAllocation.lean`](Papers/arxiv_2405_11365/PositionAllocation.lean), together with the
  exact geometric equivalence `exists_isInscribedPAPFeasible_iff_disjoint` and the two-part
  counterexample `printed_pap_eq2i_overflow_and_incompleteness`.

### 3. Implicit Off-Diagonal Domain $i \ne j$ in Pairwise Ordering Constraints

- **Source location**: `main.tex`, Section 2.2 lines 235–236 and
  Eq. `(2a)`–`(2e)`, and Section 3.3 Eq. `(10a)`–`(10e)`.
- **Note**: Lines 235–236 quantify the binary ordering indicators $\sigma_{ij}, \psi_{ij}$
  over "all $1 \le i, j \le n_V$" without stating $i \ne j$. On the diagonal $j = i$, no binary
  pair $(\sigma_{ii}, \psi_{ii}) \in \{0, 1\}^2$ satisfies both the disjunction
  $2\sigma_{ii} + 2\psi_{ii} \ge 1$ and mutual exclusion $2\sigma_{ii} \le 1$, $2\psi_{ii} \le 1$.
- **Formalization**: All pairwise disjunctive constraints are quantified over distinct pairs
  $i \ne j$, and diagonal infeasibility is proved in
  `PaperLib.Optimization.not_exists_diagonal_rect_indicators`.

### 4. Index Subscripts and Final-SOC Relation in Section 3.2–3.3

- **Source location**: `main.tex`, Section 3.2 lines 352 and 366,
  and Section 3.3 Eq. `(10g)` (line 479), Eq. `(10j)` (line 488), and Eq. `(10m)` (line 497).
- **Note**:
  1. Eq. `(10g)` prints $\eta_{\Gamma^0_b} = \alpha_{\Gamma_i} \kappa_{\Gamma_i}$ with an unbound
     visit index $i$ in place of the bus index $b$; Eq. `(10j)` prints $\eta_{\gamma_i}$ in place
     of $\eta_{\Upsilon_i}$ for non-final visits $\Upsilon_i \ne \varnothing$; and Eq. `(10m)` prints
     $\eta_{\Gamma^f_b} \ge \beta_{\Gamma_f} \kappa_{\Gamma_f}$ in place of $\beta_b \kappa_b$.
  2. Section 3.2 line 366 writes the end-of-day SOC condition as an equality
     $\eta_{\Gamma^f_b} = \beta_b \kappa_b$, whereas Section 3.2 line 352 prose and Section 3.3
     Eq. `(10m)` specify the minimum threshold $\eta_{\Gamma^f_b} \ge \beta_b \kappa_b$.
- **Formalization**: [`Papers/arxiv_2405_11365/BatteryDynamics.lean`](Papers/arxiv_2405_11365/BatteryDynamics.lean)
  (`IsBEBChargingFeasible`) formalizes the bus-indexed equations $\eta_{\Gamma^0_b} = \alpha_b \kappa_b$,
  $\eta_{\Upsilon_i} = \eta_i + \sum_q g_{iq} r_q - \Delta_i$ for $\Upsilon_i \ne \varnothing$, and
  $\eta_{\Gamma^f_b} \ge \beta_b \kappa_b$.

## Source & Attribution

- **Title**: *A Position Allocation Approach to the Scheduling of Battery-Electric Bus Charging*
- **Author(s)**: Alexander Brown, Greg Droge, Jacob Gunther
- **Copyright**: Copyright © 2024 Alexander Brown, Greg Droge, Jacob Gunther (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11365 (`arXiv:2405.11365v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical formulations and structural properties in Sections 2–4 of
`arXiv:2405.11365v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous-Time Position Allocation Problem (Section 2, `Eq. (1)`–`(2i)`)**: Formulates the
  continuous charger-bar MILP (`PAPInstance`, `papObjective`, `IsPrintedPAPFeasible`,
  `IsInscribedPAPFeasible`), proves waiting-time decomposition and unconditional spatiotemporal
  non-overlap, establishes exact geometric equivalence with pairwise half-open rectangle
  disjointness under container inscription $v_i + l_i \le L$, and demonstrates boundary overflow and
  Big-$M$ incompleteness when $v_i + l_i \le L$ is weakened to $v_i \in [0, L]$ in Eq. `(2i)`.
- **Discrete Fleet Visit Chains & Queuing Constraints (Section 3.1–3.3, `Eq. (3a)`–`(3d)` and
  `(10a)`–`(10e)`)**: Formalizes 1-based queue coordinates (`queueIndex`), the partition of
  $n_Q = n_B + n_C$ queues into $n_B$ zero-rate idle queues and $n_C$ physical chargers, coherent
  per-bus visit chains (`FleetVisitStructure.IsCoherentChain`), telescoping chain identities,
  existence of conflict-free idle-queue schedules with $n_B$ idle queues even under simultaneous
  station occupancy (`exists_idle_queuing_schedule_of_isCoherentChain`), and lower-bound sharpness
  for $n_Q < n_B$ (`not_exists_idle_queuing_of_lt_buses`).
- **Battery Charge Dynamics & BEB Charging MILP (Section 3.2–3.3, `Eq. (4)`–`(10u)`, and Section 4.1)**:
  Formalizes linear SOC propagation, Glover–McCormick linearization of continuous-binary products
  $g_{iq} = s_i w_{iq}$, unique active queue selection (`activeQueue`), day-long minimum-SOC and
  battery-capacity invariants (`min_soc_all_visits`, `max_soc_all_visits`), per-bus energy
  conservation (`bus_energy_balance`), decomposition of the Section 4.1 objective into charger
  assignment cost plus total kWh consumed (`bebObjective_eq_assign_plus_consumed_energy`), and a
  complete feasible solution on a multi-bus, multi-visit benchmark (`twoBusFiveVisitBEB_feasible_witness`).
- **Qin-Modified Threshold Heuristic Comparison (Section 4.1–4.2)**: Formalizes the three-threshold
  (`85%`, `90%`, `95%`) charger-selection policy (`qinModifiedPolicy`), dwell/95%-cap duration
  rule (`qinModifiedDuration`), and multi-visit trajectory dynamics (`IsQinModifiedTrajectory`),
  proves upper-SOC cap safety (`qinModifiedDuration_post_soc_le`,
  `IsQinModifiedTrajectory.post_soc_le`), and constructs a concrete two-bus, two-charger,
  six-visit counterexample (`qinModified_lacks_soc_guarantee_while_milp_feasible`) starting at
  `90%` initial SOC where every valid Qin-Modified trajectory drives bus `0` SOC to `0` kWh
  (violating both `minSocPct` `20%` and `finalSocPct` `70%`) while `IsBEBChargingFeasible` admits
  a valid schedule.

Numerical Gurobi solver runtimes and simulation plots for the 35-bus Utah Transit Authority (UTA)
case study in Section 4 are empirical benchmarks rather than formal mathematical theorems and are
represented here via constructive algebraic feasibility witnesses on concrete multi-bus instances.

## Module Map

- [`Papers/arxiv_2405_11365/PositionAllocation.lean`](Papers/arxiv_2405_11365/PositionAllocation.lean): Section 2 continuous-time PAP MILP (`Eq. (1)`–`(2i)`), geometric equivalence, and Eq. `(2i)` boundary analysis.
- [`Papers/arxiv_2405_11365/FleetQueuing.lean`](Papers/arxiv_2405_11365/FleetQueuing.lean): Section 3.1–3.3 discrete queuing constraints (`Eq. (3a)` vs. `Eq. (10b)`), visit-chain coherence, and idle-queue feasibility/sharpness.
- [`Papers/arxiv_2405_11365/BatteryDynamics.lean`](Papers/arxiv_2405_11365/BatteryDynamics.lean): Section 3.2–3.3 battery dynamics, Glover linearization, BEB Charging MILP (`Eq. (9)`–`(10)`), energy balance, and joint feasibility witness.
- [`Papers/arxiv_2405_11365/QinHeuristic.lean`](Papers/arxiv_2405_11365/QinHeuristic.lean): Section 4.1–4.2 Qin-Modified threshold policy, multi-visit trajectory dynamics, and comparative SOC depletion counterexample.

## Reusable Theory Modules

- `PaperLib.Optimization.IntegerProgramming.RectanglePacking.Basic`: Two-dimensional axis-aligned half-open rectangle packing, four-way disjunctive Big-$M$ soundness and completeness, boundary-overflow sharpness, and unit-height discrete strip specialization.
- `PaperLib.Optimization.IntegerProgramming.RectanglePacking.BilinearProduct`: Two-sided McCormick and nonnegative Glover linearizations of continuous-binary products $g = s w$, convex-hull characterization in $\mathbb{R}^3$, fractional LP-relaxation gap witnesses, and finite $\mathrm{SOS1}$ binary-simplex aggregation.
