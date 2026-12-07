# Optimal Reactive Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.08046v1` (`arXiv:2412.08046`, submitted 2024-12-10) in `namespace Papers.arxiv_2412_08046`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing `arXiv:2412.08046v1`
(*Optimal Reactive Operation of General Topology Supply Chain and Manufacturing Networks under
Disruptions* by Daniel Ovalle, Joshua L. Pulsipher, Yixin Ye, Kyle Harshbarger, Scott Bury, Carl D.
Laird, and Ignacio E. Grossmann) under standard Lean axioms. For each item below, both the verbatim
formulation from the compiled TeX source and the amended formulation are formalized in
`namespace Papers.arxiv_2412_08046`, together with compiling counterexamples on concrete
supply-chain networks satisfying all standing structural assumptions.

### 1. Time-Varying Shipping Lead-Time Equations (`sections/base_model.tex:114, 121, 124`, `sections/disruptions.tex:87–88`)

- **Compiled source statement**: Section 3.1 (`sections/base_model.tex:111–126`, the shipping
  lead-time balance and horizon-boundary equations) indexes the shipping duration by dispatch period
  $\tau_{mat}$ and imposes:
  $$F^{In}_{mat} = F^{Out}_{ma\{t+\tau_{mat}\}} \quad (t+\tau_{mat} \le |\mathcal{T}|), \qquad F^{In}_{mat} = 0 \quad (t+\tau_{mat} > |\mathcal{T}|), \qquad F^{Out}_{mat} = 0 \quad (t-\tau_{mat} < 0).$$
  Section 4 (`sections/disruptions.tex:87–88`) explicitly specifies that $\tau_{mat}$ can vary over
  time to represent transportation-delay disruptions.
- **Discrepancy under time-varying $\tau_{mat}$**: When $\tau_{mat}$ varies with $t$, the arrival
  map $t \mapsto t + \tau_{mat}$ need not be bijective, and testing $u - \tau_{mau} < 0$ using the
  lead time $\tau_{mau}$ at the arrival period $u$ does not guard periods $u$ outside the image of
  $t \mapsto t + \tau_{mat}$:
  1. **Uncompensated arrivals (non-conservation)**: For $T = 2$ and $\tau = (2, 1, 0)$, period
     $u = 1$ satisfies $1 \not< \tau_1 = 1$, while $t + \tau_t = 2$ for every $t \in \{0, 1, 2\}$.
     Hence $F^{Out}_{ma1} > 0$ is unconstrained by $F^{In}$, allowing positive customer delivery
     with zero supplier purchase (`Papers.arxiv_2412_08046.erratum_timeVarying_shipDelay_nonconserving`
     in `Papers/arxiv_2412_08046/ScenarioAndErrata.lean`, satisfying `IsBaseFeasible`,
     `IsArcMatConsistent`, `IsMassBalancedRecipe`, and `IsTerminalFlowDirection`).
  2. **Simultaneous-arrival collisions**: For the same $\tau = (2, 1, 0)$, shipping $2$ units at
     $t = 1$ ($1 + 1 = 2$) and $2$ units at $t = 2$ ($2 + 0 = 2$) delivers $4$ units at $u = 2$,
     which violates $F^{In}_{ma1} = F^{Out}_{ma2}$ (`Papers.arxiv_2412_08046.erratum_timeVarying_shipDelay_collision`
     in `Papers/arxiv_2412_08046/ScenarioAndErrata.lean`).
- **Resolution**: `Papers.arxiv_2412_08046.IsShipDelay` formalizes the Section 3.1 shipping
  lead-time equations verbatim, while `Papers.arxiv_2412_08046.IsShipDelayRepaired` defines
  $F^{Out}_{mau} = \sum_{t : t + \tau_{mat} = u} F^{In}_{mat}$ together with horizon cutoff
  $F^{In}_{mat} = 0$ for $t + \tau_{mat} > T$. Theorem
  `Papers.arxiv_2412_08046.isShipDelay_iff_isShipDelayRepaired_of_const` proves that the two
  formulations coincide whenever $\tau_{mat}$ is time-invariant, and
  `Papers.arxiv_2412_08046.sum_fIn_eq_sum_fOut_of_repaired` / `total_mass_balance` establish
  exact mass conservation for arbitrary time-varying $\tau_{mat}$.

### 2. Time-Varying PATP Production Duration Equations (`sections/extensions.tex:22–29`, `sections/disruptions.tex:90`)

- **Compiled source statement**: Section 3.6.1 (`sections/extensions.tex:19–31`, the PATP
  production-duration and horizon-boundary equations) models multi-period recipe execution durations
  $\tau^P_{prt}$ via:
  $$P^{In}_{prt} = P^{Out}_{pr\{t+\tau^P_{prt}\}}, \qquad P^{In}_{prt} = 0 \quad (t+\tau^P_{prt} > |\mathcal{T}|), \qquad P^{Out}_{prt} = 0 \quad (t-\tau^P_{prt} < 0),$$
  and Section 4 (`sections/disruptions.tex:90`) extends time-varying delay disruptions to
  $\tau^P_{prt}$.
- **Discrepancy under time-varying $\tau^P_{prt}$**: Exactly as for shipping delays, when
  $\tau^P_{prt}$ varies with $t$ (for example $\tau^P = (2, 1, 0)$ over $T = 2$), period $u = 1$
  satisfies $1 \not< \tau^P_1 = 1$ and is not in the image of $t \mapsto t + \tau^P_t$, permitting
  $P^{Out}_{pr1} > 0$ with $P^{In} \equiv 0$ and creating finished product without consuming raw
  material (`Papers.arxiv_2412_08046.erratum_timeVarying_prodDelay_nonconserving` in
  `Papers/arxiv_2412_08046/ScenarioAndErrata.lean`, satisfying `IsExtFeasible` with `patp := true`,
  `IsArcMatConsistent`, `IsMassBalancedRecipe`, and `IsTerminalFlowDirection`).
- **Resolution**: `Papers.arxiv_2412_08046.IsProdDelay` formalizes the Section 3.6.1
  production-duration equations verbatim, and `Papers.arxiv_2412_08046.IsProdDelayRepaired` replaces
  the pointwise shift by the arrival-sum balance
  $P^{Out}_{pru} = \sum_{t : t + \tau^P_{prt} = u} P^{In}_{prt}$. Theorem
  `Papers.arxiv_2412_08046.isProdDelay_iff_isProdDelayRepaired_of_const` proves equivalence for
  time-invariant $\tau^P_{prt}$, and `Papers.arxiv_2412_08046.total_mass_balance_patp` proves
  global mass conservation under `IsProdDelayRepaired`.

### 3. Time-Window SLA MILP Reformulation (`sections/extensions.tex:121–130, 158, 175`)

- **Compiled source statement**: Section 3.6.3 (`sections/extensions.tex:120–130`) poses the
  time-window Service Level Agreement disjunction
  $$\left[\begin{gathered} W_{mst} \\ B^{SLA}_{mst} \le \sum_{t'=t}^{t+\tau^{SLA}_{mst}} B_{mst'} \le B^U_{mst} \end{gathered}\right] \vee \left[\begin{gathered} \neg W_{mst} \\ B_{mst} = 0 \end{gathered}\right] \quad (t + \tau^{SLA}_{mst} \le |\mathcal{T}|),$$
  and `sections/extensions.tex:158, 175` states that the time-window SLA MILP reformulation,
  $$B^{SLA}_{mst} w_{mst} \le \sum_{t'=t}^{t+\tau^{SLA}_{mst}} B_{mst'} \le B^U_{mst} w_{mst},$$
  is an equivalent MILP reformulation under $w_{mst} = \mathbb{1}\{W_{mst}\}$.
- **Discrepancy for positive window $\tau^{SLA}_{mst} > 0$**: When $W_{mst} = \mathrm{False}$
  ($w_{mst} = 0$) and $\tau^{SLA}_{mst} > 0$, the time-window SLA disjunction only requires
  $B_{mst} = 0$ at period $t$, permitting an SLA contract to be activated at a later period
  $t' \in \{t + 1, \dots, t + \tau^{SLA}_{mst}\}$. By contrast, the paper's time-window SLA MILP
  reformulation imposes $\sum_{t'=t}^{t+\tau^{SLA}_{mst}} B_{mst'} \le B^U_{mst} \cdot 0 = 0$,
  which under $B_{mst'} \ge 0$ forces $B_{mst'} = 0$ across the entire future window
  $[t, t + \tau^{SLA}_{mst}]$. Theorem
  `Papers.arxiv_2412_08046.erratum_slaWindow_milp_inequivalent` (`ScenarioAndErrata.lean`) exhibits
  a schedule on $T = 2$ with $\tau^{SLA} = 1$, $B^{SLA} = 2$, $B^U = 5$,
  $W = (\mathrm{False}, \mathrm{True}, \mathrm{False})$, and $B = (0, 3, 0)$ that satisfies
  $\mathcal{S}^{SLA} \subseteq \mathcal{S}$, `IsBaseFeasible`, and the time-window SLA disjunction
  (`IsSlaWindowDisjunctive`), yet violates the verbatim time-window SLA MILP reformulation
  (`IsSlaWindowMilp`) at $t = 0$.
- **Resolution**: `Papers.arxiv_2412_08046.IsSlaWindowMilp` formalizes the Section 3.6.3
  time-window SLA MILP reformulation verbatim, while
  `Papers.arxiv_2412_08046.IsSlaWindowMilpRepaired` imposes the single-period deactivation bound
  $B_{mst} \le B^U_{mst} w_{mst}$, the window lower bound
  $B^{SLA}_{mst} w_{mst} \le \sum_{t'=t}^{t+\tau^{SLA}_{mst}} B_{mst'}$, and the big-$M$ window
  upper bound $\sum_{t'=t}^{t+\tau^{SLA}_{mst}} B_{mst'} \le B^U_{mst} + M_{mst}(1 - w_{mst})$
  (paired with variable bounds $0 \le B_{mst} \le B^U_{mst}$, and with canonical tight excess
  constant $M_{mst} = \left(\sum_{t'=t}^{t+\tau^{SLA}_{mst}} B^U_{mst'}\right) - B^U_{mst}$ given by
  `slaWindowBigM`). Theorem
  `Papers.arxiv_2412_08046.isSlaWindowDisjunctive_iff_isSlaWindowMilpRepaired` proves exact
  equivalence with the time-window SLA disjunction, and
  `isSlaWindowMilpRepaired_zero_iff_isSlaSingleMilp` verifies reduction to the single-period SLA
  MILP reformulation (`IsSlaSingleMilp`) when $\tau^{SLA}_{mst} = 0$.

## Source & Attribution

- **Title**: *Optimal Reactive Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions*
- **Author(s)**: Daniel Ovalle, Joshua L. Pulsipher, Yixin Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann
- **Copyright**: Copyright © 2024 Daniel Ovalle, Joshua L. Pulsipher, Yixin Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08046 (`arXiv:2412.08046v1`, `arXiv:2412.08046`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Shared mathematical carriers**:
  - `TauCeti.Combinatorics.Network.Basic` (`TauCeti.Network ℝ N`, `TauCeti.Network.ofCapacity`) for per-material capacitated network projections and parallel-mode capacity aggregation (`SupplyChainNetwork.toTauCetiNetwork`, `dowTauCetiFluidF`).
  - `PaperLib.Optimization.BigM.IntervalIndicator` (`Optimization.IsBinary`) for `{0, 1}` mixed-integer reformulations of Generalized Disjunctive Programming (GDP) Boolean decisions.
  - `PaperLib.Optimization.PiecewiseLinear.SymmetricEpigraph` (`Optimization.IsSymmLinearEpigraph`, `Optimization.IsSymmLinearEpigraphKKT`) for symmetric absolute-value linear epigraph reformulations and KKT exactness in Final Inventory Deviation (FID).
- **Formalized mathematical content vs. numerical solver experiments**:
  - All compiled mathematical formulations, GDP-to-MILP reformulations, structural network properties, disruption models, sensitivity properties, and case-study network structures across `sections/problem_statement.tex`, `sections/base_model.tex`, `sections/extensions.tex`, `sections/disruptions.tex`, `sections/results.tex`, and `sections/nomenclature.tex` are formalized and proved.
  - Empirical Gurobi wall-clock solve-time plots, root-node integrality-gap runtime statistics, and confidential industrial numerical demand/cost tables reported in Section 6 (`sections/results.tex`) are computational experiments rather than mathematical theorems; the mathematical objects underlying Section 5 and Section 6 — the 15-node, 12-material, 10-product Dow-inspired silicone rubber network (`dowNet`), all 48 extension configurations (`card_extensionFlags`), disruption feasibility/monotonicity, forced-order infeasibility and FID recovery, and penalty-sensitivity monotonicity/convexity/plateaus — are formalized directly.
  - Three statement discrepancies in the compiled preprint (time-varying shipping delays, time-varying PATP production durations, and time-window SLA MILP big-M constraints) are documented with both verbatim predicates, compiling counterexamples, and repaired equivalences in `## Formalization Notes` and `ScenarioAndErrata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_08046.lean` | Top-level umbrella exporting all modules in `Papers.arxiv_2412_08046`. |
| `Papers/arxiv_2412_08046/Network.lean` | `NodeRole`, `SupplyChainNetwork`, four-role node partition (`suppliers`, `plants`, `warehouses`, `customers`), `inArcs`/`outArcs` sum identities, `toTauCetiNetwork`, `IsArcMatConsistent`, `IsMassBalancedRecipe`, `boolIndicator`, `BaseParams`, and `BaseSchedule`. |
| `Papers/arxiv_2412_08046/BaseModel.lean` | Section 3 base multiperiod MILP: `IsShipDelay` and arrival-sum `IsShipDelayRepaired` (`isShipDelay_iff_isShipDelayRepaired_of_const`), warehouse/plant/demand/purchase balances, initial state and hard terminal recovery, GDP order cancellation `IsUnmetDisjunctive` ↔ `IsUnmetMilp`, cumulative unmet telescoping, LP relaxation bound `baseProfit_le_lpRelax`, optimal non-cancellation `cancel_eq_zero_of_order_eq_zero_optimal`, global mass conservation `total_mass_balance`, and MILP optimum attainment `exists_isBaseOptimal_of_feasible`. |
| `Papers/arxiv_2412_08046/Extensions.lean` | Section 3.6 extensions and Section 6.2 48-model family: PATP (`IsProdDelay`, `IsProdDelayRepaired`, `IsPlantBalDelay`, `total_mass_balance_patp`), FTC (`IsFixedFlowDisjunctive` ↔ `IsFixedFlowMilp`, `fixedTransportCost`), SLA (`IsSlaSingleDisjunctive` ↔ `IsSlaSingleMilp`, `IsSlaWindowDisjunctive`, verbatim `IsSlaWindowMilp`, repaired `IsSlaWindowMilpRepaired` ↔ `IsSlaWindowDisjunctive`), FID (`IsFidDeviation`, `isFidDeviation_iff_abs_le`, `isFidDeviation_kkt_exact`), NID (`IsNegInvDisjunctive` ↔ `IsNegInvMilp`, `negDev_eq_min_sub_zero`), `ExtensionFlags` (`Fintype.card ExtensionFlags = 48`), `IsExtFeasible`, `extProfit_le_lpRelax`, and `exists_isExtOptimal_of_feasible`. |
| `Papers/arxiv_2412_08046/DisruptionsAndSensitivity.lean` | Section 4 and Sections 6.3–6.4: bound-tightening disruptions (`IsBoundTightened`, `IsWindowBoundTightened`, `IsImmediateDisruption`, `IsScheduledDisruption`, `IsShutdown`), optimal-profit monotonicity, lead-time disruptions (`IsDelayIncreased` and rerouting preservation), economic parameter perturbations (affine linearity, Lipschitz perturbation bound, convexity of optimal profit), forced fulfillment (`IsForcedOrder`) and FID recovery (`IsTerminalFidEpigraph`), and uniform penalty sensitivity (`optimalProfit_antitone_penalties`, `optimalProfit_convex_penalties`, plateau invariance theorems, and concrete witnesses). |
| `Papers/arxiv_2412_08046/CaseStudy.lean` | Section 5 silicone rubber network (`dowNet`: 15 nodes, 12 materials, 10 recipes, 15 arcs with parallel marine/air transport `W1 → W2` and dual-role intermediates `Fluid F` and `Blend C`), `TauCeti.Network` instantiation (`dowTauCetiFluidF_parallel`), and joint feasibility and global optimality witnesses across all 48 configurations (`dowNet_all48_feasible`, `dowNet_all48_optimal`). |
| `Papers/arxiv_2412_08046/ScenarioAndErrata.lean` | Multi-period PATP witness (`dowNet_patp_positive_delay_feasible`), marine-shutdown + Plant-1-shutdown NID/FID reactive witness (`dowNet_disruption_nid_fid_feasible`), reflected displaced ReLU benchmark (`negRelu_fig4_benchmark`), single-order cumulative late-delivery penalty identity (`cum_late_penalty_single_unit`), zero-order cancellation suboptimality (`zero_order_cancel_suboptimal`), and compiling counterexamples for the three statement discrepancies (`erratum_timeVarying_shipDelay_nonconserving`, `erratum_timeVarying_shipDelay_collision`, `erratum_timeVarying_prodDelay_nonconserving`, `erratum_slaWindow_milp_inequivalent`). |
