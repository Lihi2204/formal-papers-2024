# Equitable Deployment of Energy Storage in Disadvantaged Communities (`arXiv:2408.07288v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the extended Justice40 equity optimization framework from Miguel Heleno,
Paul Lesur, and Alexandre Moreira (`arXiv:2408.07288v1`, 2024-08-14).

## Formalization Notes

This formalization covers the mathematical optimization models in Sections 2, 3, and 4.2–4.4 of
Heleno, Lesur, and Moreira (`arXiv:2408.07288v1`). Two typographical discrepancies in the printed
equations are separated via explicit counterexamples and repaired in the main model predicates:

### 1. Self-referential time index in the battery state-of-charge equation (`eq:soc`)

- **Source location**: Section 3.3.1, Eq. (`eq:soc`).
- **Note**: Eq. (`eq:soc`) is printed as
  $$soc_{k,t} = soc_{k,t} + pc_{k,t} - pd_{k,t} \qquad \forall k \in \mathcal{K}_{batt}$$
  with the same time subscript $t$ on both sides of the equality. Canceling $soc_{k,t}$ forces
  $pc_{k,t} = pd_{k,t}$ in every period (`Papers.arxiv_2408_07288.IsLiteralSocEq.pc_eq_pd`).
  Because Eq. (`eq:solar_time`) and nonnegativity force $pc_{k,t} = 0$ whenever hourly solar
  productivity $\zeta_{\tau,t} = 0$, the literal equation prevents batteries from discharging during
  non-solar hours (`Papers.arxiv_2408_07288.IsLiteralSocEq.pd_eq_zero_of_zeta_zero`) and precludes
  any intertemporal charge-then-discharge arbitrage.
- **Lean counterexample**: `Papers.arxiv_2408_07288.exists_repaired_not_literal_dispatch` in
  `Papers/arxiv_2408_07288/TimeResolvedStorage.lean` constructs a concrete two-period profile
  (`zeta = ![1, 0]`, `eld = ![0, 1]`, `dRts = 1`, `capBatt = 1`, `dur = 1`) and periodic dispatch
  charging `1` unit in period `0` and discharging `1` unit in period `1` (`aggSt = 1`), satisfying
  all operational bounds while violating `Papers.arxiv_2408_07288.IsLiteralSocEq`.
- **Amended formalization**: `Papers.arxiv_2408_07288.IsTimeResolvedDispatch.soc_transition`
  replaces the transition with $soc_{k,t+1} = soc_{k,t} + pc_{k,t} - pd_{k,t}$ over `Fin (T + 1)`,
  paired with periodic annual boundary condition `soc (Fin.last T) = soc 0` in
  `Papers.arxiv_2408_07288.IsTimeModelFeasible.soc_periodic`.

### 2. Omitted solar productivity factor $\zeta_\tau$ in the disjunctive storage cap (`1_st_l`)

- **Source location**: Section 3.3.3, Eq. (`1_st_l`).
- **Note**: Eq. (`1_st_l`) is printed as
  $$st^{rts}_k \le \overline{RTS_k} \cdot \delta_k^{batt}$$
  whereas the immediately preceding Big-$M$ lower bound (`1_st_g`) reads
  $st^{rts}_k \ge \overline{st^{rts}_k} - \zeta_\tau \cdot \overline{RTS_k} \cdot (1 -
  \delta_k^{batt})$, and annual solar generation (`eqn:rtop_generation`) is
  $d_k^{rts} \cdot \zeta_\tau$. Omitting $\zeta_\tau$ on the right-hand side of (`1_st_l`) forces
  annual stored energy $st^{rts}_k$ (in kWh/yr) below the unscaled nameplate capacity bound
  $\overline{RTS_k}$ (in kW) whenever a battery is installed ($\delta_k^{batt} = 1$), proved in
  `Papers.arxiv_2408_07288.IsStorageDisjLiteral.stOpp_le_rtsMax_of_delta_one`.
- **Lean counterexample**: `Papers.arxiv_2408_07288.exists_storageDisjLiteral_infeasible` in
  `Papers/arxiv_2408_07288/PiecewiseApproximation.lean` provides annual household parameters
  (`zeta = 1200`, `rtsMax = 5`, `z1 = 1`, `horizon = 8760`, `sSc = 300`, `ySc = 900`,
  `sSt = 400`, `ySt = -400`) satisfying breakpoint continuity and energy conservation at
  `dRts = 4` (`2100 + 1200 ≤ 1200 * 4`), for which `(sc, stOpp, st) = (2100, 1200, 1200)` satisfies
  `IsSelfConsumptionDisj` and `IsStorageDisjRepaired`, whereas `IsStorageDisjLiteral` admits no
  feasible `(stOpp', st')` when `deltaBatt = 1`.
- **Amended formalization**: `Papers.arxiv_2408_07288.IsStorageDisjRepaired.st_le_cap` restores
  the scaling factor $\zeta_\tau$ in the upper bound (`st ≤ p.zeta * p.rtsMax * deltaBatt`),
  recovering dimensional consistency and exact equivalence with the piecewise function `pwlStored`
  (`Papers.arxiv_2408_07288.exists_disjunctive_iff_pwl`).

## Source & Attribution

- **Title**: *A Modeling Framework for Equitable Deployment of Energy Storage in Disadvantaged
  Communities*
- **Authors**: Miguel Heleno, Paul Lesur, Alexandre Moreira
- **Copyright**: Copyright © 2024 Miguel Heleno, Paul Lesur, Alexandre Moreira (retained under the
  source license).
- **Source**: [https://arxiv.org/abs/2408.07288v1](https://arxiv.org/abs/2408.07288v1)
  (`arXiv:2408.07288v1`, `math.OC`, submitted `2024-08-14`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**),
  canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper and these adapted Lean 4 formalization files are
  provided **without warranties** of any kind, express or implied (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2408_07288.lean`,
  `Papers/arxiv_2408_07288/*.lean`, and `Papers/arxiv_2408_07288/README.md`) is an AI-generated
  Lean 4 formalization adapted from `arXiv:2408.07288v1`, translating the mathematical optimization
  models into Lean 4 and supplying verified proofs and counterexamples.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope & Verification

- **Axioms**: Every module builds under standard Lean axioms only (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Formalized scope**: Sections 2, 3, and 4.2–4.4 mathematical optimization models, structural
  equivalences, net-metering/net-billing storage theorems, piecewise Big-$M$ and hourly dispatch
  characterizations, the cross-model inequity error bound, and non-degenerate multi-tract
  witnesses using Section 4.2 Table 1 economic assumptions (`r = 3%`, `pvRem = 0.6 * pel`, `4`-hour
  battery duration, `6%` burden threshold, and technology lifetimes `35`/`20`/`20`/`15`/`5` years).
- **Empirical scope**: Section 4.1–4.3 Wayne County dataset assembly (LEAD, REPLICA, NSRDB, SAM,
  ResStock across 3,651 households, 1,019 household archetypes, and 436 census tracts) and
  numerical MILP solver runtimes and aggregate output indicators (`tab:table_T`, Figures 4–9) are
  empirical data-driven simulations outside algebraic theorem proving.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2408_07288`.

| Paper Section | Source Equation Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Base Justice40) | `eqn:objective_alternative`–`eqn:burden_delta_lim` | `BaseModel.lean` | `BaseInstance`, `BaseDecision`, `IsBaseFeasible`, `IsBaseFeasible.tightenDeviations`, `isBaseFeasible_zeroBaseDecision`, `exists_baseFeasible_nonzero_witness` |
| Sections 3.1–3.2 (Co-Deployment & Net-Billing) | `eqn:linear_rel_PV_batt`–`eqn:energy burden_new` | `StorageLinearization.lean` | `IsBatteryCapLinearized`, `batteryCost_linear_iff_nonlinear`, `exists_batteryCapLinearized_fractional_gap`, `netBillingBurden`, `netBillingBurden_eq_netMetering_add_gridPenalty`, `netBillingBurden_lt_of_storage_shift` |
| Section 3.3.1 (Time-Resolved Dispatch & Exact Curve) | `eq:stagg`–`eq:lim_dc`, `eqn:rts_sc` | `TimeResolvedStorage.lean` | `HourlyDispatch`, `IsTimeResolvedDispatch`, `IsLiteralSocEq`, `exists_repaired_not_literal_dispatch`, `exactSelfConsumption`, `IsSurplusThreshold`, `exactSelfConsumption_concaveOn` |
| Sections 3.3.2–3.3.3 (Piecewise Big-$M$ Approximations) | `eqn:components`, `zg`–`st_lim` | `PiecewiseApproximation.lean` | `HouseholdApproxParams`, `pwlSelfConsumption`, `pwlStored`, `IsSelfConsumptionDisj`, `IsStorageDisjRepaired`, `IsStorageDisjLiteral`, `exists_storageDisjLiteral_infeasible`, `exists_disjunctive_iff_pwl` |
| Sections 3.1–3.2 (Extended Core & Base Equivalence) | `eqn:budget constraints`–`eqn:energy burden_new` | `ExtendedCore.lean` | `ExtendedInstance`, `ExtendedDecision`, `extendedTotalCost`, `IsExtendedCoreFeasible`, `toBaseFeasible_of_netMetering`, `toExtendedCore_of_netMetering`, `eb_strict_storage_arbitrage` |
| Sections 3.3 & 4.3–4.4 (`LINEARIZED` & `TIME` MILPs) | `eq:stagg`–`st_lim`, `fig:batt_dep`, `fig:sens_batt` | `ExtendedModel.lean` | `IsLinearizedModelFeasible`, `IsTimeModelFeasible`, `IsLinearizedModelFeasible.no_storage_below_threshold`, `IsTimeModelFeasible.zeroStorageAt_below_threshold`, `withoutStorage_cost_lt_of_netMetering` |
| Sections 4.2–4.3 (Table 1 & Cross-Model Validation) | `tab:intervention_costs_case_study`, `tab:table_T` | `ModelComparison.lean` | `time_vs_linearized_objective_error_le`, `exists_linearizedModelFeasible_caseStudy_witness`, `exists_timeModelFeasible_caseStudy_witness` |
