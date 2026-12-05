module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07288.ExtendedCore
public import Papers.arxiv_2408_07288.PiecewiseApproximation
public import Papers.arxiv_2408_07288.TimeResolvedStorage

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Integrated Extended Justice40 Optimization Models (Linearized and Time-Resolved)

Formalization of the complete county-wide `LINEARIZED` and `TIME` extended Justice40 MILP
formulations of Heleno, Lesur, and Moreira (`arXiv:2408.07288`, Sections 3.3 and 4.3–4.4),
uniting `ExtendedCore`, `PiecewiseApproximation`, and `TimeResolvedStorage`:

1. **County-wide LINEARIZED MILP model**: `LinearizedApproxDecision` and
   `IsLinearizedModelFeasible`, uniting `IsExtendedCoreFeasible` with the disjunctive Big-$M$
   systems `IsSelfConsumptionDisj` and `IsStorageDisjRepaired`; exact piecewise characterization
   (`IsLinearizedModelFeasible.pwl_eq_of_continuous`); no-surplus battery exclusion below $Z_k^1$
   (`IsLinearizedModelFeasible.no_storage_below_threshold`); and net-metering storage irrelevance
   and strict cost dominance (`IsLinearizedModelFeasible.withoutStorage_feasible_of_netMetering`,
   `IsLinearizedModelFeasible.withoutStorage_cost_lt_of_netMetering`).
2. **County-wide TIME MILP model**: `TimeResolvedDecision` and `IsTimeModelFeasible`, uniting
   `IsExtendedCoreFeasible` with periodic hourly dispatch trajectories `IsTimeResolvedDispatch`;
   upper bounds on self-consumption, combined utilization, and storage throughput
   (`IsTimeModelFeasible.sc_le_exactSelfConsumption`, `IsTimeModelFeasible.sc_add_st_le_gen`,
   `IsTimeModelFeasible.st_le_cap_div_dur`); net-metering storage irrelevance and strict cost
   dominance (`IsTimeModelFeasible.withoutStorage_feasible_of_netMetering`,
   `IsTimeModelFeasible.withoutStorage_cost_lt_of_netMetering`); and strict suboptimality of
   battery deployment below $Z_k^1$ (`IsTimeModelFeasible.zeroStorageAt_below_threshold`).

## Main declarations

- **Decision structures**: `LinearizedApproxDecision`, `TimeResolvedDecision`.
- **LINEARIZED model**: `IsLinearizedModelFeasible`, `isLinearizedModelFeasible_def`,
  `isLinearizedModelFeasible_iff`, `IsLinearizedModelFeasible.pwl_eq_of_continuous`,
  `IsLinearizedModelFeasible.no_storage_below_threshold`,
  `LinearizedApproxDecision.withoutStorage`, `LinearizedApproxDecision.tightenDeviations`,
  `IsLinearizedModelFeasible.withoutStorage_feasible_of_netMetering`,
  `IsLinearizedModelFeasible.withoutStorage_cost_lt_of_netMetering`,
  `IsLinearizedModelFeasible.tightenDeviations`.
- **TIME model**: `IsTimeModelFeasible`, `isTimeModelFeasible_def`, `isTimeModelFeasible_iff`,
  `IsTimeModelFeasible.sc_le_exactSelfConsumption`, `IsTimeModelFeasible.sc_add_st_le_gen`,
  `IsTimeModelFeasible.st_le_cap_div_dur`, `HourlyDispatch.withoutStorage`,
  `TimeResolvedDecision.withoutStorage`, `TimeResolvedDecision.tightenDeviations`,
  `IsTimeModelFeasible.withoutStorage_feasible_of_netMetering`,
  `IsTimeModelFeasible.withoutStorage_cost_lt_of_netMetering`,
  `IsTimeModelFeasible.zeroStorageAt_below_threshold`, `IsTimeModelFeasible.tightenDeviations`.

## Source correspondence

Corresponds to `arXiv:2408.07288v1`:
- Section 3.3.1 & Section 4.3 (`eq:stagg`–`eq:lim_dc`, TIME model): `TimeResolvedDecision`,
  `IsTimeModelFeasible`, `IsTimeModelFeasible.sc_le_exactSelfConsumption`,
  `IsTimeModelFeasible.sc_add_st_le_gen`, `IsTimeModelFeasible.st_le_cap_div_dur`.
- Sections 3.3.2–3.3.3 & Section 4.3 (`eqn:components`–`st_lim`, LINEARIZED model):
  `LinearizedApproxDecision`, `IsLinearizedModelFeasible`,
  `IsLinearizedModelFeasible.pwl_eq_of_continuous`.
- Section 4.4 (`fig:batt_dep`, `fig:sens_batt`):
  `IsLinearizedModelFeasible.no_storage_below_threshold`,
  `IsTimeModelFeasible.zeroStorageAt_below_threshold`, and net-metering storage dominance
  theorems (`withoutStorage_feasible_of_netMetering`, `withoutStorage_cost_lt_of_netMetering`).

## Formalization notes

- `IsTimeModelFeasible` imposes hourly dispatch feasibility and aggregation over `k ∈ inst.eligRts`;
  for `k ∈ inst.eligRts \ inst.eligBatt`, `x.capBatt k = 0`, forcing zero battery charge and
  discharge whenever `0 < inst.dur` (`IsTimeResolvedDispatch.eq_zero_of_cap_zero`).
- Periodic annual state-of-charge balance `(x.dispatch k).soc (Fin.last T) = (x.dispatch k).soc 0`
  is stated explicitly in `IsTimeModelFeasible.soc_periodic`.

- Uses the repaired intertemporal state-of-charge transition
  `soc_{k,t+1} = soc_{k,t} + pc_{k,t} - pd_{k,t}` (`IsTimeResolvedDispatch`) in place of literal
  Eq. (`eq:soc`), and the dimensionally consistent storage capacity cap
  `st ≤ ζ_τ · RTS_k · δ_k^{batt}` (`IsStorageDisjRepaired`) in place of literal Eq. (`1_st_l`).
-/

@[expose] public section

namespace Papers.arxiv_2408_07288

/-! ### 1. Decision structures for LINEARIZED and TIME models -/

section ModelDecisions

/-- Decision variables for the full county-wide LINEARIZED Justice40 MILP model of Sections
3.3.2–3.3.3 and 4.3, augmenting `ExtendedDecision` with surplus indicators `z` and storage
opportunities `stOpp`. -/
@[ext]
structure LinearizedApproxDecision (τType kType : Type*) extends
    ExtendedDecision τType kType where
  /-- Binary surplus indicator $z_k$ (`1` when rooftop PV exceeds threshold $Z_k^1$). -/
  z : kType → ℝ
  /-- Linearized battery storage opportunity $\overline{st_k^{rts}}$ available if deployed. -/
  stOpp : kType → ℝ

/-- Decision variables for the full county-wide TIME Justice40 MILP model of Sections 3.3.1 and
4.3, augmenting `ExtendedDecision` with hourly dispatch trajectories over `T` periods. -/
@[ext]
structure TimeResolvedDecision (τType kType : Type*) (T : ℕ) extends
    ExtendedDecision τType kType where
  /-- Hourly rooftop solar and battery dispatch variables for each household archetype $k$. -/
  dispatch : kType → HourlyDispatch T

end ModelDecisions

/-! ### 2. Full county-wide LINEARIZED MILP model -/

section LinearizedModel

variable {τType kType : Type*}

/-- Full county-wide feasibility predicate for the LINEARIZED Justice40 + storage MILP model of
Sections 3.3.2–3.3.3 and Section 4.3. -/
structure IsLinearizedModelFeasible [Fintype τType] (inst : ExtendedInstance τType kType)
    (approx : kType → HouseholdApproxParams) (x : LinearizedApproxDecision τType kType) : Prop where
  /-- Core extended feasibility (Sections 2, 3.1, and 3.2). -/
  core : IsExtendedCoreFeasible inst x.toExtendedDecision
  /-- Binary surplus indicator `z_k ∈ {0, 1}` for rooftop-solar-eligible archetypes. -/
  z_binary : ∀ k ∈ inst.eligRts, Optimization.IsBinary (x.z k)
  /-- Disjunctive self-consumption Big-$M$ constraints (`zg`–`1l`). -/
  sc_disj : ∀ k ∈ inst.eligRts, IsSelfConsumptionDisj (approx k) (x.dRts k) (x.z k) (x.sc k)
  /-- Repaired disjunctive storage Big-$M$ constraints (`lim_delta`–`st_lim`). -/
  st_disj : ∀ k ∈ inst.eligRts,
    IsStorageDisjRepaired (approx k) (x.dRts k) (x.z k) (x.deltaBatt k) (x.stOpp k) (x.st k)

/-- Definitional unfolding lemma for `IsLinearizedModelFeasible`. -/
lemma isLinearizedModelFeasible_def [Fintype τType] (inst : ExtendedInstance τType kType)
    (approx : kType → HouseholdApproxParams) (x : LinearizedApproxDecision τType kType) :
    IsLinearizedModelFeasible inst approx x ↔
      IsExtendedCoreFeasible inst x.toExtendedDecision ∧
      (∀ k ∈ inst.eligRts, Optimization.IsBinary (x.z k)) ∧
      (∀ k ∈ inst.eligRts, IsSelfConsumptionDisj (approx k) (x.dRts k) (x.z k) (x.sc k)) ∧
      (∀ k ∈ inst.eligRts,
        IsStorageDisjRepaired (approx k) (x.dRts k) (x.z k)
          (x.deltaBatt k) (x.stOpp k) (x.st k)) :=
  ⟨fun h ↦ ⟨h.core, h.z_binary, h.sc_disj, h.st_disj⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Simplification lemma for `IsLinearizedModelFeasible`. -/
@[simp]
lemma isLinearizedModelFeasible_iff [Fintype τType] (inst : ExtendedInstance τType kType)
    (approx : kType → HouseholdApproxParams) (x : LinearizedApproxDecision τType kType) :
    IsLinearizedModelFeasible inst approx x ↔
      IsExtendedCoreFeasible inst x.toExtendedDecision ∧
      (∀ k ∈ inst.eligRts, Optimization.IsBinary (x.z k)) ∧
      (∀ k ∈ inst.eligRts, IsSelfConsumptionDisj (approx k) (x.dRts k) (x.z k) (x.sc k)) ∧
      (∀ k ∈ inst.eligRts,
        IsStorageDisjRepaired (approx k) (x.dRts k) (x.z k)
          (x.deltaBatt k) (x.stOpp k) (x.st k)) :=
  isLinearizedModelFeasible_def inst approx x

/-- Global piecewise characterization inside `IsLinearizedModelFeasible`: under breakpoint
continuity of both regressions at `(approx k).z1` and consistent solar factor
`(approx k).zeta = inst.zeta (inst.tractOf k)`, `sc`, `st`, and `sg` match `pwlSelfConsumption`,
`pwlStored`, and `pwlGridExport`. -/
theorem IsLinearizedModelFeasible.pwl_eq_of_continuous [Fintype τType]
    {inst : ExtendedInstance τType kType} {approx : kType → HouseholdApproxParams}
    {x : LinearizedApproxDecision τType kType}
    (hx : IsLinearizedModelFeasible inst approx x) {k : kType} (hk : k ∈ inst.eligRts)
    (hContSc : (approx k).sSc * (approx k).z1 + (approx k).ySc =
      (approx k).zeta * (approx k).z1)
    (hContSt : (approx k).sSt * (approx k).z1 + (approx k).ySt = 0)
    (hZeta : (approx k).zeta = inst.zeta (inst.tractOf k)) :
    x.sc k = pwlSelfConsumption (approx k) (x.dRts k) ∧
      x.st k = pwlStored (approx k) (x.dRts k) (x.deltaBatt k) ∧
      x.sg k = pwlGridExport (approx k) (x.dRts k) (x.deltaBatt k) := by
  have hzBin := hx.z_binary k hk
  have hdBin := hx.core.deltaBatt_isBinary k
  have hSc : x.sc k = pwlSelfConsumption (approx k) (x.dRts k) :=
    (hx.sc_disj k hk).eq_pwlSelfConsumption_of_continuous hzBin hContSc
  have hSt : x.st k = pwlStored (approx k) (x.dRts k) (x.deltaBatt k) :=
    ((hx.st_disj k hk).eq_pwlStored_of_continuous hzBin hdBin (hx.sc_disj k hk) hContSt).2
  have hSg : x.sg k = pwlGridExport (approx k) (x.dRts k) (x.deltaBatt k) := by
    rw [pwlGridExport_apply, ← hSc, ← hSt, hZeta]
    linarith [hx.core.rooftop_bal k hk, hx.core.gRts_eq k hk]
  exact ⟨hSc, hSt, hSg⟩

/-- No-surplus battery exclusion (Section 4.4, Fig. `fig:batt_dep`): in any feasible solution of
the LINEARIZED model, if rooftop solar deployment for `k ∈ inst.eligRts` lies strictly below the
surplus threshold (`x.dRts k < (approx k).z1`), then no battery can be deployed
(`x.deltaBatt k = 0`, `x.capBatt k = 0`, `x.cBatt k = 0`, `x.st k = 0`), `x.z k = 0`, and
`x.sc k = (approx k).zeta * x.dRts k` (with `x.sg k = 0` when
`(approx k).zeta = inst.zeta (inst.tractOf k)`). -/
theorem IsLinearizedModelFeasible.no_storage_below_threshold [Fintype τType]
    {inst : ExtendedInstance τType kType} {approx : kType → HouseholdApproxParams}
    {x : LinearizedApproxDecision τType kType}
    (hx : IsLinearizedModelFeasible inst approx x) {k : kType} (hk : k ∈ inst.eligRts)
    (hlt : x.dRts k < (approx k).z1) :
    x.z k = 0 ∧ x.deltaBatt k = 0 ∧ x.capBatt k = 0 ∧ x.cBatt k = 0 ∧
      x.stOpp k = 0 ∧ x.st k = 0 ∧ x.sc k = (approx k).zeta * x.dRts k ∧
      ((approx k).zeta = inst.zeta (inst.tractOf k) → x.sg k = 0) := by
  have hdBin := hx.core.deltaBatt_isBinary k
  obtain ⟨hz0, hd0, hOpp0, hSt0⟩ :=
    (hx.st_disj k hk).no_battery_below_threshold (hx.z_binary k hk) hdBin (hx.sc_disj k hk) hlt
  have hSc := ((hx.sc_disj k hk).of_z_zero hz0).2
  have hCap0 : x.capBatt k = 0 := by
    by_cases hkB : k ∈ inst.eligBatt
    · exact (hx.core.batt_cap k hkB).eq_zero_of_delta_zero hd0
    · exact (hx.core.batt_zero_of_not_mem k hkB).2.1
  have hcBatt0 : x.cBatt k = 0 := by
    by_cases hkB : k ∈ inst.eligBatt
    · rw [hx.core.cBatt_eq k hkB, hCap0, batteryCostLinear_apply, mul_zero, zero_mul]
    · exact (hx.core.batt_zero_of_not_mem k hkB).2.2
  refine ⟨hz0, hd0, hCap0, hcBatt0, hOpp0, hSt0, hSc, fun hZeta ↦ ?_⟩
  have hBal := hx.core.rooftop_bal k hk
  have hGen := hx.core.gRts_eq k hk
  rw [hSc, hSt0] at hBal
  rw [← hZeta, mul_comm (x.dRts k)] at hGen
  linarith

/-- Strip all battery installations from a `LinearizedApproxDecision`, converting stored PV energy
directly into grid export while keeping `z`, `stOpp`, `sc`, and all non-storage decisions
unchanged. -/
def LinearizedApproxDecision.withoutStorage (x : LinearizedApproxDecision τType kType) :
    LinearizedApproxDecision τType kType :=
  { toExtendedDecision := x.toExtendedDecision.withoutStorage
    z := x.z
    stOpp := x.stOpp }

/-- Definitional unfolding lemma for `LinearizedApproxDecision.withoutStorage`. -/
lemma LinearizedApproxDecision.withoutStorage_def (x : LinearizedApproxDecision τType kType) :
    x.withoutStorage =
      { toExtendedDecision := x.toExtendedDecision.withoutStorage
        z := x.z
        stOpp := x.stOpp } := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.withoutStorage_toExtendedDecision
    (x : LinearizedApproxDecision τType kType) :
    x.withoutStorage.toExtendedDecision = x.toExtendedDecision.withoutStorage := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.withoutStorage_toBaseDecision
    (x : LinearizedApproxDecision τType kType) :
    x.withoutStorage.toBaseDecision = x.toBaseDecision := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.withoutStorage_z
    (x : LinearizedApproxDecision τType kType) (k : kType) :
    x.withoutStorage.z k = x.z k := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.withoutStorage_stOpp
    (x : LinearizedApproxDecision τType kType) (k : kType) :
    x.withoutStorage.stOpp k = x.stOpp k := rfl

/-- Tighten the positive and negative energy-burden deviation variables of a
`LinearizedApproxDecision`. -/
def LinearizedApproxDecision.tightenDeviations (x : LinearizedApproxDecision τType kType)
    (inst : ExtendedInstance τType kType) : LinearizedApproxDecision τType kType :=
  { toExtendedDecision := x.toExtendedDecision.tightenDeviations inst
    z := x.z
    stOpp := x.stOpp }

/-- Definitional unfolding lemma for `LinearizedApproxDecision.tightenDeviations`. -/
lemma LinearizedApproxDecision.tightenDeviations_def (x : LinearizedApproxDecision τType kType)
    (inst : ExtendedInstance τType kType) :
    x.tightenDeviations inst =
      { toExtendedDecision := x.toExtendedDecision.tightenDeviations inst
        z := x.z
        stOpp := x.stOpp } := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.tightenDeviations_toExtendedDecision
    (x : LinearizedApproxDecision τType kType) (inst : ExtendedInstance τType kType) :
    (x.tightenDeviations inst).toExtendedDecision =
      x.toExtendedDecision.tightenDeviations inst := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.tightenDeviations_z
    (x : LinearizedApproxDecision τType kType) (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).z k = x.z k := rfl

@[simp, grind =]
lemma LinearizedApproxDecision.tightenDeviations_stOpp
    (x : LinearizedApproxDecision τType kType) (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).stOpp k = x.stOpp k := rfl

private lemma isStorageDisjRepaired_withoutStorage
    {p : HouseholdApproxParams} {dRts z deltaBatt stOpp st : ℝ}
    (hzBin : Optimization.IsBinary z) (hdBin : Optimization.IsBinary deltaBatt)
    (hSt : IsStorageDisjRepaired p dRts z deltaBatt stOpp st) :
    IsStorageDisjRepaired p dRts z 0 stOpp 0 := by
  have hOppLeCap : stOpp ≤ p.zeta * p.rtsMax := by
    rcases hdBin with rfl | rfl
    · have hst0 : st = 0 := by
        have hcap : st ≤ 0 := by simpa using hSt.st_le_cap
        linarith [hSt.st_nonneg]
      have hge := hSt.st_ge_opp
      rw [hst0, sub_zero, mul_one] at hge
      linarith
    · have hge : stOpp ≤ st := by simpa using hSt.st_ge_opp
      have hcap : st ≤ p.zeta * p.rtsMax := by simpa using hSt.st_le_cap
      linarith
  exact
    { delta_le_z := hzBin.nonneg
      stOpp_ge_upper := hSt.stOpp_ge_upper
      stOpp_le_upper := hSt.stOpp_le_upper
      stOpp_ge_lower := hSt.stOpp_ge_lower
      stOpp_le_lower := hSt.stOpp_le_lower
      st_ge_opp := by linarith
      st_le_cap := by norm_num
      st_le_opp := hSt.stOpp_nonneg
      stOpp_nonneg := hSt.stOpp_nonneg
      st_nonneg := le_rfl }

/-- Net-metering storage irrelevance in the LINEARIZED model (Section 4.4, Fig. `fig:sens_batt`):
when `inst.pvRem = inst.pel` and battery annualized costs weighted by household count are
nonnegative, removing all storage (`x.withoutStorage`) preserves `IsLinearizedModelFeasible`,
achieves the exact same `baseObjective`, and does not increase `extendedTotalCost`. -/
theorem IsLinearizedModelFeasible.withoutStorage_feasible_of_netMetering [Fintype τType]
    [Fintype kType] {inst : ExtendedInstance τType kType}
    {approx : kType → HouseholdApproxParams} {x : LinearizedApproxDecision τType kType}
    (hx : IsLinearizedModelFeasible inst approx x) (hNM : inst.pvRem = inst.pel)
    (hCbatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k) :
    IsLinearizedModelFeasible inst approx x.withoutStorage ∧
      baseObjective inst.toBaseInstance x.withoutStorage.toBaseDecision =
        baseObjective inst.toBaseInstance x.toBaseDecision ∧
      extendedTotalCost inst x.withoutStorage.toExtendedDecision ≤
        extendedTotalCost inst x.toExtendedDecision := by
  obtain ⟨hCore, hCostLe⟩ := hx.core.withoutStorage hNM hCbatt
  have hFeas : IsLinearizedModelFeasible inst approx x.withoutStorage :=
    { core := hCore
      z_binary := hx.z_binary
      sc_disj := hx.sc_disj
      st_disj := fun k hk ↦
        isStorageDisjRepaired_withoutStorage (hx.z_binary k hk) (hx.core.deltaBatt_isBinary k)
          (hx.st_disj k hk) }
  exact ⟨hFeas, rfl, hCostLe⟩

/-- Strict cost dominance of zero storage under net-metering in the LINEARIZED model (Section 4.4):
whenever `inst.pvRem = inst.pel` and some household archetype with positive population deploys a
battery with positive rooftop PV, `beta > 0`, `icBatt > 0`, `discountRate > 0`, and `lifeBatt > 0`,
`x.withoutStorage` strictly reduces `extendedTotalCost` at identical equity `baseObjective`. -/
theorem IsLinearizedModelFeasible.withoutStorage_cost_lt_of_netMetering [Fintype τType]
    [Fintype kType] {inst : ExtendedInstance τType kType}
    {approx : kType → HouseholdApproxParams} {x : LinearizedApproxDecision τType kType}
    (hx : IsLinearizedModelFeasible inst approx x) (hNM : inst.pvRem = inst.pel)
    (hIc : ∀ k ∈ inst.eligBatt, 0 ≤ inst.icBatt k) (hNb : ∀ k ∈ inst.eligBatt, 0 ≤ inst.nb k)
    (hr : 0 < inst.discountRate) (hLife : 0 < inst.lifeBatt)
    (hActive : ∃ k ∈ inst.eligBatt,
      x.deltaBatt k = 1 ∧ 0 < x.dRts k ∧ 0 < inst.beta ∧ 0 < inst.icBatt k ∧ 0 < inst.nb k) :
    IsLinearizedModelFeasible inst approx x.withoutStorage ∧
      baseObjective inst.toBaseInstance x.withoutStorage.toBaseDecision =
        baseObjective inst.toBaseInstance x.toBaseDecision ∧
      extendedTotalCost inst x.withoutStorage.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
  have hCbatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k := fun k hk ↦
    mul_nonneg (hx.core.cBatt_nonneg hIc hr hLife k) (hNb k hk)
  obtain ⟨hFeas, hObj, _⟩ := hx.withoutStorage_feasible_of_netMetering hNM hCbatt
  rcases hActive with ⟨k₀, hk₀, hDelta, hD, hBeta, hIc₀, hNb₀⟩
  have hCap₀ : 0 < x.capBatt k₀ := by
    rw [(hx.core.batt_cap k₀ hk₀).eq_beta_mul_of_delta_one hDelta]
    exact mul_pos hBeta hD
  have hcBatt₀ : 0 < x.cBatt k₀ := by
    rw [hx.core.cBatt_eq k₀ hk₀]
    exact batteryCostLinear_pos hIc₀ hCap₀ hr hLife
  have hSumPos : 0 < ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k :=
    Finset.sum_pos' (fun k hk ↦ hCbatt k hk) ⟨k₀, hk₀, mul_pos hcBatt₀ hNb₀⟩
  have hCostLt :
      extendedTotalCost inst x.withoutStorage.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
    simp only [extendedTotalCost_apply, LinearizedApproxDecision.withoutStorage_toExtendedDecision,
      ExtendedDecision.withoutStorage_toBaseDecision, ExtendedDecision.withoutStorage_cBatt,
      zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  exact ⟨hFeas, hObj, hCostLt⟩

/-- Tightening energy-burden deviations preserves `IsLinearizedModelFeasible` and cannot increase
`baseObjective` when household counts are nonnegative. -/
theorem IsLinearizedModelFeasible.tightenDeviations [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {approx : kType → HouseholdApproxParams}
    {x : LinearizedApproxDecision τType kType}
    (hx : IsLinearizedModelFeasible inst approx x) (hNb : ∀ k, 0 ≤ inst.nb k) :
    IsLinearizedModelFeasible inst approx (x.tightenDeviations inst) ∧
      baseObjective inst.toBaseInstance (x.tightenDeviations inst).toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision := by
  obtain ⟨hCore, hObj⟩ := hx.core.tightenDeviations hNb
  exact ⟨⟨hCore, hx.z_binary, hx.sc_disj, hx.st_disj⟩, hObj⟩

end LinearizedModel

/-! ### 3. Full county-wide TIME MILP model -/

section TimeModel

variable {τType kType : Type*}

/-- Full county-wide feasibility predicate for the TIME Justice40 + storage MILP model of Section
3.3.1 and Section 4.3, coupling `IsExtendedCoreFeasible` with periodic `IsTimeResolvedDispatch`
trajectories for every rooftop-solar-eligible household archetype. -/
structure IsTimeModelFeasible [Fintype τType] (inst : ExtendedInstance τType kType)
    {T : ℕ} (prof : kType → HouseholdTimeProfile T) (x : TimeResolvedDecision τType kType T) :
    Prop where
  /-- Core extended feasibility (Sections 2, 3.1, and 3.2). -/
  core : IsExtendedCoreFeasible inst x.toExtendedDecision
  /-- Repaired hourly solar and storage dispatch feasibility (`eq:solar_time`–`eq:lim_dc`). -/
  dispatch_feasible : ∀ k ∈ inst.eligRts,
    IsTimeResolvedDispatch (prof k) (x.dRts k) (x.capBatt k) inst.dur (x.dispatch k)
  /-- Periodic annual state-of-charge boundary condition `soc T = soc 0`. -/
  soc_periodic : ∀ k ∈ inst.eligRts, (x.dispatch k).soc (Fin.last T) = (x.dispatch k).soc 0
  /-- Aggregate annual self-consumption identity (`eq:scagg`). -/
  sc_agg : ∀ k ∈ inst.eligRts, x.sc k = (x.dispatch k).aggSc
  /-- Aggregate annual battery storage throughput identity (`eq:stagg`). -/
  st_agg : ∀ k ∈ inst.eligRts, x.st k = (x.dispatch k).aggSt
  /-- Aggregate annual grid export identity (`eq:sgagg`). -/
  sg_agg : ∀ k ∈ inst.eligRts, x.sg k = (x.dispatch k).aggSg

/-- Definitional unfolding lemma for `IsTimeModelFeasible`. -/
lemma isTimeModelFeasible_def [Fintype τType] (inst : ExtendedInstance τType kType)
    {T : ℕ} (prof : kType → HouseholdTimeProfile T) (x : TimeResolvedDecision τType kType T) :
    IsTimeModelFeasible inst prof x ↔
      IsExtendedCoreFeasible inst x.toExtendedDecision ∧
      (∀ k ∈ inst.eligRts,
        IsTimeResolvedDispatch (prof k) (x.dRts k) (x.capBatt k) inst.dur (x.dispatch k)) ∧
      (∀ k ∈ inst.eligRts, (x.dispatch k).soc (Fin.last T) = (x.dispatch k).soc 0) ∧
      (∀ k ∈ inst.eligRts, x.sc k = (x.dispatch k).aggSc) ∧
      (∀ k ∈ inst.eligRts, x.st k = (x.dispatch k).aggSt) ∧
      (∀ k ∈ inst.eligRts, x.sg k = (x.dispatch k).aggSg) :=
  ⟨fun h ↦ ⟨h.core, h.dispatch_feasible, h.soc_periodic, h.sc_agg, h.st_agg, h.sg_agg⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Simplification lemma for `IsTimeModelFeasible`. -/
@[simp]
lemma isTimeModelFeasible_iff [Fintype τType] (inst : ExtendedInstance τType kType)
    {T : ℕ} (prof : kType → HouseholdTimeProfile T) (x : TimeResolvedDecision τType kType T) :
    IsTimeModelFeasible inst prof x ↔
      IsExtendedCoreFeasible inst x.toExtendedDecision ∧
      (∀ k ∈ inst.eligRts,
        IsTimeResolvedDispatch (prof k) (x.dRts k) (x.capBatt k) inst.dur (x.dispatch k)) ∧
      (∀ k ∈ inst.eligRts, (x.dispatch k).soc (Fin.last T) = (x.dispatch k).soc 0) ∧
      (∀ k ∈ inst.eligRts, x.sc k = (x.dispatch k).aggSc) ∧
      (∀ k ∈ inst.eligRts, x.st k = (x.dispatch k).aggSt) ∧
      (∀ k ∈ inst.eligRts, x.sg k = (x.dispatch k).aggSg) :=
  isTimeModelFeasible_def inst prof x

/-- In the TIME model, realized annual direct self-consumption for any `k ∈ inst.eligRts` cannot
exceed the exact piecewise-concave curve `exactSelfConsumption (prof k) (x.dRts k)`. -/
theorem IsTimeModelFeasible.sc_le_exactSelfConsumption [Fintype τType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    {k : kType} (hk : k ∈ inst.eligRts) :
    x.sc k ≤ exactSelfConsumption (prof k) (x.dRts k) := by
  rw [hx.sc_agg k hk]
  exact (hx.dispatch_feasible k hk).aggSc_le_exactSelfConsumption

/-- In the TIME model, total local solar utilization `x.sc k + x.st k` cannot exceed annual solar
generation `x.dRts k * (prof k).annualZeta`. -/
theorem IsTimeModelFeasible.sc_add_st_le_gen [Fintype τType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    {k : kType} (hk : k ∈ inst.eligRts) :
    x.sc k + x.st k ≤ x.dRts k * (prof k).annualZeta := by
  rw [hx.sc_agg k hk, hx.st_agg k hk]
  exact (hx.dispatch_feasible k hk).aggSc_add_aggSt_le_linear (hx.soc_periodic k hk).ge

/-- In the TIME model with positive battery duration `0 < inst.dur`, annual stored solar energy
satisfies `x.st k ≤ (T : ℝ) * (x.capBatt k / inst.dur)`. -/
theorem IsTimeModelFeasible.st_le_cap_div_dur [Fintype τType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    (hDur : 0 < inst.dur) {k : kType} (hk : k ∈ inst.eligRts) :
    x.st k ≤ (T : ℝ) * (x.capBatt k / inst.dur) := by
  rw [hx.st_agg k hk]
  exact (hx.dispatch_feasible k hk).aggSt_le_cap_div_dur hDur

/-- Remove battery charging/discharging from an `HourlyDispatch`, routing all previously charged
PV energy directly into grid injection. -/
def HourlyDispatch.withoutStorage {T : ℕ} (u : HourlyDispatch T) : HourlyDispatch T :=
  { sc := u.sc
    sg := fun t ↦ u.sg t + u.pc t
    pc := fun _ ↦ 0
    pd := fun _ ↦ 0
    soc := fun _ ↦ 0 }

/-- Definitional unfolding lemma for `HourlyDispatch.withoutStorage`. -/
lemma HourlyDispatch.withoutStorage_def {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage =
      { sc := u.sc
        sg := fun t ↦ u.sg t + u.pc t
        pc := fun _ ↦ 0
        pd := fun _ ↦ 0
        soc := fun _ ↦ 0 } := rfl

@[simp, grind =]
lemma HourlyDispatch.withoutStorage_sc {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.sc = u.sc := rfl

@[simp, grind =]
lemma HourlyDispatch.withoutStorage_sg {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.sg = fun t ↦ u.sg t + u.pc t := rfl

@[simp, grind =]
lemma HourlyDispatch.withoutStorage_pc {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.pc = fun _ ↦ 0 := rfl

@[simp, grind =]
lemma HourlyDispatch.withoutStorage_pd {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.pd = fun _ ↦ 0 := rfl

@[simp, grind =]
lemma HourlyDispatch.withoutStorage_soc {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.soc = fun _ ↦ 0 := rfl

lemma HourlyDispatch.withoutStorage_aggSc {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.aggSc = u.aggSc := rfl

lemma HourlyDispatch.withoutStorage_aggSt {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.aggSt = 0 := by
  simp [HourlyDispatch.aggSt_apply, HourlyDispatch.withoutStorage]

lemma HourlyDispatch.withoutStorage_aggSg {T : ℕ} (u : HourlyDispatch T) :
    u.withoutStorage.aggSg = u.aggSg + u.aggPc := by
  simp [HourlyDispatch.aggSg_apply, HourlyDispatch.aggPc_apply, HourlyDispatch.withoutStorage,
    Finset.sum_add_distrib]

/-- Strip all battery installations and hourly storage dispatch from a `TimeResolvedDecision`. -/
def TimeResolvedDecision.withoutStorage {T : ℕ} (x : TimeResolvedDecision τType kType T) :
    TimeResolvedDecision τType kType T :=
  { toExtendedDecision := x.toExtendedDecision.withoutStorage
    dispatch := fun k ↦ (x.dispatch k).withoutStorage }

/-- Definitional unfolding lemma for `TimeResolvedDecision.withoutStorage`. -/
lemma TimeResolvedDecision.withoutStorage_def {T : ℕ} (x : TimeResolvedDecision τType kType T) :
    x.withoutStorage =
      { toExtendedDecision := x.toExtendedDecision.withoutStorage
        dispatch := fun k ↦ (x.dispatch k).withoutStorage } := rfl

@[simp, grind =]
lemma TimeResolvedDecision.withoutStorage_toExtendedDecision {T : ℕ}
    (x : TimeResolvedDecision τType kType T) :
    x.withoutStorage.toExtendedDecision = x.toExtendedDecision.withoutStorage := rfl

@[simp, grind =]
lemma TimeResolvedDecision.withoutStorage_toBaseDecision {T : ℕ}
    (x : TimeResolvedDecision τType kType T) :
    x.withoutStorage.toBaseDecision = x.toBaseDecision := rfl

@[simp, grind =]
lemma TimeResolvedDecision.withoutStorage_dispatch {T : ℕ}
    (x : TimeResolvedDecision τType kType T) (k : kType) :
    x.withoutStorage.dispatch k = (x.dispatch k).withoutStorage := rfl

/-- Tighten the positive and negative energy-burden deviation variables of a
`TimeResolvedDecision`. -/
def TimeResolvedDecision.tightenDeviations {T : ℕ} (x : TimeResolvedDecision τType kType T)
    (inst : ExtendedInstance τType kType) : TimeResolvedDecision τType kType T :=
  { toExtendedDecision := x.toExtendedDecision.tightenDeviations inst
    dispatch := x.dispatch }

/-- Definitional unfolding lemma for `TimeResolvedDecision.tightenDeviations`. -/
lemma TimeResolvedDecision.tightenDeviations_def {T : ℕ} (x : TimeResolvedDecision τType kType T)
    (inst : ExtendedInstance τType kType) :
    x.tightenDeviations inst =
      { toExtendedDecision := x.toExtendedDecision.tightenDeviations inst
        dispatch := x.dispatch } := rfl

@[simp, grind =]
lemma TimeResolvedDecision.tightenDeviations_toExtendedDecision {T : ℕ}
    (x : TimeResolvedDecision τType kType T) (inst : ExtendedInstance τType kType) :
    (x.tightenDeviations inst).toExtendedDecision =
      x.toExtendedDecision.tightenDeviations inst := rfl

@[simp, grind =]
lemma TimeResolvedDecision.tightenDeviations_dispatch {T : ℕ}
    (x : TimeResolvedDecision τType kType T) (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).dispatch k = x.dispatch k := rfl

/-- Net-metering storage irrelevance in the TIME model (Section 4.4, Fig. `fig:sens_batt`):
when `inst.pvRem = inst.pel` and battery annualized costs weighted by household count are
nonnegative, removing all battery capacities and dispatch (`x.withoutStorage`) preserves
`IsTimeModelFeasible`, preserves `baseObjective`, and does not increase `extendedTotalCost`. -/
theorem IsTimeModelFeasible.withoutStorage_feasible_of_netMetering [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    (hNM : inst.pvRem = inst.pel) (hCbatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k) :
    IsTimeModelFeasible inst prof x.withoutStorage ∧
      baseObjective inst.toBaseInstance x.withoutStorage.toBaseDecision =
        baseObjective inst.toBaseInstance x.toBaseDecision ∧
      extendedTotalCost inst x.withoutStorage.toExtendedDecision ≤
        extendedTotalCost inst x.toExtendedDecision := by
  obtain ⟨hCore, hCostLe⟩ := hx.core.withoutStorage hNM hCbatt
  have hDisp : ∀ k ∈ inst.eligRts,
      IsTimeResolvedDispatch (prof k) (x.withoutStorage.dRts k) (x.withoutStorage.capBatt k)
        inst.dur (x.withoutStorage.dispatch k) := fun k hk ↦ by
    have hD := hx.dispatch_feasible k hk
    refine
      { solar_balance := fun t ↦ by
          dsimp [TimeResolvedDecision.withoutStorage, HourlyDispatch.withoutStorage]
          linarith [hD.solar_balance t]
        sc_nonneg := hD.sc_nonneg
        sg_nonneg := fun t ↦ add_nonneg (hD.sg_nonneg t) (hD.pc_nonneg t)
        sc_le_eld := hD.sc_le_eld
        soc_transition := fun _ ↦ by
          simp [TimeResolvedDecision.withoutStorage, HourlyDispatch.withoutStorage]
        soc_nonneg := fun _ ↦ le_rfl
        soc_le_cap := fun _ ↦ le_rfl
        pc_nonneg := fun _ ↦ le_rfl
        pc_mul_dur_le := fun _ ↦ by simp [TimeResolvedDecision.withoutStorage,
          HourlyDispatch.withoutStorage]
        pd_nonneg := fun _ ↦ le_rfl
        pd_mul_dur_le := fun _ ↦ by simp [TimeResolvedDecision.withoutStorage,
          HourlyDispatch.withoutStorage] }
  have hFeas : IsTimeModelFeasible inst prof x.withoutStorage :=
    { core := hCore
      dispatch_feasible := hDisp
      soc_periodic := fun _ _ ↦ rfl
      sc_agg := fun k hk ↦ by
        change x.sc k = (x.dispatch k).withoutStorage.aggSc
        rw [HourlyDispatch.withoutStorage_aggSc]
        exact hx.sc_agg k hk
      st_agg := fun k _ ↦ by
        change (0 : ℝ) = (x.dispatch k).withoutStorage.aggSt
        rw [HourlyDispatch.withoutStorage_aggSt]
      sg_agg := fun k hk ↦ by
        change x.sg k + x.st k = (x.dispatch k).withoutStorage.aggSg
        rw [HourlyDispatch.withoutStorage_aggSg, hx.sg_agg k hk, hx.st_agg k hk,
          (hx.dispatch_feasible k hk).aggPc_eq_aggSt_of_periodic (hx.soc_periodic k hk)] }
  exact ⟨hFeas, rfl, hCostLe⟩

/-- Strict cost dominance of zero storage under net-metering in the TIME model (Section 4.4):
whenever `inst.pvRem = inst.pel` and some household archetype with positive population deploys a
battery with positive rooftop PV, `beta > 0`, `icBatt > 0`, `discountRate > 0`, and `lifeBatt > 0`,
`x.withoutStorage` strictly reduces `extendedTotalCost` at identical equity `baseObjective`. -/
theorem IsTimeModelFeasible.withoutStorage_cost_lt_of_netMetering [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    (hNM : inst.pvRem = inst.pel) (hIc : ∀ k ∈ inst.eligBatt, 0 ≤ inst.icBatt k)
    (hNb : ∀ k ∈ inst.eligBatt, 0 ≤ inst.nb k) (hr : 0 < inst.discountRate)
    (hLife : 0 < inst.lifeBatt)
    (hActive : ∃ k ∈ inst.eligBatt,
      x.deltaBatt k = 1 ∧ 0 < x.dRts k ∧ 0 < inst.beta ∧ 0 < inst.icBatt k ∧ 0 < inst.nb k) :
    IsTimeModelFeasible inst prof x.withoutStorage ∧
      baseObjective inst.toBaseInstance x.withoutStorage.toBaseDecision =
        baseObjective inst.toBaseInstance x.toBaseDecision ∧
      extendedTotalCost inst x.withoutStorage.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
  have hCbatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k := fun k hk ↦
    mul_nonneg (hx.core.cBatt_nonneg hIc hr hLife k) (hNb k hk)
  obtain ⟨hFeas, hObj, _⟩ := hx.withoutStorage_feasible_of_netMetering hNM hCbatt
  rcases hActive with ⟨k₀, hk₀, hDelta, hD, hBeta, hIc₀, hNb₀⟩
  have hCap₀ : 0 < x.capBatt k₀ := by
    rw [(hx.core.batt_cap k₀ hk₀).eq_beta_mul_of_delta_one hDelta]
    exact mul_pos hBeta hD
  have hcBatt₀ : 0 < x.cBatt k₀ := by
    rw [hx.core.cBatt_eq k₀ hk₀]
    exact batteryCostLinear_pos hIc₀ hCap₀ hr hLife
  have hSumPos : 0 < ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k :=
    Finset.sum_pos' (fun k hk ↦ hCbatt k hk) ⟨k₀, hk₀, mul_pos hcBatt₀ hNb₀⟩
  have hCostLt :
      extendedTotalCost inst x.withoutStorage.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
    simp only [extendedTotalCost_apply, TimeResolvedDecision.withoutStorage_toExtendedDecision,
      ExtendedDecision.withoutStorage_toBaseDecision, ExtendedDecision.withoutStorage_cBatt,
      zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  exact ⟨hFeas, hObj, hCostLt⟩

/-- Tightening energy-burden deviations preserves `IsTimeModelFeasible` and cannot increase
`baseObjective` when household counts are nonnegative. -/
theorem IsTimeModelFeasible.tightenDeviations [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    (hNb : ∀ k, 0 ≤ inst.nb k) :
    IsTimeModelFeasible inst prof (x.tightenDeviations inst) ∧
      baseObjective inst.toBaseInstance (x.tightenDeviations inst).toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision := by
  obtain ⟨hCore, hObj⟩ := hx.core.tightenDeviations hNb
  exact ⟨⟨hCore, hx.dispatch_feasible, hx.soc_periodic, hx.sc_agg, hx.st_agg, hx.sg_agg⟩, hObj⟩

/-- Below-threshold storage suboptimality in the TIME model (Section 4.4, Fig. `fig:batt_dep`):
even under net-billing (`inst.pvRem ≤ inst.pel`), if a rooftop-solar- and battery-eligible
archetype `k₀` deploys a battery (`x.deltaBatt k₀ = 1`, `0 < x.dRts k₀`) while its PV size lies at
or below its surplus threshold (`x.dRts k₀ ≤ z1` with `IsSurplusThreshold (prof k₀) z1`), and
net-metering burden is nonnegative, then removing the battery at `k₀` yields a feasible TIME
solution with zero storage at `k₀`, no greater `baseObjective`, and strictly lower
`extendedTotalCost`. -/
theorem IsTimeModelFeasible.zeroStorageAt_below_threshold [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {T : ℕ} {prof : kType → HouseholdTimeProfile T}
    {x : TimeResolvedDecision τType kType T} (hx : IsTimeModelFeasible inst prof x)
    {k₀ : kType} {z1 : ℝ} (hk₀Rts : k₀ ∈ inst.eligRts) (hk₀Batt : k₀ ∈ inst.eligBatt)
    (hDelta : x.deltaBatt k₀ = 1) (hDPos : 0 < x.dRts k₀)
    (hBeta : 0 < inst.beta) (hIc₀ : 0 < inst.icBatt k₀) (hNb₀ : 0 < inst.nb k₀)
    (hr : 0 < inst.discountRate) (hLife : 0 < inst.lifeBatt)
    (hAnnualZeta : (prof k₀).annualZeta = inst.zeta (inst.tractOf k₀))
    (hZeta : ∀ t, 0 ≤ (prof k₀).zeta t) (hEld : ∀ t, 0 ≤ (prof k₀).eld t)
    (hThr : IsSurplusThreshold (prof k₀) z1) (hLeZ1 : x.dRts k₀ ≤ z1)
    (hPvLe : inst.pvRem ≤ inst.pel) (hInc₀ : 0 < inst.income k₀)
    (hNmNonneg :
      0 ≤ netMeteringBurden (x.ec k₀) (x.gRts k₀) (x.gCs k₀) (x.gCw k₀) inst.pel (inst.income k₀))
    (hNb : ∀ k, 0 ≤ inst.nb k) :
    ∃ x' : TimeResolvedDecision τType kType T,
      IsTimeModelFeasible inst prof x' ∧
      x'.deltaBatt k₀ = 0 ∧
      x'.st k₀ = 0 ∧
      x'.sg k₀ = 0 ∧
      baseObjective inst.toBaseInstance x'.toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision ∧
      extendedTotalCost inst x'.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
  classical
  obtain ⟨u₀, hu₀Disp, hu₀Start, hu₀End, hu₀Sc, hu₀St, hu₀Sg⟩ :=
    exists_noBattery_exactSelfConsumption_dispatch (prof k₀) (x.dRts k₀) 0 inst.dur
      (hx.core.dRts_nonneg k₀) hZeta hEld le_rfl
  obtain ⟨hExactSc, hExactSurp⟩ :=
    exactSelfConsumption_eq_linear_of_le_threshold hZeta hThr.1 hLeZ1
  have hu₀ScGen : u₀.aggSc = x.gRts k₀ := by
    rw [hu₀Sc, hExactSc, hAnnualZeta, hx.core.gRts_eq k₀ hk₀Rts]
  have hu₀SgZero : u₀.aggSg = 0 := by rw [hu₀Sg, hExactSurp]
  let eb₀ : ℝ :=
    netMeteringBurden (x.ec k₀) (x.gRts k₀) (x.gCs k₀) (x.gCw k₀) inst.pel (inst.income k₀)
  let x' : TimeResolvedDecision τType kType T :=
    { dW := x.dW
      dRts := x.dRts
      cW := x.cW
      cRts := x.cRts
      gRts := x.gRts
      gCs := x.gCs
      gCw := x.gCw
      eg := x.eg
      eld := x.eld
      ec := x.ec
      eb := fun k ↦ if k = k₀ then eb₀ else x.eb k
      deltaEbPos := fun k ↦ if k = k₀ then max (eb₀ - inst.ebThreshold) 0 else x.deltaEbPos k
      deltaEbNeg := fun k ↦ if k = k₀ then max (inst.ebThreshold - eb₀) 0 else x.deltaEbNeg k
      dCs := x.dCs
      dCw := x.dCw
      cCs := x.cCs
      cCw := x.cCw
      deltaBatt := fun k ↦ if k = k₀ then 0 else x.deltaBatt k
      capBatt := fun k ↦ if k = k₀ then 0 else x.capBatt k
      cBatt := fun k ↦ if k = k₀ then 0 else x.cBatt k
      sc := fun k ↦ if k = k₀ then x.gRts k₀ else x.sc k
      st := fun k ↦ if k = k₀ then 0 else x.st k
      sg := fun k ↦ if k = k₀ then 0 else x.sg k
      dispatch := fun k ↦ if k = k₀ then u₀ else x.dispatch k }
  have hCap₀Pos : 0 < x.capBatt k₀ := by
    rw [(hx.core.batt_cap k₀ hk₀Batt).eq_beta_mul_of_delta_one hDelta]
    exact mul_pos hBeta hDPos
  have hcBatt₀Pos : 0 < x.cBatt k₀ := by
    rw [hx.core.cBatt_eq k₀ hk₀Batt]
    exact batteryCostLinear_pos hIc₀ hCap₀Pos hr hLife
  have hCostLt :
      extendedTotalCost inst x'.toExtendedDecision <
        extendedTotalCost inst x.toExtendedDecision := by
    rw [extendedTotalCost_apply, extendedTotalCost_apply]
    have hBaseEq : baseTotalCost inst.toBaseInstance x'.toBaseDecision =
        baseTotalCost inst.toBaseInstance x.toBaseDecision := rfl
    have hSumLt :
        ∑ k ∈ inst.eligBatt, x'.cBatt k * inst.nb k <
          ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k := by
      refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀Batt, ?_⟩
      · by_cases hkEq : k = k₀
        · subst hkEq
          have hc0 : x'.cBatt k = 0 := by simp [x']
          rw [hc0, zero_mul]
          exact mul_nonneg hcBatt₀Pos.le (hNb k)
        · simp [x', hkEq]
      · simp only [x', ↓reduceIte, zero_mul]
        exact mul_pos hcBatt₀Pos hNb₀
    linarith
  have hProdBounds : 0 ≤ inst.beta * x.dRts k₀ ∧
      inst.beta * x.dRts k₀ ≤ inst.rtsMax k₀ * inst.beta := by
    have hCap := hx.core.batt_cap k₀ hk₀Batt
    have hEq := hCap.eq_beta_mul_of_delta_one hDelta
    have hSup := hCap.le_cap_mul_delta
    rw [hDelta, mul_one, hEq] at hSup
    exact ⟨hCap.nonneg.trans hCap.le_scaled, hSup⟩
  have hCore' : IsExtendedCoreFeasible inst x'.toExtendedDecision :=
    { budget_le := by linarith [hx.core.budget_le, hCostLt]
      cW_eq := hx.core.cW_eq
      cRts_eq := hx.core.cRts_eq
      cCs_eq := hx.core.cCs_eq
      cCw_eq := hx.core.cCw_eq
      gRts_eq := hx.core.gRts_eq
      gRts_zero_of_not_mem := hx.core.gRts_zero_of_not_mem
      dW_nonneg := hx.core.dW_nonneg
      dW_le_one := hx.core.dW_le_one
      dRts_nonneg := hx.core.dRts_nonneg
      dRts_le_max := hx.core.dRts_le_max
      dCs_nonneg := hx.core.dCs_nonneg
      dCs_le_max := hx.core.dCs_le_max
      dCw_nonneg := hx.core.dCw_nonneg
      dCw_le_max := hx.core.dCw_le_max
      gCs_eq := hx.core.gCs_eq
      gCs_zero_of_not_mem := hx.core.gCs_zero_of_not_mem
      gCw_eq := hx.core.gCw_eq
      gCw_zero_of_not_mem := hx.core.gCw_zero_of_not_mem
      eg_eq := hx.core.eg_eq
      ec_nonEl_eq := hx.core.ec_nonEl_eq
      eld_nonEl_eq := hx.core.eld_nonEl_eq
      eld_el_eq := hx.core.eld_el_eq
      ec_el_eq := hx.core.ec_el_eq
      eld_nonW_eq := hx.core.eld_nonW_eq
      ec_nonW_eq := hx.core.ec_nonW_eq
      batt_bin := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · exact Optimization.isBinary_zero
        · exact hx.core.batt_bin k hk
      batt_cap := fun k hk ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq
          rw [isBatteryCapLinearized_iff]
          exact ⟨hProdBounds.1, by linarith [hProdBounds.2], by norm_num, le_rfl⟩
        · exact hx.core.batt_cap k hk
      cBatt_eq := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · simp [batteryCostLinear_apply]
        · exact hx.core.cBatt_eq k hk
      batt_zero_of_not_mem := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · exact ⟨rfl, rfl, rfl⟩
        · exact hx.core.batt_zero_of_not_mem k hk
      rooftop_bal := fun k hk ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq; ring
        · exact hx.core.rooftop_bal k hk
      sc_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · have hSum : 0 ≤ x.sc k₀ + x.st k₀ + x.sg k₀ :=
            add_nonneg (add_nonneg (hx.core.sc_nonneg k₀) (hx.core.st_nonneg k₀))
              (hx.core.sg_nonneg k₀)
          linarith [hx.core.rooftop_bal k₀ hk₀Rts]
        · exact hx.core.sc_nonneg k
      st_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · exact le_rfl
        · exact hx.core.st_nonneg k
      sg_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · exact le_rfl
        · exact hx.core.sg_nonneg k
      rooftop_zero_of_not_mem := fun k hk ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq
          exact absurd hk₀Rts hk
        · exact hx.core.rooftop_zero_of_not_mem k hk
      eb_eq := fun k ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq
          rw [netBillingBurden_apply]
          dsimp only [eb₀]
          rw [netMeteringBurden_apply]
          ring
        · exact hx.core.eb_eq k
      eb_decomp := fun k ↦ by
        dsimp only [x']
        split_ifs
        · rcases le_total eb₀ inst.ebThreshold with hle | hge
          · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
          · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
        · exact hx.core.eb_decomp k
      deltaEbPos_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · exact le_max_right _ 0
        · exact hx.core.deltaEbPos_nonneg k
      deltaEbNeg_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · exact le_max_right _ 0
        · exact hx.core.deltaEbNeg_nonneg k
      eb_nonneg := fun k ↦ by
        dsimp only [x']
        split_ifs
        · exact hNmNonneg
        · exact hx.core.eb_nonneg k }
  have hFeas' : IsTimeModelFeasible inst prof x' :=
    { core := hCore'
      dispatch_feasible := fun k hk ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq; exact hu₀Disp
        · exact hx.dispatch_feasible k hk
      soc_periodic := fun k hk ↦ by
        dsimp only [x']
        split_ifs with hkEq
        · subst hkEq; rw [hu₀End, hu₀Start]
        · exact hx.soc_periodic k hk
      sc_agg := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · exact hu₀ScGen.symm
        · exact hx.sc_agg k hk
      st_agg := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · exact hu₀St.symm
        · exact hx.st_agg k hk
      sg_agg := fun k hk ↦ by
        dsimp only [x']
        split_ifs
        · exact hu₀SgZero.symm
        · exact hx.sg_agg k hk }
  have hEbLe : eb₀ ≤ x.eb k₀ := hx.core.netMeteringBurden_le_eb hPvLe hInc₀
  have hObjLe :
      baseObjective inst.toBaseInstance x'.toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision := by
    rw [baseObjective_apply, baseObjective_apply]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (hNb k)
    dsimp only [x']
    split_ifs with hkEq
    · subst hkEq
      refine max_le ?_ (hx.core.deltaEbPos_nonneg k)
      linarith [hx.core.eb_decomp k, hx.core.deltaEbNeg_nonneg k]
    · exact le_rfl
  refine ⟨x', hFeas', by simp [x'], by simp [x'], by simp [x'], hObjLe, hCostLt⟩

end TimeModel

end Papers.arxiv_2408_07288
