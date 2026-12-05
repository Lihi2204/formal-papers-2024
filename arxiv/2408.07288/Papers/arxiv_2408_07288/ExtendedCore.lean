module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07288.BaseModel
public import Papers.arxiv_2408_07288.StorageLinearization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Extended Justice40 Optimization Model

Formalization of the shared structural core of the extended Justice40 equity optimization
framework of Heleno, Lesur, and Moreira (`arXiv:2408.07288`, Sections 2, 3.1, and 3.2),
augmenting the base model (`BaseModel`) with behind-the-meter battery storage investments,
disjunctive capacity linearization (`StorageLinearization`), three-way rooftop solar generation
decomposition `(sc, st, sg)`, and net-billing PV compensation.

## Main declarations

- **Structures & cost**: `ExtendedInstance`, `ExtendedDecision`, `extendedTotalCost`,
  `extendedTotalCost_def`, `extendedTotalCost_apply`.
- **Transformations**: `ExtendedDecision.withoutStorage`, `ExtendedDecision.tightenDeviations`.
- **Core extended feasibility**: `IsExtendedCoreFeasible`, `isExtendedCoreFeasible_def`,
  `isExtendedCoreFeasible_iff`, `IsExtendedCoreFeasible.deltaBatt_isBinary`,
  `IsExtendedCoreFeasible.cBatt_nonneg`, `IsExtendedCoreFeasible.gRts_eq_sum`,
  `IsExtendedCoreFeasible.withoutStorage`, `IsExtendedCoreFeasible.tightenDeviations`.
- **Net-metering equivalence & net-billing analysis**:
  `IsExtendedCoreFeasible.toBaseFeasible_of_netMetering`,
  `IsBaseFeasible.toExtendedCore_of_netMetering`,
  `IsExtendedCoreFeasible.eb_eq_netMetering_add_gridPenalty`,
  `IsExtendedCoreFeasible.netMeteringBurden_le_eb`,
  `IsExtendedCoreFeasible.eb_strict_storage_arbitrage`,
  `IsExtendedCoreFeasible.abs_eb_sub_le_of_same_investments`.

## Source correspondence

Corresponds to `arXiv:2408.07288v1`:
- Sections 2 & 3.1 (`eqn:objective_alternative`, `eqn:budget constraints`,
  `eqn:cost_batteries_linear`–`eqn:cost_batteries_inf`): `ExtendedInstance`, `ExtendedDecision`,
  `extendedTotalCost`, `IsExtendedCoreFeasible`.
- Section 3.2 (`eqn:rooftop_generation`, `eqn:energy burden_new`): `IsExtendedCoreFeasible.eb_eq`,
  `IsExtendedCoreFeasible.toBaseFeasible_of_netMetering`,
  `IsBaseFeasible.toExtendedCore_of_netMetering`,
  `IsExtendedCoreFeasible.eb_eq_netMetering_add_gridPenalty`,
  `IsExtendedCoreFeasible.eb_strict_storage_arbitrage`,
  `IsExtendedCoreFeasible.abs_eb_sub_le_of_same_investments`.

## Formalization notes

- `IsExtendedCoreFeasible` unites all household-level and tract-level constraints shared by both
  the `TIME` and `LINEARIZED` models of Section 3.3, explicitly fixing storage variables to `0`
  outside `inst.eligBatt` and rooftop generation components to `0` outside `inst.eligRts`.
- `IsExtendedCoreFeasible.toBaseFeasible_of_netMetering` and
  `IsBaseFeasible.toExtendedCore_of_netMetering` establish mutual consistency with the Section 2
  base model when `inst.pvRem = inst.pel`.

-/

@[expose] public section

namespace Papers.arxiv_2408_07288

open PaperLib

/-! ### 1. Extended Justice40 instance and decision structures -/

section ExtendedStructures

/-- Parameter bundle for the extended Justice40 optimization model with behind-the-meter battery
storage and net-billing PV compensation, extending `BaseInstance`. -/
@[ext]
structure ExtendedInstance (τType kType : Type*) extends BaseInstance τType kType where
  /-- Household archetypes $\mathcal{K}_{batt}$ eligible for battery storage deployment. -/
  eligBatt : Finset kType
  /-- Standardized battery-to-PV capacity ratio $\beta = d_k^{batt} / d_k^{rts}$. -/
  beta : ℝ
  /-- Battery investment cost $IC_k^{batt}$ per unit capacity for archetype $k$. -/
  icBatt : kType → ℝ
  /-- Battery investment lifetime $L_{batt}$ (years). -/
  lifeBatt : ℕ
  /-- PV grid-injection remuneration rate $PV_{rem}$ (net-billing when `< pel`). -/
  pvRem : ℝ
  /-- Storage technology duration $D^{batt}$. -/
  dur : ℝ

/-- Shared decision variables for the extended Justice40 model, extending `BaseDecision` with
battery sizing/cost decisions and the three-way rooftop solar split `(sc, st, sg)`. -/
@[ext]
structure ExtendedDecision (τType kType : Type*) extends BaseDecision τType kType where
  /-- Binary indicator $\delta_k^{batt}$ for behind-the-meter battery deployment. -/
  deltaBatt : kType → ℝ
  /-- Linearized installed battery capacity $cap_k^{batt}$ for archetype $k$. -/
  capBatt : kType → ℝ
  /-- Annualized battery installation cost $c_k^{batt}$ per building of archetype $k$. -/
  cBatt : kType → ℝ
  /-- Annual rooftop solar electricity $sc_k^{rts}$ self-consumed locally. -/
  sc : kType → ℝ
  /-- Annual rooftop solar electricity $st_k^{rts}$ stored in the battery and discharged. -/
  st : kType → ℝ
  /-- Annual rooftop solar electricity $sg_k^{rts}$ injected directly into the grid. -/
  sg : kType → ℝ

end ExtendedStructures

/-! ### 2. Extended total cost and decision transformations -/

section CoreHelpers

variable {τType kType : Type*}

/-- Total annualized intervention cost for the extended Justice40 model, adding battery
annualized costs $\sum_{k \in \mathcal{K}_{batt}} c_k^{batt} Nb_k$ to `baseTotalCost`. -/
def extendedTotalCost [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) : ℝ :=
  baseTotalCost inst.toBaseInstance x.toBaseDecision + ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k

/-- Definitional unfolding lemma for `extendedTotalCost`. -/
lemma extendedTotalCost_def [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) :
    extendedTotalCost inst x =
      baseTotalCost inst.toBaseInstance x.toBaseDecision +
        ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k := rfl

/-- Simplification lemma for `extendedTotalCost`. -/
@[simp, grind =]
lemma extendedTotalCost_apply [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) :
    extendedTotalCost inst x =
      baseTotalCost inst.toBaseInstance x.toBaseDecision +
        ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k := rfl

/-- Strip all battery installations from an `ExtendedDecision`, routing stored PV energy directly
into grid injection while leaving all base decisions and `sc` unchanged. -/
def ExtendedDecision.withoutStorage (x : ExtendedDecision τType kType) :
    ExtendedDecision τType kType :=
  { x with
    deltaBatt := fun _ ↦ 0
    capBatt := fun _ ↦ 0
    cBatt := fun _ ↦ 0
    st := fun _ ↦ 0
    sg := fun k ↦ x.sg k + x.st k }

/-- Definitional unfolding lemma for `ExtendedDecision.withoutStorage`. -/
lemma ExtendedDecision.withoutStorage_def (x : ExtendedDecision τType kType) :
    x.withoutStorage =
      { x with
        deltaBatt := fun _ ↦ 0
        capBatt := fun _ ↦ 0
        cBatt := fun _ ↦ 0
        st := fun _ ↦ 0
        sg := fun k ↦ x.sg k + x.st k } := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_toBaseDecision (x : ExtendedDecision τType kType) :
    x.withoutStorage.toBaseDecision = x.toBaseDecision := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_deltaBatt (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.deltaBatt k = 0 := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_capBatt (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.capBatt k = 0 := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_cBatt (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.cBatt k = 0 := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_sc (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.sc k = x.sc k := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_st (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.st k = 0 := rfl

@[simp, grind =]
lemma ExtendedDecision.withoutStorage_sg (x : ExtendedDecision τType kType) (k : kType) :
    x.withoutStorage.sg k = x.sg k + x.st k := rfl

/-- Tighten the positive and negative energy-burden deviation variables of an `ExtendedDecision`
relative to `inst.ebThreshold`, leaving all physical and cost variables unchanged. -/
def ExtendedDecision.tightenDeviations (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) : ExtendedDecision τType kType :=
  { toBaseDecision := x.toBaseDecision.tightenDeviations inst.toBaseInstance
    deltaBatt := x.deltaBatt
    capBatt := x.capBatt
    cBatt := x.cBatt
    sc := x.sc
    st := x.st
    sg := x.sg }

/-- Definitional unfolding lemma for `ExtendedDecision.tightenDeviations`. -/
lemma ExtendedDecision.tightenDeviations_def (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) :
    x.tightenDeviations inst =
      { toBaseDecision := x.toBaseDecision.tightenDeviations inst.toBaseInstance
        deltaBatt := x.deltaBatt
        capBatt := x.capBatt
        cBatt := x.cBatt
        sc := x.sc
        st := x.st
        sg := x.sg } := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_toBaseDecision (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) :
    (x.tightenDeviations inst).toBaseDecision =
      x.toBaseDecision.tightenDeviations inst.toBaseInstance := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_deltaBatt (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).deltaBatt k = x.deltaBatt k := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_capBatt (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).capBatt k = x.capBatt k := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_cBatt (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).cBatt k = x.cBatt k := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_sc (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).sc k = x.sc k := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_st (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).st k = x.st k := rfl

@[simp, grind =]
lemma ExtendedDecision.tightenDeviations_sg (x : ExtendedDecision τType kType)
    (inst : ExtendedInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).sg k = x.sg k := rfl

end CoreHelpers

/-! ### 3. Core extended feasibility predicate -/

section CoreFeasibility

variable {τType kType : Type*}

/-- Core shared feasibility predicate for the extended Justice40 model (Sections 2, 3.1, and 3.2),
combining annualized intervention costs, budget limit, weatherization and community generation,
disjunctive battery capacity linearization, rooftop solar decomposition, and net-billing energy
burden. -/
structure IsExtendedCoreFeasible [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) : Prop where
  /-- Extended budget constraint (`eqn:budget constraints` with battery costs). -/
  budget_le : extendedTotalCost inst x - inst.budgetShare * inst.budgetMax ≤ 0
  /-- Annualized weatherization cost (`eqn:household_level`). -/
  cW_eq : ∀ k ∈ inst.eligW,
    x.cW k = inst.icW k * x.dW k *
      Optimization.capitalRecoveryFactor inst.discountRate inst.lifeW
  /-- Annualized rooftop solar cost (`eqn:household_level`). -/
  cRts_eq : ∀ k ∈ inst.eligRts,
    x.cRts k = inst.icRts * x.dRts k *
      Optimization.capitalRecoveryFactor inst.discountRate inst.lifeRts
  /-- Annualized community solar cost (`eqn:comlevel`). -/
  cCs_eq : ∀ τ,
    x.cCs τ = inst.icCs * x.dCs τ *
      Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCs
  /-- Annualized community wind cost (`eqn:comlevel`). -/
  cCw_eq : ∀ τ,
    x.cCw τ = inst.icCw * x.dCw τ *
      Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCw
  /-- Rooftop solar generation (`eqn:rtop_generation`). -/
  gRts_eq : ∀ k ∈ inst.eligRts, x.gRts k = x.dRts k * inst.zeta (inst.tractOf k)
  /-- Zero rooftop solar generation for ineligible archetypes. -/
  gRts_zero_of_not_mem : ∀ k, k ∉ inst.eligRts → x.gRts k = 0
  /-- Nonnegativity of weatherization deployment fraction. -/
  dW_nonneg : ∀ k, 0 ≤ x.dW k
  /-- Unit upper bound on weatherization deployment fraction. -/
  dW_le_one : ∀ k, x.dW k ≤ 1
  /-- Nonnegativity of rooftop solar deployment. -/
  dRts_nonneg : ∀ k, 0 ≤ x.dRts k
  /-- Maximum rooftop solar capacity bound (`eqn:rtop_generation?lim`). -/
  dRts_le_max : ∀ k ∈ inst.eligRts, x.dRts k ≤ inst.rtsMax k
  /-- Nonnegativity of community solar deployment. -/
  dCs_nonneg : ∀ τ, 0 ≤ x.dCs τ
  /-- Maximum community solar capacity bound per tract. -/
  dCs_le_max : ∀ τ, x.dCs τ ≤ inst.csMax τ
  /-- Nonnegativity of community wind deployment. -/
  dCw_nonneg : ∀ τ, 0 ≤ x.dCw τ
  /-- Maximum community wind capacity bound per tract. -/
  dCw_le_max : ∀ τ, x.dCw τ ≤ inst.cwMax τ
  /-- Community solar generation share (`eqn:comsolar_generation`). -/
  gCs_eq : ∀ τ, ∀ k ∈ inst.eligCs τ,
    x.gCs k = x.dCs τ * inst.zeta τ / tractCsPop inst.toBaseInstance τ
  /-- Zero community solar generation for archetypes outside all tract eligibility sets. -/
  gCs_zero_of_not_mem : ∀ k, (∀ τ, k ∉ inst.eligCs τ) → x.gCs k = 0
  /-- Community wind generation share (`eqn:community_wind_geneartion`). -/
  gCw_eq : ∀ τ, ∀ k ∈ inst.eligCw τ,
    x.gCw k = x.dCw τ * inst.eta τ / tractCwPop inst.toBaseInstance τ
  /-- Zero community wind generation for archetypes outside all tract eligibility sets. -/
  gCw_zero_of_not_mem : ∀ k, (∀ τ, k ∉ inst.eligCw τ) → x.gCw k = 0
  /-- Total distributed electricity generation (`eqn:energy_generation`). -/
  eg_eq : ∀ k, x.eg k = x.gRts k + x.gCs k + x.gCw k
  /-- Energy expenditure for non-electric-heating weatherization-eligible archetypes
  (`eqn:energy_costs_weatherization_nel`). -/
  ec_nonEl_eq : ∀ k ∈ inst.eligW, k ∉ inst.eligWEl →
    x.ec k = x.eld k * inst.pel + inst.expHf k -
      inst.expHf k * x.dW k * inst.ws k + inst.expOf k
  /-- Electricity demand for non-electric-heating weatherization-eligible archetypes
  (`eqn:consumption_weatherization_nel`). -/
  eld_nonEl_eq : ∀ k ∈ inst.eligW, k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel
  /-- Electricity demand for electric-heating weatherization-eligible archetypes
  (`eqn:consumption_weatherization_ele`). -/
  eld_el_eq : ∀ k ∈ inst.eligWEl,
    x.eld k = inst.expEl k / inst.pel - x.dW k * inst.ws k * (inst.expEl k / inst.pel)
  /-- Energy expenditure for electric-heating weatherization-eligible archetypes
  (`eqn:energy_costs_weatherization_ele`). -/
  ec_el_eq : ∀ k ∈ inst.eligWEl, x.ec k = x.eld k * inst.pel + inst.expOf k
  /-- Baseline electricity demand for archetypes ineligible for weatherization. -/
  eld_nonW_eq : ∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel
  /-- Baseline energy expenditure for archetypes ineligible for weatherization. -/
  ec_nonW_eq : ∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl →
    x.ec k = x.eld k * inst.pel + inst.expHf k + inst.expOf k
  /-- Binary battery deployment decision (`δ_k^{batt} ∈ {0, 1}`). -/
  batt_bin : ∀ k ∈ inst.eligBatt, Optimization.IsBinary (x.deltaBatt k)
  /-- Disjunctive battery capacity linearization (`eqn:cost_batteries_dij_inf`–`inf`). -/
  batt_cap : ∀ k ∈ inst.eligBatt,
    IsBatteryCapLinearized inst.beta (inst.rtsMax k) (x.dRts k) (x.deltaBatt k) (x.capBatt k)
  /-- Linearized annualized battery cost (`eqn:cost_batteries_linear`). -/
  cBatt_eq : ∀ k ∈ inst.eligBatt,
    x.cBatt k = batteryCostLinear (inst.icBatt k) (x.capBatt k) inst.discountRate inst.lifeBatt
  /-- Zero battery variables for archetypes ineligible for battery deployment. -/
  batt_zero_of_not_mem : ∀ k, k ∉ inst.eligBatt →
    x.deltaBatt k = 0 ∧ x.capBatt k = 0 ∧ x.cBatt k = 0
  /-- Rooftop solar generation decomposition (`eqn:rooftop_generation`). -/
  rooftop_bal : ∀ k ∈ inst.eligRts, x.gRts k = x.sc k + x.st k + x.sg k
  /-- Nonnegativity of rooftop solar self-consumption. -/
  sc_nonneg : ∀ k, 0 ≤ x.sc k
  /-- Nonnegativity of rooftop solar stored energy. -/
  st_nonneg : ∀ k, 0 ≤ x.st k
  /-- Nonnegativity of rooftop solar grid injection. -/
  sg_nonneg : ∀ k, 0 ≤ x.sg k
  /-- Zero rooftop solar components for archetypes ineligible for rooftop solar. -/
  rooftop_zero_of_not_mem : ∀ k, k ∉ inst.eligRts →
    x.sc k = 0 ∧ x.st k = 0 ∧ x.sg k = 0
  /-- Net-billing energy burden (`eqn:energy burden_new`). -/
  eb_eq : ∀ k,
    x.eb k = netBillingBurden (x.ec k) (x.sc k) (x.st k) (x.sg k) (x.gCs k) (x.gCw k)
      inst.pel inst.pvRem (inst.income k)
  /-- Decomposition of energy burden relative to threshold (`eqn:burden_threshold`). -/
  eb_decomp : ∀ k, x.eb k - inst.ebThreshold = x.deltaEbPos k - x.deltaEbNeg k
  /-- Nonnegativity of positive energy burden deviation (`eqn:burden_delta_lim`). -/
  deltaEbPos_nonneg : ∀ k, 0 ≤ x.deltaEbPos k
  /-- Nonnegativity of negative energy burden deviation (`eqn:burden_delta_lim`). -/
  deltaEbNeg_nonneg : ∀ k, 0 ≤ x.deltaEbNeg k
  /-- Nonnegativity of energy burden (`eqn:burden_delta_lim`). -/
  eb_nonneg : ∀ k, 0 ≤ x.eb k

/-- Definitional unfolding lemma for `IsExtendedCoreFeasible`. -/
lemma isExtendedCoreFeasible_def [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) :
    IsExtendedCoreFeasible inst x ↔
      (extendedTotalCost inst x - inst.budgetShare * inst.budgetMax ≤ 0) ∧
      (∀ k ∈ inst.eligW, x.cW k = inst.icW k * x.dW k *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeW) ∧
      (∀ k ∈ inst.eligRts, x.cRts k = inst.icRts * x.dRts k *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeRts) ∧
      (∀ τ, x.cCs τ = inst.icCs * x.dCs τ *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCs) ∧
      (∀ τ, x.cCw τ = inst.icCw * x.dCw τ *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCw) ∧
      (∀ k ∈ inst.eligRts, x.gRts k = x.dRts k * inst.zeta (inst.tractOf k)) ∧
      (∀ k, k ∉ inst.eligRts → x.gRts k = 0) ∧
      (∀ k, 0 ≤ x.dW k) ∧
      (∀ k, x.dW k ≤ 1) ∧
      (∀ k, 0 ≤ x.dRts k) ∧
      (∀ k ∈ inst.eligRts, x.dRts k ≤ inst.rtsMax k) ∧
      (∀ τ, 0 ≤ x.dCs τ) ∧
      (∀ τ, x.dCs τ ≤ inst.csMax τ) ∧
      (∀ τ, 0 ≤ x.dCw τ) ∧
      (∀ τ, x.dCw τ ≤ inst.cwMax τ) ∧
      (∀ τ, ∀ k ∈ inst.eligCs τ,
        x.gCs k = x.dCs τ * inst.zeta τ / tractCsPop inst.toBaseInstance τ) ∧
      (∀ k, (∀ τ, k ∉ inst.eligCs τ) → x.gCs k = 0) ∧
      (∀ τ, ∀ k ∈ inst.eligCw τ,
        x.gCw k = x.dCw τ * inst.eta τ / tractCwPop inst.toBaseInstance τ) ∧
      (∀ k, (∀ τ, k ∉ inst.eligCw τ) → x.gCw k = 0) ∧
      (∀ k, x.eg k = x.gRts k + x.gCs k + x.gCw k) ∧
      (∀ k ∈ inst.eligW, k ∉ inst.eligWEl →
        x.ec k = x.eld k * inst.pel + inst.expHf k -
          inst.expHf k * x.dW k * inst.ws k + inst.expOf k) ∧
      (∀ k ∈ inst.eligW, k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel) ∧
      (∀ k ∈ inst.eligWEl,
        x.eld k = inst.expEl k / inst.pel - x.dW k * inst.ws k * (inst.expEl k / inst.pel)) ∧
      (∀ k ∈ inst.eligWEl, x.ec k = x.eld k * inst.pel + inst.expOf k) ∧
      (∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel) ∧
      (∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl →
        x.ec k = x.eld k * inst.pel + inst.expHf k + inst.expOf k) ∧
      (∀ k ∈ inst.eligBatt, Optimization.IsBinary (x.deltaBatt k)) ∧
      (∀ k ∈ inst.eligBatt,
        IsBatteryCapLinearized inst.beta (inst.rtsMax k) (x.dRts k)
          (x.deltaBatt k) (x.capBatt k)) ∧
      (∀ k ∈ inst.eligBatt,
        x.cBatt k = batteryCostLinear (inst.icBatt k) (x.capBatt k)
          inst.discountRate inst.lifeBatt) ∧
      (∀ k, k ∉ inst.eligBatt → x.deltaBatt k = 0 ∧ x.capBatt k = 0 ∧ x.cBatt k = 0) ∧
      (∀ k ∈ inst.eligRts, x.gRts k = x.sc k + x.st k + x.sg k) ∧
      (∀ k, 0 ≤ x.sc k) ∧
      (∀ k, 0 ≤ x.st k) ∧
      (∀ k, 0 ≤ x.sg k) ∧
      (∀ k, k ∉ inst.eligRts → x.sc k = 0 ∧ x.st k = 0 ∧ x.sg k = 0) ∧
      (∀ k, x.eb k = netBillingBurden (x.ec k) (x.sc k) (x.st k) (x.sg k)
        (x.gCs k) (x.gCw k) inst.pel inst.pvRem (inst.income k)) ∧
      (∀ k, x.eb k - inst.ebThreshold = x.deltaEbPos k - x.deltaEbNeg k) ∧
      (∀ k, 0 ≤ x.deltaEbPos k) ∧
      (∀ k, 0 ≤ x.deltaEbNeg k) ∧
      (∀ k, 0 ≤ x.eb k) := by
  constructor
  · intro h
    exact ⟨h.budget_le, h.cW_eq, h.cRts_eq, h.cCs_eq, h.cCw_eq, h.gRts_eq, h.gRts_zero_of_not_mem,
      h.dW_nonneg, h.dW_le_one, h.dRts_nonneg, h.dRts_le_max, h.dCs_nonneg, h.dCs_le_max,
      h.dCw_nonneg, h.dCw_le_max, h.gCs_eq, h.gCs_zero_of_not_mem, h.gCw_eq, h.gCw_zero_of_not_mem,
      h.eg_eq, h.ec_nonEl_eq, h.eld_nonEl_eq, h.eld_el_eq, h.ec_el_eq, h.eld_nonW_eq, h.ec_nonW_eq,
      h.batt_bin, h.batt_cap, h.cBatt_eq, h.batt_zero_of_not_mem, h.rooftop_bal, h.sc_nonneg,
      h.st_nonneg, h.sg_nonneg, h.rooftop_zero_of_not_mem, h.eb_eq, h.eb_decomp,
      h.deltaEbPos_nonneg, h.deltaEbNeg_nonneg, h.eb_nonneg⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40⟩

/-- Equivalence characterization for `IsExtendedCoreFeasible`. -/
lemma isExtendedCoreFeasible_iff [Fintype τType] (inst : ExtendedInstance τType kType)
    (x : ExtendedDecision τType kType) :
    IsExtendedCoreFeasible inst x ↔
      (extendedTotalCost inst x - inst.budgetShare * inst.budgetMax ≤ 0) ∧
      (∀ k ∈ inst.eligW, x.cW k = inst.icW k * x.dW k *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeW) ∧
      (∀ k ∈ inst.eligRts, x.cRts k = inst.icRts * x.dRts k *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeRts) ∧
      (∀ τ, x.cCs τ = inst.icCs * x.dCs τ *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCs) ∧
      (∀ τ, x.cCw τ = inst.icCw * x.dCw τ *
        Optimization.capitalRecoveryFactor inst.discountRate inst.lifeCw) ∧
      (∀ k ∈ inst.eligRts, x.gRts k = x.dRts k * inst.zeta (inst.tractOf k)) ∧
      (∀ k, k ∉ inst.eligRts → x.gRts k = 0) ∧
      (∀ k, 0 ≤ x.dW k) ∧
      (∀ k, x.dW k ≤ 1) ∧
      (∀ k, 0 ≤ x.dRts k) ∧
      (∀ k ∈ inst.eligRts, x.dRts k ≤ inst.rtsMax k) ∧
      (∀ τ, 0 ≤ x.dCs τ) ∧
      (∀ τ, x.dCs τ ≤ inst.csMax τ) ∧
      (∀ τ, 0 ≤ x.dCw τ) ∧
      (∀ τ, x.dCw τ ≤ inst.cwMax τ) ∧
      (∀ τ, ∀ k ∈ inst.eligCs τ,
        x.gCs k = x.dCs τ * inst.zeta τ / tractCsPop inst.toBaseInstance τ) ∧
      (∀ k, (∀ τ, k ∉ inst.eligCs τ) → x.gCs k = 0) ∧
      (∀ τ, ∀ k ∈ inst.eligCw τ,
        x.gCw k = x.dCw τ * inst.eta τ / tractCwPop inst.toBaseInstance τ) ∧
      (∀ k, (∀ τ, k ∉ inst.eligCw τ) → x.gCw k = 0) ∧
      (∀ k, x.eg k = x.gRts k + x.gCs k + x.gCw k) ∧
      (∀ k ∈ inst.eligW, k ∉ inst.eligWEl →
        x.ec k = x.eld k * inst.pel + inst.expHf k -
          inst.expHf k * x.dW k * inst.ws k + inst.expOf k) ∧
      (∀ k ∈ inst.eligW, k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel) ∧
      (∀ k ∈ inst.eligWEl,
        x.eld k = inst.expEl k / inst.pel - x.dW k * inst.ws k * (inst.expEl k / inst.pel)) ∧
      (∀ k ∈ inst.eligWEl, x.ec k = x.eld k * inst.pel + inst.expOf k) ∧
      (∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl → x.eld k = inst.expEl k / inst.pel) ∧
      (∀ k, k ∉ inst.eligW → k ∉ inst.eligWEl →
        x.ec k = x.eld k * inst.pel + inst.expHf k + inst.expOf k) ∧
      (∀ k ∈ inst.eligBatt, Optimization.IsBinary (x.deltaBatt k)) ∧
      (∀ k ∈ inst.eligBatt,
        IsBatteryCapLinearized inst.beta (inst.rtsMax k) (x.dRts k)
          (x.deltaBatt k) (x.capBatt k)) ∧
      (∀ k ∈ inst.eligBatt,
        x.cBatt k = batteryCostLinear (inst.icBatt k) (x.capBatt k)
          inst.discountRate inst.lifeBatt) ∧
      (∀ k, k ∉ inst.eligBatt → x.deltaBatt k = 0 ∧ x.capBatt k = 0 ∧ x.cBatt k = 0) ∧
      (∀ k ∈ inst.eligRts, x.gRts k = x.sc k + x.st k + x.sg k) ∧
      (∀ k, 0 ≤ x.sc k) ∧
      (∀ k, 0 ≤ x.st k) ∧
      (∀ k, 0 ≤ x.sg k) ∧
      (∀ k, k ∉ inst.eligRts → x.sc k = 0 ∧ x.st k = 0 ∧ x.sg k = 0) ∧
      (∀ k, x.eb k = netBillingBurden (x.ec k) (x.sc k) (x.st k) (x.sg k)
        (x.gCs k) (x.gCw k) inst.pel inst.pvRem (inst.income k)) ∧
      (∀ k, x.eb k - inst.ebThreshold = x.deltaEbPos k - x.deltaEbNeg k) ∧
      (∀ k, 0 ≤ x.deltaEbPos k) ∧
      (∀ k, 0 ≤ x.deltaEbNeg k) ∧
      (∀ k, 0 ≤ x.eb k) :=
  isExtendedCoreFeasible_def inst x

end CoreFeasibility

/-! ### 4. Core extended properties, net-metering reduction, and net-billing bounds -/

section CoreTheorems

variable {τType kType : Type*}

/-- In any extended feasible solution, `x.deltaBatt k` is binary for every archetype `k` (either
by eligibility or because it vanishes outside `inst.eligBatt`). -/
theorem IsExtendedCoreFeasible.deltaBatt_isBinary [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (k : kType) :
    Optimization.IsBinary (x.deltaBatt k) := by
  by_cases hk : k ∈ inst.eligBatt
  · exact hx.batt_bin k hk
  · rw [(hx.batt_zero_of_not_mem k hk).1]
    exact Optimization.isBinary_zero

/-- In any extended feasible solution, battery annualized cost is nonnegative whenever battery
investment costs are nonnegative, the discount rate is positive, and battery lifetime is
positive. -/
theorem IsExtendedCoreFeasible.cBatt_nonneg [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hIc : ∀ k ∈ inst.eligBatt, 0 ≤ inst.icBatt k)
    (hr : 0 < inst.discountRate) (hLife : 0 < inst.lifeBatt) (k : kType) :
    0 ≤ x.cBatt k := by
  by_cases hk : k ∈ inst.eligBatt
  · rw [hx.cBatt_eq k hk]
    exact batteryCostLinear_nonneg (hIc k hk) (hx.batt_cap k hk).nonneg hr hLife
  · rw [(hx.batt_zero_of_not_mem k hk).2.2]

/-- Exact rooftop generation balance for all household archetypes in an extended feasible solution:
`x.gRts k = x.sc k + x.st k + x.sg k` both inside and outside `inst.eligRts`. -/
theorem IsExtendedCoreFeasible.gRts_eq_sum [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (k : kType) :
    x.gRts k = x.sc k + x.st k + x.sg k := by
  by_cases hk : k ∈ inst.eligRts
  · exact hx.rooftop_bal k hk
  · obtain ⟨hSc, hSt, hSg⟩ := hx.rooftop_zero_of_not_mem k hk
    rw [hx.gRts_zero_of_not_mem k hk, hSc, hSt, hSg]
    ring

private lemma isBatteryCapLinearized_zero_of_isBinary
    {beta rtsMax dRts deltaBatt capBatt : ℝ}
    (hBin : Optimization.IsBinary deltaBatt)
    (hCap : IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt) :
    IsBatteryCapLinearized beta rtsMax dRts 0 0 := by
  rw [isBatteryCapLinearized_iff]
  have hProdNonneg : 0 ≤ beta * dRts := hCap.nonneg.trans hCap.le_scaled
  have hProdLe : beta * dRts ≤ rtsMax * beta := by
    rcases hBin with rfl | rfl
    · have hZero := hCap.eq_zero_of_delta_zero rfl
      have hGe := hCap.ge_scaled_sub
      rw [hZero] at hGe
      linarith
    · have hEq := hCap.eq_beta_mul_of_delta_one rfl
      have hSup := hCap.le_cap_mul_delta
      rw [hEq, mul_one] at hSup
      exact hSup
  exact ⟨hProdNonneg, by linarith, by norm_num, le_rfl⟩

private lemma IsExtendedCoreFeasible.with_storage_and_deviations [Fintype τType]
    {inst : ExtendedInstance τType kType} {x y : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x)
    (hcW : y.cW = x.cW) (hcRts : y.cRts = x.cRts) (hcCs : y.cCs = x.cCs)
    (hcCw : y.cCw = x.cCw) (hdW : y.dW = x.dW) (hdRts : y.dRts = x.dRts)
    (hdCs : y.dCs = x.dCs) (hdCw : y.dCw = x.dCw) (hgRts : y.gRts = x.gRts)
    (hgCs : y.gCs = x.gCs) (hgCw : y.gCw = x.gCw) (heg : y.eg = x.eg)
    (held : y.eld = x.eld) (hec : y.ec = x.ec) (heb : y.eb = x.eb)
    (hBudget : extendedTotalCost inst y - inst.budgetShare * inst.budgetMax ≤ 0)
    (hBattBin : ∀ k ∈ inst.eligBatt, Optimization.IsBinary (y.deltaBatt k))
    (hBattCap : ∀ k ∈ inst.eligBatt,
      IsBatteryCapLinearized inst.beta (inst.rtsMax k) (y.dRts k)
        (y.deltaBatt k) (y.capBatt k))
    (hCBatt : ∀ k ∈ inst.eligBatt,
      y.cBatt k = batteryCostLinear (inst.icBatt k) (y.capBatt k) inst.discountRate inst.lifeBatt)
    (hBattZero : ∀ k, k ∉ inst.eligBatt → y.deltaBatt k = 0 ∧ y.capBatt k = 0 ∧ y.cBatt k = 0)
    (hRooftopBal : ∀ k ∈ inst.eligRts, y.gRts k = y.sc k + y.st k + y.sg k)
    (hScNonneg : ∀ k, 0 ≤ y.sc k) (hStNonneg : ∀ k, 0 ≤ y.st k) (hSgNonneg : ∀ k, 0 ≤ y.sg k)
    (hRooftopZero : ∀ k, k ∉ inst.eligRts → y.sc k = 0 ∧ y.st k = 0 ∧ y.sg k = 0)
    (hEbEq : ∀ k, y.eb k = netBillingBurden (y.ec k) (y.sc k) (y.st k) (y.sg k)
      (y.gCs k) (y.gCw k) inst.pel inst.pvRem (inst.income k))
    (hEbDecomp : ∀ k, y.eb k - inst.ebThreshold = y.deltaEbPos k - y.deltaEbNeg k)
    (hPosNonneg : ∀ k, 0 ≤ y.deltaEbPos k) (hNegNonneg : ∀ k, 0 ≤ y.deltaEbNeg k) :
    IsExtendedCoreFeasible inst y :=
  { budget_le := hBudget
    cW_eq := by simpa [hcW, hdW] using hx.cW_eq
    cRts_eq := by simpa [hcRts, hdRts] using hx.cRts_eq
    cCs_eq := by simpa [hcCs, hdCs] using hx.cCs_eq
    cCw_eq := by simpa [hcCw, hdCw] using hx.cCw_eq
    gRts_eq := by simpa [hgRts, hdRts] using hx.gRts_eq
    gRts_zero_of_not_mem := by simpa [hgRts] using hx.gRts_zero_of_not_mem
    dW_nonneg := by simpa [hdW] using hx.dW_nonneg
    dW_le_one := by simpa [hdW] using hx.dW_le_one
    dRts_nonneg := by simpa [hdRts] using hx.dRts_nonneg
    dRts_le_max := by simpa [hdRts] using hx.dRts_le_max
    dCs_nonneg := by simpa [hdCs] using hx.dCs_nonneg
    dCs_le_max := by simpa [hdCs] using hx.dCs_le_max
    dCw_nonneg := by simpa [hdCw] using hx.dCw_nonneg
    dCw_le_max := by simpa [hdCw] using hx.dCw_le_max
    gCs_eq := by simpa [hgCs, hdCs] using hx.gCs_eq
    gCs_zero_of_not_mem := by simpa [hgCs] using hx.gCs_zero_of_not_mem
    gCw_eq := by simpa [hgCw, hdCw] using hx.gCw_eq
    gCw_zero_of_not_mem := by simpa [hgCw] using hx.gCw_zero_of_not_mem
    eg_eq := by simpa [heg, hgRts, hgCs, hgCw] using hx.eg_eq
    ec_nonEl_eq := by simpa [hec, held, hdW] using hx.ec_nonEl_eq
    eld_nonEl_eq := by simpa [held] using hx.eld_nonEl_eq
    eld_el_eq := by simpa [held, hdW] using hx.eld_el_eq
    ec_el_eq := by simpa [hec, held] using hx.ec_el_eq
    eld_nonW_eq := by simpa [held] using hx.eld_nonW_eq
    ec_nonW_eq := by simpa [hec, held] using hx.ec_nonW_eq
    batt_bin := hBattBin
    batt_cap := hBattCap
    cBatt_eq := hCBatt
    batt_zero_of_not_mem := hBattZero
    rooftop_bal := hRooftopBal
    sc_nonneg := hScNonneg
    st_nonneg := hStNonneg
    sg_nonneg := hSgNonneg
    rooftop_zero_of_not_mem := hRooftopZero
    eb_eq := hEbEq
    eb_decomp := hEbDecomp
    deltaEbPos_nonneg := hPosNonneg
    deltaEbNeg_nonneg := hNegNonneg
    eb_nonneg := by simpa [heb] using hx.eb_nonneg }

/-- Under net-metering (`inst.pvRem = inst.pel`), stripping all batteries via
`ExtendedDecision.withoutStorage` preserves `IsExtendedCoreFeasible` and cannot increase
`extendedTotalCost` whenever battery costs weighted by household counts are nonnegative. -/
theorem IsExtendedCoreFeasible.withoutStorage [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hNM : inst.pvRem = inst.pel)
    (hCbatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k) :
    IsExtendedCoreFeasible inst x.withoutStorage ∧
      extendedTotalCost inst x.withoutStorage ≤ extendedTotalCost inst x := by
  have hCostLe : extendedTotalCost inst x.withoutStorage ≤ extendedTotalCost inst x := by
    simp only [extendedTotalCost_apply, ExtendedDecision.withoutStorage_toBaseDecision,
      ExtendedDecision.withoutStorage_cBatt, zero_mul, Finset.sum_const_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ hCbatt k hk)
  refine ⟨hx.with_storage_and_deviations
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by linarith [hx.budget_le])
    (fun _ _ ↦ Optimization.isBinary_zero)
    (fun k hk ↦ isBatteryCapLinearized_zero_of_isBinary (hx.batt_bin k hk) (hx.batt_cap k hk))
    (fun k _ ↦ by simp [batteryCostLinear_apply])
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun k hk ↦ by
      simp only [ExtendedDecision.withoutStorage_toBaseDecision,
        ExtendedDecision.withoutStorage_sc, ExtendedDecision.withoutStorage_st,
        ExtendedDecision.withoutStorage_sg]
      linarith [hx.rooftop_bal k hk])
    hx.sc_nonneg
    (fun _ ↦ le_rfl)
    (fun k ↦ add_nonneg (hx.sg_nonneg k) (hx.st_nonneg k))
    (fun k hk ↦ by
      obtain ⟨hSc, hSt, hSg⟩ := hx.rooftop_zero_of_not_mem k hk
      simp [hSc, hSt, hSg])
    (fun k ↦ by
      simp only [ExtendedDecision.withoutStorage_toBaseDecision,
        ExtendedDecision.withoutStorage_sc, ExtendedDecision.withoutStorage_st,
        ExtendedDecision.withoutStorage_sg]
      rw [hx.eb_eq k]
      exact (netBillingBurden_invariant_under_netMetering hNM (by ring)).symm)
    hx.eb_decomp hx.deltaEbPos_nonneg hx.deltaEbNeg_nonneg, hCostLe⟩

/-- Tightening the energy-burden deviation variables preserves `IsExtendedCoreFeasible` and cannot
increase `baseObjective` whenever household counts are nonnegative. -/
theorem IsExtendedCoreFeasible.tightenDeviations [Fintype τType] [Fintype kType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hNb : ∀ k, 0 ≤ inst.nb k) :
    IsExtendedCoreFeasible inst (x.tightenDeviations inst) ∧
      baseObjective inst.toBaseInstance (x.tightenDeviations inst).toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision := by
  have hFeas : IsExtendedCoreFeasible inst (x.tightenDeviations inst) :=
    hx.with_storage_and_deviations
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hx.budget_le hx.batt_bin hx.batt_cap hx.cBatt_eq hx.batt_zero_of_not_mem
      hx.rooftop_bal hx.sc_nonneg hx.st_nonneg hx.sg_nonneg hx.rooftop_zero_of_not_mem hx.eb_eq
      (fun k ↦ by
        simp only [ExtendedDecision.tightenDeviations_toBaseDecision,
          BaseDecision.tightenDeviations_eb, BaseDecision.tightenDeviations_deltaEbPos,
          BaseDecision.tightenDeviations_deltaEbNeg]
        rcases le_total (x.eb k) inst.ebThreshold with hle | hge
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring)
      (fun _ ↦ by
        simp only [ExtendedDecision.tightenDeviations_toBaseDecision,
          BaseDecision.tightenDeviations_deltaEbPos]
        exact le_max_right _ 0)
      (fun _ ↦ by
        simp only [ExtendedDecision.tightenDeviations_toBaseDecision,
          BaseDecision.tightenDeviations_deltaEbNeg]
        exact le_max_right _ 0)
  have hObj :
      baseObjective inst.toBaseInstance (x.tightenDeviations inst).toBaseDecision ≤
        baseObjective inst.toBaseInstance x.toBaseDecision := by
    rw [baseObjective_apply, baseObjective_apply]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (hNb k)
    simp only [ExtendedDecision.tightenDeviations_toBaseDecision,
      BaseDecision.tightenDeviations_deltaEbPos]
    refine max_le ?_ (hx.deltaEbPos_nonneg k)
    linarith [hx.eb_decomp k, hx.deltaEbNeg_nonneg k]
  exact ⟨hFeas, hObj⟩

/-- Base-model reduction under net-metering (`inst.pvRem = inst.pel`): when battery annualized
costs weighted by household count are nonnegative, the projected base decision `x.toBaseDecision`
satisfies `IsBaseFeasible inst.toBaseInstance` and has `baseTotalCost ≤ extendedTotalCost`. -/
theorem IsExtendedCoreFeasible.toBaseFeasible_of_netMetering [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hNM : inst.pvRem = inst.pel)
    (hBatt : ∀ k ∈ inst.eligBatt, 0 ≤ x.cBatt k * inst.nb k) :
    IsBaseFeasible inst.toBaseInstance x.toBaseDecision ∧
      baseTotalCost inst.toBaseInstance x.toBaseDecision ≤ extendedTotalCost inst x := by
  have hSumNonneg : 0 ≤ ∑ k ∈ inst.eligBatt, x.cBatt k * inst.nb k :=
    Finset.sum_nonneg fun k hk ↦ hBatt k hk
  have hCostLe : baseTotalCost inst.toBaseInstance x.toBaseDecision ≤ extendedTotalCost inst x := by
    rw [extendedTotalCost_apply]
    linarith
  refine ⟨?_, hCostLe⟩
  refine
    { budget_le := by linarith [hx.budget_le]
      cW_eq := hx.cW_eq
      cRts_eq := hx.cRts_eq
      cCs_eq := hx.cCs_eq
      cCw_eq := hx.cCw_eq
      gRts_eq := hx.gRts_eq
      gRts_zero_of_not_mem := hx.gRts_zero_of_not_mem
      dW_nonneg := hx.dW_nonneg
      dW_le_one := hx.dW_le_one
      dRts_nonneg := hx.dRts_nonneg
      dRts_le_max := hx.dRts_le_max
      dCs_nonneg := hx.dCs_nonneg
      dCs_le_max := hx.dCs_le_max
      dCw_nonneg := hx.dCw_nonneg
      dCw_le_max := hx.dCw_le_max
      gCs_eq := hx.gCs_eq
      gCs_zero_of_not_mem := hx.gCs_zero_of_not_mem
      gCw_eq := hx.gCw_eq
      gCw_zero_of_not_mem := hx.gCw_zero_of_not_mem
      eg_eq := hx.eg_eq
      ec_nonEl_eq := hx.ec_nonEl_eq
      eld_nonEl_eq := hx.eld_nonEl_eq
      eld_el_eq := hx.eld_el_eq
      ec_el_eq := hx.ec_el_eq
      eld_nonW_eq := hx.eld_nonW_eq
      ec_nonW_eq := hx.ec_nonW_eq
      eb_eq := fun k ↦ by
        rw [hx.eb_eq k, netBillingBurden_eq_netMetering_of_eq (hx.gRts_eq_sum k) hNM,
          netMeteringBurden_apply, hx.eg_eq k]
      eb_decomp := hx.eb_decomp
      deltaEbPos_nonneg := hx.deltaEbPos_nonneg
      deltaEbNeg_nonneg := hx.deltaEbNeg_nonneg
      eb_nonneg := hx.eb_nonneg }

/-- Embedding of any Section 2 base-feasible decision into `IsExtendedCoreFeasible` under
net-metering (`inst.pvRem = inst.pel`), deploying zero batteries and matching `extendedTotalCost` to
`baseTotalCost`. -/
theorem IsBaseFeasible.toExtendedCore_of_netMetering [Fintype τType]
    {inst : ExtendedInstance τType kType} {xBase : BaseDecision τType kType}
    (hx : IsBaseFeasible inst.toBaseInstance xBase) (hNM : inst.pvRem = inst.pel)
    (hBattSub : inst.eligBatt ⊆ inst.eligRts)
    (hBeta : 0 ≤ inst.beta) (hZeta : ∀ k ∈ inst.eligRts, 0 ≤ inst.zeta (inst.tractOf k)) :
    ∃ x : ExtendedDecision τType kType,
      x.toBaseDecision = xBase ∧
      IsExtendedCoreFeasible inst x ∧
      extendedTotalCost inst x = baseTotalCost inst.toBaseInstance xBase := by
  let x : ExtendedDecision τType kType :=
    { toBaseDecision := xBase
      deltaBatt := fun _ ↦ 0
      capBatt := fun _ ↦ 0
      cBatt := fun _ ↦ 0
      sc := fun _ ↦ 0
      st := fun _ ↦ 0
      sg := xBase.gRts }
  have hCostEq : extendedTotalCost inst x = baseTotalCost inst.toBaseInstance xBase := by
    simp [extendedTotalCost_apply, x]
  refine ⟨x, rfl, ?_, hCostEq⟩
  refine
    { budget_le := by linarith [hx.budget_le]
      cW_eq := hx.cW_eq
      cRts_eq := hx.cRts_eq
      cCs_eq := hx.cCs_eq
      cCw_eq := hx.cCw_eq
      gRts_eq := hx.gRts_eq
      gRts_zero_of_not_mem := hx.gRts_zero_of_not_mem
      dW_nonneg := hx.dW_nonneg
      dW_le_one := hx.dW_le_one
      dRts_nonneg := hx.dRts_nonneg
      dRts_le_max := hx.dRts_le_max
      dCs_nonneg := hx.dCs_nonneg
      dCs_le_max := hx.dCs_le_max
      dCw_nonneg := hx.dCw_nonneg
      dCw_le_max := hx.dCw_le_max
      gCs_eq := hx.gCs_eq
      gCs_zero_of_not_mem := hx.gCs_zero_of_not_mem
      gCw_eq := hx.gCw_eq
      gCw_zero_of_not_mem := hx.gCw_zero_of_not_mem
      eg_eq := hx.eg_eq
      ec_nonEl_eq := hx.ec_nonEl_eq
      eld_nonEl_eq := hx.eld_nonEl_eq
      eld_el_eq := hx.eld_el_eq
      ec_el_eq := hx.ec_el_eq
      eld_nonW_eq := hx.eld_nonW_eq
      ec_nonW_eq := hx.ec_nonW_eq
      batt_bin := fun _ _ ↦ Optimization.isBinary_zero
      batt_cap := fun k hk ↦ by
        rw [isBatteryCapLinearized_iff_eq_mul Optimization.isBinary_zero hBeta
          (hx.dRts_nonneg k) (hx.dRts_le_max k (hBattSub hk))]
        simp [x]
      cBatt_eq := fun _ _ ↦ by simp [x, batteryCostLinear_apply]
      batt_zero_of_not_mem := fun _ _ ↦ ⟨rfl, rfl, rfl⟩
      rooftop_bal := fun k _ ↦ by simp [x]
      sc_nonneg := fun _ ↦ le_rfl
      st_nonneg := fun _ ↦ le_rfl
      sg_nonneg := fun k ↦ by
        by_cases hkR : k ∈ inst.eligRts
        · dsimp [x]
          rw [hx.gRts_eq k hkR]
          exact mul_nonneg (hx.dRts_nonneg k) (hZeta k hkR)
        · dsimp [x]
          rw [hx.gRts_zero_of_not_mem k hkR]
      rooftop_zero_of_not_mem := fun k hkR ↦
        ⟨rfl, rfl, hx.gRts_zero_of_not_mem k hkR⟩
      eb_eq := fun k ↦ by
        dsimp [x]
        rw [hx.eb_eq k, hx.eg_eq k, hNM]
        ring
      eb_decomp := hx.eb_decomp
      deltaEbPos_nonneg := hx.deltaEbPos_nonneg
      deltaEbNeg_nonneg := hx.deltaEbNeg_nonneg
      eb_nonneg := hx.eb_nonneg }

/-- Decomposition of any extended-feasible household energy burden into the net-metering burden plus
the grid-export penalty `x.sg k * (inst.pel - inst.pvRem) / inst.income k`. -/
theorem IsExtendedCoreFeasible.eb_eq_netMetering_add_gridPenalty [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (k : kType) :
    x.eb k =
      netMeteringBurden (x.ec k) (x.gRts k) (x.gCs k) (x.gCw k) inst.pel (inst.income k) +
        x.sg k * (inst.pel - inst.pvRem) / inst.income k := by
  rw [hx.eb_eq k]
  exact netBillingBurden_eq_netMetering_add_gridPenalty (hx.gRts_eq_sum k)

/-- Net-metering lower bound on energy burden when `inst.pvRem ≤ inst.pel` and
`0 < inst.income k`. -/
theorem IsExtendedCoreFeasible.netMeteringBurden_le_eb [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hLe : inst.pvRem ≤ inst.pel)
    {k : kType} (hInc : 0 < inst.income k) :
    netMeteringBurden (x.ec k) (x.gRts k) (x.gCs k) (x.gCw k) inst.pel (inst.income k) ≤
      x.eb k := by
  rw [hx.eb_eq k]
  exact netMeteringBurden_le_netBillingBurden (hx.gRts_eq_sum k) (hx.sg_nonneg k) hLe hInc

/-- Strict battery arbitrage benefit under net-billing (`inst.pvRem < inst.pel`): in any extended
feasible solution with strictly positive stored PV energy `0 < x.st k` and positive household income
`0 < inst.income k`, the achieved energy burden `x.eb k` is strictly lower than exporting `x.st k`
to the grid at rate `inst.pvRem`. -/
theorem IsExtendedCoreFeasible.eb_strict_storage_arbitrage [Fintype τType]
    {inst : ExtendedInstance τType kType} {x : ExtendedDecision τType kType}
    (hx : IsExtendedCoreFeasible inst x) (hNB : inst.pvRem < inst.pel)
    {k : kType} (hInc : 0 < inst.income k) (hSt : 0 < x.st k) :
    x.eb k <
      netBillingBurden (x.ec k) (x.sc k) 0 (x.st k + x.sg k) (x.gCs k) (x.gCw k)
        inst.pel inst.pvRem (inst.income k) := by
  rw [hx.eb_eq k]
  simpa using netBillingBurden_lt_of_storage_shift
    (ec := x.ec k) (sc := x.sc k) (st := 0) (sg := x.st k + x.sg k)
    (gCs := x.gCs k) (gCw := x.gCw k) (pel := inst.pel) (pvRem := inst.pvRem)
    (income := inst.income k) (delta := x.st k) hSt hNB hInc

/-- Pointwise energy-burden discrepancy bound between two extended-feasible decisions sharing
energy expenditures `ec`, rooftop generation `gRts`, community solar `gCs`, and community wind
`gCw` (e.g., comparing TIME and LINEARIZED portfolios with identical investment capacities). -/
theorem IsExtendedCoreFeasible.abs_eb_sub_le_of_same_investments [Fintype τType]
    {inst : ExtendedInstance τType kType} {x₁ x₂ : ExtendedDecision τType kType}
    (hx₁ : IsExtendedCoreFeasible inst x₁) (hx₂ : IsExtendedCoreFeasible inst x₂)
    {k : kType} (hEc : x₁.ec k = x₂.ec k) (hRts : x₁.gRts k = x₂.gRts k)
    (hCs : x₁.gCs k = x₂.gCs k) (hCw : x₁.gCw k = x₂.gCw k) (hInc : 0 < inst.income k) :
    |x₁.eb k - x₂.eb k| ≤
      (|x₁.sc k - x₂.sc k| + |x₁.st k - x₂.st k|) * |inst.pel - inst.pvRem| / inst.income k := by
  rw [hx₁.eb_eq k, hx₂.eb_eq k, hEc, hCs, hCw]
  have hTot : x₁.sc k + x₁.st k + x₁.sg k = x₂.sc k + x₂.st k + x₂.sg k := by
    rw [← hx₁.gRts_eq_sum k, ← hx₂.gRts_eq_sum k, hRts]
  exact abs_netBillingBurden_sub_le hTot hInc

end CoreTheorems

end Papers.arxiv_2408_07288
