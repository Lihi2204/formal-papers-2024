module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Benders.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Base Justice40 Equitable Energy Intervention Model

Formalization of Section 2 ("Base optimization framework: the Justice40 model") of Heleno, Lesur,
and Moreira (arXiv:2408.07288), encoding the place-based equity optimization model for deploying
weatherization, rooftop solar, community solar, and community wind across household archetypes and
census tracts under an annualized budget constraint.

## Main declarations

- **Capital recovery factor bridges**: `crf_eq_inv_formula`, `crf_eq_paper_formula`.
- **Model parameters & decision variables**: `BaseInstance`, `BaseDecision`.
- **Objective, cost, and eligible population functionals**: `baseObjective`, `baseObjective_def`,
  `baseObjective_apply`, `baseTotalCost`, `baseTotalCost_def`, `baseTotalCost_apply`,
  `tractCsPop`, `tractCsPop_def`, `tractCsPop_apply`, `tractCwPop`, `tractCwPop_def`,
  `tractCwPop_apply`.
- **Feasibility predicate**: `IsBaseFeasible`.
- **Structural results**: `IsBaseFeasible.max_sub_le_deltaEbPos`,
  `IsBaseFeasible.sum_max_sub_le_baseObjective`, `BaseDecision.tightenDeviations`,
  `BaseDecision.tightenDeviations_def`, `BaseDecision.tightenDeviations_complementarity`,
  `IsBaseFeasible.tightenDeviations`, `IsBaseFeasible.baseObjective_tightenDeviations_le`,
  `IsBaseFeasible.baseObjective_tightenDeviations_lt`, `IsBaseFeasible.ec_eq_nonEl_simplified`,
  `IsBaseFeasible.ec_eq_el_simplified`, `IsBaseFeasible.sum_gCs_mul_nb`,
  `IsBaseFeasible.sum_gCw_mul_nb`, `zeroBaseDecision`, `isBaseFeasible_zeroBaseDecision`,
  `exists_baseFeasible_nonzero_witness`.

## Source correspondence

Corresponds to Section 2 (`sec:methodology`) of Heleno, Lesur, and Moreira (`arXiv:2408.07288v1`):
- Objective (`eqn:objective_alternative`): `baseObjective`.
- Budget constraint (`eqn:budget constraints`): `baseTotalCost`, `IsBaseFeasible.budget_le`.
- Annualized household-level and tract-level costs (`eqn:household_level`, `eqn:comlevel`):
  `crf_eq_paper_formula`, `IsBaseFeasible.cW_eq`, `IsBaseFeasible.cRts_eq`,
  `IsBaseFeasible.cCs_eq`, `IsBaseFeasible.cCw_eq`.
- Distributed generation and capacity bounds (`eqn:rtop_generation`–`eqn:energy_generation`):
  `IsBaseFeasible.gRts_eq`, `IsBaseFeasible.dRts_le_max`, `IsBaseFeasible.gCs_eq`,
  `IsBaseFeasible.gCw_eq`, `IsBaseFeasible.eg_eq`.
- Weatherization demand and cost equations
  (`eqn:energy_costs_weatherization_nel`–`eqn:energy_costs_weatherization_ele`):
  `IsBaseFeasible.ec_nonEl_eq`, `IsBaseFeasible.eld_nonEl_eq`, `IsBaseFeasible.eld_el_eq`,
  `IsBaseFeasible.ec_el_eq`.
- Energy burden and threshold decomposition
  (`eqn:energy burden_definition`–`eqn:burden_delta_lim`): `IsBaseFeasible.eb_eq`,
  `IsBaseFeasible.eb_decomp`, `IsBaseFeasible.deltaEbPos_nonneg`,
  `IsBaseFeasible.deltaEbNeg_nonneg`, `IsBaseFeasible.eb_nonneg`.

## Formalization notes

- Eq. (`eqn:household_level`) writes $IC_{hl}$ without an archetype index, whereas Table 1
  (`tab:intervention_costs_case_study`) notes that weatherization costs vary by building archetype;
  accordingly `BaseInstance.icW` is indexed by `kType`.
- Eqs. (`eqn:energy_costs_weatherization_nel`)–(`eqn:energy_costs_weatherization_ele`) state
  demand and cost equations only for weatherization-eligible archetypes; for archetypes outside
  $\mathcal{K}_w \cup \mathcal{K}_w^{el}$, baseline demand and energy cost are stated explicitly
  in `IsBaseFeasible.eld_nonW_eq` and `IsBaseFeasible.ec_nonW_eq`, alongside explicit zero
  generation for ineligible archetypes and nonnegativity/capacity bounds introduced in the
  nomenclature.
- In Eq. (`eqn:rtop_generation`), the tract index $\tau$ of archetype $k$ is made explicit via
  `BaseInstance.tractOf`.
- In Eqs. (`eqn:comsolar_generation`) and (`eqn:community_wind_geneartion`), the summation index
  $k$ in the denominator shadows the free archetype index $k$ on the left-hand side; this is
  disambiguated via `tractCsPop` and `tractCwPop`.

-/

@[expose] public section

namespace Papers.arxiv_2408_07288

open PaperLib

/-! ### 1. Capital recovery factor identities -/

section CapitalRecovery

/-- Equivalence between `Optimization.capitalRecoveryFactor` and the inverse-power formula
`r / (1 - ((1 + r) ^ L)⁻¹)` whenever `1 + r ≠ 0`. -/
theorem crf_eq_inv_formula (r : ℝ) (L : ℕ) (h1 : 1 + r ≠ 0) :
    Optimization.capitalRecoveryFactor r L = r / (1 - ((1 + r) ^ L)⁻¹) := by
  rw [Optimization.capitalRecoveryFactor_apply]
  have hPow : (1 + r) ^ L ≠ 0 := pow_ne_zero L h1
  have hSub : 1 - ((1 + r) ^ L)⁻¹ = ((1 + r) ^ L - 1) / (1 + r) ^ L := by
    rw [sub_div, div_self hPow, one_div]
  rw [hSub, div_div_eq_mul_div]

/-- Equivalence between `Optimization.capitalRecoveryFactor` and the paper's exact formula
`r / (1 - (1 + r) ^ (-(L : ℤ)))` in Eqs. (`eqn:household_level`) and (`eqn:comlevel`), valid
whenever `1 + r ≠ 0`. -/
theorem crf_eq_paper_formula (r : ℝ) (L : ℕ) (h1 : 1 + r ≠ 0) :
    Optimization.capitalRecoveryFactor r L = r / (1 - (1 + r) ^ (-(L : ℤ))) := by
  rw [crf_eq_inv_formula r L h1, zpow_neg, zpow_natCast]

end CapitalRecovery

/-! ### 2. Base Justice40 instance and decision structures -/

section Structures

/-- Parameter bundle for the Section 2 Justice40 base optimization model over census tracts
`τType` ($\mathcal{T}$) and household archetypes `kType` ($\mathcal{K}$). -/
@[ext]
structure BaseInstance (τType kType : Type*) where
  /-- Census tract $\tau$ containing household archetype $k$. -/
  tractOf : kType → τType
  /-- Household archetypes $\mathcal{K}_w$ eligible for weatherization interventions. -/
  eligW : Finset kType
  /-- Weatherization-eligible household archetypes $\mathcal{K}_w^{el}$ with electric heating. -/
  eligWEl : Finset kType
  /-- Household archetypes $\mathcal{K}_{rts}$ eligible for rooftop solar deployment. -/
  eligRts : Finset kType
  /-- Household archetypes $\mathcal{K}_{cs}^\tau$ eligible for community solar in tract $\tau$. -/
  eligCs : τType → Finset kType
  /-- Household archetypes $\mathcal{K}_{cw}^\tau$ eligible for community wind in tract $\tau$. -/
  eligCw : τType → Finset kType
  /-- Number of households $Nb_k$ represented by archetype $k$. -/
  nb : kType → ℝ
  /-- Solar productivity factor $\zeta_\tau$ for census tract $\tau$. -/
  zeta : τType → ℝ
  /-- Wind productivity factor $\eta_\tau$ for census tract $\tau$. -/
  eta : τType → ℝ
  /-- Weatherization investment cost $IC_w$ per building for archetype $k$. -/
  icW : kType → ℝ
  /-- Investment cost $IC_{rts}$ per unit capacity of rooftop solar. -/
  icRts : ℝ
  /-- Investment cost $IC_{cs}$ per unit capacity of community solar. -/
  icCs : ℝ
  /-- Investment cost $IC_{cw}$ per unit capacity of community wind. -/
  icCw : ℝ
  /-- Investment lifetime $L_w$ (years) for weatherization. -/
  lifeW : ℕ
  /-- Investment lifetime $L_{rts}$ (years) for rooftop solar. -/
  lifeRts : ℕ
  /-- Investment lifetime $L_{cs}$ (years) for community solar. -/
  lifeCs : ℕ
  /-- Investment lifetime $L_{cw}$ (years) for community wind. -/
  lifeCw : ℕ
  /-- Annual discount rate $r$ used in capital recovery amortization. -/
  discountRate : ℝ
  /-- Retail electricity price $Pel$. -/
  pel : ℝ
  /-- Fractional weatherization energy savings $WS_k$ for archetype $k$. -/
  ws : kType → ℝ
  /-- Baseline annual electricity expenditure $E_k^{el}$ for archetype $k$. -/
  expEl : kType → ℝ
  /-- Baseline annual non-electric heating-fuel expenditure $E_k^{hf}$ for archetype $k$. -/
  expHf : kType → ℝ
  /-- Baseline annual other-fuel expenditure $E_k^{of}$ for archetype $k$. -/
  expOf : kType → ℝ
  /-- Maximum rooftop solar capacity $\overline{RTS_k}$ allowed in archetype building $k$. -/
  rtsMax : kType → ℝ
  /-- Maximum community solar capacity $\overline{CS_\tau}$ allowed in tract $\tau$. -/
  csMax : τType → ℝ
  /-- Maximum community wind capacity $\overline{CW_\tau}$ allowed in tract $\tau$. -/
  cwMax : τType → ℝ
  /-- Maximum available annualized budget $\bar{B}$. -/
  budgetMax : ℝ
  /-- Budget share multiplier $\theta$ scaling $\bar{B}$ in the budget constraint. -/
  budgetShare : ℝ
  /-- Annual household income $I_k$ of archetype $k$. -/
  income : kType → ℝ
  /-- Energy burden insecurity threshold $\overline{Eb}$ (typically $6\%$). -/
  ebThreshold : ℝ

/-- Decision variables for the Section 2 Justice40 base optimization model. -/
@[ext]
structure BaseDecision (τType kType : Type*) where
  /-- Fraction $d_k^w$ of households of archetype $k$ receiving weatherization. -/
  dW : kType → ℝ
  /-- Rooftop solar capacity $d_k^{rts}$ installed per building of archetype $k$. -/
  dRts : kType → ℝ
  /-- Annualized weatherization cost $c_k^w$ per building of archetype $k$. -/
  cW : kType → ℝ
  /-- Annualized rooftop solar cost $c_k^{rts}$ per building of archetype $k$. -/
  cRts : kType → ℝ
  /-- Annual electricity $g_k^{rts}$ generated from rooftop solar by archetype $k$. -/
  gRts : kType → ℝ
  /-- Portion $g_k^{cs}$ of community solar electricity attributed to archetype $k$. -/
  gCs : kType → ℝ
  /-- Portion $g_k^{cw}$ of community wind electricity attributed to archetype $k$. -/
  gCw : kType → ℝ
  /-- Total annual distributed electricity generation $eg_k$ associated with archetype $k$. -/
  eg : kType → ℝ
  /-- Annual electricity demand $eld_k$ of household archetype $k$. -/
  eld : kType → ℝ
  /-- Total annual energy expenditure $ec_k$ of household archetype $k$. -/
  ec : kType → ℝ
  /-- Post-intervention energy burden $eb_k$ of household archetype $k$. -/
  eb : kType → ℝ
  /-- Positive energy burden deviation (energy overburden) $\Delta eb_k^+$ above threshold. -/
  deltaEbPos : kType → ℝ
  /-- Negative energy burden deviation $\Delta eb_k^-$ below threshold. -/
  deltaEbNeg : kType → ℝ
  /-- Community solar capacity $d_\tau^{cs}$ installed in census tract $\tau$. -/
  dCs : τType → ℝ
  /-- Community wind capacity $d_\tau^{cw}$ installed in census tract $\tau$. -/
  dCw : τType → ℝ
  /-- Annualized community solar cost $c_\tau^{cs}$ in census tract $\tau$. -/
  cCs : τType → ℝ
  /-- Annualized community wind cost $c_\tau^{cw}$ in census tract $\tau$. -/
  cCw : τType → ℝ

end Structures

/-! ### 3. Objective, total cost, and tract population helpers -/

section Helpers

variable {τType kType : Type*}

/-- Population-weighted energy overburden objective $\sum_{k \in \mathcal{K}} \Delta eb_k^+ Nb_k$
from Eq. (`eqn:objective_alternative`). -/
def baseObjective [Fintype kType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) : ℝ :=
  ∑ k, x.deltaEbPos k * inst.nb k

/-- Definitional unfolding lemma for `baseObjective`. -/
lemma baseObjective_def [Fintype kType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) :
    baseObjective inst x = ∑ k, x.deltaEbPos k * inst.nb k := rfl

/-- Simplification lemma for `baseObjective`. -/
@[simp, grind =] lemma baseObjective_apply [Fintype kType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) :
    baseObjective inst x = ∑ k, x.deltaEbPos k * inst.nb k := rfl

/-- Total annualized intervention cost on the left-hand side of Eq. (`eqn:budget constraints`). -/
def baseTotalCost [Fintype τType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) : ℝ :=
  (∑ k ∈ inst.eligW, x.cW k * inst.nb k) +
    (∑ k ∈ inst.eligRts, x.cRts k * inst.nb k) +
    ∑ τ, (x.cCs τ + x.cCw τ)

/-- Definitional unfolding lemma for `baseTotalCost`. -/
lemma baseTotalCost_def [Fintype τType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) :
    baseTotalCost inst x =
      (∑ k ∈ inst.eligW, x.cW k * inst.nb k) +
        (∑ k ∈ inst.eligRts, x.cRts k * inst.nb k) +
        ∑ τ, (x.cCs τ + x.cCw τ) := rfl

/-- Simplification lemma for `baseTotalCost`. -/
@[simp, grind =] lemma baseTotalCost_apply [Fintype τType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) :
    baseTotalCost inst x =
      (∑ k ∈ inst.eligW, x.cW k * inst.nb k) +
        (∑ k ∈ inst.eligRts, x.cRts k * inst.nb k) +
        ∑ τ, (x.cCs τ + x.cCw τ) := rfl

/-- Total number of households eligible for community solar in tract $\tau$:
$\sum_{k \in \mathcal{K}_{cs}^\tau} Nb_k$. -/
def tractCsPop (inst : BaseInstance τType kType) (τ : τType) : ℝ :=
  ∑ k ∈ inst.eligCs τ, inst.nb k

/-- Definitional unfolding lemma for `tractCsPop`. -/
lemma tractCsPop_def (inst : BaseInstance τType kType) (τ : τType) :
    tractCsPop inst τ = ∑ k ∈ inst.eligCs τ, inst.nb k := rfl

/-- Simplification lemma for `tractCsPop`. -/
@[simp, grind =] lemma tractCsPop_apply (inst : BaseInstance τType kType) (τ : τType) :
    tractCsPop inst τ = ∑ k ∈ inst.eligCs τ, inst.nb k := rfl

/-- Total number of households eligible for community wind in tract $\tau$:
$\sum_{k \in \mathcal{K}_{cw}^\tau} Nb_k$. -/
def tractCwPop (inst : BaseInstance τType kType) (τ : τType) : ℝ :=
  ∑ k ∈ inst.eligCw τ, inst.nb k

/-- Definitional unfolding lemma for `tractCwPop`. -/
lemma tractCwPop_def (inst : BaseInstance τType kType) (τ : τType) :
    tractCwPop inst τ = ∑ k ∈ inst.eligCw τ, inst.nb k := rfl

/-- Simplification lemma for `tractCwPop`. -/
@[simp, grind =] lemma tractCwPop_apply (inst : BaseInstance τType kType) (τ : τType) :
    tractCwPop inst τ = ∑ k ∈ inst.eligCw τ, inst.nb k := rfl

end Helpers

/-! ### 4. Feasibility predicate for the base Justice40 model -/

section Feasibility

variable {τType kType : Type*}

/-- Feasibility predicate encoding constraints (`eqn:budget constraints`) through
(`eqn:burden_delta_lim`) of Section 2 of Heleno, Lesur, and Moreira (arXiv:2408.07288). -/
structure IsBaseFeasible [Fintype τType] (inst : BaseInstance τType kType)
    (x : BaseDecision τType kType) : Prop where
  /-- Budget constraint (`eqn:budget constraints`). -/
  budget_le : baseTotalCost inst x - inst.budgetShare * inst.budgetMax ≤ 0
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
  gCs_eq : ∀ τ, ∀ k ∈ inst.eligCs τ, x.gCs k = x.dCs τ * inst.zeta τ / tractCsPop inst τ
  /-- Zero community solar generation for archetypes outside all tract eligibility sets. -/
  gCs_zero_of_not_mem : ∀ k, (∀ τ, k ∉ inst.eligCs τ) → x.gCs k = 0
  /-- Community wind generation share (`eqn:community_wind_geneartion`). -/
  gCw_eq : ∀ τ, ∀ k ∈ inst.eligCw τ, x.gCw k = x.dCw τ * inst.eta τ / tractCwPop inst τ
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
  /-- Energy burden definition (`eqn:energy burden_definition`). -/
  eb_eq : ∀ k, x.eb k = (x.ec k - x.eg k * inst.pel) / inst.income k
  /-- Decomposition of energy burden relative to threshold (`eqn:burden_threshold`). -/
  eb_decomp : ∀ k, x.eb k - inst.ebThreshold = x.deltaEbPos k - x.deltaEbNeg k
  /-- Nonnegativity of positive energy burden deviation (`eqn:burden_delta_lim`). -/
  deltaEbPos_nonneg : ∀ k, 0 ≤ x.deltaEbPos k
  /-- Nonnegativity of negative energy burden deviation (`eqn:burden_delta_lim`). -/
  deltaEbNeg_nonneg : ∀ k, 0 ≤ x.deltaEbNeg k
  /-- Nonnegativity of energy burden (`eqn:burden_delta_lim`). -/
  eb_nonneg : ∀ k, 0 ≤ x.eb k

end Feasibility

/-! ### 5. Structural theorems on the base model -/

section StructuralTheorems

variable {τType kType : Type*}

/-- Every feasible positive deviation $\Delta eb_k^+$ dominates the positive part
$\max(eb_k - \overline{Eb}, 0)$. -/
theorem IsBaseFeasible.max_sub_le_deltaEbPos [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (k : kType) :
    max (x.eb k - inst.ebThreshold) 0 ≤ x.deltaEbPos k := by
  refine max_le ?_ (hx.deltaEbPos_nonneg k)
  linarith [hx.eb_decomp k, hx.deltaEbNeg_nonneg k]

/-- For nonnegative household counts $Nb_k \ge 0$, the base objective is bounded below by the
population-weighted sum of exact threshold excesses $\max(eb_k - \overline{Eb}, 0)$. -/
theorem IsBaseFeasible.sum_max_sub_le_baseObjective [Fintype τType] [Fintype kType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (hNb : ∀ k, 0 ≤ inst.nb k) :
    ∑ k, max (x.eb k - inst.ebThreshold) 0 * inst.nb k ≤ baseObjective inst x := by
  rw [baseObjective_apply]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (hx.max_sub_le_deltaEbPos k) (hNb k)

/-- Replace the energy-burden deviation variables `deltaEbPos` and `deltaEbNeg` of a decision `x`
with the tight complementary positive and negative parts relative to `inst.ebThreshold`, leaving
all physical, cost, and energy-burden fields unchanged. -/
def BaseDecision.tightenDeviations (x : BaseDecision τType kType)
    (inst : BaseInstance τType kType) : BaseDecision τType kType :=
  { x with
    deltaEbPos := fun k ↦ max (x.eb k - inst.ebThreshold) 0
    deltaEbNeg := fun k ↦ max (inst.ebThreshold - x.eb k) 0 }

/-- Definitional unfolding lemma for `BaseDecision.tightenDeviations`. -/
lemma BaseDecision.tightenDeviations_def (x : BaseDecision τType kType)
    (inst : BaseInstance τType kType) :
    x.tightenDeviations inst =
      { x with
        deltaEbPos := fun k ↦ max (x.eb k - inst.ebThreshold) 0
        deltaEbNeg := fun k ↦ max (inst.ebThreshold - x.eb k) 0 } := rfl

/-- Energy burden field of `BaseDecision.tightenDeviations`. -/
@[simp, grind =] lemma BaseDecision.tightenDeviations_eb
    (x : BaseDecision τType kType) (inst : BaseInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).eb k = x.eb k := rfl

/-- Positive deviation field of `BaseDecision.tightenDeviations`. -/
@[simp, grind =] lemma BaseDecision.tightenDeviations_deltaEbPos
    (x : BaseDecision τType kType) (inst : BaseInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).deltaEbPos k = max (x.eb k - inst.ebThreshold) 0 := rfl

/-- Negative deviation field of `BaseDecision.tightenDeviations`. -/
@[simp, grind =] lemma BaseDecision.tightenDeviations_deltaEbNeg
    (x : BaseDecision τType kType) (inst : BaseInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).deltaEbNeg k = max (inst.ebThreshold - x.eb k) 0 := rfl

/-- Complementarity of the tightened positive and negative energy burden deviations: at most one
of `deltaEbPos k` and `deltaEbNeg k` is nonzero. -/
theorem BaseDecision.tightenDeviations_complementarity (x : BaseDecision τType kType)
    (inst : BaseInstance τType kType) (k : kType) :
    (x.tightenDeviations inst).deltaEbPos k * (x.tightenDeviations inst).deltaEbNeg k = 0 := by
  simp only [BaseDecision.tightenDeviations_deltaEbPos, BaseDecision.tightenDeviations_deltaEbNeg]
  rcases le_total (x.eb k) inst.ebThreshold with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
  · rw [max_eq_right (sub_nonpos.mpr hge), mul_zero]

/-- Tightening the energy-burden deviation variables preserves feasibility in the base model. -/
theorem IsBaseFeasible.tightenDeviations [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) :
    IsBaseFeasible inst (x.tightenDeviations inst) :=
  { budget_le := hx.budget_le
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
    eb_eq := hx.eb_eq
    eb_decomp := fun k ↦ by
      simp only [BaseDecision.tightenDeviations_eb, BaseDecision.tightenDeviations_deltaEbPos,
        BaseDecision.tightenDeviations_deltaEbNeg]
      rcases le_total (x.eb k) inst.ebThreshold with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]
        ring
    deltaEbPos_nonneg := fun k ↦ le_max_right _ 0
    deltaEbNeg_nonneg := fun k ↦ le_max_right _ 0
    eb_nonneg := hx.eb_nonneg }

/-- Tightening the energy-burden deviation variables cannot increase the base objective when
household counts are nonnegative. -/
theorem IsBaseFeasible.baseObjective_tightenDeviations_le [Fintype τType] [Fintype kType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (hNb : ∀ k, 0 ≤ inst.nb k) :
    baseObjective inst (x.tightenDeviations inst) ≤ baseObjective inst x := by
  simpa [baseObjective_apply] using hx.sum_max_sub_le_baseObjective hNb

/-- Tightening the energy-burden deviation variables strictly improves the base objective whenever
some archetype with strictly positive population has slack in `deltaEbPos`. -/
theorem IsBaseFeasible.baseObjective_tightenDeviations_lt [Fintype τType] [Fintype kType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (hNb : ∀ k, 0 ≤ inst.nb k)
    (hStrict : ∃ k, 0 < inst.nb k ∧ max (x.eb k - inst.ebThreshold) 0 < x.deltaEbPos k) :
    baseObjective inst (x.tightenDeviations inst) < baseObjective inst x := by
  rcases hStrict with ⟨k₀, hk₀Pos, hk₀Lt⟩
  simp only [baseObjective_apply, BaseDecision.tightenDeviations_deltaEbPos]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact mul_le_mul_of_nonneg_right (hx.max_sub_le_deltaEbPos k) (hNb k)
  · exact mul_lt_mul_of_pos_right hk₀Lt hk₀Pos

/-- Simplified energy expenditure formula for non-electric-heating weatherization-eligible
archetypes when `inst.pel ≠ 0`, obtained by substituting (`eqn:consumption_weatherization_nel`)
into (`eqn:energy_costs_weatherization_nel`). -/
theorem IsBaseFeasible.ec_eq_nonEl_simplified [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) {k : kType}
    (hkW : k ∈ inst.eligW) (hkNotEl : k ∉ inst.eligWEl) (hPel : inst.pel ≠ 0) :
    x.ec k = inst.expEl k + inst.expHf k * (1 - x.dW k * inst.ws k) + inst.expOf k := by
  rw [hx.ec_nonEl_eq k hkW hkNotEl, hx.eld_nonEl_eq k hkW hkNotEl, div_mul_cancel₀ _ hPel]
  ring

/-- Simplified energy expenditure formula for electric-heating weatherization-eligible archetypes
when `inst.pel ≠ 0`, obtained by substituting (`eqn:consumption_weatherization_ele`) into
(`eqn:energy_costs_weatherization_ele`). -/
theorem IsBaseFeasible.ec_eq_el_simplified [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) {k : kType}
    (hkEl : k ∈ inst.eligWEl) (hPel : inst.pel ≠ 0) :
    x.ec k = inst.expEl k * (1 - x.dW k * inst.ws k) + inst.expOf k := by
  rw [hx.ec_el_eq k hkEl, hx.eld_el_eq k hkEl]
  field_simp [hPel]

/-- Conservation of community solar generation across eligible households in tract $\tau$:
summing per-household shares weighted by household count recovers total tract generation
$d_\tau^{cs} \zeta_\tau$ whenever `tractCsPop inst τ ≠ 0`. -/
theorem IsBaseFeasible.sum_gCs_mul_nb [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (τ : τType) (hPop : tractCsPop inst τ ≠ 0) :
    ∑ k ∈ inst.eligCs τ, x.gCs k * inst.nb k = x.dCs τ * inst.zeta τ := by
  calc
    ∑ k ∈ inst.eligCs τ, x.gCs k * inst.nb k
        = ∑ k ∈ inst.eligCs τ, (x.dCs τ * inst.zeta τ / tractCsPop inst τ) * inst.nb k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hx.gCs_eq τ k hk]
    _ = (x.dCs τ * inst.zeta τ / tractCsPop inst τ) * ∑ k ∈ inst.eligCs τ, inst.nb k := by
          rw [Finset.mul_sum]
    _ = (x.dCs τ * inst.zeta τ / tractCsPop inst τ) * tractCsPop inst τ := by
          rw [tractCsPop_apply]
    _ = x.dCs τ * inst.zeta τ := div_mul_cancel₀ _ hPop

/-- Conservation of community wind generation across eligible households in tract $\tau$:
summing per-household shares weighted by household count recovers total tract generation
$d_\tau^{cw} \eta_\tau$ whenever `tractCwPop inst τ ≠ 0`. -/
theorem IsBaseFeasible.sum_gCw_mul_nb [Fintype τType]
    {inst : BaseInstance τType kType} {x : BaseDecision τType kType}
    (hx : IsBaseFeasible inst x) (τ : τType) (hPop : tractCwPop inst τ ≠ 0) :
    ∑ k ∈ inst.eligCw τ, x.gCw k * inst.nb k = x.dCw τ * inst.eta τ := by
  calc
    ∑ k ∈ inst.eligCw τ, x.gCw k * inst.nb k
        = ∑ k ∈ inst.eligCw τ, (x.dCw τ * inst.eta τ / tractCwPop inst τ) * inst.nb k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hx.gCw_eq τ k hk]
    _ = (x.dCw τ * inst.eta τ / tractCwPop inst τ) * ∑ k ∈ inst.eligCw τ, inst.nb k := by
          rw [Finset.mul_sum]
    _ = (x.dCw τ * inst.eta τ / tractCwPop inst τ) * tractCwPop inst τ := by
          rw [tractCwPop_apply]
    _ = x.dCw τ * inst.eta τ := div_mul_cancel₀ _ hPop

/-- Zero-intervention (status-quo) decision for a base Justice40 instance: all deployments,
annualized costs, and distributed generations vanish, electricity demand equals baseline
$E_k^{el} / Pel$, energy cost equals baseline expenditure, energy burden equals baseline cost
divided by income, and deviations are tight relative to `inst.ebThreshold`. -/
noncomputable def zeroBaseDecision (inst : BaseInstance τType kType) :
    BaseDecision τType kType := by
  classical
  let ecFn : kType → ℝ := fun k ↦
    if k ∈ inst.eligWEl then inst.expEl k + inst.expOf k
    else inst.expEl k + inst.expHf k + inst.expOf k
  let ebFn : kType → ℝ := fun k ↦ ecFn k / inst.income k
  exact
    { dW := fun _ ↦ 0
      dRts := fun _ ↦ 0
      cW := fun _ ↦ 0
      cRts := fun _ ↦ 0
      gRts := fun _ ↦ 0
      gCs := fun _ ↦ 0
      gCw := fun _ ↦ 0
      eg := fun _ ↦ 0
      eld := fun k ↦ inst.expEl k / inst.pel
      ec := ecFn
      eb := ebFn
      deltaEbPos := fun k ↦ max (ebFn k - inst.ebThreshold) 0
      deltaEbNeg := fun k ↦ max (inst.ebThreshold - ebFn k) 0
      dCs := fun _ ↦ 0
      dCw := fun _ ↦ 0
      cCs := fun _ ↦ 0
      cCw := fun _ ↦ 0 }

/-- The zero-intervention decision sets weatherization deployment to `0`. -/
@[simp] lemma zeroBaseDecision_dW (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).dW k = 0 := rfl

/-- The zero-intervention decision sets rooftop solar deployment to `0`. -/
@[simp] lemma zeroBaseDecision_dRts (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).dRts k = 0 := rfl

/-- The zero-intervention decision sets community solar deployment to `0`. -/
@[simp] lemma zeroBaseDecision_dCs (inst : BaseInstance τType kType) (τ : τType) :
    (zeroBaseDecision inst).dCs τ = 0 := rfl

/-- The zero-intervention decision sets community wind deployment to `0`. -/
@[simp] lemma zeroBaseDecision_dCw (inst : BaseInstance τType kType) (τ : τType) :
    (zeroBaseDecision inst).dCw τ = 0 := rfl

/-- The zero-intervention decision sets weatherization cost to `0`. -/
@[simp] lemma zeroBaseDecision_cW (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).cW k = 0 := rfl

/-- The zero-intervention decision sets rooftop solar cost to `0`. -/
@[simp] lemma zeroBaseDecision_cRts (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).cRts k = 0 := rfl

/-- The zero-intervention decision sets community solar cost to `0`. -/
@[simp] lemma zeroBaseDecision_cCs (inst : BaseInstance τType kType) (τ : τType) :
    (zeroBaseDecision inst).cCs τ = 0 := rfl

/-- The zero-intervention decision sets community wind cost to `0`. -/
@[simp] lemma zeroBaseDecision_cCw (inst : BaseInstance τType kType) (τ : τType) :
    (zeroBaseDecision inst).cCw τ = 0 := rfl

/-- The zero-intervention decision sets rooftop solar generation to `0`. -/
@[simp] lemma zeroBaseDecision_gRts (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).gRts k = 0 := rfl

/-- The zero-intervention decision sets community solar generation to `0`. -/
@[simp] lemma zeroBaseDecision_gCs (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).gCs k = 0 := rfl

/-- The zero-intervention decision sets community wind generation to `0`. -/
@[simp] lemma zeroBaseDecision_gCw (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).gCw k = 0 := rfl

/-- The zero-intervention decision sets total distributed generation to `0`. -/
@[simp] lemma zeroBaseDecision_eg (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).eg k = 0 := rfl

/-- The zero-intervention decision sets electricity demand to baseline `inst.expEl k / inst.pel`. -/
@[simp] lemma zeroBaseDecision_eld (inst : BaseInstance τType kType) (k : kType) :
    (zeroBaseDecision inst).eld k = inst.expEl k / inst.pel := rfl

/-- The zero-intervention decision has zero total annualized intervention cost. -/
theorem baseTotalCost_zeroBaseDecision [Fintype τType]
    (inst : BaseInstance τType kType) :
    baseTotalCost inst (zeroBaseDecision inst) = 0 := by
  simp [baseTotalCost_apply]

/-- Feasibility of the zero-intervention decision `zeroBaseDecision` under standard nonnegative
budget, capacity, baseline expenditure, positive income, and nonzero electricity price
assumptions. -/
theorem isBaseFeasible_zeroBaseDecision [Fintype τType] (inst : BaseInstance τType kType)
    (hBudget : 0 ≤ inst.budgetShare * inst.budgetMax)
    (hPel : inst.pel ≠ 0)
    (hRtsMax : ∀ k, 0 ≤ inst.rtsMax k)
    (hCsMax : ∀ τ, 0 ≤ inst.csMax τ)
    (hCwMax : ∀ τ, 0 ≤ inst.cwMax τ)
    (hInc : ∀ k, 0 < inst.income k)
    (hExpEl : ∀ k, 0 ≤ inst.expEl k)
    (hExpHf : ∀ k, 0 ≤ inst.expHf k)
    (hExpOf : ∀ k, 0 ≤ inst.expOf k) :
    IsBaseFeasible inst (zeroBaseDecision inst) := by
  classical
  refine
    { budget_le := by
        rw [baseTotalCost_zeroBaseDecision]
        linarith
      cW_eq := fun _ _ ↦ by simp
      cRts_eq := fun _ _ ↦ by simp
      cCs_eq := fun _ ↦ by simp
      cCw_eq := fun _ ↦ by simp
      gRts_eq := fun _ _ ↦ by simp
      gRts_zero_of_not_mem := fun _ _ ↦ rfl
      dW_nonneg := fun _ ↦ le_rfl
      dW_le_one := fun _ ↦ zero_le_one
      dRts_nonneg := fun _ ↦ le_rfl
      dRts_le_max := fun k _ ↦ hRtsMax k
      dCs_nonneg := fun _ ↦ le_rfl
      dCs_le_max := fun τ ↦ hCsMax τ
      dCw_nonneg := fun _ ↦ le_rfl
      dCw_le_max := fun τ ↦ hCwMax τ
      gCs_eq := fun _ _ _ ↦ by simp
      gCs_zero_of_not_mem := fun _ _ ↦ rfl
      gCw_eq := fun _ _ _ ↦ by simp
      gCw_zero_of_not_mem := fun _ _ ↦ rfl
      eg_eq := fun _ ↦ by simp
      ec_nonEl_eq := fun k _ hkNotEl ↦ by
        simp [zeroBaseDecision, hkNotEl, div_mul_cancel₀ _ hPel]
      eld_nonEl_eq := fun _ _ _ ↦ rfl
      eld_el_eq := fun _ _ ↦ by simp
      ec_el_eq := fun k hkEl ↦ by
        simp [zeroBaseDecision, hkEl, div_mul_cancel₀ _ hPel]
      eld_nonW_eq := fun _ _ _ ↦ rfl
      ec_nonW_eq := fun k _ hkNotEl ↦ by
        simp [zeroBaseDecision, hkNotEl, div_mul_cancel₀ _ hPel]
      eb_eq := fun _ ↦ by simp [zeroBaseDecision]
      eb_decomp := fun k ↦ by
        dsimp only [zeroBaseDecision]
        rcases le_total ((if k ∈ inst.eligWEl then inst.expEl k + inst.expOf k
          else inst.expEl k + inst.expHf k + inst.expOf k) / inst.income k) inst.ebThreshold
          with hle | hge
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
          ring
        · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]
          ring
      deltaEbPos_nonneg := fun _ ↦ le_max_right _ 0
      deltaEbNeg_nonneg := fun _ ↦ le_max_right _ 0
      eb_nonneg := fun k ↦ by
        dsimp only [zeroBaseDecision]
        refine div_nonneg ?_ (hInc k).le
        split_ifs
        · exact add_nonneg (hExpEl k) (hExpOf k)
        · exact add_nonneg (add_nonneg (hExpEl k) (hExpHf k)) (hExpOf k) }

/-- Concrete non-degenerate multi-tract, multi-archetype witness for the base Justice40 model:
across 2 census tracts and 3 household archetypes (non-electric-heating weatherization,
electric-heating weatherization plus rooftop solar, and community solar/wind), strictly positive
deployments at discount rate `3%` satisfy `IsBaseFeasible` and strictly reduce `baseObjective`
below the status-quo `zeroBaseDecision` baseline. -/
theorem exists_baseFeasible_nonzero_witness :
    ∃ (inst : BaseInstance (Fin 2) (Fin 3)) (x : BaseDecision (Fin 2) (Fin 3)),
      IsBaseFeasible inst x ∧
      0 < inst.discountRate ∧
      0 < x.dW 0 ∧
      0 < x.dW 1 ∧
      0 < x.dRts 1 ∧
      0 < x.dCs 0 ∧
      0 < x.dCs 1 ∧
      0 < x.dCw 0 ∧
      0 < x.dCw 1 ∧
      baseObjective inst x < baseObjective inst (zeroBaseDecision inst) := by
  classical
  let r : ℝ := 3 / 100
  let crfW : ℝ := Optimization.capitalRecoveryFactor r 35
  let crfRts : ℝ := Optimization.capitalRecoveryFactor r 20
  let crfCs : ℝ := Optimization.capitalRecoveryFactor r 20
  let crfCw : ℝ := Optimization.capitalRecoveryFactor r 15
  let inst : BaseInstance (Fin 2) (Fin 3) :=
    { tractOf := ![0, 0, 1]
      eligW := {0, 1}
      eligWEl := {1}
      eligRts := {1}
      eligCs := fun τ ↦ match τ with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {2}
      eligCw := fun τ ↦ match τ with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {2}
      nb := ![1, 1, 1]
      zeta := ![1200, 1200]
      eta := ![2000, 2000]
      icW := ![4000, 4000, 4000]
      icRts := 2400
      icCs := 1600
      icCw := 2500
      lifeW := 35
      lifeRts := 20
      lifeCs := 20
      lifeCw := 15
      discountRate := r
      pel := 15 / 100
      ws := ![3 / 10, 3 / 10, 3 / 10]
      expEl := ![900, 3000, 1500]
      expHf := ![2000, 0, 1000]
      expOf := ![100, 100, 100]
      rtsMax := ![5, 5, 5]
      csMax := ![10, 10]
      cwMax := ![10, 10]
      budgetMax := 50000
      budgetShare := 1
      income := ![30000, 30000, 30000]
      ebThreshold := 6 / 100 }
  let x : BaseDecision (Fin 2) (Fin 3) :=
    { dW := ![1, 1, 0]
      dRts := ![0, 4, 0]
      cW := ![4000 * crfW, 4000 * crfW, 0]
      cRts := ![0, 2400 * 4 * crfRts, 0]
      gRts := ![0, 4800, 0]
      gCs := ![2400, 0, 2400]
      gCw := ![2000, 0, 4000]
      eg := ![4400, 4800, 6400]
      eld := ![6000, 14000, 10000]
      ec := ![2400, 2200, 2600]
      eb := ![1740 / 30000, 1480 / 30000, 1640 / 30000]
      deltaEbPos := ![0, 0, 0]
      deltaEbNeg := ![60 / 30000, 320 / 30000, 160 / 30000]
      dCs := ![2, 2]
      dCw := ![1, 2]
      cCs := ![1600 * 2 * crfCs, 1600 * 2 * crfCs]
      cCw := ![2500 * 1 * crfCw, 2500 * 2 * crfCw] }
  have hrPos : 0 < r := by norm_num [r]
  have hCrf1 : Optimization.capitalRecoveryFactor r 1 = 1 + r := by
    rw [Optimization.capitalRecoveryFactor_apply]
    have hNe : r ≠ 0 := hrPos.ne'
    field_simp [hNe]
    ring
  have hCrfWLe : crfW ≤ 1 + r := by
    have hLe := Optimization.capitalRecoveryFactor_antitone_lifetime hrPos Nat.one_pos
      (by decide : 1 ≤ 35)
    rw [hCrf1] at hLe
    exact hLe
  have hCrfRtsLe : crfRts ≤ 1 + r := by
    have hLe := Optimization.capitalRecoveryFactor_antitone_lifetime hrPos Nat.one_pos
      (by decide : 1 ≤ 20)
    rw [hCrf1] at hLe
    exact hLe
  have hCrfCsLe : crfCs ≤ 1 + r := by
    have hLe := Optimization.capitalRecoveryFactor_antitone_lifetime hrPos Nat.one_pos
      (by decide : 1 ≤ 20)
    rw [hCrf1] at hLe
    exact hLe
  have hCrfCwLe : crfCw ≤ 1 + r := by
    have hLe := Optimization.capitalRecoveryFactor_antitone_lifetime hrPos Nat.one_pos
      (by decide : 1 ≤ 15)
    rw [hCrf1] at hLe
    exact hLe
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k :=
    fun h0 h1 h2 k ↦ match k with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2
  have hFeas : IsBaseFeasible inst x := by
    refine
      { budget_le := by
          rw [baseTotalCost_apply]
          have hW : (∑ k ∈ inst.eligW, x.cW k * inst.nb k) = 8000 * crfW := by
            simp only [inst, x,
              Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
              Finset.sum_singleton]
            norm_num
            ring
          have hRts : (∑ k ∈ inst.eligRts, x.cRts k * inst.nb k) = 9600 * crfRts := by
            simp only [inst, x, Finset.sum_singleton]
            norm_num
          have hTract : (∑ τ : Fin 2, (x.cCs τ + x.cCw τ)) = 6400 * crfCs + 7500 * crfCw := by
            rw [Fin.sum_univ_two]
            simp only [x]
            norm_num
            ring
          rw [hW, hRts, hTract]
          have h1r : 1 + r ≤ 103 / 100 := by norm_num [r]
          have h1 : crfW ≤ 103 / 100 := hCrfWLe.trans h1r
          have h2 : crfRts ≤ 103 / 100 := hCrfRtsLe.trans h1r
          have h3 : crfCs ≤ 103 / 100 := hCrfCsLe.trans h1r
          have h4 : crfCw ≤ 103 / 100 := hCrfCwLe.trans h1r
          dsimp [inst]
          linarith [h1, h2, h3, h4]
        cW_eq := fun k hk ↦ by
          simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [x, inst, crfW]
        cRts_eq := fun k hk ↦ by
          simp only [inst, Finset.mem_singleton] at hk
          subst hk
          simp [x, inst, crfRts]
        cCs_eq := fun τ ↦ by
          revert τ
          rw [Fin.forall_fin_two]
          exact ⟨by simp [x, inst, crfCs], by simp [x, inst, crfCs]⟩
        cCw_eq := fun τ ↦ by
          revert τ
          rw [Fin.forall_fin_two]
          exact ⟨by simp [x, inst, crfCw], by simp [x, inst, crfCw]⟩
        gRts_eq := fun k hk ↦ by
          simp only [inst, Finset.mem_singleton] at hk
          subst hk
          norm_num [x, inst]
        gRts_zero_of_not_mem := hFin3 (fun _ ↦ rfl) (fun h ↦ absurd (by decide) h) (fun _ ↦ rfl)
        dW_nonneg := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        dW_le_one := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        dRts_nonneg := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        dRts_le_max := fun k hk ↦ by
          simp only [inst, Finset.mem_singleton] at hk
          subst hk
          norm_num [x, inst]
        dCs_nonneg := by rw [Fin.forall_fin_two]; norm_num [x]
        dCs_le_max := by rw [Fin.forall_fin_two]; norm_num [x, inst]
        dCw_nonneg := by rw [Fin.forall_fin_two]; norm_num [x]
        dCw_le_max := by rw [Fin.forall_fin_two]; norm_num [x, inst]
        gCs_eq := by
          rw [Fin.forall_fin_two]
          refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · simp only [inst, Finset.mem_singleton] at hk
            subst hk
            rw [tractCsPop_apply]
            norm_num [x, inst]
          · simp only [inst, Finset.mem_singleton] at hk
            subst hk
            rw [tractCsPop_apply]
            norm_num [x, inst]
        gCs_zero_of_not_mem := hFin3
          (fun h ↦ absurd (by decide) (h 0)) (fun _ ↦ rfl) (fun h ↦ absurd (by decide) (h 1))
        gCw_eq := by
          rw [Fin.forall_fin_two]
          refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · simp only [inst, Finset.mem_singleton] at hk
            subst hk
            rw [tractCwPop_apply]
            norm_num [x, inst]
          · simp only [inst, Finset.mem_singleton] at hk
            subst hk
            rw [tractCwPop_apply]
            norm_num [x, inst]
        gCw_zero_of_not_mem := hFin3
          (fun h ↦ absurd (by decide) (h 0)) (fun _ ↦ rfl) (fun h ↦ absurd (by decide) (h 1))
        eg_eq := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        ec_nonEl_eq := fun k hk hnot ↦ by
          simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hk hnot
          rcases hk with rfl | rfl
          · norm_num [x, inst]
          · exact absurd rfl hnot
        eld_nonEl_eq := fun k hk hnot ↦ by
          simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hk hnot
          rcases hk with rfl | rfl
          · norm_num [x, inst]
          · exact absurd rfl hnot
        eld_el_eq := fun k hk ↦ by
          simp only [inst, Finset.mem_singleton] at hk
          subst hk
          norm_num [x, inst]
        ec_el_eq := fun k hk ↦ by
          simp only [inst, Finset.mem_singleton] at hk
          subst hk
          norm_num [x, inst]
        eld_nonW_eq := hFin3
          (fun h _ ↦ absurd (by decide) h) (fun h _ ↦ absurd (by decide) h)
          (fun _ _ ↦ by norm_num [x, inst])
        ec_nonW_eq := hFin3
          (fun h _ ↦ absurd (by decide) h) (fun h _ ↦ absurd (by decide) h)
          (fun _ _ ↦ by norm_num [x, inst])
        eb_eq := hFin3
          (by norm_num [x, inst]) (by norm_num [x, inst]) (by norm_num [x, inst])
        eb_decomp := hFin3
          (by norm_num [x, inst]) (by norm_num [x, inst]) (by norm_num [x, inst])
        deltaEbPos_nonneg := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        deltaEbNeg_nonneg := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        eb_nonneg := hFin3 (by norm_num [x]) (by norm_num [x]) (by norm_num [x]) }
  refine ⟨inst, x, hFeas, hrPos, by norm_num [x], by norm_num [x], by norm_num [x],
    by norm_num [x], by norm_num [x], by norm_num [x], by norm_num [x], ?_⟩
  have hObjX : baseObjective inst x = 0 := by
    rw [baseObjective_apply, Fin.sum_univ_three]
    norm_num [x]
  have hObjZ : 0 < baseObjective inst (zeroBaseDecision inst) := by
    rw [baseObjective_apply, Fin.sum_univ_three]
    dsimp [zeroBaseDecision, inst]
    norm_num
  linarith

end StructuralTheorems

end Papers.arxiv_2408_07288
