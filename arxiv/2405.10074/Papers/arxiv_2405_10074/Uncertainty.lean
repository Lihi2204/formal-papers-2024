module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Schmidt, Anita Schöbel, "Planning and
   Optimizing Transit Lines", arXiv:2405.10074, https://arxiv.org/abs/2405.10074v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2405_10074.CostAndFrequencies
public import Papers.arxiv_2405_10074.Defs
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Transit Line Planning Under Uncertainty (`arXiv:2405.10074`, Section 4)

This module formalizes Section 4 of Schmidt and Schöbel,
*Planning and Optimizing Transit Lines* (`arXiv:2405.10074`):

- **Optimality concepts under uncertainty (Section 4)**:
  - One-stage (strictly) robust objective `strictRobustObj` (`sup_{ξ ∈ U} f x ξ`),
  - Two-stage (adjustable / recovery) robust objective `twoStageRobustObj`
    (`sup_{ξ ∈ U} inf_{y ∈ Y x ξ} f x y ξ`),
  - Minimax relaxation theorem `twoStageRobustObj_le_strictRobustObj`,
  - One-stage stochastic expected objective `stochasticExpectedObj` and upper bound
    `stochasticExpectedObj_le_strictRobustObj`.
- **Box and budgeted (`Γ`) uncertainty sets (Section 4 & Section 4.1)**:
  - Box uncertainty set `boxUncertaintySet` (`\cU_{\textup{box}}`) and Bertsimas--Sim budgeted
    uncertainty set `budgetUncertaintySet` (`\cU_\Gamma`),
  - Membership characterizations, inclusion, corner membership, redundant-budget and empty-budget
    regimes, convexity, compactness, bridge theorems to `Optimization.budgetedUncertaintySet`, and
    concrete two-link driving-time example (`l = ![8, 15]`, `u = ![10, 20]`, `Γ = 25`).
- **Demand uncertainty & equilibrium paradox (Section 4.1)**:
  - Real-valued link traffic load `realTrafficLoad` and box worst-case attainment at `u`
    (`realTrafficLoad_le_upper_of_mem_box`, `sSup_realTrafficLoad_box`),
  - Wardrop user-equilibrium routing (`IsUserEquilibrium`, `totalEquilibriumTravelTime`) and a
    4-station, 5-link Braess-type equilibrium demand paradox witness
    (`braess_equilibrium_demand_paradox`, `braess_upper_not_worstCase`).
- **Link failure & two-stage zero-sum game (Section 4.2)**:
  - Disrupted demand `disruptedDemand` and one-stage link-failure worst-case theorem
    `worstCase_disruptedDemand_eq_max_load`,
  - Two-player zero-sum link-failure game saddle-point predicate `IsSaddlePoint`, weak minimax
    duality `weak_minimax_duality`, `saddlePoint_isMinimaxOptimal`, and a two-stage transit
    line-planning saddle-point witness (`linkFailureGame_saddlePoint_witness`).
- **Driving-time uncertainty, buffers, reliability, and dispersion (Section 4.3)**:
  - Schedule buffer protection (`bufferedTravelTime`, `bufferedTravelTime_feasible_of_delay_le`),
  - Probabilistic travel-time reliability (`delayExceedanceProb`, `IsTravelTimeReliable`,
    `delayExceedanceProb_add_onTimeProb`, `delayExceedanceProb_le_expected_div`),
  - Network load dispersion bound (`dispersion_average_le_max_load`).

## Main declarations

- `Papers.arxiv_2405_10074.strictRobustObj`,
  `Papers.arxiv_2405_10074.twoStageRobustObj`,
  `Papers.arxiv_2405_10074.twoStageRobustObj_le_strictRobustObj`,
  `Papers.arxiv_2405_10074.stochasticExpectedObj`,
  `Papers.arxiv_2405_10074.stochasticExpectedObj_le_strictRobustObj`
- `Papers.arxiv_2405_10074.boxUncertaintySet`,
  `Papers.arxiv_2405_10074.budgetUncertaintySet`,
  `Papers.arxiv_2405_10074.convex_boxUncertaintySet`,
  `Papers.arxiv_2405_10074.convex_budgetUncertaintySet`,
  `Papers.arxiv_2405_10074.isCompact_boxUncertaintySet`,
  `Papers.arxiv_2405_10074.isCompact_budgetUncertaintySet`,
  `Papers.arxiv_2405_10074.budgetUncertaintySet_eq_horizon_budgetedUncertaintySet`,
  `Papers.arxiv_2405_10074.horizon_budgetedUncertaintySet_subset_budgetUncertaintySet`,
  `Papers.arxiv_2405_10074.drivingTime_uncertainty_witnesses`
- `Papers.arxiv_2405_10074.realTrafficLoad`,
  `Papers.arxiv_2405_10074.realTrafficLoad_le_upper_of_mem_box`,
  `Papers.arxiv_2405_10074.sSup_realTrafficLoad_box`,
  `Papers.arxiv_2405_10074.IsUserEquilibrium`,
  `Papers.arxiv_2405_10074.totalEquilibriumTravelTime`,
  `Papers.arxiv_2405_10074.braess_equilibrium_demand_paradox`,
  `Papers.arxiv_2405_10074.braess_upper_not_worstCase`
- `Papers.arxiv_2405_10074.disruptedDemand`,
  `Papers.arxiv_2405_10074.worstCase_disruptedDemand_eq_max_load`,
  `Papers.arxiv_2405_10074.IsSaddlePoint`,
  `Papers.arxiv_2405_10074.weak_minimax_duality`,
  `Papers.arxiv_2405_10074.saddlePoint_isMinimaxOptimal`,
  `Papers.arxiv_2405_10074.linkFailureGame_saddlePoint_witness`
- `Papers.arxiv_2405_10074.bufferedTravelTime`,
  `Papers.arxiv_2405_10074.delayExceedanceProb`,
  `Papers.arxiv_2405_10074.IsTravelTimeReliable`,
  `Papers.arxiv_2405_10074.delayExceedanceProb_le_expected_div`,
  `Papers.arxiv_2405_10074.dispersion_average_le_max_load`

## Source correspondence

- `transit.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset PaperLib

universe u v w

/-! ### Optimality concepts under uncertainty -/

section OptimalityConcepts

/-- Strictly robust (one-stage minimax) objective `sup_{ξ ∈ U} f x ξ` hedging against the
worst-case scenario in `U`. -/
noncomputable def strictRobustObj {Ω X : Type*} (U : Set Ω) (f : X → Ω → ℝ) (x : X) : ℝ :=
  sSup ((f x) '' U)

theorem strictRobustObj_def {Ω X : Type*} (U : Set Ω) (f : X → Ω → ℝ) (x : X) :
    strictRobustObj U f x = sSup ((f x) '' U) :=
  rfl

/-- Two-stage (adjustable / recovery) robust objective `sup_{ξ ∈ U} inf_{y ∈ Y x ξ} f x y ξ`
for first-stage decision `x` and scenario-dependent second-stage recourse set `Y x ξ`. -/
noncomputable def twoStageRobustObj {Ω X Z : Type*}
    (U : Set Ω) (Y : X → Ω → Set Z) (f : X → Z → Ω → ℝ) (x : X) : ℝ :=
  sSup ((fun ξ ↦ sInf ((fun y ↦ f x y ξ) '' Y x ξ)) '' U)

theorem twoStageRobustObj_def {Ω X Z : Type*}
    (U : Set Ω) (Y : X → Ω → Set Z) (f : X → Z → Ω → ℝ) (x : X) :
    twoStageRobustObj U Y f x = sSup ((fun ξ ↦ sInf ((fun y ↦ f x y ξ) '' Y x ξ)) '' U) :=
  rfl

/-- **Minimax relaxation theorem**: any recourse action `y₀` that remains feasible in `Y x ξ` for
every scenario `ξ ∈ U` provides a one-stage strictly robust upper bound on `twoStageRobustObj`. -/
theorem twoStageRobustObj_le_strictRobustObj {Ω X Z : Type*}
    {U : Set Ω} {Y : X → Ω → Set Z} {f : X → Z → Ω → ℝ} {x : X} {y₀ : Z}
    (hU : U.Nonempty)
    (hbddAbove : BddAbove ((fun ξ ↦ f x y₀ ξ) '' U))
    (hy₀ : ∀ ξ ∈ U, y₀ ∈ Y x ξ)
    (hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f x y ξ) '' Y x ξ)) :
    twoStageRobustObj U Y f x ≤ strictRobustObj U (fun x' ξ ↦ f x' y₀ ξ) x := by
  rw [twoStageRobustObj_def, strictRobustObj_def]
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have h1 : sInf ((fun y ↦ f x y ξ) '' Y x ξ) ≤ f x y₀ ξ :=
    csInf_le (hbddBelow ξ hξ) ⟨y₀, hy₀ ξ hξ, rfl⟩
  have h2 : f x y₀ ξ ≤ sSup ((fun ξ' ↦ f x y₀ ξ') '' U) :=
    le_csSup hbddAbove ⟨ξ, hξ, rfl⟩
  exact le_trans h1 h2

/-- One-stage stochastic expected objective `∑ ξ, prob ξ * f x ξ` under a probability distribution
`prob` on a finite scenario space `Ω`. -/
def stochasticExpectedObj {Ω X : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (f : X → Ω → ℝ) (x : X) : ℝ :=
  ∑ ξ, prob ξ * f x ξ

theorem stochasticExpectedObj_def {Ω X : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (f : X → Ω → ℝ) (x : X) :
    stochasticExpectedObj prob f x = ∑ ξ, prob ξ * f x ξ :=
  rfl

/-- Expected objective under any discrete probability distribution `prob` is bounded above by the
strictly robust worst-case objective over `Set.univ`. -/
theorem stochasticExpectedObj_le_strictRobustObj {Ω X : Type*} [Fintype Ω]
    {prob : Ω → ℝ} (f : X → Ω → ℝ) (x : X)
    (hprob : ∀ ξ, 0 ≤ prob ξ) (hsum : ∑ ξ, prob ξ = 1) :
    stochasticExpectedObj prob f x ≤ strictRobustObj Set.univ f x := by
  rw [stochasticExpectedObj_def, strictRobustObj_def]
  have hbdd : BddAbove ((f x) '' Set.univ) := by
    simpa only [Set.image_univ] using (Set.finite_range (f x)).bddAbove
  calc
    (∑ ξ : Ω, prob ξ * f x ξ)
        ≤ ∑ ξ : Ω, prob ξ * sSup ((f x) '' Set.univ) := by
          refine Finset.sum_le_sum fun ξ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨ξ, Set.mem_univ ξ, rfl⟩) (hprob ξ)
    _ = (∑ ξ : Ω, prob ξ) * sSup ((f x) '' Set.univ) := (Finset.sum_mul Finset.univ prob _).symm
    _ = 1 * sSup ((f x) '' Set.univ) := by rw [hsum]
    _ = sSup ((f x) '' Set.univ) := one_mul _

end OptimalityConcepts

/-! ### Box and budgeted (`Γ`) uncertainty sets -/

section UncertaintySets

/-- Box-wise uncertainty set `\cU_{\textup{box}} := {d | ∀ i, l i ≤ d i ∧ d i ≤ u i}` with
independent coordinate intervals `[l i, u i]`. -/
def boxUncertaintySet {ι : Type*} (l u : ι → ℝ) : Set (ι → ℝ) :=
  {d | ∀ i, l i ≤ d i ∧ d i ≤ u i}

theorem boxUncertaintySet_def {ι : Type*} (l u : ι → ℝ) :
    boxUncertaintySet l u = {d | ∀ i, l i ≤ d i ∧ d i ≤ u i} :=
  rfl

@[simp, grind =]
theorem mem_boxUncertaintySet_iff {ι : Type*} {l u d : ι → ℝ} :
    d ∈ boxUncertaintySet l u ↔ ∀ i, l i ≤ d i ∧ d i ≤ u i :=
  Iff.rfl

/-- Bertsimas--Sim budgeted (`Γ`) uncertainty set
`\cU_\Gamma := {d ∈ boxUncertaintySet l u | ∑ i, d i ≤ Γ}` bounding total parameter sum by `Γ`. -/
def budgetUncertaintySet {ι : Type*} [Fintype ι] (l u : ι → ℝ) (Γ : ℝ) : Set (ι → ℝ) :=
  {d ∈ boxUncertaintySet l u | ∑ i, d i ≤ Γ}

theorem budgetUncertaintySet_def {ι : Type*} [Fintype ι] (l u : ι → ℝ) (Γ : ℝ) :
    budgetUncertaintySet l u Γ = {d ∈ boxUncertaintySet l u | ∑ i, d i ≤ Γ} :=
  rfl

@[simp, grind =]
theorem mem_budgetUncertaintySet_iff {ι : Type*} [Fintype ι]
    {l u : ι → ℝ} {Γ : ℝ} {d : ι → ℝ} :
    d ∈ budgetUncertaintySet l u Γ ↔ (∀ i, l i ≤ d i ∧ d i ≤ u i) ∧ ∑ i, d i ≤ Γ :=
  Iff.rfl

/-- Every budgeted uncertainty set is contained in its underlying box uncertainty set. -/
theorem budgetUncertaintySet_subset_boxUncertaintySet {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (Γ : ℝ) :
    budgetUncertaintySet l u Γ ⊆ boxUncertaintySet l u :=
  fun _ hd ↦ hd.1

/-- When `∀ i, l i ≤ u i`, the upper corner `u` belongs to `boxUncertaintySet l u`. -/
theorem upper_mem_boxUncertaintySet {ι : Type*} {l u : ι → ℝ} (h : ∀ i, l i ≤ u i) :
    u ∈ boxUncertaintySet l u :=
  fun i ↦ ⟨h i, le_rfl⟩

/-- When `∀ i, l i ≤ u i`, the lower corner `l` belongs to `boxUncertaintySet l u`. -/
theorem lower_mem_boxUncertaintySet {ι : Type*} {l u : ι → ℝ} (h : ∀ i, l i ≤ u i) :
    l ∈ boxUncertaintySet l u :=
  fun i ↦ ⟨le_rfl, h i⟩

/-- When `∑ i, u i ≤ Γ`, the budget constraint is redundant and `budgetUncertaintySet l u Γ`
coincides with `boxUncertaintySet l u`. -/
theorem budgetUncertaintySet_eq_boxUncertaintySet_of_sum_le {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) {Γ : ℝ} (hΓ : ∑ i, u i ≤ Γ) :
    budgetUncertaintySet l u Γ = boxUncertaintySet l u := by
  ext d
  simp only [mem_budgetUncertaintySet_iff, mem_boxUncertaintySet_iff, and_iff_left_iff_imp]
  intro hbox
  exact (Finset.sum_le_sum fun i _ ↦ (hbox i).2).trans hΓ

/-- When `Γ < ∑ i, l i`, the budget constraint is infeasible and `budgetUncertaintySet l u Γ` is
empty. -/
theorem budgetUncertaintySet_eq_empty_of_lt_sum {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) {Γ : ℝ} (hΓ : Γ < ∑ i, l i) :
    budgetUncertaintySet l u Γ = ∅ := by
  ext d
  simp only [mem_budgetUncertaintySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hbox hsum
  have hle : ∑ i, l i ≤ ∑ i, d i := Finset.sum_le_sum fun i _ ↦ (hbox i).1
  linarith

/-- The box uncertainty set `boxUncertaintySet l u` is convex. -/
theorem convex_boxUncertaintySet {ι : Type*} (l u : ι → ℝ) :
    Convex ℝ (boxUncertaintySet l u) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl : a * l i + b * l i = l i := by rw [← add_mul, hab, one_mul]
  have hu : a * u i + b * u i = u i := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- The budgeted uncertainty set `budgetUncertaintySet l u Γ` is convex. -/
theorem convex_budgetUncertaintySet {ι : Type*} [Fintype ι] (l u : ι → ℝ) (Γ : ℝ) :
    Convex ℝ (budgetUncertaintySet l u Γ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_boxUncertaintySet l u hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : a * ∑ i, x i ≤ a * Γ := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 : b * ∑ i, y i ≤ b * Γ := mul_le_mul_of_nonneg_left hy.2 hb
  have hΓ : a * Γ + b * Γ = Γ := by rw [← add_mul, hab, one_mul]
  linarith

/-- For any index type `ι`, `boxUncertaintySet l u` is compact in the product topology. -/
theorem isCompact_boxUncertaintySet {ι : Type*} (l u : ι → ℝ) :
    IsCompact (boxUncertaintySet l u) := by
  have hEq : boxUncertaintySet l u = Set.univ.pi fun i ↦ Set.Icc (l i) (u i) := by
    ext d
    simp only [mem_boxUncertaintySet_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For a finite index type `ι`, `budgetUncertaintySet l u Γ` is compact. -/
theorem isCompact_budgetUncertaintySet {ι : Type*} [Fintype ι] (l u : ι → ℝ) (Γ : ℝ) :
    IsCompact (budgetUncertaintySet l u Γ) := by
  have hEq :
      budgetUncertaintySet l u Γ = boxUncertaintySet l u ∩ {d : ι → ℝ | ∑ i, d i ≤ Γ} := by
    ext d
    simp only [mem_budgetUncertaintySet_iff, mem_boxUncertaintySet_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
  rw [hEq]
  refine (isCompact_boxUncertaintySet l u).inter_right ?_
  exact isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
    continuous_const

/-- **Bridge to `Optimization.budgetedUncertaintySet` (unit-box regime)**: when every coordinate
interval `[l i, u i]` has unit width `u i - l i = 1`, `budgetUncertaintySet l u Γ` equals
`Optimization.budgetedUncertaintySet l (fun _ ↦ 1) (Γ - ∑ i, l i)`. -/
theorem budgetUncertaintySet_eq_horizon_budgetedUncertaintySet {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (Γ : ℝ) (hunit : ∀ i, u i - l i = 1) :
    budgetUncertaintySet l u Γ =
      Optimization.budgetedUncertaintySet l (fun _ ↦ 1) (Γ - ∑ i, l i) := by
  ext c
  rw [mem_budgetUncertaintySet_iff, Optimization.mem_budgetedUncertaintySet_iff]
  constructor
  · rintro ⟨hbox, hsum⟩
    refine ⟨fun i ↦ c i - l i, ⟨fun i ↦ ?_, ?_⟩, fun i ↦ by ring⟩
    · refine ⟨sub_nonneg.mpr (hbox i).1, ?_⟩
      have hui : u i = l i + 1 := eq_add_of_sub_eq' (hunit i)
      linarith [(hbox i).2]
    · simp only [Finset.sum_sub_distrib]
      linarith
  · rintro ⟨δ, hδ, hc⟩
    rw [Optimization.mem_budgetPolytope_iff] at hδ
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hci : c i = l i + δ i := by simpa using hc i
      have hui : u i = l i + 1 := eq_add_of_sub_eq' (hunit i)
      exact ⟨by linarith [(hδ.1 i).1], by linarith [(hδ.1 i).2]⟩
    · have hsumc : ∑ i, c i = (∑ i, l i) + ∑ i, δ i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa using hc i
      linarith [hδ.2]

/-- **Bridge to `Optimization.budgetedUncertaintySet` (general box regime)**: for any `l ≤ u` and
cardinality budget `γ`, `Optimization.budgetedUncertaintySet l (fun i ↦ u i - l i) γ` embeds into
`budgetUncertaintySet l u (∑ i, l i + γ * ∑ i, (u i - l i))`. -/
theorem horizon_budgetedUncertaintySet_subset_budgetUncertaintySet {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (γ : ℝ) (hlu : ∀ i, l i ≤ u i) :
    Optimization.budgetedUncertaintySet l (fun i ↦ u i - l i) γ ⊆
      budgetUncertaintySet l u (∑ i, l i + γ * ∑ i, (u i - l i)) := by
  intro c hc
  rw [Optimization.mem_budgetedUncertaintySet_iff] at hc
  rcases hc with ⟨δ, hδ, hc⟩
  rw [Optimization.mem_budgetPolytope_iff] at hδ
  rw [mem_budgetUncertaintySet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hdiff : 0 ≤ u i - l i := sub_nonneg.mpr (hlu i)
    rw [hc i]
    refine ⟨by nlinarith [(hδ.1 i).1], ?_⟩
    have hmul : (u i - l i) * δ i ≤ u i - l i := mul_le_of_le_one_right hdiff (hδ.1 i).2
    linarith
  · have hsumc : ∑ i, c i = (∑ i, l i) + ∑ i, (u i - l i) * δ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hc i
    have hdev : ∑ i, (u i - l i) * δ i ≤ γ * ∑ i, (u i - l i) := by
      calc
        (∑ i, (u i - l i) * δ i)
            ≤ ∑ i, (u i - l i) * (∑ j, δ j) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ (hδ.1 j).1) (Finset.mem_univ i))
                (sub_nonneg.mpr (hlu i))
        _ = (∑ i, (u i - l i)) * (∑ j, δ j) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i, (u i - l i)) * γ := by
              refine mul_le_mul_of_nonneg_left hδ.2 ?_
              exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hlu i)
        _ = γ * ∑ i, (u i - l i) := mul_comm _ _
    linarith

/-- Lower driving-time vector `(8, 15)` on two links `a₁, a₂`. -/
def drivingTimeLower : Fin 2 → ℝ := ![8, 15]

/-- Upper driving-time vector `(10, 20)` on two links `a₁, a₂`. -/
def drivingTimeUpper : Fin 2 → ℝ := ![10, 20]

/-- Concrete two-link driving-time example (`l = ![8, 15]`, `u = ![10, 20]`, `Γ = 25`): `(9, 16)`
lies in `budgetUncertaintySet l u 25`, while `(10, 20)` lies in `boxUncertaintySet l u` but exceeds
the budget `Γ = 25`. -/
theorem drivingTime_uncertainty_witnesses :
    (![(9 : ℝ), 16] ∈ budgetUncertaintySet drivingTimeLower drivingTimeUpper 25) ∧
      (![(10 : ℝ), 20] ∈ boxUncertaintySet drivingTimeLower drivingTimeUpper) ∧
      (![(10 : ℝ), 20] ∉ budgetUncertaintySet drivingTimeLower drivingTimeUpper 25) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_budgetUncertaintySet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [drivingTimeLower, drivingTimeUpper] <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
  · rw [mem_boxUncertaintySet_iff]
    intro i
    fin_cases i <;> simp [drivingTimeLower, drivingTimeUpper] <;> norm_num
  · rw [mem_budgetUncertaintySet_iff]
    rintro ⟨_, hsum⟩
    rw [Fin.sum_univ_two] at hsum
    norm_num at hsum

end UncertaintySets

/-! ### Demand uncertainty & equilibrium paradox -/

section DemandUncertainty

variable {V : Type u} {Arc : V → V → Type v}

/-- Real-valued link traffic load `d_a := ∑_{(s, t)} [a ∈ P_{s, t}] OD_{s, t}` induced by routing
each OD pair `(s, t)` along walk `route s t`. -/
def realTrafficLoad [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) : ℝ :=
  ∑ p : V × V, if a ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0

theorem realTrafficLoad_def [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    realTrafficLoad od route a =
      ∑ p : V × V, if a ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0 :=
  rfl

/-- Agreement between natural-number `trafficLoad` and real-valued `realTrafficLoad`. -/
theorem nat_cast_trafficLoad_eq_realTrafficLoad
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℕ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    (trafficLoad od route a : ℝ) =
      realTrafficLoad ⟨fun s t ↦ (od.demand s t : ℝ)⟩ route a := by
  rw [trafficLoad_eq_sum_univ, realTrafficLoad_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- **Box worst-case traffic load bound**: under static routing `route`, if an OD matrix lies in
`boxUncertaintySet l u` on `V × V`, its traffic load on every link `a` is bounded above by the load
at the upper-bound OD matrix `u`. -/
theorem realTrafficLoad_le_upper_of_mem_box
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    {l u : (V × V) → ℝ} {od : ODMatrix V ℝ}
    (hod : Function.uncurry od.demand ∈ boxUncertaintySet l u)
    (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    realTrafficLoad od route a ≤ realTrafficLoad ⟨Function.curry u⟩ route a := by
  rw [realTrafficLoad_def, realTrafficLoad_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs
  · exact (hod p).2
  · exact le_rfl

/-- **Box worst-case traffic load attainment**: when `∀ p, l p ≤ u p`, the upper-bound scenario `u`
belongs to `boxUncertaintySet l u` and attains the maximum traffic load over `boxUncertaintySet l u`
on every link `a`. -/
theorem isGreatest_realTrafficLoad_box
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    {l u : (V × V) → ℝ} (hlu : ∀ p : V × V, l p ≤ u p)
    (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    IsGreatest
      ((fun d : (V × V) → ℝ ↦ realTrafficLoad ⟨Function.curry d⟩ route a) ''
        boxUncertaintySet l u)
      (realTrafficLoad ⟨Function.curry u⟩ route a) := by
  refine ⟨⟨u, upper_mem_boxUncertaintySet hlu, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact realTrafficLoad_le_upper_of_mem_box hd route a

/-- Under static routing `route` and `l ≤ u`, the supremum of link traffic load over
`boxUncertaintySet l u` equals the traffic load at the upper-bound OD matrix `u`. -/
theorem sSup_realTrafficLoad_box
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    {l u : (V × V) → ℝ} (hlu : ∀ p : V × V, l p ≤ u p)
    (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    sSup
      ((fun d : (V × V) → ℝ ↦ realTrafficLoad ⟨Function.curry d⟩ route a) ''
        boxUncertaintySet l u) =
      realTrafficLoad ⟨Function.curry u⟩ route a :=
  (isGreatest_realTrafficLoad_box hlu route a).csSup_eq

/-- OD-matrix form of `realTrafficLoad_le_upper_of_mem_box` for lower/upper bound matrices
`l u : V → V → ℝ`. -/
theorem realTrafficLoad_le_upper_of_mem_box_od
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    {l u : V → V → ℝ} {od : ODMatrix V ℝ}
    (hod : Function.uncurry od.demand ∈
      boxUncertaintySet (Function.uncurry l) (Function.uncurry u))
    (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    realTrafficLoad od route a ≤ realTrafficLoad ⟨u⟩ route a :=
  realTrafficLoad_le_upper_of_mem_box hod route a

/-- OD-matrix form of `sSup_realTrafficLoad_box`: when `∀ s t, l s t ≤ u s t`, `u` belongs to
`boxUncertaintySet` and attains the worst-case link traffic load `realTrafficLoad ⟨u⟩ route a`. -/
theorem sSup_realTrafficLoad_box_od
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    {l u : V → V → ℝ} (hlu : ∀ s t, l s t ≤ u s t)
    (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    Function.uncurry u ∈ boxUncertaintySet (Function.uncurry l) (Function.uncurry u) ∧
      sSup
        ((fun d : (V × V) → ℝ ↦ realTrafficLoad ⟨Function.curry d⟩ route a) ''
          boxUncertaintySet (Function.uncurry l) (Function.uncurry u)) =
        realTrafficLoad ⟨u⟩ route a :=
  ⟨upper_mem_boxUncertaintySet fun p ↦ hlu p.1 p.2,
    sSup_realTrafficLoad_box (fun p ↦ hlu p.1 p.2) route a⟩

end DemandUncertainty

/-! #### Wardrop user-equilibrium routing and demand paradox witness -/

section EquilibriumParadox

variable {V : Type u} {Arc : V → V → Type v}

/-- Flow feasibility of a multi-route passenger assignment `flow` for OD demand matrix `od`:
all route flows are nonnegative and sum to `od.demand s t` for each OD pair `(s, t)`. -/
def IsFeasibleRouteFlow {ι : V → V → Type*} [∀ s t, Fintype (ι s t)]
    (od : ODMatrix V ℝ) (flow : ∀ s t, ι s t → ℝ) : Prop :=
  (∀ s t r, 0 ≤ flow s t r) ∧ ∀ s t, ∑ r : ι s t, flow s t r = od.demand s t

/-- Total passenger load on link `a` induced by a multi-route assignment `flow`. -/
def routeFlowLinkLoad {ι : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)] [∀ s t, Fintype (ι s t)]
    (path : ∀ s t, ι s t → TauCeti.ArrowWalk Arc s t)
    (flow : ∀ s t, ι s t → ℝ) (a : PTNArc Arc) : ℝ :=
  ∑ p : V × V, ∑ r : ι p.1 p.2, if a ∈ (path p.1 p.2 r).arrows then flow p.1 p.2 r else 0

/-- Congested travel time along route `r` for OD pair `(s, t)` under flow-dependent link travel
times `linkTime`. -/
def routeTravelTime {ι : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)] [∀ s t, Fintype (ι s t)]
    (linkTime : PTNArc Arc → ℝ → ℝ)
    (path : ∀ s t, ι s t → TauCeti.ArrowWalk Arc s t)
    (flow : ∀ s t, ι s t → ℝ) (s t : V) (r : ι s t) : ℝ :=
  ((path s t r).arrows.map fun a ↦ linkTime a (routeFlowLinkLoad path flow a)).sum

/-- **Wardrop User Equilibrium (First Principle)**: `flow` is demand-feasible and every used route
(`0 < flow s t r₁`) achieves minimum travel time among all available routes `r₂` for `(s, t)`. -/
def IsUserEquilibrium {ι : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)] [∀ s t, Fintype (ι s t)]
    (linkTime : PTNArc Arc → ℝ → ℝ)
    (path : ∀ s t, ι s t → TauCeti.ArrowWalk Arc s t)
    (od : ODMatrix V ℝ) (flow : ∀ s t, ι s t → ℝ) : Prop :=
  IsFeasibleRouteFlow od flow ∧
    ∀ s t r₁ r₂, 0 < flow s t r₁ →
      routeTravelTime linkTime path flow s t r₁ ≤ routeTravelTime linkTime path flow s t r₂

/-- Total passenger travel time across all OD pairs and routes under assignment `flow`. -/
def totalFlowTravelTime {ι : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)] [∀ s t, Fintype (ι s t)]
    (linkTime : PTNArc Arc → ℝ → ℝ)
    (path : ∀ s t, ι s t → TauCeti.ArrowWalk Arc s t)
    (flow : ∀ s t, ι s t → ℝ) : ℝ :=
  ∑ p : V × V, ∑ r : ι p.1 p.2,
    flow p.1 p.2 r * routeTravelTime linkTime path flow p.1 p.2 r

/-- Worst-case total equilibrium travel time associated with OD demand matrix `od`. -/
noncomputable def totalEquilibriumTravelTime {ι : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)] [∀ s t, Fintype (ι s t)]
    (linkTime : PTNArc Arc → ℝ → ℝ)
    (path : ∀ s t, ι s t → TauCeti.ArrowWalk Arc s t)
    (od : ODMatrix V ℝ) : ℝ :=
  sSup ((fun flow ↦ totalFlowTravelTime linkTime path flow) ''
    {flow | IsUserEquilibrium linkTime path od flow})

/-- Directed link relation on a 4-station Braess network `Fin 4`. -/
inductive BraessArc : Fin 4 → Fin 4 → Type
  | e01 : BraessArc 0 1
  | e23 : BraessArc 2 3
  | e02 : BraessArc 0 2
  | e13 : BraessArc 1 3
  | e12 : BraessArc 1 2
  deriving DecidableEq

/-- Route index type enumerating all directed walks in `BraessArc` between `s` and `t`. -/
inductive BraessRoute : Fin 4 → Fin 4 → Type
  | nil (s : Fin 4) : BraessRoute s s
  | r01 : BraessRoute 0 1
  | r23 : BraessRoute 2 3
  | r12 : BraessRoute 1 2
  | r02_direct : BraessRoute 0 2
  | r02_via1 : BraessRoute 0 2
  | r13_direct : BraessRoute 1 3
  | r13_via2 : BraessRoute 1 3
  | r03_top : BraessRoute 0 3
  | r03_bot : BraessRoute 0 3
  | r03_zig : BraessRoute 0 3
  deriving DecidableEq

/-- Explicit finite set of directed routes in `BraessRoute s t` for each station pair `(s, t)`.
-/
def braessRouteFinset : ∀ s t : Fin 4, Finset (BraessRoute s t)
  | ⟨0, _⟩, ⟨0, _⟩ => {.nil 0}
  | ⟨1, _⟩, ⟨1, _⟩ => {.nil 1}
  | ⟨2, _⟩, ⟨2, _⟩ => {.nil 2}
  | ⟨3, _⟩, ⟨3, _⟩ => {.nil 3}
  | ⟨0, _⟩, ⟨1, _⟩ => {.r01}
  | ⟨2, _⟩, ⟨3, _⟩ => {.r23}
  | ⟨1, _⟩, ⟨2, _⟩ => {.r12}
  | ⟨0, _⟩, ⟨2, _⟩ => {.r02_direct, .r02_via1}
  | ⟨1, _⟩, ⟨3, _⟩ => {.r13_direct, .r13_via2}
  | ⟨0, _⟩, ⟨3, _⟩ => {.r03_top, .r03_bot, .r03_zig}
  | ⟨_ + 4, h⟩, _ => absurd h (by omega)
  | _, ⟨_ + 4, h⟩ => absurd h (by omega)
  | ⟨1, _⟩, ⟨0, _⟩ => ∅
  | ⟨2, _⟩, ⟨0, _⟩ => ∅
  | ⟨2, _⟩, ⟨1, _⟩ => ∅
  | ⟨3, _⟩, ⟨0, _⟩ => ∅
  | ⟨3, _⟩, ⟨1, _⟩ => ∅
  | ⟨3, _⟩, ⟨2, _⟩ => ∅

instance instFintypeBraessRoute (s t : Fin 4) : Fintype (BraessRoute s t) where
  elems := braessRouteFinset s t
  complete r := by
    cases r with
    | nil s =>
        rcases s with ⟨s, hs⟩
        interval_cases s <;> decide +revert
    | _ => decide

private lemma braess_univ_eq (s t : Fin 4) :
    (Finset.univ : Finset (BraessRoute s t)) = braessRouteFinset s t :=
  rfl

@[simp] private lemma braessRouteFinset_03 :
    braessRouteFinset 0 3 = {.r03_top, .r03_bot, .r03_zig} :=
  rfl

@[simp] private lemma braessRouteFinset_12 :
    braessRouteFinset 1 2 = {.r12} :=
  rfl

/-- Directed walk in `BraessArc` corresponding to each `BraessRoute s t`. -/
def braessWalk : ∀ s t : Fin 4, BraessRoute s t → TauCeti.ArrowWalk BraessArc s t
  | s, _, .nil _ => TauCeti.ArrowWalk.nil s
  | _, _, .r01 => (TauCeti.ArrowWalk.nil 0).cons .e01
  | _, _, .r23 => (TauCeti.ArrowWalk.nil 2).cons .e23
  | _, _, .r12 => (TauCeti.ArrowWalk.nil 1).cons .e12
  | _, _, .r02_direct => (TauCeti.ArrowWalk.nil 0).cons .e02
  | _, _, .r02_via1 => ((TauCeti.ArrowWalk.nil 0).cons .e01).cons .e12
  | _, _, .r13_direct => (TauCeti.ArrowWalk.nil 1).cons .e13
  | _, _, .r13_via2 => ((TauCeti.ArrowWalk.nil 1).cons .e12).cons .e23
  | _, _, .r03_top => ((TauCeti.ArrowWalk.nil 0).cons .e01).cons .e13
  | _, _, .r03_bot => ((TauCeti.ArrowWalk.nil 0).cons .e02).cons .e23
  | _, _, .r03_zig => (((TauCeti.ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23

@[simp] private lemma braessWalk_r03_top :
    braessWalk 0 3 .r03_top = ((TauCeti.ArrowWalk.nil 0).cons .e01).cons .e13 := rfl

@[simp] private lemma braessWalk_r03_bot :
    braessWalk 0 3 .r03_bot = ((TauCeti.ArrowWalk.nil 0).cons .e02).cons .e23 := rfl

@[simp] private lemma braessWalk_r03_zig :
    braessWalk 0 3 .r03_zig =
      (((TauCeti.ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23 := rfl

@[simp] private lemma braessWalk_r12 :
    braessWalk 1 2 .r12 = (TauCeti.ArrowWalk.nil 1).cons .e12 := rfl

/-- Every directed walk in `BraessArc` is represented by `braessWalk`. -/
theorem braessWalk_surjective :
    ∀ s t : Fin 4, ∀ w : TauCeti.ArrowWalk BraessArc s t,
      ∃ r : BraessRoute s t, braessWalk s t r = w := by
  intro s t w
  induction w with
  | nil => exact ⟨.nil _, rfl⟩
  | @cons y z p e ih =>
      rcases ih with ⟨r, rfl⟩
      cases r <;> cases e
      · exact ⟨.r01, rfl⟩
      · exact ⟨.r23, rfl⟩
      · exact ⟨.r02_direct, rfl⟩
      · exact ⟨.r13_direct, rfl⟩
      · exact ⟨.r12, rfl⟩
      · exact ⟨.r03_top, rfl⟩
      · exact ⟨.r02_via1, rfl⟩
      · exact ⟨.r13_via2, rfl⟩
      · exact ⟨.r03_bot, rfl⟩
      · exact ⟨.r03_zig, rfl⟩

/-- Strictly increasing affine link travel time functions on `BraessArc`:
`c_{01}(v) = 8v`, `c_{23}(v) = 8v`, `c_{02}(v) = 400 + 2v`, `c_{13}(v) = 400 + 2v`, and
`c_{12}(v) = 60 + 5v`. -/
def braessLinkTime : PTNArc BraessArc → ℝ → ℝ
  | ⟨0, 1, .e01⟩ => fun v ↦ 8 * v
  | ⟨2, 3, .e23⟩ => fun v ↦ 8 * v
  | ⟨0, 2, .e02⟩ => fun v ↦ 400 + 2 * v
  | ⟨1, 3, .e13⟩ => fun v ↦ 400 + 2 * v
  | ⟨1, 2, .e12⟩ => fun v ↦ 60 + 5 * v

/-- Low-demand OD matrix on the Braess network: `100` passengers from `0` to `3`, `0` elsewhere. -/
def braessODLow : ODMatrix (Fin 4) ℝ where
  demand
    | 0, 3 => 100
    | _, _ => 0

/-- High-demand OD matrix on the Braess network: `100` passengers from `0` to `3` and `4`
passengers from `1` to `2` (`braessODLow ≤ braessODHigh` entrywise). -/
def braessODHigh : ODMatrix (Fin 4) ℝ where
  demand
    | 0, 3 => 100
    | 1, 2 => 4
    | _, _ => 0

/-- Entrywise inequality `braessODLow ≤ braessODHigh` between the two Braess OD matrices. -/
theorem braessODLow_le_braessODHigh :
    ∀ s t : Fin 4, braessODLow.demand s t ≤ braessODHigh.demand s t := by
  intro s t
  fin_cases s <;> fin_cases t <;> simp [braessODLow, braessODHigh]

private noncomputable def braessParamFlow (d zStar : ℝ) : ∀ s t : Fin 4, BraessRoute s t → ℝ
  | _, _, .r03_top => (100 - zStar) / 2
  | _, _, .r03_bot => (100 - zStar) / 2
  | _, _, .r03_zig => zStar
  | _, _, .r12 => d
  | _, _, _ => 0

private lemma braess_sum_03 (f : BraessRoute 0 3 → ℝ) :
    ∑ r : BraessRoute 0 3, f r = f .r03_top + f .r03_bot + f .r03_zig := by
  rw [braess_univ_eq, braessRouteFinset_03, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma braess_sum_12 (f : BraessRoute 1 2 → ℝ) :
    ∑ r : BraessRoute 1 2, f r = f .r12 := by
  rw [braess_univ_eq, braessRouteFinset_12, Finset.sum_singleton]

private lemma braess_sum_pairs (g : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (hg : ∀ s t : Fin 4, (s, t) ≠ (0, 3) → (s, t) ≠ (1, 2) → ∀ r, g s t r = 0) :
    (∑ p : Fin 4 × Fin 4, ∑ r : BraessRoute p.1 p.2, g p.1 p.2 r) =
      g 0 3 .r03_top + g 0 3 .r03_bot + g 0 3 .r03_zig + g 1 2 .r12 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ s : Fin 4, (∑ t : Fin 4, ∑ r : BraessRoute s t, g s t r) =
      if s = 0 then ∑ r : BraessRoute 0 3, g 0 3 r
      else if s = 1 then ∑ r : BraessRoute 1 2, g 1 2 r
      else 0 := by
    intro s
    fin_cases s <;>
    · simp only [Fin.sum_univ_four]
      simp [hg]
  simp only [Fin.sum_univ_four, hrow]
  norm_num
  rw [braess_sum_03, braess_sum_12]

private lemma braess_zero_flow_of_feasible
    (d : ℝ) (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (hfeas : IsFeasibleRouteFlow
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩ flow) :
    (∀ s t : Fin 4, (s, t) ≠ (0, 3) → (s, t) ≠ (1, 2) → ∀ r, flow s t r = 0) := by
  intro s t h03 h12 r
  have hnonneg : ∀ r', 0 ≤ flow s t r' := hfeas.1 s t
  have hsum : ∑ r' : BraessRoute s t, flow s t r' = 0 := by
    rw [hfeas.2 s t]
    rcases s with ⟨s, hs⟩
    rcases t with ⟨t, ht⟩
    interval_cases s <;> interval_cases t <;> simp_all
  exact (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hnonneg r').mp hsum r (Finset.mem_univ r)

private lemma braess_linkLoads
    (d : ℝ) (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (hfeas : IsFeasibleRouteFlow
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩ flow) :
    let x₀ := flow 0 3 .r03_top
    let x₁ := flow 0 3 .r03_bot
    let x₂ := flow 0 3 .r03_zig
    routeFlowLinkLoad braessWalk flow ⟨0, 1, .e01⟩ = x₀ + x₂ ∧
      routeFlowLinkLoad braessWalk flow ⟨2, 3, .e23⟩ = x₁ + x₂ ∧
      routeFlowLinkLoad braessWalk flow ⟨0, 2, .e02⟩ = x₁ ∧
      routeFlowLinkLoad braessWalk flow ⟨1, 3, .e13⟩ = x₀ ∧
      routeFlowLinkLoad braessWalk flow ⟨1, 2, .e12⟩ = x₂ + d := by
  have hz := braess_zero_flow_of_feasible d flow hfeas
  have h12 : flow 1 2 .r12 = d := by
    have hsum := hfeas.2 1 2
    rw [braess_sum_12] at hsum
    simpa using hsum
  have hload : ∀ a : PTNArc BraessArc, routeFlowLinkLoad braessWalk flow a =
      (if a ∈ (braessWalk 0 3 .r03_top).arrows then flow 0 3 .r03_top else 0) +
      (if a ∈ (braessWalk 0 3 .r03_bot).arrows then flow 0 3 .r03_bot else 0) +
      (if a ∈ (braessWalk 0 3 .r03_zig).arrows then flow 0 3 .r03_zig else 0) +
      (if a ∈ (braessWalk 1 2 .r12).arrows then flow 1 2 .r12 else 0) := by
    intro a
    have hsum := braess_sum_pairs
      (fun s t r ↦ if a ∈ (braessWalk s t r).arrows then flow s t r else 0)
      (fun s t h03 h12' r ↦ by simp [hz s t h03 h12' r])
    rw [routeFlowLinkLoad, hsum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hload]
    simp [h12]

private lemma braess_routeTimes
    (d : ℝ) (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (hfeas : IsFeasibleRouteFlow
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩ flow) :
    let x₀ := flow 0 3 .r03_top
    let x₁ := flow 0 3 .r03_bot
    let x₂ := flow 0 3 .r03_zig
    routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_top = 400 + 10 * x₀ + 8 * x₂ ∧
      routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_bot = 400 + 10 * x₁ + 8 * x₂ ∧
      routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_zig =
        60 + 5 * d + 8 * x₀ + 8 * x₁ + 21 * x₂ ∧
      routeTravelTime braessLinkTime braessWalk flow 1 2 .r12 = 60 + 5 * (x₂ + d) := by
  obtain ⟨hl01, hl23, hl02, hl13, hl12⟩ := braess_linkLoads d flow hfeas
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [routeTravelTime, braessLinkTime, hl01, hl13]; ring
  · simp [routeTravelTime, braessLinkTime, hl02, hl23]; ring
  · simp [routeTravelTime, braessLinkTime, hl01, hl12, hl23]; ring
  · simp [routeTravelTime, braessLinkTime, hl12]

private lemma braess_totalTime_formula
    (d : ℝ) (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (hfeas : IsFeasibleRouteFlow
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩ flow) :
    totalFlowTravelTime braessLinkTime braessWalk flow =
      flow 0 3 .r03_top * routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_top +
        flow 0 3 .r03_bot * routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_bot +
        flow 0 3 .r03_zig * routeTravelTime braessLinkTime braessWalk flow 0 3 .r03_zig +
        d * routeTravelTime braessLinkTime braessWalk flow 1 2 .r12 := by
  have hz := braess_zero_flow_of_feasible d flow hfeas
  have h12 : flow 1 2 .r12 = d := by
    have hsum := hfeas.2 1 2
    rw [braess_sum_12] at hsum
    simpa using hsum
  have hsum := braess_sum_pairs
    (fun s t r ↦ flow s t r * routeTravelTime braessLinkTime braessWalk flow s t r)
    (fun s t h03 h12' r ↦ by simp [hz s t h03 h12' r])
  rw [totalFlowTravelTime, hsum, h12]

private lemma braess_equilibrium_totalTime_param
    (d zStar : ℝ) (hd : 0 ≤ d) (hz0 : 0 ≤ zStar) (hdz : 10 * zStar + 5 * d = 40)
    (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (heq : IsUserEquilibrium braessLinkTime braessWalk
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩ flow) :
    totalFlowTravelTime braessLinkTime braessWalk flow =
      100 * (900 + 3 * zStar) + d * (60 + 5 * (zStar + d)) := by
  rcases heq with ⟨hfeas, hward⟩
  obtain ⟨ht0, ht1, ht2, ht12⟩ := braess_routeTimes d flow hfeas
  have hsum03 : flow 0 3 .r03_top + flow 0 3 .r03_bot + flow 0 3 .r03_zig = 100 := by
    have hsum := hfeas.2 0 3
    rw [braess_sum_03] at hsum
    simpa using hsum
  have hx01 : flow 0 3 .r03_top = flow 0 3 .r03_bot := by
    by_contra hne
    rcases lt_trichotomy (flow 0 3 .r03_top) (flow 0 3 .r03_bot) with hlt | heq' | hgt
    · have hw := hward 0 3 .r03_bot .r03_top (lt_of_le_of_lt (hfeas.1 0 3 .r03_top) hlt)
      linarith
    · exact hne heq'
    · have hw := hward 0 3 .r03_top .r03_bot (lt_of_le_of_lt (hfeas.1 0 3 .r03_bot) hgt)
      linarith
  have hz_ge : zStar ≤ flow 0 3 .r03_zig := by
    by_contra hlt
    push Not at hlt
    have hxpos : 0 < flow 0 3 .r03_top := by linarith
    have hw := hward 0 3 .r03_top .r03_zig hxpos
    linarith
  have hz_le : flow 0 3 .r03_zig ≤ zStar := by
    by_contra hgt
    push Not at hgt
    have hzpos : 0 < flow 0 3 .r03_zig := by linarith
    have hw := hward 0 3 .r03_zig .r03_top hzpos
    linarith
  have hz : flow 0 3 .r03_zig = zStar := le_antisymm hz_le hz_ge
  have hx0 : flow 0 3 .r03_top = (100 - zStar) / 2 := by linarith
  have hx1 : flow 0 3 .r03_bot = (100 - zStar) / 2 := by linarith
  rw [braess_totalTime_formula d flow hfeas, ht0, ht1, ht2, ht12, hx0, hx1, hz]
  linear_combination zStar * hdz

private lemma braess_equilibrium_exists_param
    (d zStar : ℝ) (hz0 : 0 < zStar) (hz100 : zStar < 100) (hd : 0 ≤ d)
    (hdz : 10 * zStar + 5 * d = 40) :
    IsUserEquilibrium braessLinkTime braessWalk
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩
      (braessParamFlow d zStar) := by
  have hfeas : IsFeasibleRouteFlow
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => d | _, _ => 0⟩
      (braessParamFlow d zStar) := by
    refine ⟨fun s t r ↦ ?_, fun s t ↦ ?_⟩
    · cases r <;> simp [braessParamFlow] <;> linarith
    · rw [braess_univ_eq]
      rcases s with ⟨s, hs⟩
      rcases t with ⟨t, ht⟩
      interval_cases s <;> interval_cases t <;> simp [braessRouteFinset, braessParamFlow]
      ring
  obtain ⟨ht0, ht1, ht2, _⟩ := braess_routeTimes d (braessParamFlow d zStar) hfeas
  refine ⟨hfeas, fun s t r₁ r₂ hpos ↦ ?_⟩
  cases r₁ <;> simp [braessParamFlow] at hpos
  · have hr₂ : r₂ ∈ braessRouteFinset 1 2 := by rw [← braess_univ_eq]; exact Finset.mem_univ r₂
    simp only [braessRouteFinset, Finset.mem_singleton] at hr₂
    rcases hr₂ with rfl
    exact le_rfl
  · have hr₂ : r₂ ∈ braessRouteFinset 0 3 := by rw [← braess_univ_eq]; exact Finset.mem_univ r₂
    simp only [braessRouteFinset, Finset.mem_insert, Finset.mem_singleton] at hr₂
    rcases hr₂ with rfl | rfl | rfl <;> simp [braessParamFlow] at ht0 ht1 ht2 <;> linarith
  · have hr₂ : r₂ ∈ braessRouteFinset 0 3 := by rw [← braess_univ_eq]; exact Finset.mem_univ r₂
    simp only [braessRouteFinset, Finset.mem_insert, Finset.mem_singleton] at hr₂
    rcases hr₂ with rfl | rfl | rfl <;> simp [braessParamFlow] at ht0 ht1 ht2 <;> linarith
  · have hr₂ : r₂ ∈ braessRouteFinset 0 3 := by rw [← braess_univ_eq]; exact Finset.mem_univ r₂
    simp only [braessRouteFinset, Finset.mem_insert, Finset.mem_singleton] at hr₂
    rcases hr₂ with rfl | rfl | rfl <;> simp [braessParamFlow] at ht0 ht1 ht2 <;> linarith

/-- Total equilibrium travel time under low demand `braessODLow` is uniquely `91200`. -/
theorem braessEquilibriumLow_totalTravelTime
    (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (heq : IsUserEquilibrium braessLinkTime braessWalk braessODLow flow) :
    totalFlowTravelTime braessLinkTime braessWalk flow = 91200 := by
  have heq' : IsUserEquilibrium braessLinkTime braessWalk
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => 0 | _, _ => 0⟩ flow := by
    convert heq using 2
    ext s t
    rcases s with ⟨s, hs⟩
    rcases t with ⟨t, ht⟩
    interval_cases s <;> interval_cases t <;> rfl
  rw [braess_equilibrium_totalTime_param 0 4 (by norm_num) (by norm_num) (by norm_num) flow heq']
  norm_num

/-- Total equilibrium travel time under high demand `braessODHigh` is uniquely `90960`. -/
theorem braessEquilibriumHigh_totalTravelTime
    (flow : ∀ s t : Fin 4, BraessRoute s t → ℝ)
    (heq : IsUserEquilibrium braessLinkTime braessWalk braessODHigh flow) :
    totalFlowTravelTime braessLinkTime braessWalk flow = 90960 := by
  have heq' : IsUserEquilibrium braessLinkTime braessWalk
      ⟨fun s t ↦ match s, t with | 0, 3 => 100 | 1, 2 => 4 | _, _ => 0⟩ flow := by
    convert heq using 2
    ext s t
    rcases s with ⟨s, hs⟩
    rcases t with ⟨t, ht⟩
    interval_cases s <;> interval_cases t <;> rfl
  rw [braess_equilibrium_totalTime_param 4 2 (by norm_num) (by norm_num) (by norm_num) flow heq']
  norm_num

/-- Existence of a Wardrop user equilibrium under `braessODLow`. -/
theorem braessEquilibriumLow_exists :
    ∃ flow, IsUserEquilibrium braessLinkTime braessWalk braessODLow flow := by
  refine ⟨braessParamFlow 0 4, ?_⟩
  convert braess_equilibrium_exists_param 0 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) using 2
  ext s t
  rcases s with ⟨s, hs⟩
  rcases t with ⟨t, ht⟩
  interval_cases s <;> interval_cases t <;> rfl

/-- Existence of a Wardrop user equilibrium under `braessODHigh`. -/
theorem braessEquilibriumHigh_exists :
    ∃ flow, IsUserEquilibrium braessLinkTime braessWalk braessODHigh flow := by
  refine ⟨braessParamFlow 4 2, ?_⟩
  convert braess_equilibrium_exists_param 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) using 2
  ext s t
  rcases s with ⟨s, hs⟩
  rcases t with ⟨t, ht⟩
  interval_cases s <;> interval_cases t <;> rfl

/-- **Equilibrium demand paradox (`arXiv:2405.10074`, Section 4.1)**: under Wardrop user-equilibrium
routing on the Braess network with strictly increasing affine link travel times, increasing OD
demand from `braessODLow` to `braessODHigh` (`braessODLow ≤ braessODHigh`) strictly decreases total
equilibrium travel time (`90960 < 91200`), proving maximum demand is not the worst-case scenario. -/
theorem braess_equilibrium_demand_paradox :
    totalEquilibriumTravelTime braessLinkTime braessWalk braessODHigh <
      totalEquilibriumTravelTime braessLinkTime braessWalk braessODLow := by
  obtain ⟨flowL, hflowL⟩ := braessEquilibriumLow_exists
  obtain ⟨flowH, hflowH⟩ := braessEquilibriumHigh_exists
  have hsetL :
      ((fun flow ↦ totalFlowTravelTime braessLinkTime braessWalk flow) ''
        {flow | IsUserEquilibrium braessLinkTime braessWalk braessODLow flow}) = {91200} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ braessEquilibriumLow_totalTravelTime f hf,
      fun hEq ↦ ⟨flowL, hflowL, hEq ▸ braessEquilibriumLow_totalTravelTime flowL hflowL⟩⟩
  have hsetH :
      ((fun flow ↦ totalFlowTravelTime braessLinkTime braessWalk flow) ''
        {flow | IsUserEquilibrium braessLinkTime braessWalk braessODHigh flow}) = {90960} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ braessEquilibriumHigh_totalTravelTime f hf,
      fun hEq ↦ ⟨flowH, hflowH, hEq ▸ braessEquilibriumHigh_totalTravelTime flowH hflowH⟩⟩
  rw [totalEquilibriumTravelTime, hsetH, csSup_singleton,
    totalEquilibriumTravelTime, hsetL, csSup_singleton]
  norm_num

/-- Under equilibrium routing, the upper-bound corner `braessODHigh` of the box uncertainty set
`[braessODLow, braessODHigh]` does not attain the worst-case equilibrium travel time. -/
theorem braess_upper_not_worstCase :
    ∃ od ∈ boxUncertaintySet (Function.uncurry braessODLow.demand)
        (Function.uncurry braessODHigh.demand),
      totalEquilibriumTravelTime braessLinkTime braessWalk braessODHigh <
        totalEquilibriumTravelTime braessLinkTime braessWalk ⟨Function.curry od⟩ := by
  refine ⟨Function.uncurry braessODLow.demand, ?_, ?_⟩
  · exact lower_mem_boxUncertaintySet fun p ↦ braessODLow_le_braessODHigh p.1 p.2
  · have hod : (⟨Function.curry (Function.uncurry braessODLow.demand)⟩ : ODMatrix (Fin 4) ℝ) =
        braessODLow := by
      ext s t
      rfl
    rw [hod]
    exact braess_equilibrium_demand_paradox

end EquilibriumParadox

/-! ### Link failure & two-stage zero-sum game -/

section LinkFailureAndGame

variable {V : Type u} {Arc : V → V → Type v}

/-- Passenger demand disrupted when link `failedArc` fails under static routing `route`. -/
def disruptedDemand [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t)
    (failedArc : PTNArc Arc) : ℝ :=
  ∑ p : V × V, if failedArc ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0

theorem disruptedDemand_def [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t)
    (failedArc : PTNArc Arc) :
    disruptedDemand od route failedArc =
      ∑ p : V × V, if failedArc ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0 :=
  rfl

/-- Under static routing `route`, failing link `a` disrupts `realTrafficLoad od route a` demand. -/
theorem disruptedDemand_eq_realTrafficLoad [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    disruptedDemand od route a = realTrafficLoad od route a :=
  rfl

/-- Undisturbed passenger demand whose route avoids `failedArc`. -/
def survivingDemand [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t)
    (failedArc : PTNArc Arc) : ℝ :=
  ∑ p : V × V, if failedArc ∉ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0

/-- Total passenger demand decomposes into disrupted demand plus undisturbed demand for any failed
link `a`. -/
theorem disruptedDemand_add_survivingDemand [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    disruptedDemand od route a + survivingDemand od route a = od.totalDemand := by
  rw [disruptedDemand_def, survivingDemand, ODMatrix.totalDemand_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> ring

/-- **One-stage link-failure worst-case theorem**: under static routing `route`, the worst-case
disrupted demand over a nonempty finite link set `A` is attained at a link `aMax ∈ A` of maximum
traffic load. -/
theorem worstCase_disruptedDemand_eq_max_load [Fintype V] [DecidableEq V]
    [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℝ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t)
    (A : Finset (PTNArc Arc)) (hA : A.Nonempty) :
    ∃ aMax ∈ A,
      (∀ a ∈ A, realTrafficLoad od route a ≤ realTrafficLoad od route aMax) ∧
      sSup ((disruptedDemand od route) '' (A : Set (PTNArc Arc))) =
        realTrafficLoad od route aMax := by
  obtain ⟨aMax, haMax, hmax⟩ := Finset.exists_max_image A (realTrafficLoad od route) hA
  refine ⟨aMax, haMax, hmax, ?_⟩
  have hgreatest :
      IsGreatest ((disruptedDemand od route) '' (A : Set (PTNArc Arc)))
        (realTrafficLoad od route aMax) := by
    refine ⟨⟨aMax, haMax, disruptedDemand_eq_realTrafficLoad od route aMax⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [disruptedDemand_eq_realTrafficLoad]
    exact hmax a ha
  exact hgreatest.csSup_eq

/-- Two-player zero-sum game saddle-point predicate: planner strategy `xStar ∈ X` and adversary
link choice `aStar ∈ A` satisfy `payoff xStar a ≤ payoff xStar aStar ≤ payoff x aStar` for all
`x ∈ X` and `a ∈ A`. -/
def IsSaddlePoint {XFeat AFeat : Type*} (X : Set XFeat) (A : Set AFeat)
    (payoff : XFeat → AFeat → ℝ) (xStar : XFeat) (aStar : AFeat) : Prop :=
  xStar ∈ X ∧ aStar ∈ A ∧
    ∀ x ∈ X, ∀ a ∈ A, payoff xStar a ≤ payoff xStar aStar ∧ payoff xStar aStar ≤ payoff x aStar

/-- **Weak minimax duality**: for any nonempty strategy set `X` and failing-link set `A` with
bounded payoff images, `sup_{a ∈ A} inf_{x ∈ X} payoff x a ≤ inf_{x ∈ X} sup_{a ∈ A} payoff x a`.
-/
theorem weak_minimax_duality {XFeat AFeat : Type*} {X : Set XFeat} {A : Set AFeat}
    {payoff : XFeat → AFeat → ℝ}
    (hX : X.Nonempty) (hA : A.Nonempty)
    (hbddAbove : ∀ x ∈ X, BddAbove ((fun a ↦ payoff x a) '' A))
    (hbddBelow : ∀ a ∈ A, BddBelow ((fun x ↦ payoff x a) '' X)) :
    sSup ((fun a ↦ sInf ((fun x ↦ payoff x a) '' X)) '' A) ≤
      sInf ((fun x ↦ sSup ((fun a ↦ payoff x a) '' A)) '' X) := by
  refine csSup_le (hA.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (csInf_le (hbddBelow a ha) ⟨x, hx, rfl⟩)
    (le_csSup (hbddAbove x hx) ⟨a, ha, rfl⟩)

/-- **Two-stage zero-sum link-failure game saddle-point theorem (`arXiv:2405.10074`, Section 4.2)**:
if `(x*, a*)` is a saddle point of `payoff` on `(X, A)`, then `x*` minimizes the worst-case loss
`fun x ↦ sSup ((fun a ↦ payoff x a) '' A)` over `X`, and weak minimax duality holds. -/
theorem saddlePoint_isMinimaxOptimal {XFeat AFeat : Type*} {X : Set XFeat} {A : Set AFeat}
    {payoff : XFeat → AFeat → ℝ} {xStar : XFeat} {aStar : AFeat}
    (hxStar : xStar ∈ X) (haStar : aStar ∈ A)
    (hsaddle : ∀ x ∈ X, ∀ a ∈ A,
      payoff xStar a ≤ payoff xStar aStar ∧ payoff xStar aStar ≤ payoff x aStar)
    (hbddAbove : ∀ x ∈ X, BddAbove ((fun a ↦ payoff x a) '' A))
    (hbddBelow : ∀ a ∈ A, BddBelow ((fun x ↦ payoff x a) '' X)) :
    (∀ x ∈ X, sSup ((fun a ↦ payoff xStar a) '' A) ≤ sSup ((fun a ↦ payoff x a) '' A)) ∧
      sSup ((fun a ↦ sInf ((fun x ↦ payoff x a) '' X)) '' A) ≤
        sInf ((fun x ↦ sSup ((fun a ↦ payoff x a) '' A)) '' X) := by
  have hsupStar : sSup ((fun a ↦ payoff xStar a) '' A) = payoff xStar aStar := by
    refine IsGreatest.csSup_eq ⟨⟨aStar, haStar, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hsaddle xStar hxStar a ha).1
  refine ⟨fun x hx ↦ ?_, weak_minimax_duality ⟨xStar, hxStar⟩ ⟨aStar, haStar⟩ hbddAbove hbddBelow⟩
  rw [hsupStar]
  exact le_trans (hsaddle x hx aStar haStar).2 (le_csSup (hbddAbove x hx) ⟨aStar, haStar, rfl⟩)

/-- Finite-set specialization of `saddlePoint_isMinimaxOptimal` for finite strategy and link-failure
sets, where boundedness of payoff images holds automatically. -/
theorem saddlePoint_isMinimaxOptimal_fintype {XFeat AFeat : Type*} [Finite XFeat] [Finite AFeat]
    {X : Set XFeat} {A : Set AFeat} {payoff : XFeat → AFeat → ℝ}
    {xStar : XFeat} {aStar : AFeat}
    (hxStar : xStar ∈ X) (haStar : aStar ∈ A)
    (hsaddle : ∀ x ∈ X, ∀ a ∈ A,
      payoff xStar a ≤ payoff xStar aStar ∧ payoff xStar aStar ≤ payoff x aStar) :
    (∀ x ∈ X, sSup ((fun a ↦ payoff xStar a) '' A) ≤ sSup ((fun a ↦ payoff x a) '' A)) ∧
      sSup ((fun a ↦ sInf ((fun x ↦ payoff x a) '' X)) '' A) ≤
        sInf ((fun x ↦ sSup ((fun a ↦ payoff x a) '' A)) '' X) :=
  saddlePoint_isMinimaxOptimal hxStar haStar hsaddle
    (fun _ _ ↦ (Set.toFinite _).bddAbove) (fun _ _ ↦ (Set.toFinite _).bddBelow)

/-- Directed links on a 3-station bypass PTN `Fin 3` with a two-hop upper path `0 → 1 → 2` and a
direct lower bypass `0 → 2`. -/
inductive BypassArc : Fin 3 → Fin 3 → Type
  | upper01 : BypassArc 0 1
  | upper12 : BypassArc 1 2
  | lower02 : BypassArc 0 2
  deriving DecidableEq

/-- Two-line pool on `BypassArc`: line `0` traverses `0 → 1 → 2` and line `1` traverses `0 → 2`. -/
def bypassPool : LinePool (Fin 3) BypassArc (Fin 2) where
  line
    | 0 =>
      { origin := 0
        destination := 2
        walk := (TauCeti.ArrowWalk.nil 0).cons .upper01 |>.cons .upper12 }
    | 1 =>
      { origin := 0
        destination := 2
        walk := (TauCeti.ArrowWalk.nil 0).cons .lower02 }

/-- Vulnerable PTN links targeted by the adversary: `0 ↦ ⟨0, 1, .upper01⟩` and
`1 ↦ ⟨0, 2, .lower02⟩`. -/
def bypassVulnerableArc : Fin 2 → PTNArc BypassArc
  | 0 => ⟨0, 1, .upper01⟩
  | 1 => ⟨0, 2, .lower02⟩

/-- Candidate line frequency vectors `Fin 3 → (Fin 2 → ℕ)` corresponding to operating only line `0`
(`plan 0`), both lines `0, 1` (`plan 1`), or only line `1` (`plan 2`). -/
def bypassPlanFreq : Fin 3 → Fin 2 → ℕ
  | 0 => ![1, 0]
  | 1 => ![1, 1]
  | 2 => ![0, 1]

/-- Second-stage available recourse choices (`some l` = ride active line `l` avoiding failed link
`a`, `none` = use alternative mode). -/
def bypassRecourse (x : Fin 3) (a : Fin 2) : Set (Option (Fin 2)) :=
  {y | match y with
    | none => True
    | some l => l ∈ activeLinePlan (bypassPlanFreq x) ∧
        ¬ (bypassPool.line l).ContainsArc (bypassVulnerableArc a)}

/-- Generalized first-stage setup plus second-stage travel/penalty loss for plan `x`, recourse `y`,
and failed link `a`. -/
def bypassLoss (x : Fin 3) (y : Option (Fin 2)) (_a : Fin 2) : ℝ :=
  let setup : Fin 3 → ℝ := ![0, 3, 4]
  let ride : Fin 2 → ℝ := ![4, 6]
  match y with
  | none => 20
  | some l => setup x + ride l

/-- Concrete two-stage zero-sum link-failure game witness on `bypassPool`: operating both primary
and backup lines (`x* = 1`) against adversary link failure `a* = 0` forms a saddle point whose
two-stage robust objective equals `9` and minimizes worst-case loss over all candidate plans. -/
theorem linkFailureGame_saddlePoint_witness :
    let payoff : Fin 3 → Fin 2 → ℝ :=
      fun x a ↦ sInf ((fun y ↦ bypassLoss x y a) '' bypassRecourse x a)
    IsSaddlePoint Set.univ Set.univ payoff 1 0 ∧
      twoStageRobustObj Set.univ bypassRecourse bypassLoss 1 = 9 ∧
      ∀ x : Fin 3,
        twoStageRobustObj Set.univ bypassRecourse bypassLoss 1 ≤
          twoStageRobustObj Set.univ bypassRecourse bypassLoss x := by
  intro payoff
  have hpay00 : payoff 0 0 = 20 := by
    refine IsLeast.csInf_eq ⟨⟨none, trivial, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · exact le_rfl
    · fin_cases l <;>
        simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def] at hy
  have hpay01 : payoff 0 1 = 4 := by
    refine IsLeast.csInf_eq ⟨⟨some 0, by simp [bypassRecourse, bypassPlanFreq, bypassPool,
        bypassVulnerableArc, TransitLine.containsArc_def], by simp [bypassLoss]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · simp [bypassLoss]; norm_num
    · fin_cases l <;>
        simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def, bypassLoss] at hy ⊢
  have hpay10 : payoff 1 0 = 9 := by
    refine IsLeast.csInf_eq ⟨⟨some 1, by simp [bypassRecourse, bypassPlanFreq, bypassPool,
        bypassVulnerableArc, TransitLine.containsArc_def], by simp [bypassLoss]; norm_num⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · simp [bypassLoss]; norm_num
    · rcases l with ⟨l, hl⟩
      interval_cases l
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def] at hy
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def, bypassLoss] at hy ⊢
        norm_num
  have hpay11 : payoff 1 1 = 7 := by
    refine IsLeast.csInf_eq ⟨⟨some 0, by simp [bypassRecourse, bypassPlanFreq, bypassPool,
        bypassVulnerableArc, TransitLine.containsArc_def], by simp [bypassLoss]; norm_num⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · simp [bypassLoss]; norm_num
    · rcases l with ⟨l, hl⟩
      interval_cases l
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def, bypassLoss] at hy ⊢
        norm_num
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def] at hy
  have hpay20 : payoff 2 0 = 10 := by
    refine IsLeast.csInf_eq ⟨⟨some 1, by simp [bypassRecourse, bypassPlanFreq, bypassPool,
        bypassVulnerableArc, TransitLine.containsArc_def], by simp [bypassLoss]; norm_num⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · simp [bypassLoss]; norm_num
    · rcases l with ⟨l, hl⟩
      interval_cases l
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def] at hy
      · simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def, bypassLoss] at hy ⊢
        norm_num
  have hpay21 : payoff 2 1 = 20 := by
    refine IsLeast.csInf_eq ⟨⟨none, trivial, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with _ | l
    · exact le_rfl
    · fin_cases l <;>
        simp [bypassRecourse, bypassPlanFreq, bypassPool, bypassVulnerableArc,
          TransitLine.containsArc_def] at hy
  have hsaddle : ∀ x : Fin 3, ∀ a : Fin 2,
      payoff 1 a ≤ payoff 1 0 ∧ payoff 1 0 ≤ payoff x 0 := by
    intro x a
    rcases x with ⟨x, hx⟩
    rcases a with ⟨a, ha⟩
    interval_cases x <;> interval_cases a
    · have hx0 : (⟨0, hx⟩ : Fin 3) = 0 := rfl
      have ha0 : (⟨0, ha⟩ : Fin 2) = 0 := rfl
      rw [hx0, ha0, hpay10, hpay00]
      constructor <;> norm_num
    · have hx0 : (⟨0, hx⟩ : Fin 3) = 0 := rfl
      have ha1 : (⟨1, ha⟩ : Fin 2) = 1 := rfl
      rw [hx0, ha1, hpay11, hpay10, hpay00]
      constructor <;> norm_num
    · exact ⟨le_rfl, le_rfl⟩
    · have hx1 : (⟨1, hx⟩ : Fin 3) = 1 := rfl
      have ha1 : (⟨1, ha⟩ : Fin 2) = 1 := rfl
      rw [hx1, ha1, hpay11, hpay10]
      constructor <;> norm_num
    · have hx2 : (⟨2, hx⟩ : Fin 3) = 2 := rfl
      have ha0 : (⟨0, ha⟩ : Fin 2) = 0 := rfl
      rw [hx2, ha0, hpay10, hpay20]
      constructor <;> norm_num
    · have hx2 : (⟨2, hx⟩ : Fin 3) = 2 := rfl
      have ha1 : (⟨1, ha⟩ : Fin 2) = 1 := rfl
      rw [hx2, ha1, hpay11, hpay10, hpay20]
      constructor <;> norm_num
  have hopt := saddlePoint_isMinimaxOptimal_fintype
    (Set.mem_univ (1 : Fin 3)) (Set.mem_univ (0 : Fin 2))
    (fun x _ a _ ↦ hsaddle x a)
  have hval : twoStageRobustObj Set.univ bypassRecourse bypassLoss 1 = 9 := by
    rw [twoStageRobustObj_def]
    refine IsGreatest.csSup_eq ⟨⟨0, Set.mem_univ 0, hpay10⟩, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    rcases a with ⟨a, ha⟩
    interval_cases a
    · exact le_of_eq hpay10
    · have ha1 : (⟨1, ha⟩ : Fin 2) = 1 := rfl
      rw [ha1]
      change payoff 1 1 ≤ 9
      rw [hpay11]
      norm_num
  refine ⟨⟨Set.mem_univ 1, Set.mem_univ 0, fun x _ a _ ↦ hsaddle x a⟩, hval, fun x ↦ ?_⟩
  simpa [twoStageRobustObj_def] using hopt.1 x (Set.mem_univ x)

end LinkFailureAndGame

/-! ### Driving-time uncertainty, buffers, reliability, and dispersion -/

section TravelTimeUncertainty

variable {V : Type u} {Arc : V → V → Type v}

/-- Buffered OD travel time `nominal s t + buffer s t` protecting against driving-time delays. -/
def bufferedTravelTime (nominal buffer : V → V → ℝ) (s t : V) : ℝ :=
  nominal s t + buffer s t

theorem bufferedTravelTime_def (nominal buffer : V → V → ℝ) (s t : V) :
    bufferedTravelTime nominal buffer s t = nominal s t + buffer s t :=
  rfl

/-- Any realized delay bounded by `buffer s t` yields realized travel time at most
`bufferedTravelTime nominal buffer s t`. -/
theorem bufferedTravelTime_feasible_of_delay_le
    (nominal buffer delay : V → V → ℝ) {s t : V} (hdelay : delay s t ≤ buffer s t) :
    nominal s t + delay s t ≤ bufferedTravelTime nominal buffer s t := by
  rw [bufferedTravelTime_def]
  linarith

/-- Probability that realized travel time `realized ω` strictly exceeds threshold `threshold`
on a finite probability space `(Ω, prob)`. -/
noncomputable def delayExceedanceProb {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (realized : Ω → ℝ) (threshold : ℝ) : ℝ :=
  ∑ ω : Ω, if threshold < realized ω then prob ω else 0

theorem delayExceedanceProb_def {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (realized : Ω → ℝ) (threshold : ℝ) :
    delayExceedanceProb prob realized threshold =
      ∑ ω : Ω, if threshold < realized ω then prob ω else 0 :=
  rfl

/-- Probability that realized travel time `realized ω` meets the threshold `realized ω ≤ threshold`
on a finite probability space `(Ω, prob)`. -/
noncomputable def onTimeProb {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (realized : Ω → ℝ) (threshold : ℝ) : ℝ :=
  ∑ ω : Ω, if realized ω ≤ threshold then prob ω else 0

/-- Exceedance probability and on-time probability partition total probability mass `1`. -/
theorem delayExceedanceProb_add_onTimeProb {Ω : Type*} [Fintype Ω]
    {prob : Ω → ℝ} (hsum : ∑ ω : Ω, prob ω = 1)
    (realized : Ω → ℝ) (threshold : ℝ) :
    delayExceedanceProb prob realized threshold + onTimeProb prob realized threshold = 1 := by
  rw [delayExceedanceProb_def, onTimeProb, ← Finset.sum_add_distrib, ← hsum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> linarith

/-- Probabilistic travel-time reliability constraint `P(realized > threshold) ≤ ε`. -/
def IsTravelTimeReliable {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (realized : Ω → ℝ) (threshold ε : ℝ) : Prop :=
  delayExceedanceProb prob realized threshold ≤ ε

/-- **Markov Travel-Time Reliability Bound**: for nonnegative realized travel times `0 ≤ realized ω`
and a positive threshold `0 < threshold`, the exceedance probability is bounded above by the
expected travel time divided by `threshold`. -/
theorem delayExceedanceProb_le_expected_div {Ω : Type*} [Fintype Ω]
    {prob : Ω → ℝ} (hprob : ∀ ω, 0 ≤ prob ω)
    {realized : Ω → ℝ} (hreal : ∀ ω, 0 ≤ realized ω)
    {threshold : ℝ} (hth : 0 < threshold) :
    delayExceedanceProb prob realized threshold ≤
      (∑ ω : Ω, prob ω * realized ω) / threshold := by
  rw [delayExceedanceProb_def, le_div_iff₀ hth, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with hlt
  · exact mul_le_mul_of_nonneg_left hlt.le (hprob ω)
  · rw [zero_mul]
    exact mul_nonneg (hprob ω) (hreal ω)

/-- **Network Load Dispersion Bound**: across any nonempty finite link set `A`, the average
traffic load `(∑ a ∈ A, load a) / A.card` is bounded above by the maximum link load on `A`,
attained at a bottleneck link `aMax ∈ A`. -/
theorem dispersion_average_le_max_load
    (load : PTNArc Arc → ℝ) (A : Finset (PTNArc Arc)) (hA : A.Nonempty) :
    ∃ aMax ∈ A,
      (∀ a ∈ A, load a ≤ load aMax) ∧
      (∑ a ∈ A, load a) / (A.card : ℝ) ≤ load aMax := by
  obtain ⟨aMax, haMax, hmax⟩ := Finset.exists_max_image A load hA
  refine ⟨aMax, haMax, hmax, ?_⟩
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  rw [div_le_iff₀ hcard]
  calc
    (∑ a ∈ A, load a) ≤ ∑ _a ∈ A, load aMax := Finset.sum_le_sum hmax
    _ = (A.card : ℝ) * load aMax := by simp
    _ = load aMax * (A.card : ℝ) := mul_comm _ _

end TravelTimeUncertainty

end Papers.arxiv_2405_10074

