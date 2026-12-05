module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu, "Pediatric
   vaccine tender scheduling in low- and middle-income countries", arXiv:2403.07755 (v1),
   https://arxiv.org/abs/2403.07755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Multi-Period Pediatric Vaccine Tender Scheduling MINLP Model

Formalizes the sets, parameters, decision variables, objective function, and mixed-integer
nonlinear programming (MINLP) constraints of Section 2 of Nicholas Uhorchak, Ruben A. Proano,
Sandra Eksioglu, Fatih Cengil, and Burak Eksioglu, *"Pediatric vaccine tender scheduling in low-
and middle-income countries"* (`arXiv:2403.07755v1`,
`IISE_Short_paper_19FEB24.tex`).

## Main declarations

- **Supply network & incidence sets**: `Papers.arxiv_2403_07755.SupplyNetwork`,
  `Papers.arxiv_2403_07755.SupplyNetwork.antigenVaccines`,
  `Papers.arxiv_2403_07755.SupplyNetwork.vaccineProducers`,
  `Papers.arxiv_2403_07755.SupplyNetwork.producerAntigens`,
  `Papers.arxiv_2403_07755.SupplyNetwork.antigenProducers`,
  `Papers.arxiv_2403_07755.SupplyNetwork.IsMonovalent`,
  `Papers.arxiv_2403_07755.SupplyNetwork.IsCombinationVaccine`,
  `Papers.arxiv_2403_07755.SupplyNetwork.HasFullCoverage`.
- **Horizon & 5-year tender end-period windows**: `Papers.arxiv_2403_07755.horizonSet`,
  `Papers.arxiv_2403_07755.tenderEndSet`, `Papers.arxiv_2403_07755.card_horizonSet`,
  `Papers.arxiv_2403_07755.self_mem_tenderEndSet`,
  `Papers.arxiv_2403_07755.tenderEndSet_subset_horizonSet`,
  `Papers.arxiv_2403_07755.tenderDuration_pos`,
  `Papers.arxiv_2403_07755.tenderDuration_le_five`.
- **Parameters & decision variables**: `Papers.arxiv_2403_07755.TenderParameters`,
  `Papers.arxiv_2403_07755.TenderParameters.withUnvaxPenalty`,
  `Papers.arxiv_2403_07755.IsAdmissibleParameters`,
  `Papers.arxiv_2403_07755.TenderSchedule`,
  `Papers.arxiv_2403_07755.effectiveCapacity`.
- **Discounted objective decomposition**: `Papers.arxiv_2403_07755.periodTenderCost`,
  `Papers.arxiv_2403_07755.periodPurchaseCost`, `Papers.arxiv_2403_07755.periodUnvaxCount`,
  `Papers.arxiv_2403_07755.periodUnvaxCost`, `Papers.arxiv_2403_07755.periodHoldingCost`,
  `Papers.arxiv_2403_07755.periodCapExtCost`, `Papers.arxiv_2403_07755.discountedUnvax`,
  `Papers.arxiv_2403_07755.adjustedObjective`, `Papers.arxiv_2403_07755.totalObjective`,
  `Papers.arxiv_2403_07755.totalObjective_eq_adjustedObjective_add`.
- **MINLP constraints & feasibility predicates**: `Papers.arxiv_2403_07755.MeetsTenderSupply`,
  `Papers.arxiv_2403_07755.MeetsStrictTenderSupply`,
  `Papers.arxiv_2403_07755.MeetsNoSameStartOverlap`,
  `Papers.arxiv_2403_07755.MeetsHorizonCoverage`,
  `Papers.arxiv_2403_07755.MeetsActiveHorizonCoverage`,
  `Papers.arxiv_2403_07755.MeetsPortfolioLinking`,
  `Papers.arxiv_2403_07755.MeetsCommitmentCapacity`,
  `Papers.arxiv_2403_07755.MeetsBilinearDeliveryBound`,
  `Papers.arxiv_2403_07755.MeetsPeriodCapacity`,
  `Papers.arxiv_2403_07755.MeetsInventoryBalance`,
  `Papers.arxiv_2403_07755.MeetsUnvaxBalance`,
  `Papers.arxiv_2403_07755.MeetsProducerROI`,
  `Papers.arxiv_2403_07755.MeetsNonnegativity`,
  `Papers.arxiv_2403_07755.MeetsBinaryIntegrality`,
  `Papers.arxiv_2403_07755.MeetsInitialState`,
  `Papers.arxiv_2403_07755.IsMINLPFeasible`,
  `Papers.arxiv_2403_07755.IsRepairedMINLPFeasible`,
  `Papers.arxiv_2403_07755.IsMINLPOptimal`,
  `Papers.arxiv_2403_07755.IsRepairedMINLPOptimal`.

## Source correspondence

- `IISE_Short_paper_19FEB24.tex` (Section 2, lines 59–130):
  - Table `\label{sets}`: `SupplyNetwork`, `horizonSet`, `tenderEndSet`.
  - Table `\label{parameters}`: `TenderParameters`.
  - Table `\label{decisions}`: `TenderSchedule`.
  - Objective `\label{obj}`: `totalObjective` and `adjustedObjective`.
  - Constraints `\label{eq:tender}`–`\label{eq:binary}`: `MeetsTenderSupply` through
    `MeetsBinaryIntegrality`, bundled into `IsMINLPFeasible` and `IsRepairedMINLPFeasible`.

## Formalization Notes

None in this definitions module; formal counterexamples and repairs for `\label{eq:1ab-newa}` and
`\label{eq:tender}` are established in `Papers.arxiv_2403_07755.FeasibilityAndErrata`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07755

/-! ### Supply Network Incidence Structure -/

section SupplyNetwork

/-- Multi-antigen, multi-vaccine, multi-producer supply network specifying the subset of antigens
`vaccineAntigens v` ($\mathcal{A}_v$) contained in each vaccine `v` and the subset of vaccines
`producerVaccines p` ($\mathcal{V}_p$) manufactured by each producer `p`. -/
@[ext]
structure SupplyNetwork (V A P : Type*) where
  /-- Subset of antigens contained in one dose of vaccine `v` ($\mathcal{A}_v$). -/
  vaccineAntigens : V → Finset A
  /-- Subset of vaccines manufactured by producer `p` ($\mathcal{V}_p$). -/
  producerVaccines : P → Finset V

namespace SupplyNetwork

/-- Set of vaccines containing antigen `a` ($\mathcal{V}_a$). -/
def antigenVaccines {V A P : Type*} [Fintype V] [DecidableEq A]
    (net : SupplyNetwork V A P) (a : A) : Finset V :=
  Finset.univ.filter fun v ↦ a ∈ net.vaccineAntigens v

lemma antigenVaccines_def {V A P : Type*} [Fintype V] [DecidableEq A]
    (net : SupplyNetwork V A P) (a : A) :
    net.antigenVaccines a = Finset.univ.filter fun v ↦ a ∈ net.vaccineAntigens v := rfl

@[simp, grind =]
lemma mem_antigenVaccines_iff {V A P : Type*} [Fintype V] [DecidableEq A]
    {net : SupplyNetwork V A P} {a : A} {v : V} :
    v ∈ net.antigenVaccines a ↔ a ∈ net.vaccineAntigens v := by
  simp [antigenVaccines_def]

/-- Set of producers of vaccine `v` ($\mathcal{P}_v$). -/
def vaccineProducers {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (v : V) : Finset P :=
  Finset.univ.filter fun p ↦ v ∈ net.producerVaccines p

lemma vaccineProducers_def {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (v : V) :
    net.vaccineProducers v = Finset.univ.filter fun p ↦ v ∈ net.producerVaccines p := rfl

@[simp, grind =]
lemma mem_vaccineProducers_iff {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {v : V} {p : P} :
    p ∈ net.vaccineProducers v ↔ v ∈ net.producerVaccines p := by
  simp [vaccineProducers_def]

/-- Subset of antigens contained in producer `p`'s portfolio ($\mathcal{A}_p$). -/
def producerAntigens {V A P : Type*} [DecidableEq A] (net : SupplyNetwork V A P) (p : P) :
    Finset A :=
  (net.producerVaccines p).biUnion net.vaccineAntigens

lemma producerAntigens_def {V A P : Type*} [DecidableEq A] (net : SupplyNetwork V A P)
    (p : P) :
    net.producerAntigens p = (net.producerVaccines p).biUnion net.vaccineAntigens := rfl

@[simp, grind =]
lemma mem_producerAntigens_iff {V A P : Type*} [DecidableEq A] {net : SupplyNetwork V A P}
    {p : P} {a : A} :
    a ∈ net.producerAntigens p ↔ ∃ v ∈ net.producerVaccines p, a ∈ net.vaccineAntigens v := by
  simp [producerAntigens_def]

/-- Set of producers whose portfolio contains antigen `a` ($\mathcal{P}_a$). -/
def antigenProducers {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (a : A) : Finset P :=
  Finset.univ.filter fun p ↦ a ∈ net.producerAntigens p

lemma antigenProducers_def {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (a : A) :
    net.antigenProducers a = Finset.univ.filter fun p ↦ a ∈ net.producerAntigens p := rfl

@[simp, grind =]
lemma mem_antigenProducers_iff {V A P : Type*} [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {a : A} {p : P} :
    p ∈ net.antigenProducers a ↔ a ∈ net.producerAntigens p := by
  simp [antigenProducers_def]

/-- A vaccine `v` is monovalent when it targets exactly one antigen. -/
def IsMonovalent {V A P : Type*} (net : SupplyNetwork V A P) (v : V) : Prop :=
  (net.vaccineAntigens v).card = 1

lemma isMonovalent_def {V A P : Type*} (net : SupplyNetwork V A P) (v : V) :
    net.IsMonovalent v = ((net.vaccineAntigens v).card = 1) := rfl

@[simp, grind =]
lemma isMonovalent_iff {V A P : Type*} {net : SupplyNetwork V A P} {v : V} :
    net.IsMonovalent v ↔ (net.vaccineAntigens v).card = 1 := Iff.rfl

/-- A vaccine `v` is a combination vaccine when it targets at least two antigens. -/
def IsCombinationVaccine {V A P : Type*} (net : SupplyNetwork V A P) (v : V) : Prop :=
  2 ≤ (net.vaccineAntigens v).card

lemma isCombinationVaccine_def {V A P : Type*} (net : SupplyNetwork V A P) (v : V) :
    net.IsCombinationVaccine v = (2 ≤ (net.vaccineAntigens v).card) := rfl

@[simp, grind =]
lemma isCombinationVaccine_iff {V A P : Type*} {net : SupplyNetwork V A P} {v : V} :
    net.IsCombinationVaccine v ↔ 2 ≤ (net.vaccineAntigens v).card := Iff.rfl

/-- A supply network has full antigen coverage if every antigen `a` is present in at least one
producer's portfolio. -/
def HasFullCoverage {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) : Prop :=
  ∀ a : A, (net.antigenProducers a).Nonempty

lemma hasFullCoverage_def {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) :
    net.HasFullCoverage = ∀ a : A, (net.antigenProducers a).Nonempty := rfl

@[simp, grind =]
lemma hasFullCoverage_iff {V A P : Type*} [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} :
    net.HasFullCoverage ↔ ∀ a : A, (net.antigenProducers a).Nonempty := Iff.rfl

/-- Under full antigen coverage, every antigen is contained in at least one vaccine. -/
theorem antigenVaccines_nonempty_of_hasFullCoverage {V A P : Type*} [Fintype V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} (hcov : net.HasFullCoverage) (a : A) :
    (net.antigenVaccines a).Nonempty := by
  obtain ⟨p, hp⟩ := hcov a
  obtain ⟨v, _, hva⟩ := mem_producerAntigens_iff.mp (mem_antigenProducers_iff.mp hp)
  exact ⟨v, mem_antigenVaccines_iff.mpr hva⟩

end SupplyNetwork

end SupplyNetwork

/-! ### Planning Horizon and Tender End-Period Windows -/

section Horizon

/-- Planning horizon $\mathcal{T} = \{1, 2, \dots, T\}$ of `T` discrete periods. -/
def horizonSet (T : ℕ) : Finset ℕ :=
  Finset.Icc 1 T

lemma horizonSet_def (T : ℕ) : horizonSet T = Finset.Icc 1 T := rfl

@[simp, grind =]
lemma mem_horizonSet_iff {T t : ℕ} : t ∈ horizonSet T ↔ 1 ≤ t ∧ t ≤ T := by
  simp [horizonSet_def]

@[simp]
lemma card_horizonSet (T : ℕ) : (horizonSet T).card = T := by
  simp [horizonSet_def]

/-- Allowable tender end periods $\mathcal{T}_t' = \{t, t + 1, \dots, \min\{t + 4, T\}\}$ for a
tender starting in period `t`, enforcing a maximum tender duration of 5 periods. -/
def tenderEndSet (T t : ℕ) : Finset ℕ :=
  Finset.Icc t (min (t + 4) T)

lemma tenderEndSet_def (T t : ℕ) :
    tenderEndSet T t = Finset.Icc t (min (t + 4) T) := rfl

@[simp, grind =]
lemma mem_tenderEndSet_iff {T t τ : ℕ} :
    τ ∈ tenderEndSet T t ↔ t ≤ τ ∧ τ ≤ min (t + 4) T := by
  simp [tenderEndSet_def]

lemma mem_tenderEndSet_iff_le {T t τ : ℕ} :
    τ ∈ tenderEndSet T t ↔ t ≤ τ ∧ τ ≤ t + 4 ∧ τ ≤ T := by
  rw [mem_tenderEndSet_iff, le_min_iff]

/-- Every period `t` in the planning horizon is a valid 1-period tender end date for itself. -/
lemma self_mem_tenderEndSet {T t : ℕ} (ht : t ∈ horizonSet T) : t ∈ tenderEndSet T t := by
  rw [mem_horizonSet_iff] at ht
  rw [mem_tenderEndSet_iff_le]
  exact ⟨le_rfl, by omega, ht.2⟩

/-- Every valid tender end period `τ ∈ tenderEndSet T t` for `t ∈ horizonSet T` lies in
`horizonSet T`. -/
lemma tenderEndSet_subset_horizonSet {T t : ℕ} (ht : t ∈ horizonSet T) :
    tenderEndSet T t ⊆ horizonSet T := by
  intro τ hτ
  rw [mem_horizonSet_iff] at ht ⊢
  rw [mem_tenderEndSet_iff_le] at hτ
  exact ⟨ht.1.trans hτ.1, hτ.2.2⟩

/-- Every tender duration `τ - t + 1` spans at least `1` period. -/
lemma tenderDuration_pos (t τ : ℕ) : 1 ≤ τ - t + 1 := by
  omega

/-- Every tender ending in `τ ∈ tenderEndSet T t` spans at most `5` periods. -/
lemma tenderDuration_le_five {T t τ : ℕ} (hτ : τ ∈ tenderEndSet T t) : τ - t + 1 ≤ 5 := by
  rw [mem_tenderEndSet_iff_le] at hτ
  omega

end Horizon

/-! ### Economic, Capacity, and Epidemiological Parameters -/

section Parameters

/-- Problem parameters for multi-period vaccine tender scheduling over a planning horizon of
`horizon` periods: producer ROI requirements $l_{vp}$, antigen demands $d_{at}$, setup costs
$f_{vpt}$, base capacities $s_{pt}$, holding rates $h_v$, tender initiation costs $g_t$,
reservation prices $r_{vpt}$, capacity extension costs $\Gamma_p$, average vaccine prices
$\bar{r}_{vt}$, capacity extension rate $\kappa$, initial unvaccinated counts $S_{a0}$, initial
inventories $I_{v0}$, unvaccinated penalty $\beta$, and discount factor $\delta$. -/
@[ext]
structure TenderParameters (V A P : Type*) where
  /-- Planning horizon length $|\mathcal{T}|$. -/
  horizon : ℕ
  /-- Annualized return on investment $l_{vp}$ required by producer `p` for vaccine `v`. -/
  roi : V → P → ℝ
  /-- Demand $d_{at}$ for antigen `a` in period `t`. -/
  demand : A → ℕ → ℝ
  /-- Production setup cost $f_{vpt}$ of producer `p` for vaccine `v` in period `t`. -/
  prodSetupCost : V → P → ℕ → ℝ
  /-- Base production capacity $s_{pt}$ of producer `p` in period `t`. -/
  baseCapacity : P → ℕ → ℝ
  /-- Annual holding cost proportion $h_v$ for vaccine `v`. -/
  holdingRate : V → ℝ
  /-- Set-up cost $g_t$ for initiating a tender in period `t`. -/
  tenderSetupCost : ℕ → ℝ
  /-- Reservation price $r_{vpt}$ of vaccine `v` produced by `p` in period `t`. -/
  reservationPrice : V → P → ℕ → ℝ
  /-- Capacity extension cost $\Gamma_p$ for producer `p`. -/
  capExtCost : P → ℝ
  /-- Average price $\bar{r}_{vt}$ of vaccine `v` across producers in period `t`. -/
  avgPrice : V → ℕ → ℝ
  /-- Allowable capacity extension rate $\kappa$. -/
  capExtRate : ℝ
  /-- Initial number $S_{a0}$ of children unvaccinated with antigen `a`. -/
  initUnvax : A → ℝ
  /-- Initial inventory $I_{v0}$ for vaccine `v`. -/
  initInventory : V → ℝ
  /-- Penalty $\beta$ per unit of unvaccinated-children shortage. -/
  unvaxPenalty : ℝ
  /-- Discount factor $\delta \in (0, 1]$. -/
  discountFactor : ℝ

namespace TenderParameters

/-- Replaces the unvaccinated-children penalty $\beta$ while holding all other model parameters
fixed (for parametric sensitivity analysis). -/
def withUnvaxPenalty {V A P : Type*} (params : TenderParameters V A P) (β : ℝ) :
    TenderParameters V A P :=
  { params with unvaxPenalty := β }

lemma withUnvaxPenalty_def {V A P : Type*} (params : TenderParameters V A P) (β : ℝ) :
    params.withUnvaxPenalty β = { params with unvaxPenalty := β } := rfl

@[simp]
lemma withUnvaxPenalty_horizon {V A P : Type*} (params : TenderParameters V A P) (β : ℝ) :
    (params.withUnvaxPenalty β).horizon = params.horizon := rfl

@[simp]
lemma withUnvaxPenalty_unvaxPenalty {V A P : Type*} (params : TenderParameters V A P) (β : ℝ) :
    (params.withUnvaxPenalty β).unvaxPenalty = β := rfl

@[simp]
lemma withUnvaxPenalty_discountFactor {V A P : Type*} (params : TenderParameters V A P)
    (β : ℝ) :
    (params.withUnvaxPenalty β).discountFactor = params.discountFactor := rfl

end TenderParameters

/-- Standing economic and physical admissibility conditions on `TenderParameters`: positive
horizon, nonnegative costs, capacities, demands, and initial stocks, nonnegative extension rate
and penalty, and discount factor $\delta \in (0, 1]$. -/
def IsAdmissibleParameters {V A P : Type*} (params : TenderParameters V A P) : Prop :=
  0 < params.horizon ∧
  (∀ v p, 0 ≤ params.roi v p) ∧
  (∀ a t, 0 ≤ params.demand a t) ∧
  (∀ v p t, 0 ≤ params.prodSetupCost v p t) ∧
  (∀ p t, 0 ≤ params.baseCapacity p t) ∧
  (∀ v, 0 ≤ params.holdingRate v) ∧
  (∀ t, 0 ≤ params.tenderSetupCost t) ∧
  (∀ v p t, 0 ≤ params.reservationPrice v p t) ∧
  (∀ p, 0 ≤ params.capExtCost p) ∧
  (∀ v t, 0 ≤ params.avgPrice v t) ∧
  0 ≤ params.capExtRate ∧
  (∀ a, 0 ≤ params.initUnvax a) ∧
  (∀ v, 0 ≤ params.initInventory v) ∧
  0 ≤ params.unvaxPenalty ∧
  0 < params.discountFactor ∧ params.discountFactor ≤ 1

lemma isAdmissibleParameters_def {V A P : Type*} (params : TenderParameters V A P) :
    IsAdmissibleParameters params =
      (0 < params.horizon ∧
      (∀ v p, 0 ≤ params.roi v p) ∧
      (∀ a t, 0 ≤ params.demand a t) ∧
      (∀ v p t, 0 ≤ params.prodSetupCost v p t) ∧
      (∀ p t, 0 ≤ params.baseCapacity p t) ∧
      (∀ v, 0 ≤ params.holdingRate v) ∧
      (∀ t, 0 ≤ params.tenderSetupCost t) ∧
      (∀ v p t, 0 ≤ params.reservationPrice v p t) ∧
      (∀ p, 0 ≤ params.capExtCost p) ∧
      (∀ v t, 0 ≤ params.avgPrice v t) ∧
      0 ≤ params.capExtRate ∧
      (∀ a, 0 ≤ params.initUnvax a) ∧
      (∀ v, 0 ≤ params.initInventory v) ∧
      0 ≤ params.unvaxPenalty ∧
      0 < params.discountFactor ∧ params.discountFactor ≤ 1) := rfl

end Parameters

/-! ### Decision Variables and Discounted Cost Objective -/

section ScheduleAndObjective

/-- Decision variables of the multi-period pediatric vaccine tender scheduling model:
tender indicators $F_{at\tau}$, procurement commitments $Q_{vpt\tau}$, delivered doses $X_{vpt}$,
production indicators $Y_{pt}$, producer commitment indicators $W_{pt\tau}$, capacity extension
decisions $L_{pt}$, stock levels $I_{vt}$, vaccinated children $V_{vt}$, and unvaccinated children
$S_{at}$. -/
@[ext]
structure TenderSchedule (V A P : Type*) where
  /-- Binary indicator $F_{at\tau}$ of a tender covering antigen `a` for periods `t` through `τ`. -/
  tender : A → ℕ → ℕ → ℝ
  /-- Procurement commitment $Q_{vpt\tau}$ for vaccine `v` by producer `p` over `t` through `τ`. -/
  commitment : V → P → ℕ → ℕ → ℝ
  /-- Doses $X_{vpt}$ of vaccine `v` delivered by producer `p` in period `t`. -/
  delivery : V → P → ℕ → ℝ
  /-- Binary indicator $Y_{pt}$ of whether producer `p` produces in period `t`. -/
  produces : P → ℕ → ℝ
  /-- Binary indicator $W_{pt\tau}$ of whether producer `p` has commitments over `t` through `τ`. -/
  hasCommitment : P → ℕ → ℕ → ℝ
  /-- Binary indicator $L_{pt}$ of whether producer `p` extends capacity in period `t`. -/
  extendsCap : P → ℕ → ℝ
  /-- Stock level $I_{vt}$ for vaccine `v` at the end of period `t` (with $I_{v0}$ initial). -/
  inventory : V → ℕ → ℝ
  /-- Number $V_{vt}$ of children vaccinated with vaccine `v` in period `t`. -/
  vaccinated : V → ℕ → ℝ
  /-- Number $S_{at}$ of children unvaccinated for antigen `a` at the end of period `t`. -/
  unvaccinated : A → ℕ → ℝ

/-- Effective production capacity $s_{pt} + \sum_{l=1}^t s_{pl} \kappa L_{pl}$ of producer `p` in
period `t`, accounting for cumulative prior and current capacity extensions. -/
def effectiveCapacity {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (p : P) (t : ℕ) : ℝ :=
  params.baseCapacity p t +
    ∑ l ∈ Finset.Icc 1 t, params.baseCapacity p l * params.capExtRate * sched.extendsCap p l

lemma effectiveCapacity_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (p : P) (t : ℕ) :
    effectiveCapacity params sched p t =
      params.baseCapacity p t +
        ∑ l ∈ Finset.Icc 1 t,
          params.baseCapacity p l * params.capExtRate * sched.extendsCap p l := rfl

/-- Undiscounted tender setup cost $\sum_{a \in \mathcal{A}} \sum_{\tau \in \mathcal{T}_t'}
g_t F_{at\tau}$ in period `t`. -/
def periodTenderCost {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ a : A, ∑ τ ∈ tenderEndSet params.horizon t, params.tenderSetupCost t * sched.tender a t τ

lemma periodTenderCost_def {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodTenderCost params sched t =
      ∑ a : A, ∑ τ ∈ tenderEndSet params.horizon t,
        params.tenderSetupCost t * sched.tender a t τ := rfl

/-- Undiscounted vaccine procurement cost $\sum_{v \in \mathcal{V}} \sum_{p \in \mathcal{P}_v}
r_{vpt} X_{vpt}$ in period `t`. -/
def periodPurchaseCost {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ v : V, ∑ p ∈ net.vaccineProducers v, params.reservationPrice v p t * sched.delivery v p t

lemma periodPurchaseCost_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodPurchaseCost net params sched t =
      ∑ v : V, ∑ p ∈ net.vaccineProducers v,
        params.reservationPrice v p t * sched.delivery v p t := rfl

/-- Total unvaccinated children $\sum_{a \in \mathcal{A}} S_{at}$ across all antigens in period
`t`. -/
def periodUnvaxCount {V A P : Type*} [Fintype A] (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ a : A, sched.unvaccinated a t

lemma periodUnvaxCount_def {V A P : Type*} [Fintype A] (sched : TenderSchedule V A P)
    (t : ℕ) :
    periodUnvaxCount sched t = ∑ a : A, sched.unvaccinated a t := rfl

/-- Undiscounted unvaccinated-children penalty $\sum_{a \in \mathcal{A}} \beta S_{at}$ in period
`t`. -/
def periodUnvaxCost {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ a : A, params.unvaxPenalty * sched.unvaccinated a t

lemma periodUnvaxCost_def {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodUnvaxCost params sched t =
      ∑ a : A, params.unvaxPenalty * sched.unvaccinated a t := rfl

lemma periodUnvaxCost_eq_mul {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodUnvaxCost params sched t = params.unvaxPenalty * periodUnvaxCount sched t := by
  rw [periodUnvaxCost_def, periodUnvaxCount_def, Finset.mul_sum]

/-- Undiscounted inventory holding cost $\sum_{v \in \mathcal{V}} h_v \bar{r}_{vt} I_{vt}$ in
period `t`. -/
def periodHoldingCost {V A P : Type*} [Fintype V] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ v : V, params.holdingRate v * params.avgPrice v t * sched.inventory v t

lemma periodHoldingCost_def {V A P : Type*} [Fintype V] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodHoldingCost params sched t =
      ∑ v : V, params.holdingRate v * params.avgPrice v t * sched.inventory v t := rfl

/-- Undiscounted capacity extension cost $\sum_{p \in \mathcal{P}} \Gamma_p L_{pt}$ in period
`t`. -/
def periodCapExtCost {V A P : Type*} [Fintype P] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) : ℝ :=
  ∑ p : P, params.capExtCost p * sched.extendsCap p t

lemma periodCapExtCost_def {V A P : Type*} [Fintype P] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (t : ℕ) :
    periodCapExtCost params sched t =
      ∑ p : P, params.capExtCost p * sched.extendsCap p t := rfl

/-- Present-value discounted sum of unvaccinated children
$\sum_{t \in \mathcal{T}} \delta^t \sum_{a \in \mathcal{A}} S_{at}$. -/
def discountedUnvax {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : ℝ :=
  ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t * periodUnvaxCount sched t

lemma discountedUnvax_def {V A P : Type*} [Fintype A] (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    discountedUnvax params sched =
      ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t * periodUnvaxCount sched t := rfl

/-- Adjusted objective function excluding the unvaccinated-children penalty term: total discounted
tender setup, vaccine purchase, inventory holding, and capacity extension costs. -/
def adjustedObjective {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : ℝ :=
  ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t *
    (periodTenderCost params sched t + periodPurchaseCost net params sched t +
      periodHoldingCost params sched t + periodCapExtCost params sched t)

lemma adjustedObjective_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    adjustedObjective net params sched =
      ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t *
        (periodTenderCost params sched t + periodPurchaseCost net params sched t +
          periodHoldingCost params sched t + periodCapExtCost params sched t) := rfl

/-- Total discounted objective function of the MINLP model:
$$\sum_{t \in \mathcal{T}} \delta^t \left(\sum_{a \in \mathcal{A}} \sum_{\tau \in \mathcal{T}_t'}
g_t F_{at\tau} + \sum_{v \in \mathcal{V}} \sum_{p \in \mathcal{P}_v} r_{vpt} X_{vpt} +
\sum_{a \in \mathcal{A}} \beta S_{at} + \sum_{v \in \mathcal{V}} h_v \bar{r}_{vt} I_{vt} +
\sum_{p \in \mathcal{P}} \Gamma_p L_{pt}\right).$$ -/
def totalObjective {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : ℝ :=
  ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t *
    (periodTenderCost params sched t + periodPurchaseCost net params sched t +
      periodUnvaxCost params sched t + periodHoldingCost params sched t +
      periodCapExtCost params sched t)

lemma totalObjective_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    totalObjective net params sched =
      ∑ t ∈ horizonSet params.horizon, params.discountFactor ^ t *
        (periodTenderCost params sched t + periodPurchaseCost net params sched t +
          periodUnvaxCost params sched t + periodHoldingCost params sched t +
          periodCapExtCost params sched t) := rfl

/-- Exact affine decomposition of `totalObjective` with respect to the unvaccinated-children
penalty $\beta$: `totalObjective = adjustedObjective + β * discountedUnvax`. -/
theorem totalObjective_eq_adjustedObjective_add {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    totalObjective net params sched =
      adjustedObjective net params sched +
        params.unvaxPenalty * discountedUnvax params sched := by
  rw [totalObjective_def, adjustedObjective_def, discountedUnvax_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [periodUnvaxCost_eq_mul]
  ring

@[simp]
lemma adjustedObjective_withUnvaxPenalty {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (β : ℝ) :
    adjustedObjective net (params.withUnvaxPenalty β) sched =
      adjustedObjective net params sched := rfl

@[simp]
lemma discountedUnvax_withUnvaxPenalty {V A P : Type*} [Fintype A]
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) (β : ℝ) :
    discountedUnvax (params.withUnvaxPenalty β) sched = discountedUnvax params sched := rfl

end ScheduleAndObjective

/-! ### MINLP Constraints and Feasibility Predicates -/

section Constraints

/-- Aggregate tender supply constraint:
$(\tau - t + 1) F_{at\tau} \le \sum_{p \in \mathcal{P}_a} \sum_{l=t}^\tau Y_{pl}$ for all
$a \in \mathcal{A}, t \in \mathcal{T}, \tau \in \mathcal{T}_t'$. -/
def MeetsTenderSupply {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    ((τ - t + 1 : ℕ) : ℝ) * sched.tender a t τ ≤
      ∑ p ∈ net.antigenProducers a, ∑ l ∈ Finset.Icc t τ, sched.produces p l

lemma meetsTenderSupply_def {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsTenderSupply net params sched =
      ∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        ((τ - t + 1 : ℕ) : ℝ) * sched.tender a t τ ≤
          ∑ p ∈ net.antigenProducers a, ∑ l ∈ Finset.Icc t τ, sched.produces p l := rfl

/-- Disaggregated per-period tender supply constraint:
$F_{at\tau} \le \sum_{p \in \mathcal{P}_a} Y_{pl}$ for every period $l \in \{t, \dots, \tau\}$ of an
active tender. -/
def MeetsStrictTenderSupply {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    ∀ l ∈ Finset.Icc t τ,
      sched.tender a t τ ≤ ∑ p ∈ net.antigenProducers a, sched.produces p l

lemma meetsStrictTenderSupply_def {V A P : Type*} [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsStrictTenderSupply net params sched =
      ∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        ∀ l ∈ Finset.Icc t τ,
          sched.tender a t τ ≤ ∑ p ∈ net.antigenProducers a, sched.produces p l := rfl

/-- Same-start tender non-overlap constraint:
$F_{at\tau} + F_{at\tau'} \le 1$ for all $a \in \mathcal{A}, t \in \mathcal{T}$ and distinct
$\tau \neq \tau' \in \mathcal{T}_t'$. -/
def MeetsNoSameStartOverlap {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ t ∈ horizonSet params.horizon,
    ∀ τ ∈ tenderEndSet params.horizon t, ∀ τ' ∈ tenderEndSet params.horizon t,
      τ ≠ τ' → sched.tender a t τ + sched.tender a t τ' ≤ 1

lemma meetsNoSameStartOverlap_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsNoSameStartOverlap params sched =
      ∀ a : A, ∀ t ∈ horizonSet params.horizon,
        ∀ τ ∈ tenderEndSet params.horizon t, ∀ τ' ∈ tenderEndSet params.horizon t,
          τ ≠ τ' → sched.tender a t τ + sched.tender a t τ' ≤ 1 := rfl

/-- Unfiltered horizon coverage sum as written in the manuscript:
$\sum_{t = \max\{1, l-4\}}^l \sum_{\tau \in \mathcal{T}_t'} F_{at\tau} \ge 1$ for all
$a \in \mathcal{A}, l \in \mathcal{T}$. -/
def MeetsHorizonCoverage {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ l ∈ horizonSet params.horizon,
    1 ≤ ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
      ∑ τ ∈ tenderEndSet params.horizon t, sched.tender a t τ

lemma meetsHorizonCoverage_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsHorizonCoverage params sched =
      ∀ a : A, ∀ l ∈ horizonSet params.horizon,
        1 ≤ ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
          ∑ τ ∈ tenderEndSet params.horizon t, sched.tender a t τ := rfl

/-- Repaired active-tender horizon coverage constraint restricting the inner sum to tenders with
end period $\tau \ge l$:
$\sum_{t = \max\{1, l-4\}}^l \sum_{\tau \in \mathcal{T}_t', \tau \ge l} F_{at\tau} \ge 1$ for all
$a \in \mathcal{A}, l \in \mathcal{T}$. -/
def MeetsActiveHorizonCoverage {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ l ∈ horizonSet params.horizon,
    1 ≤ ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
      ∑ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ), sched.tender a t τ

lemma meetsActiveHorizonCoverage_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsActiveHorizonCoverage params sched =
      ∀ a : A, ∀ l ∈ horizonSet params.horizon,
        1 ≤ ∑ t ∈ Finset.Icc (max 1 (l - 4)) l,
          ∑ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
            sched.tender a t τ := rfl

/-- Portfolio-to-commitment linking constraints:
$W_{pt\tau} \le \sum_{a \in \mathcal{A}_p} F_{at\tau} \le |\mathcal{A}_p| W_{pt\tau}$ for all
$p \in \mathcal{P}, t \in \mathcal{T}, \tau \in \mathcal{T}_t'$. -/
def MeetsPortfolioLinking {V A P : Type*} [DecidableEq A] (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) : Prop :=
  ∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    sched.hasCommitment p t τ ≤ ∑ a ∈ net.producerAntigens p, sched.tender a t τ ∧
      ∑ a ∈ net.producerAntigens p, sched.tender a t τ ≤
        ((net.producerAntigens p).card : ℝ) * sched.hasCommitment p t τ

lemma meetsPortfolioLinking_def {V A P : Type*} [DecidableEq A] (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) :
    MeetsPortfolioLinking net params sched =
      ∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        sched.hasCommitment p t τ ≤ ∑ a ∈ net.producerAntigens p, sched.tender a t τ ∧
          ∑ a ∈ net.producerAntigens p, sched.tender a t τ ≤
            ((net.producerAntigens p).card : ℝ) * sched.hasCommitment p t τ := rfl

/-- Cumulative commitment capacity constraint:
$\sum_{v \in \mathcal{V}_p} Q_{vpt\tau} \le W_{pt\tau} \sum_{l=t}^\tau
(s_{pl} + \sum_{k=1}^l s_{pk} \kappa L_{pk})$ for all
$p \in \mathcal{P}, t \in \mathcal{T}, \tau \in \mathcal{T}_t'$. -/
def MeetsCommitmentCapacity {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) : Prop :=
  ∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    ∑ v ∈ net.producerVaccines p, sched.commitment v p t τ ≤
      sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, effectiveCapacity params sched p l

lemma meetsCommitmentCapacity_def {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) :
    MeetsCommitmentCapacity net params sched =
      ∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        ∑ v ∈ net.producerVaccines p, sched.commitment v p t τ ≤
          sched.hasCommitment p t τ *
            ∑ l ∈ Finset.Icc t τ, effectiveCapacity params sched p l := rfl

/-- Bilinear delivery-within-commitment constraint:
$Q_{vpt\tau} \ge W_{pt\tau} \sum_{l=t}^\tau X_{vpl}$ for all
$v \in \mathcal{V}, p \in \mathcal{P}_v, t \in \mathcal{T}, \tau \in \mathcal{T}_t'$. -/
def MeetsBilinearDeliveryBound {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ v : V, ∀ p ∈ net.vaccineProducers v,
    ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤
        sched.commitment v p t τ

lemma meetsBilinearDeliveryBound_def {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsBilinearDeliveryBound net params sched =
      ∀ v : V, ∀ p ∈ net.vaccineProducers v,
        ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
          sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤
            sched.commitment v p t τ := rfl

/-- Per-period production capacity constraint:
$\sum_{v \in \mathcal{V}_p} X_{vpt} \le Y_{pt} (s_{pt} + \sum_{l=1}^t s_{pl} \kappa L_{pl})$
for all $p \in \mathcal{P}, t \in \mathcal{T}$. -/
def MeetsPeriodCapacity {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) : Prop :=
  ∀ p : P, ∀ t ∈ horizonSet params.horizon,
    ∑ v ∈ net.producerVaccines p, sched.delivery v p t ≤
      sched.produces p t * effectiveCapacity params sched p t

lemma meetsPeriodCapacity_def {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) :
    MeetsPeriodCapacity net params sched =
      ∀ p : P, ∀ t ∈ horizonSet params.horizon,
        ∑ v ∈ net.producerVaccines p, sched.delivery v p t ≤
          sched.produces p t * effectiveCapacity params sched p t := rfl

/-- Period-to-period vaccine inventory flow conservation:
$I_{v,t-1} + \sum_{p \in \mathcal{P}_v} X_{vpt} = V_{vt} + I_{vt}$ for all
$v \in \mathcal{V}, t \in \mathcal{T}$. -/
def MeetsInventoryBalance {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ v : V, ∀ t ∈ horizonSet params.horizon,
    sched.inventory v (t - 1) + ∑ p ∈ net.vaccineProducers v, sched.delivery v p t =
      sched.vaccinated v t + sched.inventory v t

lemma meetsInventoryBalance_def {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsInventoryBalance net params sched =
      ∀ v : V, ∀ t ∈ horizonSet params.horizon,
        sched.inventory v (t - 1) + ∑ p ∈ net.vaccineProducers v, sched.delivery v p t =
          sched.vaccinated v t + sched.inventory v t := rfl

/-- Period-to-period unvaccinated children carryover inequality:
$d_{at} - \sum_{v \in \mathcal{V}_a} V_{vt} + S_{a,t-1} \le S_{at}$ for all
$a \in \mathcal{A}, t \in \mathcal{T}$. -/
def MeetsUnvaxBalance {V A P : Type*} [Fintype V] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  ∀ a : A, ∀ t ∈ horizonSet params.horizon,
    params.demand a t - ∑ v ∈ net.antigenVaccines a, sched.vaccinated v t +
      sched.unvaccinated a (t - 1) ≤ sched.unvaccinated a t

lemma meetsUnvaxBalance_def {V A P : Type*} [Fintype V] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsUnvaxBalance net params sched =
      ∀ a : A, ∀ t ∈ horizonSet params.horizon,
        params.demand a t - ∑ v ∈ net.antigenVaccines a, sched.vaccinated v t +
          sched.unvaccinated a (t - 1) ≤ sched.unvaccinated a t := rfl

/-- Producer annualized return-on-investment (ROI) profitability constraint:
$\sum_{v \in \mathcal{V}_p} r_{vpt} X_{vpt} \ge \sum_{v \in \mathcal{V}_p}
(1 + l_{vp}) f_{vpt} Y_{pt}$ for all $p \in \mathcal{P}, t \in \mathcal{T}$. -/
def MeetsProducerROI {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) : Prop :=
  ∀ p : P, ∀ t ∈ horizonSet params.horizon,
    ∑ v ∈ net.producerVaccines p,
      (1 + params.roi v p) * params.prodSetupCost v p t * sched.produces p t ≤
        ∑ v ∈ net.producerVaccines p, params.reservationPrice v p t * sched.delivery v p t

lemma meetsProducerROI_def {V A P : Type*} (net : SupplyNetwork V A P)
    (params : TenderParameters V A P) (sched : TenderSchedule V A P) :
    MeetsProducerROI net params sched =
      ∀ p : P, ∀ t ∈ horizonSet params.horizon,
        ∑ v ∈ net.producerVaccines p,
          (1 + params.roi v p) * params.prodSetupCost v p t * sched.produces p t ≤
            ∑ v ∈ net.producerVaccines p,
              params.reservationPrice v p t * sched.delivery v p t := rfl

/-- Continuous variable nonnegativity constraints:
$Q_{vpt\tau}, X_{vpt}, I_{vt}, S_{at}, V_{vt} \ge 0$ across all valid indices. -/
def MeetsNonnegativity {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  (∀ v : V, ∀ p ∈ net.vaccineProducers v, ∀ t ∈ horizonSet params.horizon,
    (∀ τ ∈ tenderEndSet params.horizon t, 0 ≤ sched.commitment v p t τ) ∧
      0 ≤ sched.delivery v p t) ∧
  (∀ v : V, ∀ t ∈ horizonSet params.horizon,
    0 ≤ sched.inventory v t ∧ 0 ≤ sched.vaccinated v t) ∧
  (∀ a : A, ∀ t ∈ horizonSet params.horizon, 0 ≤ sched.unvaccinated a t)

lemma meetsNonnegativity_def {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsNonnegativity net params sched =
      ((∀ v : V, ∀ p ∈ net.vaccineProducers v, ∀ t ∈ horizonSet params.horizon,
        (∀ τ ∈ tenderEndSet params.horizon t, 0 ≤ sched.commitment v p t τ) ∧
          0 ≤ sched.delivery v p t) ∧
      (∀ v : V, ∀ t ∈ horizonSet params.horizon,
        0 ≤ sched.inventory v t ∧ 0 ≤ sched.vaccinated v t) ∧
      (∀ a : A, ∀ t ∈ horizonSet params.horizon, 0 ≤ sched.unvaccinated a t)) := rfl

/-- Binary integrality constraints $F_{at\tau}, Y_{pt}, W_{pt\tau}, L_{pt} \in \{0, 1\}$. -/
def MeetsBinaryIntegrality {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  (∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    Optimization.IsBinary (sched.tender a t τ)) ∧
  (∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
    Optimization.IsBinary (sched.hasCommitment p t τ)) ∧
  (∀ p : P, ∀ t ∈ horizonSet params.horizon,
    Optimization.IsBinary (sched.produces p t) ∧
    Optimization.IsBinary (sched.extendsCap p t))

lemma meetsBinaryIntegrality_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsBinaryIntegrality params sched =
      ((∀ a : A, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        Optimization.IsBinary (sched.tender a t τ)) ∧
      (∀ p : P, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        Optimization.IsBinary (sched.hasCommitment p t τ)) ∧
      (∀ p : P, ∀ t ∈ horizonSet params.horizon,
        Optimization.IsBinary (sched.produces p t) ∧
        Optimization.IsBinary (sched.extendsCap p t))) := rfl

/-- Initial inventory $I_{v0}$ and initial unvaccinated children $S_{a0}$ boundary conditions. -/
def MeetsInitialState {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  (∀ v : V, sched.inventory v 0 = params.initInventory v) ∧
  (∀ a : A, sched.unvaccinated a 0 = params.initUnvax a)

lemma meetsInitialState_def {V A P : Type*} (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    MeetsInitialState params sched =
      ((∀ v : V, sched.inventory v 0 = params.initInventory v) ∧
      (∀ a : A, sched.unvaccinated a 0 = params.initUnvax a)) := rfl

/-- Full feasibility predicate for the manuscript's MINLP formulation (equations (1b)–(1n)
together with the initial state conditions). -/
def IsMINLPFeasible {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  MeetsInitialState params sched ∧
  MeetsTenderSupply net params sched ∧
  MeetsNoSameStartOverlap params sched ∧
  MeetsHorizonCoverage params sched ∧
  MeetsPortfolioLinking net params sched ∧
  MeetsCommitmentCapacity net params sched ∧
  MeetsBilinearDeliveryBound net params sched ∧
  MeetsPeriodCapacity net params sched ∧
  MeetsInventoryBalance net params sched ∧
  MeetsUnvaxBalance net params sched ∧
  MeetsProducerROI net params sched ∧
  MeetsNonnegativity net params sched ∧
  MeetsBinaryIntegrality params sched

lemma isMINLPFeasible_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    IsMINLPFeasible net params sched =
      (MeetsInitialState params sched ∧
      MeetsTenderSupply net params sched ∧
      MeetsNoSameStartOverlap params sched ∧
      MeetsHorizonCoverage params sched ∧
      MeetsPortfolioLinking net params sched ∧
      MeetsCommitmentCapacity net params sched ∧
      MeetsBilinearDeliveryBound net params sched ∧
      MeetsPeriodCapacity net params sched ∧
      MeetsInventoryBalance net params sched ∧
      MeetsUnvaxBalance net params sched ∧
      MeetsProducerROI net params sched ∧
      MeetsNonnegativity net params sched ∧
      MeetsBinaryIntegrality params sched) := rfl

/-- Full feasibility predicate for the repaired MINLP formulation replacing the unfiltered
horizon-coverage sum with `MeetsActiveHorizonCoverage`. -/
def IsRepairedMINLPFeasible {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  MeetsInitialState params sched ∧
  MeetsTenderSupply net params sched ∧
  MeetsNoSameStartOverlap params sched ∧
  MeetsActiveHorizonCoverage params sched ∧
  MeetsPortfolioLinking net params sched ∧
  MeetsCommitmentCapacity net params sched ∧
  MeetsBilinearDeliveryBound net params sched ∧
  MeetsPeriodCapacity net params sched ∧
  MeetsInventoryBalance net params sched ∧
  MeetsUnvaxBalance net params sched ∧
  MeetsProducerROI net params sched ∧
  MeetsNonnegativity net params sched ∧
  MeetsBinaryIntegrality params sched

lemma isRepairedMINLPFeasible_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    IsRepairedMINLPFeasible net params sched =
      (MeetsInitialState params sched ∧
      MeetsTenderSupply net params sched ∧
      MeetsNoSameStartOverlap params sched ∧
      MeetsActiveHorizonCoverage params sched ∧
      MeetsPortfolioLinking net params sched ∧
      MeetsCommitmentCapacity net params sched ∧
      MeetsBilinearDeliveryBound net params sched ∧
      MeetsPeriodCapacity net params sched ∧
      MeetsInventoryBalance net params sched ∧
      MeetsUnvaxBalance net params sched ∧
      MeetsProducerROI net params sched ∧
      MeetsNonnegativity net params sched ∧
      MeetsBinaryIntegrality params sched) := rfl

/-- Global optimality predicate for the MINLP formulation. -/
def IsMINLPOptimal {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  IsMINLPFeasible net params sched ∧
    ∀ sched' : TenderSchedule V A P, IsMINLPFeasible net params sched' →
      totalObjective net params sched ≤ totalObjective net params sched'

lemma isMINLPOptimal_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    IsMINLPOptimal net params sched =
      (IsMINLPFeasible net params sched ∧
        ∀ sched' : TenderSchedule V A P, IsMINLPFeasible net params sched' →
          totalObjective net params sched ≤ totalObjective net params sched') := rfl

/-- Global optimality predicate for the repaired MINLP formulation. -/
def IsRepairedMINLPOptimal {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) : Prop :=
  IsRepairedMINLPFeasible net params sched ∧
    ∀ sched' : TenderSchedule V A P, IsRepairedMINLPFeasible net params sched' →
      totalObjective net params sched ≤ totalObjective net params sched'

lemma isRepairedMINLPOptimal_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    IsRepairedMINLPOptimal net params sched =
      (IsRepairedMINLPFeasible net params sched ∧
        ∀ sched' : TenderSchedule V A P, IsRepairedMINLPFeasible net params sched' →
          totalObjective net params sched ≤ totalObjective net params sched') := rfl

end Constraints

end Papers.arxiv_2403_07755

