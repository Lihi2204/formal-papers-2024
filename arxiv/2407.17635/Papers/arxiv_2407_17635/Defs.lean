module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Option

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Static Bike-Sharing Repositioning Problem Definitions (`arXiv:2407.17635v1`)

Core domain carriers, station partitions, closed vehicle routes, loading instructions, feasibility
conditions, normalized multi-objective functions, and a concrete heterogeneous-fleet benchmark
instance for the Station-Based Static Bike-sharing Repositioning Problem (SSBRP) of
Julio-Mario Daza-Escorcia and David Álvarez-Martínez (`arXiv:2407.17635v1`,
`MIC2024-JMD.tex`).

Nodes of the complete directed graph $G_o = (V_o, A_o)$ with $V_o = V \cup \{O\}$ are represented
canonically by `Option V`, where `none` denotes the depot $O$ and `some v` denotes station
$v \in V$.

## Main declarations

- **Problem instance and well-posedness**:
  `Papers.arxiv_2407_17635.SSBRPInstance`, `Papers.arxiv_2407_17635.SSBRPInstance.IsWellPosed`,
  `Papers.arxiv_2407_17635.SSBRPInstance.isWellPosed_def`,
  `Papers.arxiv_2407_17635.SSBRPInstance.isWellPosed_iff`,
  `Papers.arxiv_2407_17635.SSBRPInstance.IsUndamaged`,
  `Papers.arxiv_2407_17635.SSBRPInstance.isUndamaged_iff`.
- **Initial imbalance and station classification**:
  `Papers.arxiv_2407_17635.SSBRPInstance.initImbalance`,
  `Papers.arxiv_2407_17635.SSBRPInstance.balancedStations`,
  `Papers.arxiv_2407_17635.SSBRPInstance.surplusStations`,
  `Papers.arxiv_2407_17635.SSBRPInstance.deficitStations`,
  `Papers.arxiv_2407_17635.SSBRPInstance.damagedStations`,
  `Papers.arxiv_2407_17635.SSBRPInstance.literalDamagedStations`,
  `Papers.arxiv_2407_17635.SSBRPInstance.partition_stations_univ`,
  `Papers.arxiv_2407_17635.SSBRPInstance.sum_abs_initImbalance_eq`.
- **Vehicle routes, loading instructions, and solutions**:
  `Papers.arxiv_2407_17635.listTravelTime`, `Papers.arxiv_2407_17635.VehicleRoute`,
  `Papers.arxiv_2407_17635.VehicleRoute.IsClosed`,
  `Papers.arxiv_2407_17635.VehicleRoute.travelTime`,
  `Papers.arxiv_2407_17635.VehicleRoute.visitIndices`,
  `Papers.arxiv_2407_17635.VehicleLoading`,
  `Papers.arxiv_2407_17635.VehicleLoading.operLoadAfter`,
  `Papers.arxiv_2407_17635.VehicleLoading.damLoadAfter`,
  `Papers.arxiv_2407_17635.VehicleLoading.totalNodeOper`,
  `Papers.arxiv_2407_17635.VehicleLoading.totalNodeDam`,
  `Papers.arxiv_2407_17635.SSBRPSolution`,
  `Papers.arxiv_2407_17635.SSBRPSolution.finalOper`,
  `Papers.arxiv_2407_17635.SSBRPSolution.finalDam`,
  `Papers.arxiv_2407_17635.SSBRPSolution.finalImbalance`,
  `Papers.arxiv_2407_17635.SSBRPSolution.IsRouteFeasible`,
  `Papers.arxiv_2407_17635.SSBRPSolution.IsVehicleLoadFeasible`,
  `Papers.arxiv_2407_17635.SSBRPSolution.IsFeasible`,
  `Papers.arxiv_2407_17635.SSBRPSolution.trivial`,
  `Papers.arxiv_2407_17635.SSBRPSolution.trivial_isFeasible`.
- **Multi-objective function and normalization variants**:
  `Papers.arxiv_2407_17635.SSBRPInstance.weightedNormDenom`,
  `Papers.arxiv_2407_17635.SSBRPInstance.literalNormDenom`,
  `Papers.arxiv_2407_17635.SSBRPSolution.imbalanceTerm`,
  `Papers.arxiv_2407_17635.SSBRPSolution.damagedTerm`,
  `Papers.arxiv_2407_17635.SSBRPSolution.timeTerm`,
  `Papers.arxiv_2407_17635.SSBRPSolution.weightedObjective`,
  `Papers.arxiv_2407_17635.SSBRPSolution.literalObjective`,
  `Papers.arxiv_2407_17635.SSBRPSolution.weightedObjective_eq_literalObjective_of_weight_one`,
  `Papers.arxiv_2407_17635.SSBRPSolution.weightedObjective_trivial_eq_one`,
  `Papers.arxiv_2407_17635.SSBRPSolution.weightedObjective_nonneg`.
- **Concrete intended-domain benchmark instance**:
  `Papers.arxiv_2407_17635.sampleInstance`,
  `Papers.arxiv_2407_17635.sampleInstance_isWellPosed`,
  `Papers.arxiv_2407_17635.sampleInstance_allClasses_nonempty`,
  `Papers.arxiv_2407_17635.sampleInstance_weightedNormDenom_pos`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Problem_Description}`:

- Graph $G_o = (V_o, A_o)$, depot $O$, stations $V$, fleet $L$, capacities, inventories, targets,
  weights, travel times, and route time limit $T$: `SSBRPInstance`, `SSBRPInstance.IsWellPosed`.
- Initial imbalance $d_v = p_v - q_v$ and station sets $V_{bal}, V_{pic}, V_{del}, V_{ave}$:
  `initImbalance`, `balancedStations`, `surplusStations`, `deficitStations`, `damagedStations`,
  `literalDamagedStations`.
- Routes $r^l$, loading instructions $y^l = \{(B_i^l, A_i^l)\}$, and final inventories
  $\hat{p}_v, \hat{a}_v$: `VehicleRoute`, `VehicleLoading`, `SSBRPSolution`, `finalOper`,
  `finalDam`, `IsFeasible`.
- Objective function `\label{FO-SBRP}` (Eq. (1)): `weightedNormDenom`, `literalNormDenom`,
  `imbalanceTerm`, `damagedTerm`, `timeTerm`, `weightedObjective`, `literalObjective`.

## Formalization Notes

- Section `\label{sec:Problem_Description}` writes $V_{ave} = \{v \in V \mid a_v \ge 0\}$ (which
  equals all of $V$), whereas Sections `\label{sec:Randomized_Multi-Start_Algorithm}` and
  `\label{sec:Optimal_Loading_Instructions}` require $a_v > 0$; both `damagedStations`
  ($a_v > 0$) and `literalDamagedStations` ($a_v \ge 0$) are defined.
- Equation `\label{FO-SBRP}` omits parentheses in the normalization denominator
  $\sum_{v \in V} w_v |q_v - p_v| + a_v$; both `weightedObjective` (weighting both $|q_v - p_v|$
  and $a_v$ by $w_v$) and `literalObjective` (literal grouping) are defined.
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

/-! ### Problem instance and well-posedness -/

/-- Parameters of a Station-Based Static Bike-sharing Repositioning Problem (SSBRP) instance
with station type `V` and vehicle type `L`. Extended network nodes $V_o = V \cup \{O\}$ are indexed
by `Option V`, where `none` is the depot $O$ and `some v` is station $v \in V$. -/
@[ext]
structure SSBRPInstance (V L : Type*) where
  /-- Travel time $t_{(u,v)}$ along arc $(u,v) \in A_o$. -/
  travelTime : Option V → Option V → ℝ
  /-- Capacity $c_o$ of the depot $O$. -/
  depotCap : ℕ
  /-- Initial operative bike inventory $p_o \ge 0$ at the depot $O$. -/
  depotInitOper : ℕ
  /-- Dock capacity $c_v$ at station $v \in V$. -/
  stationCap : V → ℕ
  /-- Initial operative bike inventory $p_v \ge 0$ at station $v \in V$. -/
  stationInitOper : V → ℕ
  /-- Initial damaged bike inventory $a_v \ge 0$ at station $v \in V$. -/
  stationInitDam : V → ℕ
  /-- Target operative bike inventory $q_v \ge 0$ at station $v \in V$. -/
  stationTarget : V → ℕ
  /-- Visit priority weight $w_v$ at station $v \in V$. -/
  stationWeight : V → ℝ
  /-- Heterogeneous capacity $k^l$ of vehicle $l \in L$. -/
  vehicleCap : L → ℕ
  /-- Maximum route travel time $T$ per vehicle. -/
  maxTime : ℝ
  /-- Objective weight $\gamma_d$ for operative station imbalance. -/
  weightImbalance : ℝ
  /-- Objective weight $\gamma_a$ for unremoved damaged bikes. -/
  weightDamaged : ℝ
  /-- Objective weight $\gamma_t$ for total vehicle travel time. -/
  weightTime : ℝ

namespace SSBRPInstance

variable {V L : Type*}

/-- Standing well-posedness assumptions for an `SSBRPInstance`: nonnegative travel times
vanishing on self-loops, positive station and vehicle capacities, feasible initial and target
station inventories within $c_v$ and depot initial inventory within $c_o$, positive station
weights, positive route time limit $T$, and nonnegative objective weights. -/
def IsWellPosed (I : SSBRPInstance V L) : Prop :=
  (∀ u v, 0 ≤ I.travelTime u v) ∧
  (∀ u, I.travelTime u u = 0) ∧
  (I.depotInitOper ≤ I.depotCap) ∧
  (∀ v, 0 < I.stationCap v) ∧
  (∀ v, I.stationInitOper v + I.stationInitDam v ≤ I.stationCap v) ∧
  (∀ v, I.stationTarget v ≤ I.stationCap v) ∧
  (∀ v, 0 < I.stationWeight v) ∧
  (∀ l, 0 < I.vehicleCap l) ∧
  (0 < I.maxTime) ∧
  (0 ≤ I.weightImbalance) ∧
  (0 ≤ I.weightDamaged) ∧
  (0 ≤ I.weightTime)

/-- Definitional expansion of `SSBRPInstance.IsWellPosed`. -/
theorem isWellPosed_def (I : SSBRPInstance V L) :
    I.IsWellPosed =
      ((∀ u v, 0 ≤ I.travelTime u v) ∧
      (∀ u, I.travelTime u u = 0) ∧
      (I.depotInitOper ≤ I.depotCap) ∧
      (∀ v, 0 < I.stationCap v) ∧
      (∀ v, I.stationInitOper v + I.stationInitDam v ≤ I.stationCap v) ∧
      (∀ v, I.stationTarget v ≤ I.stationCap v) ∧
      (∀ v, 0 < I.stationWeight v) ∧
      (∀ l, 0 < I.vehicleCap l) ∧
      (0 < I.maxTime) ∧
      (0 ≤ I.weightImbalance) ∧
      (0 ≤ I.weightDamaged) ∧
      (0 ≤ I.weightTime)) := rfl

@[simp, grind =]
theorem isWellPosed_iff (I : SSBRPInstance V L) :
    I.IsWellPosed ↔
      (∀ u v, 0 ≤ I.travelTime u v) ∧
      (∀ u, I.travelTime u u = 0) ∧
      (I.depotInitOper ≤ I.depotCap) ∧
      (∀ v, 0 < I.stationCap v) ∧
      (∀ v, I.stationInitOper v + I.stationInitDam v ≤ I.stationCap v) ∧
      (∀ v, I.stationTarget v ≤ I.stationCap v) ∧
      (∀ v, 0 < I.stationWeight v) ∧
      (∀ l, 0 < I.vehicleCap l) ∧
      (0 < I.maxTime) ∧
      (0 ≤ I.weightImbalance) ∧
      (0 ≤ I.weightDamaged) ∧
      (0 ≤ I.weightTime) := Iff.rfl

/-- Travel times are nonnegative in a well-posed instance. -/
theorem IsWellPosed.travelTime_nonneg {I : SSBRPInstance V L} (h : I.IsWellPosed)
    (u v : Option V) : 0 ≤ I.travelTime u v := h.1 u v

/-- Self-loop travel times vanish in a well-posed instance. -/
theorem IsWellPosed.travelTime_self {I : SSBRPInstance V L} (h : I.IsWellPosed)
    (u : Option V) : I.travelTime u u = 0 := h.2.1 u

/-- Initial depot inventory is bounded by depot capacity in a well-posed instance. -/
theorem IsWellPosed.depotInitOper_le_depotCap {I : SSBRPInstance V L} (h : I.IsWellPosed) :
    I.depotInitOper ≤ I.depotCap := h.2.2.1

/-- Station capacities are strictly positive in a well-posed instance. -/
theorem IsWellPosed.stationCap_pos {I : SSBRPInstance V L} (h : I.IsWellPosed) (v : V) :
    0 < I.stationCap v := h.2.2.2.1 v

/-- Initial station bikes fit within station capacity in a well-posed instance. -/
theorem IsWellPosed.stationInit_le_cap {I : SSBRPInstance V L} (h : I.IsWellPosed) (v : V) :
    I.stationInitOper v + I.stationInitDam v ≤ I.stationCap v := h.2.2.2.2.1 v

/-- Target operative bikes fit within station capacity in a well-posed instance. -/
theorem IsWellPosed.stationTarget_le_cap {I : SSBRPInstance V L} (h : I.IsWellPosed) (v : V) :
    I.stationTarget v ≤ I.stationCap v := h.2.2.2.2.2.1 v

/-- Station weights are strictly positive in a well-posed instance. -/
theorem IsWellPosed.stationWeight_pos {I : SSBRPInstance V L} (h : I.IsWellPosed) (v : V) :
    0 < I.stationWeight v := h.2.2.2.2.2.2.1 v

/-- Station weights are nonnegative in a well-posed instance. -/
theorem IsWellPosed.stationWeight_nonneg {I : SSBRPInstance V L} (h : I.IsWellPosed) (v : V) :
    0 ≤ I.stationWeight v := (h.stationWeight_pos v).le

/-- Vehicle capacities are strictly positive in a well-posed instance. -/
theorem IsWellPosed.vehicleCap_pos {I : SSBRPInstance V L} (h : I.IsWellPosed) (l : L) :
    0 < I.vehicleCap l := h.2.2.2.2.2.2.2.1 l

/-- Maximum route time is strictly positive in a well-posed instance. -/
theorem IsWellPosed.maxTime_pos {I : SSBRPInstance V L} (h : I.IsWellPosed) :
    0 < I.maxTime := h.2.2.2.2.2.2.2.2.1

/-- Imbalance objective weight is nonnegative in a well-posed instance. -/
theorem IsWellPosed.weightImbalance_nonneg {I : SSBRPInstance V L} (h : I.IsWellPosed) :
    0 ≤ I.weightImbalance := h.2.2.2.2.2.2.2.2.2.1

/-- Damaged-bike objective weight is nonnegative in a well-posed instance. -/
theorem IsWellPosed.weightDamaged_nonneg {I : SSBRPInstance V L} (h : I.IsWellPosed) :
    0 ≤ I.weightDamaged := h.2.2.2.2.2.2.2.2.2.2.1

/-- Route-time objective weight is nonnegative in a well-posed instance. -/
theorem IsWellPosed.weightTime_nonneg {I : SSBRPInstance V L} (h : I.IsWellPosed) :
    0 ≤ I.weightTime := h.2.2.2.2.2.2.2.2.2.2.2

/-! ### Initial imbalance and station classification -/

/-- Initial operative imbalance $d_v = p_v - q_v$ at station $v \in V$. -/
def initImbalance (I : SSBRPInstance V L) (v : V) : ℤ :=
  (I.stationInitOper v : ℤ) - I.stationTarget v

/-- Definitional formula for `initImbalance`. -/
theorem initImbalance_def (I : SSBRPInstance V L) (v : V) :
    I.initImbalance v = (I.stationInitOper v : ℤ) - I.stationTarget v := rfl

section StationSets

variable [Fintype V]

/-- Balanced stations $V_{bal} = \{v \in V \mid d_v = 0\}$. -/
def balancedStations (I : SSBRPInstance V L) : Finset V :=
  Finset.univ.filter fun v ↦ I.initImbalance v = 0

/-- Surplus stations $V_{pic} = V_{spl} = \{v \in V \mid d_v > 0\}$. -/
def surplusStations (I : SSBRPInstance V L) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < I.initImbalance v

/-- Deficit stations $V_{del} = V_{def} = \{v \in V \mid d_v < 0\}$. -/
def deficitStations (I : SSBRPInstance V L) : Finset V :=
  Finset.univ.filter fun v ↦ I.initImbalance v < 0

/-- Stations with strictly positive damaged bikes $V_{dam} = \{v \in V \mid a_v > 0\}$. -/
def damagedStations (I : SSBRPInstance V L) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < I.stationInitDam v

/-- Nonnegative damaged-station filter $V_{ave} = \{v \in V \mid a_v \ge 0\}$. -/
def literalDamagedStations (I : SSBRPInstance V L) : Finset V :=
  Finset.univ.filter fun v ↦ 0 ≤ I.stationInitDam v

@[simp, grind =]
theorem mem_balancedStations_iff (I : SSBRPInstance V L) (v : V) :
    v ∈ I.balancedStations ↔ I.initImbalance v = 0 := by
  simp [balancedStations]

@[simp, grind =]
theorem mem_surplusStations_iff (I : SSBRPInstance V L) (v : V) :
    v ∈ I.surplusStations ↔ 0 < I.initImbalance v := by
  simp [surplusStations]

@[simp, grind =]
theorem mem_deficitStations_iff (I : SSBRPInstance V L) (v : V) :
    v ∈ I.deficitStations ↔ I.initImbalance v < 0 := by
  simp [deficitStations]

@[simp, grind =]
theorem mem_damagedStations_iff (I : SSBRPInstance V L) (v : V) :
    v ∈ I.damagedStations ↔ 0 < I.stationInitDam v := by
  simp [damagedStations]

/-- Because `stationInitDam` is natural-valued, `literalDamagedStations` equals `Finset.univ`. -/
@[simp, grind =]
theorem literalDamagedStations_eq_univ (I : SSBRPInstance V L) :
    I.literalDamagedStations = Finset.univ := by
  ext v
  simp [literalDamagedStations]

/-- `balancedStations` and `surplusStations` are disjoint. -/
theorem disjoint_balancedStations_surplusStations (I : SSBRPInstance V L) :
    Disjoint I.balancedStations I.surplusStations := by
  rw [Finset.disjoint_left]
  intro v hb hs
  rw [mem_balancedStations_iff] at hb
  rw [mem_surplusStations_iff] at hs
  omega

/-- `balancedStations` and `deficitStations` are disjoint. -/
theorem disjoint_balancedStations_deficitStations (I : SSBRPInstance V L) :
    Disjoint I.balancedStations I.deficitStations := by
  rw [Finset.disjoint_left]
  intro v hb hd
  rw [mem_balancedStations_iff] at hb
  rw [mem_deficitStations_iff] at hd
  omega

/-- `surplusStations` and `deficitStations` are disjoint. -/
theorem disjoint_surplusStations_deficitStations (I : SSBRPInstance V L) :
    Disjoint I.surplusStations I.deficitStations := by
  rw [Finset.disjoint_left]
  intro v hs hd
  rw [mem_surplusStations_iff] at hs
  rw [mem_deficitStations_iff] at hd
  omega

/-- Every station belongs to exactly one of `balancedStations`, `surplusStations`, or
`deficitStations`. -/
theorem partition_stations_univ [DecidableEq V] (I : SSBRPInstance V L) :
    I.balancedStations ∪ I.surplusStations ∪ I.deficitStations = Finset.univ := by
  refine Finset.ext fun v ↦ ?_
  simp only [Finset.mem_union, mem_balancedStations_iff, mem_surplusStations_iff,
    mem_deficitStations_iff, Finset.mem_univ, iff_true]
  rcases lt_trichotomy (I.initImbalance v) 0 with h | h | h
  · exact Or.inr h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

/-- Sum of absolute initial imbalances decomposes over surplus and deficit stations. -/
theorem sum_abs_initImbalance_eq (I : SSBRPInstance V L) :
    (∑ v : V, |I.initImbalance v|) =
      (∑ v ∈ I.surplusStations, I.initImbalance v) -
        ∑ v ∈ I.deficitStations, I.initImbalance v := by
  classical
  have hpart : (∑ v : V, |I.initImbalance v|) =
      (∑ v ∈ I.balancedStations, |I.initImbalance v|) +
      (∑ v ∈ I.surplusStations, |I.initImbalance v|) +
      (∑ v ∈ I.deficitStations, |I.initImbalance v|) := by
    rw [← Finset.sum_union I.disjoint_balancedStations_surplusStations,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨I.disjoint_balancedStations_deficitStations, I.disjoint_surplusStations_deficitStations⟩),
      I.partition_stations_univ]
  have hbal : (∑ v ∈ I.balancedStations, |I.initImbalance v|) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_balancedStations_iff] at hv
    simp [hv]
  have hsur : (∑ v ∈ I.surplusStations, |I.initImbalance v|) =
      ∑ v ∈ I.surplusStations, I.initImbalance v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_surplusStations_iff] at hv
    exact abs_of_pos hv
  have hdef : (∑ v ∈ I.deficitStations, |I.initImbalance v|) =
      - ∑ v ∈ I.deficitStations, I.initImbalance v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_deficitStations_iff] at hv
    exact abs_of_neg hv
  rw [hpart, hbal, hsur, hdef, zero_add, sub_eq_add_neg]

end StationSets

end SSBRPInstance

/-! ### Vehicle routes, loading instructions, and solutions -/

/-- Recursive sum of edge travel times along a stop list. -/
def listTravelTime {α : Type*} (t : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => t u v + listTravelTime t (v :: rest)

@[simp, grind =]
theorem listTravelTime_nil {α : Type*} (t : α → α → ℝ) : listTravelTime t [] = 0 := rfl

@[simp, grind =]
theorem listTravelTime_singleton {α : Type*} (t : α → α → ℝ) (u : α) :
    listTravelTime t [u] = 0 := rfl

@[simp, grind =]
theorem listTravelTime_cons_cons {α : Type*} (t : α → α → ℝ) (u v : α) (rest : List α) :
    listTravelTime t (u :: v :: rest) = t u v + listTravelTime t (v :: rest) := rfl

/-- Travel time along a nonempty list appended with a single stop. -/
theorem listTravelTime_concat_of_ne_nil {α : Type*} (t : α → α → ℝ)
    {xs : List α} (hxs : xs ≠ []) (u : α) :
    listTravelTime t (xs ++ [u]) =
      listTravelTime t xs + t (xs.getLast hxs) u := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have hne : b :: tail ≠ [] := List.cons_ne_nil b tail
      have ih' := ih hne
      simp only [List.cons_append, listTravelTime_cons_cons, List.getLast_cons hne] at ih' ⊢
      linarith

/-- Nonnegativity of `listTravelTime` under nonnegative edge travel times. -/
theorem listTravelTime_nonneg {α : Type*} {t : α → α → ℝ} (ht : ∀ u v, 0 ≤ t u v)
    (xs : List α) : 0 ≤ listTravelTime t xs := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tail =>
      rw [listTravelTime_cons_cons]
      exact add_nonneg (ht u v) ih

/-- An ordered route $r^l = \{v_1^l, \dots, v_{n^l}^l\}$ on `Option V`. -/
@[ext]
structure VehicleRoute (V : Type*) where
  /-- Ordered sequence of stops, where `none` represents the depot $O$ and `some v` represents
  station $v \in V$. -/
  stops : List (Option V)

namespace VehicleRoute

variable {V L : Type*}

/-- A route is closed if it has at least two stops and both begins and ends at the depot
`none`. -/
def IsClosed (r : VehicleRoute V) : Prop :=
  2 ≤ r.stops.length ∧ r.stops.head? = some none ∧ r.stops.getLast? = some none

/-- Definitional formula for `VehicleRoute.IsClosed`. -/
theorem isClosed_def (r : VehicleRoute V) :
    r.IsClosed = (2 ≤ r.stops.length ∧ r.stops.head? = some none ∧
      r.stops.getLast? = some none) := rfl

@[simp, grind =]
theorem isClosed_iff (r : VehicleRoute V) :
    r.IsClosed ↔ 2 ≤ r.stops.length ∧ r.stops.head? = some none ∧
      r.stops.getLast? = some none := Iff.rfl

/-- Total travel time $t^l$ of route `r` under travel-time matrix `I.travelTime`. -/
def travelTime (r : VehicleRoute V) (I : SSBRPInstance V L) : ℝ :=
  listTravelTime I.travelTime r.stops

/-- Definitional formula for `VehicleRoute.travelTime`. -/
theorem travelTime_def (r : VehicleRoute V) (I : SSBRPInstance V L) :
    r.travelTime I = listTravelTime I.travelTime r.stops := rfl

/-- Travel time is nonnegative when `I.IsWellPosed`. -/
theorem travelTime_nonneg (r : VehicleRoute V) {I : SSBRPInstance V L} (hI : I.IsWellPosed) :
    0 ≤ r.travelTime I :=
  listTravelTime_nonneg hI.travelTime_nonneg r.stops

/-- Equivalence between `listTravelTime` and the indexed sum over `Fin (xs.length - 1)`. -/
theorem listTravelTime_eq_sum_fin {α : Type*} (t : α → α → ℝ) (xs : List α) :
    listTravelTime t xs =
      ∑ i : Fin (xs.length - 1),
        t (xs[i.1]'(by omega)) (xs[i.1 + 1]'(by omega)) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [listTravelTime_cons_cons, ih]
      let g : Fin ((a :: b :: tail).length - 1) → ℝ := fun i ↦
        t ((a :: b :: tail)[i.1]'(by omega)) ((a :: b :: tail)[i.1 + 1]'(by omega))
      have hsucc : ∑ i : Fin ((b :: tail).length - 1 + 1),
          g ⟨i.1, by simp⟩ =
          g ⟨0, by simp⟩ + ∑ j : Fin ((b :: tail).length - 1),
            g ⟨j.1 + 1, by simp⟩ := by
        simpa [Fin.val_zero, Fin.val_succ] using
          Fin.sum_univ_succ (fun i : Fin ((b :: tail).length - 1 + 1) ↦
            g ⟨i.1, by simp⟩)
      have heq : (∑ i : Fin ((a :: b :: tail).length - 1), g i) =
          ∑ i : Fin ((b :: tail).length - 1 + 1), g ⟨i.1, by simp⟩ :=
        Fintype.sum_equiv (Fin.castOrderIso (by simp)).toEquiv _ _ fun i ↦ rfl
      rw [heq, hsucc]
      rfl

/-- Set of stop indices $I_u^l$ at which route `r` visits node `u : Option V`. -/
noncomputable def visitIndices (r : VehicleRoute V) (u : Option V) :
    Finset (Fin r.stops.length) := by
  classical exact Finset.univ.filter fun i ↦ r.stops[i] = u

@[simp, grind =]
theorem mem_visitIndices_iff (r : VehicleRoute V) (u : Option V)
    (i : Fin r.stops.length) : i ∈ r.visitIndices u ↔ r.stops[i] = u := by
  classical simp [visitIndices]

/-- Visit index sets for distinct nodes are disjoint. -/
theorem disjoint_visitIndices (r : VehicleRoute V) {u w : Option V} (h : u ≠ w) :
    Disjoint (r.visitIndices u) (r.visitIndices w) := by
  rw [Finset.disjoint_left]
  intro i hu hw
  rw [mem_visitIndices_iff] at hu hw
  exact h (hu.symm.trans hw)

/-- If a route is closed, index `0` and index `r.stops.length - 1` belong to `visitIndices none`. -/
theorem endpoints_mem_visitIndices_depot {r : VehicleRoute V}
    (hc : r.IsClosed) :
    ⟨0, by have := hc.1; omega⟩ ∈ r.visitIndices none ∧
      ⟨r.stops.length - 1, by have := hc.1; omega⟩ ∈ r.visitIndices none := by
  rcases hc with ⟨hlen, hhead, hlast⟩
  have hne : r.stops ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [mem_visitIndices_iff, mem_visitIndices_iff]
  constructor
  · have h := List.head?_eq_some_head hne
    rw [hhead] at h
    have h0 := Option.some.inj h
    simpa [List.head_eq_getElem] using h0.symm
  · have h := List.getLast?_eq_some_getLast hne
    rw [hlast] at h
    have hl := Option.some.inj h
    simpa [List.getLast_eq_getElem] using hl.symm

end VehicleRoute

/-- Loading instructions $y^l = \{(B_1^l, A_1^l), \dots, (B_{n^l}^l, A_{n^l}^l)\}$ along a route
of length `n`: `oper i` ($>0$ loaded onto vehicle, $<0$ unloaded from vehicle) and `dam i`
($>0$ loaded onto vehicle, $<0$ unloaded from vehicle). -/
@[ext]
structure VehicleLoading (n : ℕ) where
  /-- Operative bikes loaded (`> 0`) or unloaded (`< 0`) at each stop. -/
  oper : Fin n → ℤ
  /-- Damaged bikes loaded (`> 0`) or unloaded (`< 0`) at each stop. -/
  dam : Fin n → ℤ

namespace VehicleLoading

variable {V : Type*} {n : ℕ}

/-- Cumulative operative bikes on the vehicle immediately after stop `j`. -/
def operLoadAfter (y : VehicleLoading n) (j : Fin n) : ℤ :=
  ∑ i ∈ Finset.Iic j, y.oper i

/-- Definitional formula for `operLoadAfter`. -/
theorem operLoadAfter_def (y : VehicleLoading n) (j : Fin n) :
    y.operLoadAfter j = ∑ i ∈ Finset.Iic j, y.oper i := rfl

/-- Cumulative damaged bikes on the vehicle immediately after stop `j`. -/
def damLoadAfter (y : VehicleLoading n) (j : Fin n) : ℤ :=
  ∑ i ∈ Finset.Iic j, y.dam i

/-- Definitional formula for `damLoadAfter`. -/
theorem damLoadAfter_def (y : VehicleLoading n) (j : Fin n) :
    y.damLoadAfter j = ∑ i ∈ Finset.Iic j, y.dam i := rfl

/-- Total operative bikes loaded (`+`) or unloaded (`-`) at node `u` along route `r`. -/
noncomputable def totalNodeOper {r : VehicleRoute V} (y : VehicleLoading r.stops.length)
    (u : Option V) : ℤ :=
  ∑ i ∈ r.visitIndices u, y.oper i

/-- Definitional formula for `totalNodeOper`. -/
theorem totalNodeOper_def {r : VehicleRoute V} (y : VehicleLoading r.stops.length)
    (u : Option V) :
    y.totalNodeOper u = ∑ i ∈ r.visitIndices u, y.oper i := rfl

/-- Total damaged bikes loaded (`+`) or unloaded (`-`) at node `u` along route `r`. -/
noncomputable def totalNodeDam {r : VehicleRoute V} (y : VehicleLoading r.stops.length)
    (u : Option V) : ℤ :=
  ∑ i ∈ r.visitIndices u, y.dam i

/-- Definitional formula for `totalNodeDam`. -/
theorem totalNodeDam_def {r : VehicleRoute V} (y : VehicleLoading r.stops.length)
    (u : Option V) :
    y.totalNodeDam u = ∑ i ∈ r.visitIndices u, y.dam i := rfl

/-- Zero loading instruction on `n` stops. -/
def zero (n : ℕ) : VehicleLoading n where
  oper := fun _ ↦ 0
  dam := fun _ ↦ 0

@[simp, grind =]
theorem zero_oper (n : ℕ) (i : Fin n) : (zero n).oper i = 0 := rfl

@[simp, grind =]
theorem zero_dam (n : ℕ) (i : Fin n) : (zero n).dam i = 0 := rfl

@[simp, grind =]
theorem operLoadAfter_zero (n : ℕ) (j : Fin n) : (zero n).operLoadAfter j = 0 := by
  simp [operLoadAfter]

@[simp, grind =]
theorem damLoadAfter_zero (n : ℕ) (j : Fin n) : (zero n).damLoadAfter j = 0 := by
  simp [damLoadAfter]

@[simp, grind =]
theorem totalNodeOper_zero (r : VehicleRoute V) (u : Option V) :
    (zero r.stops.length).totalNodeOper (r := r) u = 0 := by
  simp [totalNodeOper]

@[simp, grind =]
theorem totalNodeDam_zero (r : VehicleRoute V) (u : Option V) :
    (zero r.stops.length).totalNodeDam (r := r) u = 0 := by
  simp [totalNodeDam]

/-- Sum of `totalNodeOper` over all nodes equals the sum of all `oper` entries along the route. -/
theorem sum_totalNodeOper_option [Fintype V] {r : VehicleRoute V}
    (y : VehicleLoading r.stops.length) :
    (∑ u : Option V, y.totalNodeOper (r := r) u) = ∑ i : Fin r.stops.length, y.oper i := by
  classical
  simp only [totalNodeOper_def]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp [VehicleRoute.mem_visitIndices_iff]
  · intro u _ w _ huw
    exact r.disjoint_visitIndices huw

/-- Sum of `totalNodeDam` over all nodes equals the sum of all `dam` entries along the route. -/
theorem sum_totalNodeDam_option [Fintype V] {r : VehicleRoute V}
    (y : VehicleLoading r.stops.length) :
    (∑ u : Option V, y.totalNodeDam (r := r) u) = ∑ i : Fin r.stops.length, y.dam i := by
  classical
  simp only [totalNodeDam_def]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp [VehicleRoute.mem_visitIndices_iff]
  · intro u _ w _ huw
    exact r.disjoint_visitIndices huw

end VehicleLoading

/-- A candidate solution to an SSBRP instance consists of a route `route l` and compatible
loading instructions `loading l` for every vehicle `l : L`. -/
@[ext]
structure SSBRPSolution {V L : Type*} (I : SSBRPInstance V L) where
  /-- Route assigned to vehicle $l \in L$. -/
  route : L → VehicleRoute V
  /-- Loading instructions along vehicle $l$'s route. -/
  loading : ∀ l : L, VehicleLoading (route l).stops.length

namespace SSBRPSolution

variable {V L : Type*} {I : SSBRPInstance V L}

/-- Route feasibility for `S`: every route is closed and takes at most `I.maxTime`. -/
def IsRouteFeasible (S : SSBRPSolution I) : Prop :=
  ∀ l : L, (S.route l).IsClosed ∧ (S.route l).travelTime I ≤ I.maxTime

/-- Definitional formula for `IsRouteFeasible`. -/
theorem isRouteFeasible_def (S : SSBRPSolution I) :
    S.IsRouteFeasible =
      (∀ l : L, (S.route l).IsClosed ∧ (S.route l).travelTime I ≤ I.maxTime) := rfl

@[simp, grind =]
theorem isRouteFeasible_iff (S : SSBRPSolution I) :
    S.IsRouteFeasible ↔
      ∀ l : L, (S.route l).IsClosed ∧ (S.route l).travelTime I ≤ I.maxTime := Iff.rfl

/-- Vehicle load feasibility for `S`: along each route `l`, operative and damaged bike loads are
nonnegative, total vehicle load never exceeds `I.vehicleCap l`, operative load returns to `0` at
the end of the route, and damaged load returns to `0` at every depot stop. -/
def IsVehicleLoadFeasible (S : SSBRPSolution I) : Prop :=
  ∀ l : L,
    (∀ j : Fin (S.route l).stops.length,
      0 ≤ (S.loading l).operLoadAfter j ∧
      0 ≤ (S.loading l).damLoadAfter j ∧
      (S.loading l).operLoadAfter j + (S.loading l).damLoadAfter j ≤ I.vehicleCap l) ∧
    (∀ hpos : 0 < (S.route l).stops.length,
      (S.loading l).operLoadAfter ⟨(S.route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ =
        0) ∧
    (∀ j ∈ (S.route l).visitIndices none, (S.loading l).damLoadAfter j = 0)

/-- Definitional formula for `IsVehicleLoadFeasible`. -/
theorem isVehicleLoadFeasible_def (S : SSBRPSolution I) :
    S.IsVehicleLoadFeasible =
      (∀ l : L,
        (∀ j : Fin (S.route l).stops.length,
          0 ≤ (S.loading l).operLoadAfter j ∧
          0 ≤ (S.loading l).damLoadAfter j ∧
          (S.loading l).operLoadAfter j + (S.loading l).damLoadAfter j ≤ I.vehicleCap l) ∧
        (∀ hpos : 0 < (S.route l).stops.length,
          (S.loading l).operLoadAfter ⟨(S.route l).stops.length - 1,
            Nat.sub_lt hpos zero_lt_one⟩ = 0) ∧
        (∀ j ∈ (S.route l).visitIndices none, (S.loading l).damLoadAfter j = 0)) := rfl

@[simp, grind =]
theorem isVehicleLoadFeasible_iff (S : SSBRPSolution I) :
    S.IsVehicleLoadFeasible ↔
      ∀ l : L,
        (∀ j : Fin (S.route l).stops.length,
          0 ≤ (S.loading l).operLoadAfter j ∧
          0 ≤ (S.loading l).damLoadAfter j ∧
          (S.loading l).operLoadAfter j + (S.loading l).damLoadAfter j ≤ I.vehicleCap l) ∧
        (∀ hpos : 0 < (S.route l).stops.length,
          (S.loading l).operLoadAfter ⟨(S.route l).stops.length - 1,
            Nat.sub_lt hpos zero_lt_one⟩ = 0) ∧
        (∀ j ∈ (S.route l).visitIndices none, (S.loading l).damLoadAfter j = 0) := Iff.rfl

section StateQueries

variable [Fintype L]

/-- Final operative bike count $\hat{p}_v$ at station $v \in V$ after applying solution `S`. -/
noncomputable def finalOper (S : SSBRPSolution I) (v : V) : ℤ :=
  (I.stationInitOper v : ℤ) - ∑ l : L, (S.loading l).totalNodeOper (r := S.route l) (some v)

/-- Definitional formula for `finalOper`. -/
theorem finalOper_def (S : SSBRPSolution I) (v : V) :
    S.finalOper v =
      (I.stationInitOper v : ℤ) -
        ∑ l : L, (S.loading l).totalNodeOper (r := S.route l) (some v) := rfl

/-- Final damaged bike count $\hat{a}_v$ at station $v \in V$ after applying solution `S`. -/
noncomputable def finalDam (S : SSBRPSolution I) (v : V) : ℤ :=
  (I.stationInitDam v : ℤ) - ∑ l : L, (S.loading l).totalNodeDam (r := S.route l) (some v)

/-- Definitional formula for `finalDam`. -/
theorem finalDam_def (S : SSBRPSolution I) (v : V) :
    S.finalDam v =
      (I.stationInitDam v : ℤ) -
        ∑ l : L, (S.loading l).totalNodeDam (r := S.route l) (some v) := rfl

/-- Final operative imbalance $\hat{d}_v = \hat{p}_v - q_v$ at station $v \in V$. -/
noncomputable def finalImbalance (S : SSBRPSolution I) (v : V) : ℤ :=
  S.finalOper v - I.stationTarget v

/-- Definitional formula for `finalImbalance`. -/
theorem finalImbalance_def (S : SSBRPSolution I) (v : V) :
    S.finalImbalance v = S.finalOper v - I.stationTarget v := rfl

/-- Identity $\hat{d}_v = d_v - \sum_{l \in L} \sum_{i \in I_v^l} B_i^l$. -/
theorem finalImbalance_eq_initImbalance_sub (S : SSBRPSolution I) (v : V) :
    S.finalImbalance v =
      I.initImbalance v - ∑ l : L, (S.loading l).totalNodeOper (r := S.route l) (some v) := by
  simp only [finalImbalance_def, finalOper_def, SSBRPInstance.initImbalance_def]
  omega

/-- Equivalence $|q_v - \hat{p}_v| = |\hat{d}_v|$ in $\mathbb{R}$. -/
theorem abs_target_sub_finalOper_eq_abs_finalImbalance (S : SSBRPSolution I) (v : V) :
    |(I.stationTarget v : ℝ) - S.finalOper v| = |(S.finalImbalance v : ℝ)| := by
  rw [finalImbalance_def, Int.cast_sub, Int.cast_natCast, abs_sub_comm]

/-- Station and depot feasibility for `S`: final operative and damaged inventories at every station
stay nonnegative with `finalOper v + finalDam v ≤ I.stationCap v`, and total net operative bikes
taken from the depot across the fleet does not exceed `I.depotInitOper`. -/
def IsInventoryFeasible (S : SSBRPSolution I) : Prop :=
  (∀ v : V, 0 ≤ S.finalOper v ∧ 0 ≤ S.finalDam v ∧
    S.finalOper v + S.finalDam v ≤ I.stationCap v) ∧
  ((∑ l : L, (S.loading l).totalNodeOper (r := S.route l) none) ≤ I.depotInitOper)

/-- Definitional formula for `IsInventoryFeasible`. -/
theorem isInventoryFeasible_def (S : SSBRPSolution I) :
    S.IsInventoryFeasible =
      ((∀ v : V, 0 ≤ S.finalOper v ∧ 0 ≤ S.finalDam v ∧
        S.finalOper v + S.finalDam v ≤ I.stationCap v) ∧
      ((∑ l : L, (S.loading l).totalNodeOper (r := S.route l) none) ≤ I.depotInitOper)) := rfl

@[simp, grind =]
theorem isInventoryFeasible_iff (S : SSBRPSolution I) :
    S.IsInventoryFeasible ↔
      (∀ v : V, 0 ≤ S.finalOper v ∧ 0 ≤ S.finalDam v ∧
        S.finalOper v + S.finalDam v ≤ I.stationCap v) ∧
      ((∑ l : L, (S.loading l).totalNodeOper (r := S.route l) none) ≤ I.depotInitOper) := Iff.rfl

/-- Full feasibility of an SSBRP solution `S`. -/
def IsFeasible (S : SSBRPSolution I) : Prop :=
  S.IsRouteFeasible ∧ S.IsVehicleLoadFeasible ∧ S.IsInventoryFeasible

/-- Definitional formula for `IsFeasible`. -/
theorem isFeasible_def (S : SSBRPSolution I) :
    S.IsFeasible = (S.IsRouteFeasible ∧ S.IsVehicleLoadFeasible ∧ S.IsInventoryFeasible) := rfl

@[simp, grind =]
theorem isFeasible_iff (S : SSBRPSolution I) :
    S.IsFeasible ↔ S.IsRouteFeasible ∧ S.IsVehicleLoadFeasible ∧ S.IsInventoryFeasible := Iff.rfl

end StateQueries

/-- Trivial zero-movement solution in which every vehicle stays at the depot (`[none, none]`) with
zero loading instructions. -/
def trivial (I : SSBRPInstance V L) : SSBRPSolution I where
  route := fun _ ↦ ⟨[none, none]⟩
  loading := fun _ ↦ VehicleLoading.zero 2

@[simp, grind =]
theorem trivial_route_stops (I : SSBRPInstance V L) (l : L) :
    ((trivial I).route l).stops = [none, none] := rfl

@[simp, grind =]
theorem trivial_finalOper [Fintype L] (I : SSBRPInstance V L) (v : V) :
    (trivial I).finalOper v = I.stationInitOper v := by
  have hzero : (∑ l : L, ((trivial I).loading l).totalNodeOper (r := (trivial I).route l)
      (some v)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ VehicleLoading.totalNodeOper_zero ((trivial I).route l) (some v)
  rw [finalOper_def, hzero, sub_zero]

@[simp, grind =]
theorem trivial_finalDam [Fintype L] (I : SSBRPInstance V L) (v : V) :
    (trivial I).finalDam v = I.stationInitDam v := by
  have hzero : (∑ l : L, ((trivial I).loading l).totalNodeDam (r := (trivial I).route l)
      (some v)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ VehicleLoading.totalNodeDam_zero ((trivial I).route l) (some v)
  rw [finalDam_def, hzero, sub_zero]

@[simp, grind =]
theorem trivial_finalImbalance [Fintype L] (I : SSBRPInstance V L) (v : V) :
    (trivial I).finalImbalance v = I.initImbalance v := by
  simp [finalImbalance_def, SSBRPInstance.initImbalance_def]

/-- The trivial route takes zero travel time in a well-posed instance. -/
theorem trivial_travelTime (I : SSBRPInstance V L) (hI : I.IsWellPosed) (l : L) :
    ((trivial I).route l).travelTime I = 0 := by
  simp [VehicleRoute.travelTime_def, trivial, hI.travelTime_self]

/-- The trivial zero-movement solution is feasible for every well-posed SSBRP instance. -/
theorem trivial_isFeasible [Fintype L] {I : SSBRPInstance V L} (hI : I.IsWellPosed) :
    (trivial I).IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
    rw [trivial_travelTime I hI l]
    exact hI.maxTime_pos.le
  · intro l
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hop : ((trivial I).loading l).operLoadAfter j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ rfl
      have hdam : ((trivial I).loading l).damLoadAfter j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ rfl
      rw [hop, hdam, zero_add]
      exact ⟨le_rfl, le_rfl, Int.natCast_nonneg _⟩
    · intro hpos
      exact Finset.sum_eq_zero fun i _ ↦ rfl
    · intro j _
      exact Finset.sum_eq_zero fun i _ ↦ rfl
  · refine ⟨fun v ↦ ?_, ?_⟩
    · simp only [trivial_finalOper, trivial_finalDam]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
        by exact_mod_cast hI.stationInit_le_cap v⟩
    · have hzero : (∑ l : L, ((trivial I).loading l).totalNodeOper (r := (trivial I).route l)
          none) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ VehicleLoading.totalNodeOper_zero ((trivial I).route l) none
      rw [hzero]
      exact Int.natCast_nonneg _

end SSBRPSolution

/-! ### Multi-objective function -/

namespace SSBRPInstance

variable {V L : Type*}

/-- Predicate characterizing undamaged single-bike-type SBRP instances ($a_v = 0$ for all
$v \in V$), corresponding to literature variants without damaged bikes. -/
def IsUndamaged (I : SSBRPInstance V L) : Prop :=
  ∀ v : V, I.stationInitDam v = 0

/-- Definitional formula for `IsUndamaged`. -/
theorem isUndamaged_def (I : SSBRPInstance V L) :
    I.IsUndamaged = (∀ v : V, I.stationInitDam v = 0) := rfl

@[simp, grind =]
theorem isUndamaged_iff (I : SSBRPInstance V L) :
    I.IsUndamaged ↔ ∀ v : V, I.stationInitDam v = 0 := Iff.rfl

section NormDenom

variable [Fintype V]

/-- Weighted normalization denominator $\sum_{v \in V} w_v (|q_v - p_v| + a_v)$ for the normalized
station-imbalance and damaged-bike objective terms. -/
def weightedNormDenom (I : SSBRPInstance V L) : ℝ :=
  ∑ v : V, I.stationWeight v * (|(I.stationTarget v : ℝ) - I.stationInitOper v| +
    I.stationInitDam v)

/-- Definitional formula for `weightedNormDenom`. -/
theorem weightedNormDenom_def (I : SSBRPInstance V L) :
    I.weightedNormDenom =
      ∑ v : V, I.stationWeight v * (|(I.stationTarget v : ℝ) - I.stationInitOper v| +
        I.stationInitDam v) := rfl

/-- Unparenthesized normalization denominator $\sum_{v \in V} (w_v |q_v - p_v| + a_v)$ without
outer parentheses around $|q_v - p_v| + a_v$. -/
def literalNormDenom (I : SSBRPInstance V L) : ℝ :=
  ∑ v : V, (I.stationWeight v * |(I.stationTarget v : ℝ) - I.stationInitOper v| +
    I.stationInitDam v)

/-- Definitional formula for `literalNormDenom`. -/
theorem literalNormDenom_def (I : SSBRPInstance V L) :
    I.literalNormDenom =
      ∑ v : V, (I.stationWeight v * |(I.stationTarget v : ℝ) - I.stationInitOper v| +
        I.stationInitDam v) := rfl

/-- When all station weights equal `1`, `weightedNormDenom` and `literalNormDenom` coincide. -/
theorem weightedNormDenom_eq_literalNormDenom_of_weight_one {I : SSBRPInstance V L}
    (hw : ∀ v : V, I.stationWeight v = 1) :
    I.weightedNormDenom = I.literalNormDenom := by
  simp [weightedNormDenom_def, literalNormDenom_def, hw]

/-- `weightedNormDenom` is nonnegative whenever `I.IsWellPosed`. -/
theorem weightedNormDenom_nonneg {I : SSBRPInstance V L} (hI : I.IsWellPosed) :
    0 ≤ I.weightedNormDenom := by
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hI.stationWeight_nonneg v) ?_
  exact add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- An undamaged instance has empty `damagedStations`. -/
theorem damagedStations_eq_empty_of_isUndamaged {I : SSBRPInstance V L} (h : I.IsUndamaged) :
    I.damagedStations = ∅ := by
  ext v
  simp [h v]

/-- On an undamaged instance, `weightedNormDenom` reduces to the weighted initial operative
imbalance $\sum_{v \in V} w_v |q_v - p_v|$. -/
theorem weightedNormDenom_eq_of_isUndamaged {I : SSBRPInstance V L} (h : I.IsUndamaged) :
    I.weightedNormDenom =
      ∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - I.stationInitOper v| := by
  have h0 : ∀ v : V, I.stationInitDam v = 0 := h
  simp [weightedNormDenom_def, h0]

end NormDenom

end SSBRPInstance

namespace SSBRPSolution

variable {V L : Type*} {I : SSBRPInstance V L}

/-- Normalized operative-imbalance objective term with explicit denominator `denom`. -/
noncomputable def imbalanceTerm [Fintype V] [Fintype L] (S : SSBRPSolution I) (denom : ℝ) : ℝ :=
  (∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - S.finalOper v|) / denom *
    I.weightImbalance

/-- Definitional formula for `imbalanceTerm`. -/
theorem imbalanceTerm_def [Fintype V] [Fintype L] (S : SSBRPSolution I) (denom : ℝ) :
    S.imbalanceTerm denom =
      (∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - S.finalOper v|) / denom *
        I.weightImbalance := rfl

/-- Normalized unremoved-damaged-bike objective term with explicit denominator `denom`. -/
noncomputable def damagedTerm [Fintype V] [Fintype L] (S : SSBRPSolution I) (denom : ℝ) : ℝ :=
  (∑ v : V, I.stationWeight v * (S.finalDam v : ℝ)) / denom * I.weightDamaged

/-- Definitional formula for `damagedTerm`. -/
theorem damagedTerm_def [Fintype V] [Fintype L] (S : SSBRPSolution I) (denom : ℝ) :
    S.damagedTerm denom =
      (∑ v : V, I.stationWeight v * (S.finalDam v : ℝ)) / denom * I.weightDamaged := rfl

/-- Normalized total vehicle route-time objective term
$\frac{\sum_{l \in L} t^l}{T \cdot |L|} \gamma_t$. -/
noncomputable def timeTerm [Fintype L] (S : SSBRPSolution I) : ℝ :=
  (∑ l : L, (S.route l).travelTime I) / (I.maxTime * Fintype.card L) * I.weightTime

/-- Definitional formula for `timeTerm`. -/
theorem timeTerm_def [Fintype L] (S : SSBRPSolution I) :
    S.timeTerm =
      (∑ l : L, (S.route l).travelTime I) / (I.maxTime * Fintype.card L) * I.weightTime := rfl

/-- Weighted normalized multi-objective value of solution `S` using `I.weightedNormDenom`. -/
noncomputable def weightedObjective [Fintype V] [Fintype L] (S : SSBRPSolution I) : ℝ :=
  S.imbalanceTerm I.weightedNormDenom + S.damagedTerm I.weightedNormDenom + S.timeTerm

/-- Definitional formula for `weightedObjective`. -/
theorem weightedObjective_def [Fintype V] [Fintype L] (S : SSBRPSolution I) :
    S.weightedObjective =
      S.imbalanceTerm I.weightedNormDenom + S.damagedTerm I.weightedNormDenom + S.timeTerm := rfl

/-- Literal multi-objective value of solution `S` using `I.literalNormDenom`. -/
noncomputable def literalObjective [Fintype V] [Fintype L] (S : SSBRPSolution I) : ℝ :=
  S.imbalanceTerm I.literalNormDenom + S.damagedTerm I.literalNormDenom + S.timeTerm

/-- Definitional formula for `literalObjective`. -/
theorem literalObjective_def [Fintype V] [Fintype L] (S : SSBRPSolution I) :
    S.literalObjective =
      S.imbalanceTerm I.literalNormDenom + S.damagedTerm I.literalNormDenom + S.timeTerm := rfl

/-- When all station weights equal `1`, `weightedObjective` and `literalObjective` coincide. -/
theorem weightedObjective_eq_literalObjective_of_weight_one [Fintype V] [Fintype L]
    (S : SSBRPSolution I) (hw : ∀ v : V, I.stationWeight v = 1) :
    S.weightedObjective = S.literalObjective := by
  rw [weightedObjective_def, literalObjective_def,
    SSBRPInstance.weightedNormDenom_eq_literalNormDenom_of_weight_one hw]

/-- Under well-posedness and nonnegative final damaged counts, `weightedObjective` is
nonnegative. -/
theorem weightedObjective_nonneg [Fintype V] [Fintype L] {S : SSBRPSolution I}
    (hI : I.IsWellPosed) (hdam : ∀ v : V, 0 ≤ S.finalDam v) :
    0 ≤ S.weightedObjective := by
  have hden := I.weightedNormDenom_nonneg hI
  have himb : 0 ≤ S.imbalanceTerm I.weightedNormDenom := by
    rw [imbalanceTerm_def]
    refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) hden) hI.weightImbalance_nonneg
    exact mul_nonneg (hI.stationWeight_nonneg v) (abs_nonneg _)
  have hdamT : 0 ≤ S.damagedTerm I.weightedNormDenom := by
    rw [damagedTerm_def]
    refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) hden) hI.weightDamaged_nonneg
    exact mul_nonneg (hI.stationWeight_nonneg v) (by exact_mod_cast hdam v)
  have htime : 0 ≤ S.timeTerm := by
    rw [timeTerm_def]
    refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun l _ ↦ ?_) ?_) hI.weightTime_nonneg
    · exact (S.route l).travelTime_nonneg hI
    · exact mul_nonneg hI.maxTime_pos.le (Nat.cast_nonneg _)
  rw [weightedObjective_def]
  exact add_nonneg (add_nonneg himb hdamT) htime

/-- On a well-posed instance with `I.weightImbalance = 1`, `I.weightDamaged = 1`, and strictly
positive normalization denominator, the trivial zero-movement solution achieves `weightedObjective`
equal to `1`. -/
theorem weightedObjective_trivial_eq_one [Fintype V] [Fintype L] {I : SSBRPInstance V L}
    (hI : I.IsWellPosed) (hden : 0 < I.weightedNormDenom) (hgd : I.weightImbalance = 1)
    (hga : I.weightDamaged = 1) :
    (trivial I).weightedObjective = 1 := by
  have htime : (trivial I).timeTerm = 0 := by
    simp [timeTerm_def, trivial_travelTime I hI]
  rw [weightedObjective_def, htime, add_zero, imbalanceTerm_def, damagedTerm_def, hgd, hga,
    mul_one, mul_one, ← add_div]
  have hnum : (∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - (trivial I).finalOper v|) +
      (∑ v : V, I.stationWeight v * ((trivial I).finalDam v : ℝ)) = I.weightedNormDenom := by
    simp only [trivial_finalOper, trivial_finalDam, SSBRPInstance.weightedNormDenom_def,
      Int.cast_natCast, ← Finset.sum_add_distrib, ← mul_add]
  rw [hnum, div_self hden.ne']

end SSBRPSolution

/-! ### Concrete non-degenerate benchmark instance (`Fin 3`, `Fin 2`) -/

section SampleInstance

/-- Travel-time matrix for `sampleInstance`. -/
def sampleTravelTime : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => 0
  | none, some ⟨0, _⟩ => 3
  | none, some ⟨1, _⟩ => 4
  | none, some ⟨2, _⟩ => 5
  | some ⟨0, _⟩, none => 3
  | some ⟨0, _⟩, some ⟨0, _⟩ => 0
  | some ⟨0, _⟩, some ⟨1, _⟩ => 2
  | some ⟨0, _⟩, some ⟨2, _⟩ => 4
  | some ⟨1, _⟩, none => 4
  | some ⟨1, _⟩, some ⟨0, _⟩ => 3
  | some ⟨1, _⟩, some ⟨1, _⟩ => 0
  | some ⟨1, _⟩, some ⟨2, _⟩ => 3
  | some ⟨2, _⟩, none => 5
  | some ⟨2, _⟩, some ⟨0, _⟩ => 4
  | some ⟨2, _⟩, some ⟨1, _⟩ => 2
  | some ⟨2, _⟩, some ⟨2, _⟩ => 0

/-- Concrete non-degenerate SSBRP instance on 3 stations (`Fin 3`) and a heterogeneous 2-vehicle
fleet (`Fin 2`, capacities `5` and `3`) with surplus (`0`), deficit (`1`), and balanced-damaged
(`2`) stations, positive depot stock (`2`), and `γ_d = γ_a = γ_t = 1`. -/
def sampleInstance : SSBRPInstance (Fin 3) (Fin 2) where
  travelTime := sampleTravelTime
  depotCap := 30
  depotInitOper := 2
  stationCap := fun
    | ⟨0, _⟩ => 12
    | ⟨1, _⟩ => 12
    | ⟨2, _⟩ => 10
  stationInitOper := fun
    | ⟨0, _⟩ => 8
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 4
  stationInitDam := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
  stationTarget := fun
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 6
    | ⟨2, _⟩ => 4
  stationWeight := fun _ ↦ 1
  vehicleCap := fun
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 3
  maxTime := 20
  weightImbalance := 1
  weightDamaged := 1
  weightTime := 1

/-- `sampleInstance` satisfies all standing well-posedness assumptions. -/
theorem sampleInstance_isWellPosed : sampleInstance.IsWellPosed := by
  refine ⟨?_, ?_, by decide, ?_, ?_, ?_, fun _ ↦ by norm_num [sampleInstance],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    rcases u with _ | u <;> rcases v with _ | v
    · simp [sampleInstance, sampleTravelTime]
    · fin_cases v <;> norm_num [sampleInstance, sampleTravelTime]
    · fin_cases u <;> norm_num [sampleInstance, sampleTravelTime]
    · fin_cases u <;> fin_cases v <;> norm_num [sampleInstance, sampleTravelTime]
  · intro u
    rcases u with _ | u
    · rfl
    · fin_cases u <;> rfl
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro l; fin_cases l <;> decide
  · norm_num [sampleInstance]
  · norm_num [sampleInstance]
  · norm_num [sampleInstance]
  · norm_num [sampleInstance]

/-- `sampleInstance` simultaneously inhabits surplus, deficit, balanced, and damaged station
classes. -/
theorem sampleInstance_allClasses_nonempty :
    sampleInstance.surplusStations.Nonempty ∧
    sampleInstance.deficitStations.Nonempty ∧
    sampleInstance.balancedStations.Nonempty ∧
    sampleInstance.damagedStations.Nonempty := by
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩, ⟨0, ?_⟩⟩ <;>
    simp [sampleInstance, SSBRPInstance.initImbalance_def]

/-- Normalization denominator on `sampleInstance` is `12`. -/
theorem sampleInstance_weightedNormDenom_eq :
    sampleInstance.weightedNormDenom = 12 := by
  simp only [SSBRPInstance.weightedNormDenom_def, Fin.sum_univ_three, sampleInstance]
  norm_num

/-- Normalization denominator on `sampleInstance` is strictly positive. -/
theorem sampleInstance_weightedNormDenom_pos :
    0 < sampleInstance.weightedNormDenom := by
  rw [sampleInstance_weightedNormDenom_eq]
  norm_num

/-- Distinct nodes in `sampleInstance` have strictly positive travel time. -/
theorem sampleInstance_travelTime_pos {u v : Option (Fin 3)} (h : u ≠ v) :
    0 < sampleInstance.travelTime u v := by
  rcases u with _ | u <;> rcases v with _ | v
  · exact absurd rfl h
  · fin_cases v <;> norm_num [sampleInstance, sampleTravelTime]
  · fin_cases u <;> norm_num [sampleInstance, sampleTravelTime]
  · fin_cases u <;> fin_cases v
    · exact absurd rfl h
    · norm_num [sampleInstance, sampleTravelTime]
    · norm_num [sampleInstance, sampleTravelTime]
    · norm_num [sampleInstance, sampleTravelTime]
    · exact absurd rfl h
    · norm_num [sampleInstance, sampleTravelTime]
    · norm_num [sampleInstance, sampleTravelTime]
    · norm_num [sampleInstance, sampleTravelTime]
    · exact absurd rfl h

@[simp, grind =]
theorem sampleTravelTime_none_none : sampleTravelTime none none = 0 := rfl

@[simp, grind =]
theorem sampleTravelTime_none_zero : sampleTravelTime none (some 0) = 3 := rfl

@[simp, grind =]
theorem sampleTravelTime_none_one : sampleTravelTime none (some 1) = 4 := rfl

@[simp, grind =]
theorem sampleTravelTime_none_two : sampleTravelTime none (some 2) = 5 := rfl

@[simp, grind =]
theorem sampleTravelTime_zero_none : sampleTravelTime (some 0) none = 3 := rfl

@[simp, grind =]
theorem sampleTravelTime_zero_zero : sampleTravelTime (some 0) (some 0) = 0 := rfl

@[simp, grind =]
theorem sampleTravelTime_zero_one : sampleTravelTime (some 0) (some 1) = 2 := rfl

@[simp, grind =]
theorem sampleTravelTime_zero_two : sampleTravelTime (some 0) (some 2) = 4 := rfl

@[simp, grind =]
theorem sampleTravelTime_one_none : sampleTravelTime (some 1) none = 4 := rfl

@[simp, grind =]
theorem sampleTravelTime_one_zero : sampleTravelTime (some 1) (some 0) = 3 := rfl

@[simp, grind =]
theorem sampleTravelTime_one_one : sampleTravelTime (some 1) (some 1) = 0 := rfl

@[simp, grind =]
theorem sampleTravelTime_one_two : sampleTravelTime (some 1) (some 2) = 3 := rfl

@[simp, grind =]
theorem sampleTravelTime_two_none : sampleTravelTime (some 2) none = 5 := rfl

@[simp, grind =]
theorem sampleTravelTime_two_zero : sampleTravelTime (some 2) (some 0) = 4 := rfl

@[simp, grind =]
theorem sampleTravelTime_two_one : sampleTravelTime (some 2) (some 1) = 2 := rfl

@[simp, grind =]
theorem sampleTravelTime_two_two : sampleTravelTime (some 2) (some 2) = 0 := rfl

@[simp, grind =]
theorem sampleInstance_travelTime : sampleInstance.travelTime = sampleTravelTime := rfl

@[simp, grind =]
theorem sampleInstance_depotInitOper : sampleInstance.depotInitOper = 2 := rfl

@[simp, grind =]
theorem sampleInstance_stationCap_zero : sampleInstance.stationCap 0 = 12 := rfl

@[simp, grind =]
theorem sampleInstance_stationCap_one : sampleInstance.stationCap 1 = 12 := rfl

@[simp, grind =]
theorem sampleInstance_stationCap_two : sampleInstance.stationCap 2 = 10 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitOper_zero : sampleInstance.stationInitOper 0 = 8 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitOper_one : sampleInstance.stationInitOper 1 = 2 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitOper_two : sampleInstance.stationInitOper 2 = 4 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitDam_zero : sampleInstance.stationInitDam 0 = 1 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitDam_one : sampleInstance.stationInitDam 1 = 2 := rfl

@[simp, grind =]
theorem sampleInstance_stationInitDam_two : sampleInstance.stationInitDam 2 = 2 := rfl

@[simp, grind =]
theorem sampleInstance_stationTarget_zero : sampleInstance.stationTarget 0 = 5 := rfl

@[simp, grind =]
theorem sampleInstance_stationTarget_one : sampleInstance.stationTarget 1 = 6 := rfl

@[simp, grind =]
theorem sampleInstance_stationTarget_two : sampleInstance.stationTarget 2 = 4 := rfl

@[simp, grind =]
theorem sampleInstance_stationWeight (v : Fin 3) : sampleInstance.stationWeight v = 1 := rfl

@[simp, grind =]
theorem sampleInstance_vehicleCap_zero : sampleInstance.vehicleCap 0 = 5 := rfl

@[simp, grind =]
theorem sampleInstance_vehicleCap_one : sampleInstance.vehicleCap 1 = 3 := rfl

@[simp, grind =]
theorem sampleInstance_maxTime : sampleInstance.maxTime = 20 := rfl

@[simp, grind =]
theorem sampleInstance_weightTime : sampleInstance.weightTime = 1 := rfl

/-- Exact station classification sets on `sampleInstance`: `surplusStations = {0}`,
`deficitStations = {1}`, `balancedStations = {2}`, and `damagedStations = {0, 1, 2}`. -/
theorem sampleInstance_stationClasses_eq :
    sampleInstance.surplusStations = {0} ∧
    sampleInstance.deficitStations = {1} ∧
    sampleInstance.balancedStations = {2} ∧
    sampleInstance.damagedStations = {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v; rw [SSBRPInstance.mem_surplusStations_iff, Finset.mem_singleton]
    fin_cases v <;> simp [SSBRPInstance.initImbalance_def]
  · ext v; rw [SSBRPInstance.mem_deficitStations_iff, Finset.mem_singleton]
    fin_cases v <;> simp [SSBRPInstance.initImbalance_def]
  · ext v; rw [SSBRPInstance.mem_balancedStations_iff, Finset.mem_singleton]
    fin_cases v <;> simp [SSBRPInstance.initImbalance_def]
  · ext v; rw [SSBRPInstance.mem_damagedStations_iff]
    fin_cases v <;> simp

end SampleInstance

namespace SSBRPSolution

/-- Contrast witness on a well-posed 3-station, heterogeneous 2-vehicle instance (`Fin 3`,
`Fin 2`) with strictly positive off-diagonal travel times and non-unit station weights `w_v = 2`:
`literalObjective` evaluates to `2` on the zero-movement `trivial` solution whereas
`weightedObjective` evaluates to `1`. -/
theorem literalObjective_trivial_ne_one_witness :
    ∃ (I : SSBRPInstance (Fin 3) (Fin 2)),
      I.IsWellPosed ∧
      (∀ u v : Option (Fin 3), u ≠ v → 0 < I.travelTime u v) ∧
      I.vehicleCap 0 ≠ I.vehicleCap 1 ∧
      I.weightImbalance = 1 ∧ I.weightDamaged = 1 ∧
      0 < I.literalNormDenom ∧ (trivial I).literalObjective = 2 ∧
      (trivial I).weightedObjective = 1 := by
  let I : SSBRPInstance (Fin 3) (Fin 2) :=
    { sampleInstance with
      stationTarget := sampleInstance.stationInitOper
      stationWeight := fun _ ↦ 2 }
  have hwp := sampleInstance_isWellPosed
  have hI : I.IsWellPosed :=
    ⟨hwp.1, hwp.2.1, hwp.2.2.1, hwp.2.2.2.1, hwp.2.2.2.2.1,
      fun v ↦ le_trans (Nat.le_add_right _ _) (hwp.2.2.2.2.1 v),
      fun _ ↦ by norm_num [I], hwp.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.1,
      hwp.2.2.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨I, hI, fun u v h ↦ sampleInstance_travelTime_pos h, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [SSBRPInstance.literalNormDenom_def, Fin.sum_univ_three, I]
    norm_num [sampleInstance]
  · have htime : (trivial I).timeTerm = 0 := by simp [timeTerm_def, trivial_travelTime I hI]
    simp only [literalObjective_def, htime, add_zero, imbalanceTerm_def, damagedTerm_def,
      trivial_finalOper, trivial_finalDam, SSBRPInstance.literalNormDenom_def,
      Fin.sum_univ_three, I]
    norm_num [sampleInstance]
  · refine weightedObjective_trivial_eq_one hI ?_ rfl rfl
    simp only [SSBRPInstance.weightedNormDenom_def, Fin.sum_univ_three, I]
    norm_num [sampleInstance]

end SSBRPSolution

end Papers.arxiv_2407_17635
