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

public import Papers.arxiv_2407_17635.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phase II Optimal Loading Instructions Integer Model (`arXiv:2407.17635v1`)

Formalization of Section `\label{sec:Optimal_Loading_Instructions}` of
Julio-Mario Daza-Escorcia and David Álvarez-Martínez (`arXiv:2407.17635v1`,
`MIC2024-JMD.tex`): the Phase II mixed-integer linear programming
model for optimizing operative and damaged bike loading instructions along a fixed set of routes.

Both the literal formulation `(5)–(22)` (`\label{eq:fo}`–`\label{eq:R22}`) and the sign-corrected
integral formulation (`IsRepairedFeasible` and dock-capacity-safe `IsCapRepairedFeasible`) are
formalized, together with structural consequences, lifting to feasible SSBRP solutions
(`SSBRPSolution.IsFeasible`), and affine and order equivalence with
`SSBRPSolution.weightedObjective` for uniform station weights. Finite-domain existence of optimal
loading plans and named Phase II operators live in `Papers.arxiv_2407_17635.OptimalLoading`, and
concrete counterexamples and optimal solutions on `sampleInstance` are verified in
`Papers.arxiv_2407_17635.LoadingExamples`.

## Main declarations

- **Variables and objective**:
  `Papers.arxiv_2407_17635.LoadingPlan`, `Papers.arxiv_2407_17635.LoadingPlan.leavingOperLoad`,
  `Papers.arxiv_2407_17635.LoadingPlan.leavingDamLoad`,
  `Papers.arxiv_2407_17635.LoadingPlan.nodeOperMove`,
  `Papers.arxiv_2407_17635.LoadingPlan.nodeDamMove`,
  `Papers.arxiv_2407_17635.LoadingPlan.loadingObjective`.
- **Literal Phase II constraints (`\label{eq:cap_veh}`–`\label{eq:R22}`)**:
  `Papers.arxiv_2407_17635.LoadingPlan.IsVehicleBounded`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsDamagedZeroAtDepot`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsStationBounded`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsDepotBounded`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsZeroOnBalancedAndUndamaged`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsLiteralDomain`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsLiteralFeasible`.
- **Literal-model collapse theorems**:
  `Papers.arxiv_2407_17635.LoadingPlan.damMove_eq_zero_of_isLiteralFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.nodeDamMove_eq_zero_of_isLiteralFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.literal_deficit_no_reduction`.
- **Repaired integral Phase II model & solution lifting**:
  `Papers.arxiv_2407_17635.LoadingPlan.IsRepairedDomain`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsStationCapSafe`,
  `Papers.arxiv_2407_17635.LoadingPlan.IsCapRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.damLoadAfter_nonneg_of_isRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution`,
  `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_sum_totalNodeOper`,
  `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_sum_totalNodeDam`,
  `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_isFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.toSSBRPSolution_isFeasible_of_isCapRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.loadingObjective_eq_final_l1`,
  `Papers.arxiv_2407_17635.LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine`,
  `LoadingPlan.weightedObjective_toSSBRPSolution_le_iff_loadingObjective_le`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Optimal_Loading_Instructions}`:

- Objective `\label{eq:fo}`: `loadingObjective`.
- Vehicle capacity & nonnegativity `\label{eq:cap_veh}`–`\label{eq:pos_veh}` and end unloading
  `\label{eq:descarga_buenas_veh}`: `IsVehicleBounded`.
- Damaged unloading at depot `\label{eq:descarga_ave_veh}`: `IsDamagedZeroAtDepot`.
- Station & depot balance `\label{eq:R4}`–`\label{eq:depot}`: `IsStationBounded`,
  `IsDepotBounded`.
- Variable domains `\label{eq:R18a}`–`\label{eq:R22}`: `IsZeroOnBalancedAndUndamaged`,
  `IsLiteralDomain`, `IsRepairedDomain`.

## Formalization Notes

1. Constraint `\label{eq:R19}` specifies $x_i^l \in \mathbb{Z}_+$ for deficit stations
   $v \in V_{def}$, whereas $x_i^l \le 0$ is required to unload operative bikes at deficit stations.
   Every literal feasible plan satisfies $|q_v - \hat{p}_v| \ge |d_v|$ on $V_{def}$
   (`literal_deficit_no_reduction`).
2. Constraint `\label{eq:R20a}` specifies $y_i^l \in \mathbb{Z}_+$ at depot visits $i \in I_0^l$,
   which with `\label{eq:descarga_ave_veh}` ($\sum_{i=1}^j y_i^l = 0$ for $j \in I_0^l$) and
   `\label{eq:R20}`/`\label{eq:R18b}` forces $y_i^l = 0$ at every stop along every closed route
   (`damMove_eq_zero_of_isLiteralFeasible`).
3. Constraint `\label{eq:R22}` relaxes depot operative movements to $x_i^l \in \mathbb{R}$,
   permitting fractional intermediate depot withdrawals/returns even when all station movements
   are integral (witnessed in `Papers.arxiv_2407_17635.LoadingExamples`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

/-- Loading-instruction decision variables for a fixed active fleet `activeFleet : Finset L` and
fixed routes `route : L → VehicleRoute V`. Here `operMove l i` represents $x_i^l \in \mathbb{R}$,
`damMove l i` represents $y_i^l \in \mathbb{Z}$, and `depotReserved l` represents
$w_0^l \in \mathbb{Z}_+$ (the depot operative stock reserved for vehicle $l$). -/
@[ext]
structure LoadingPlan {V L : Type*} (I : SSBRPInstance V L)
    (activeFleet : Finset L) (route : L → VehicleRoute V) where
  /-- Reserved initial depot operative bikes $w_0^l \in \mathbb{Z}_{\ge 0}$ allocated to vehicle
  $l \in \overline{L}$. -/
  depotReserved : L → ℕ
  /-- Operative bikes taken (`> 0`) or left (`< 0`) at visit `i` of route `l`, matching
  $x_i^l \in \mathbb{R}$. -/
  operMove : ∀ l : L, Fin (route l).stops.length → ℝ
  /-- Damaged bikes taken (`> 0`) or left (`< 0`) at visit `i` of route `l`, matching
  $y_i^l \in \mathbb{Z}$. -/
  damMove : ∀ l : L, Fin (route l).stops.length → ℤ

namespace LoadingPlan

variable {V L : Type*} {I : SSBRPInstance V L}
  {activeFleet : Finset L} {route : L → VehicleRoute V}

/-- Leaving operative bike load $z_j^l = \sum_{i \le j} x_i^l$ on vehicle $l$ after stop `j`. -/
def leavingOperLoad (P : LoadingPlan I activeFleet route) (l : L)
    (j : Fin (route l).stops.length) : ℝ :=
  ∑ i ∈ Finset.Iic j, P.operMove l i

/-- Definitional formula for `leavingOperLoad`. -/
theorem leavingOperLoad_def (P : LoadingPlan I activeFleet route) (l : L)
    (j : Fin (route l).stops.length) :
    P.leavingOperLoad l j = ∑ i ∈ Finset.Iic j, P.operMove l i := rfl

/-- Leaving damaged bike load $w_j^l = \sum_{i \le j} y_i^l$ on vehicle $l$ after stop `j`. -/
def leavingDamLoad (P : LoadingPlan I activeFleet route) (l : L)
    (j : Fin (route l).stops.length) : ℤ :=
  ∑ i ∈ Finset.Iic j, P.damMove l i

/-- Definitional formula for `leavingDamLoad`. -/
theorem leavingDamLoad_def (P : LoadingPlan I activeFleet route) (l : L)
    (j : Fin (route l).stops.length) :
    P.leavingDamLoad l j = ∑ i ∈ Finset.Iic j, P.damMove l i := rfl

/-- Total operative movement $\sum_{l \in \overline{L}} \sum_{i \in I_v^l} x_i^l$ at node
`u : Option V`. -/
noncomputable def nodeOperMove (P : LoadingPlan I activeFleet route) (u : Option V) : ℝ :=
  ∑ l ∈ activeFleet, ∑ i ∈ (route l).visitIndices u, P.operMove l i

/-- Definitional formula for `nodeOperMove`. -/
theorem nodeOperMove_def (P : LoadingPlan I activeFleet route) (u : Option V) :
    P.nodeOperMove u = ∑ l ∈ activeFleet, ∑ i ∈ (route l).visitIndices u, P.operMove l i := rfl

/-- Total damaged movement $\sum_{l \in \overline{L}} \sum_{i \in I_v^l} y_i^l$ at node
`u : Option V`. -/
noncomputable def nodeDamMove (P : LoadingPlan I activeFleet route) (u : Option V) : ℤ :=
  ∑ l ∈ activeFleet, ∑ i ∈ (route l).visitIndices u, P.damMove l i

/-- Definitional formula for `nodeDamMove`. -/
theorem nodeDamMove_def (P : LoadingPlan I activeFleet route) (u : Option V) :
    P.nodeDamMove u = ∑ l ∈ activeFleet, ∑ i ∈ (route l).visitIndices u, P.damMove l i := rfl

/-- Zero loading plan for arbitrary `activeFleet` and `route`. -/
def zero (I : SSBRPInstance V L) (activeFleet : Finset L) (route : L → VehicleRoute V) :
    LoadingPlan I activeFleet route where
  depotReserved := fun _ ↦ 0
  operMove := fun _ _ ↦ 0
  damMove := fun _ _ ↦ 0

@[simp, grind =]
theorem zero_depotReserved (l : L) : (zero I activeFleet route).depotReserved l = 0 := rfl

@[simp, grind =]
theorem zero_operMove (l : L) (i : Fin (route l).stops.length) :
    (zero I activeFleet route).operMove l i = 0 := rfl

@[simp, grind =]
theorem zero_damMove (l : L) (i : Fin (route l).stops.length) :
    (zero I activeFleet route).damMove l i = 0 := rfl

@[simp, grind =]
theorem leavingOperLoad_zero (l : L) (j : Fin (route l).stops.length) :
    (zero I activeFleet route).leavingOperLoad l j = 0 := by
  simp [leavingOperLoad_def]

@[simp, grind =]
theorem leavingDamLoad_zero (l : L) (j : Fin (route l).stops.length) :
    (zero I activeFleet route).leavingDamLoad l j = 0 := by
  simp [leavingDamLoad_def]

@[simp, grind =]
theorem nodeOperMove_zero (u : Option V) :
    (zero I activeFleet route).nodeOperMove u = 0 := by
  simp [nodeOperMove_def]

@[simp, grind =]
theorem nodeDamMove_zero (u : Option V) :
    (zero I activeFleet route).nodeDamMove u = 0 := by
  simp [nodeDamMove_def]

/-- Linear loading-instruction objective function:
$$\sum_{v \in V_{spl}} (d_v - \sum_{l \in \overline{L}} \sum_{i \in I_v^l} x_i^l)
  - \sum_{v \in V_{def}} (d_v - \sum_{l \in \overline{L}} \sum_{i \in I_v^l} x_i^l)
  + \sum_{v \in V_{dam}} (a_v - \sum_{l \in \overline{L}} \sum_{i \in I_v^l} y_i^l).$$ -/
noncomputable def loadingObjective [Fintype V] (P : LoadingPlan I activeFleet route) : ℝ :=
  (∑ v ∈ I.surplusStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) -
  (∑ v ∈ I.deficitStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) +
  (∑ v ∈ I.damagedStations, ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v)))

/-- Definitional formula for `loadingObjective`. -/
theorem loadingObjective_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.loadingObjective =
      (∑ v ∈ I.surplusStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) -
      (∑ v ∈ I.deficitStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) +
      (∑ v ∈ I.damagedStations, ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v))) := rfl

/-! ### Literal Phase II MILP Constraints (`\label{eq:cap_veh}`–`\label{eq:R22}`) -/

/-- Vehicle capacity, prefix-load nonnegativity, and final operative unloading: for every active
vehicle $l \in \overline{L}$, prefix loads satisfy $0 \le z_j^l$ and $z_j^l + w_j^l \le k^l$ for
all $j < n^l - 1$, and all operative bikes are unloaded at the final stop $n^l - 1$. -/
def IsVehicleBounded (P : LoadingPlan I activeFleet route) : Prop :=
  ∀ l ∈ activeFleet,
    (∀ j : Fin (route l).stops.length, j.1 < (route l).stops.length - 1 →
      P.leavingOperLoad l j + (P.leavingDamLoad l j : ℝ) ≤ I.vehicleCap l ∧
      0 ≤ P.leavingOperLoad l j) ∧
    (∀ hpos : 0 < (route l).stops.length,
      P.operMove l ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ =
        - ∑ i ∈ Finset.univ.filter (fun i : Fin (route l).stops.length ↦
          i.1 < (route l).stops.length - 1), P.operMove l i)

/-- Definitional formula for `IsVehicleBounded`. -/
theorem isVehicleBounded_def (P : LoadingPlan I activeFleet route) :
    P.IsVehicleBounded =
      (∀ l ∈ activeFleet,
        (∀ j : Fin (route l).stops.length, j.1 < (route l).stops.length - 1 →
          P.leavingOperLoad l j + (P.leavingDamLoad l j : ℝ) ≤ I.vehicleCap l ∧
          0 ≤ P.leavingOperLoad l j) ∧
        (∀ hpos : 0 < (route l).stops.length,
          P.operMove l ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin (route l).stops.length ↦
              i.1 < (route l).stops.length - 1), P.operMove l i)) := rfl

@[simp, grind =]
theorem isVehicleBounded_iff (P : LoadingPlan I activeFleet route) :
    P.IsVehicleBounded ↔
      ∀ l ∈ activeFleet,
        (∀ j : Fin (route l).stops.length, j.1 < (route l).stops.length - 1 →
          P.leavingOperLoad l j + (P.leavingDamLoad l j : ℝ) ≤ I.vehicleCap l ∧
          0 ≤ P.leavingOperLoad l j) ∧
        (∀ hpos : 0 < (route l).stops.length,
          P.operMove l ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin (route l).stops.length ↦
              i.1 < (route l).stops.length - 1), P.operMove l i) := Iff.rfl

/-- Cumulative damaged bike load on each active vehicle equals `0` at every depot visit
$j \in I_0^l$. -/
def IsDamagedZeroAtDepot (P : LoadingPlan I activeFleet route) : Prop :=
  ∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none, P.leavingDamLoad l j = 0

/-- Definitional formula for `IsDamagedZeroAtDepot`. -/
theorem isDamagedZeroAtDepot_def (P : LoadingPlan I activeFleet route) :
    P.IsDamagedZeroAtDepot =
      (∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none, P.leavingDamLoad l j = 0) := rfl

@[simp, grind =]
theorem isDamagedZeroAtDepot_iff (P : LoadingPlan I activeFleet route) :
    P.IsDamagedZeroAtDepot ↔
      ∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none, P.leavingDamLoad l j = 0 := Iff.rfl

/-- Station operative imbalance and damaged-bike supply bounds across `surplusStations`,
`deficitStations`, and `damagedStations`. -/
def IsStationBounded [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  (∀ v ∈ I.surplusStations, P.nodeOperMove (some v) ≤ I.initImbalance v) ∧
  (∀ v ∈ I.deficitStations, (I.initImbalance v : ℝ) ≤ P.nodeOperMove (some v)) ∧
  (∀ v ∈ I.damagedStations, P.nodeDamMove (some v) ≤ I.stationInitDam v)

/-- Definitional formula for `IsStationBounded`. -/
theorem isStationBounded_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsStationBounded =
      ((∀ v ∈ I.surplusStations, P.nodeOperMove (some v) ≤ I.initImbalance v) ∧
      (∀ v ∈ I.deficitStations, (I.initImbalance v : ℝ) ≤ P.nodeOperMove (some v)) ∧
      (∀ v ∈ I.damagedStations, P.nodeDamMove (some v) ≤ I.stationInitDam v)) := rfl

@[simp, grind =]
theorem isStationBounded_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsStationBounded ↔
      (∀ v ∈ I.surplusStations, P.nodeOperMove (some v) ≤ I.initImbalance v) ∧
      (∀ v ∈ I.deficitStations, (I.initImbalance v : ℝ) ≤ P.nodeOperMove (some v)) ∧
      (∀ v ∈ I.damagedStations, P.nodeDamMove (some v) ≤ I.stationInitDam v) := Iff.rfl

/-- Depot stock bounds: reserved depot bikes sum to at most $p_o$, and each depot stop withdrawal
$x_j^l$ respects remaining reserved stock $w_0^l - \sum_{i \in I_0^l, i < j} x_i^l$. -/
def IsDepotBounded (P : LoadingPlan I activeFleet route) : Prop :=
  (∑ l ∈ activeFleet, P.depotReserved l) ≤ I.depotInitOper ∧
  ∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none,
    P.operMove l j ≤
      (P.depotReserved l : ℝ) -
        ∑ i ∈ (route l).visitIndices none with i.1 < j.1, P.operMove l i

/-- Definitional formula for `IsDepotBounded`. -/
theorem isDepotBounded_def (P : LoadingPlan I activeFleet route) :
    P.IsDepotBounded =
      ((∑ l ∈ activeFleet, P.depotReserved l) ≤ I.depotInitOper ∧
      ∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none,
        P.operMove l j ≤
          (P.depotReserved l : ℝ) -
            ∑ i ∈ (route l).visitIndices none with i.1 < j.1, P.operMove l i) := rfl

@[simp, grind =]
theorem isDepotBounded_iff (P : LoadingPlan I activeFleet route) :
    P.IsDepotBounded ↔
      (∑ l ∈ activeFleet, P.depotReserved l) ≤ I.depotInitOper ∧
      ∀ l ∈ activeFleet, ∀ j ∈ (route l).visitIndices none,
        P.operMove l j ≤
          (P.depotReserved l : ℝ) -
            ∑ i ∈ (route l).visitIndices none with i.1 < j.1, P.operMove l i := Iff.rfl

/-- Zero-movement constraints on balanced stations (`operMove = 0`) and undamaged stations
(`damMove = 0`). -/
def IsZeroOnBalancedAndUndamaged [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  (∀ l ∈ activeFleet, ∀ v ∈ I.balancedStations,
    ∀ i ∈ (route l).visitIndices (some v), P.operMove l i = 0) ∧
  (∀ l ∈ activeFleet, ∀ v : V, v ∉ I.damagedStations →
    ∀ i ∈ (route l).visitIndices (some v), P.damMove l i = 0)

/-- Definitional formula for `IsZeroOnBalancedAndUndamaged`. -/
theorem isZeroOnBalancedAndUndamaged_def [Fintype V]
    (P : LoadingPlan I activeFleet route) :
    P.IsZeroOnBalancedAndUndamaged =
      ((∀ l ∈ activeFleet, ∀ v ∈ I.balancedStations,
        ∀ i ∈ (route l).visitIndices (some v), P.operMove l i = 0) ∧
      (∀ l ∈ activeFleet, ∀ v : V, v ∉ I.damagedStations →
        ∀ i ∈ (route l).visitIndices (some v), P.damMove l i = 0)) := rfl

@[simp, grind =]
theorem isZeroOnBalancedAndUndamaged_iff [Fintype V]
    (P : LoadingPlan I activeFleet route) :
    P.IsZeroOnBalancedAndUndamaged ↔
      (∀ l ∈ activeFleet, ∀ v ∈ I.balancedStations,
        ∀ i ∈ (route l).visitIndices (some v), P.operMove l i = 0) ∧
      (∀ l ∈ activeFleet, ∀ v : V, v ∉ I.damagedStations →
        ∀ i ∈ (route l).visitIndices (some v), P.damMove l i = 0) := Iff.rfl

/-- Literal variable-domain and sign constraints: station operative movements are nonnegative
integers on both $V_{spl}$ and $V_{def}$, and damaged movements are nonnegative integers on both
$V_{dam}$ and depot visits $I_0^l$. -/
def IsLiteralDomain [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  (∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
    ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
  (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
    ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
  (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
    ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
  (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, 0 ≤ P.damMove l i)

/-- Definitional formula for `IsLiteralDomain`. -/
theorem isLiteralDomain_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsLiteralDomain =
      ((∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
        ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, 0 ≤ P.damMove l i)) := rfl

@[simp, grind =]
theorem isLiteralDomain_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsLiteralDomain ↔
      (∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
        ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, 0 ≤ P.damMove l i) := Iff.rfl

/-- Complete literal loading-model feasibility predicate combining `IsVehicleBounded`,
`IsDamagedZeroAtDepot`, `IsStationBounded`, `IsDepotBounded`, `IsZeroOnBalancedAndUndamaged`, and
`IsLiteralDomain`. -/
def IsLiteralFeasible [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
  P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsLiteralDomain

/-- Definitional formula for `IsLiteralFeasible`. -/
theorem isLiteralFeasible_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsLiteralFeasible =
      (P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
      P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsLiteralDomain) := rfl

@[simp, grind =]
theorem isLiteralFeasible_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsLiteralFeasible ↔
      P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
      P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsLiteralDomain := Iff.rfl

/-- Repaired sign and integrality constraints:
- unloading operative bikes at deficit stations ($x_i^l \in \mathbb{Z}_{\le 0}$);
- unloading damaged bikes at depot visits ($y_i^l \in \mathbb{Z}_{\le 0}$);
- integral depot operative movements ($x_i^l \in \mathbb{Z}$). -/
def IsRepairedDomain [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  (∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
    ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
  (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
    ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = - (n : ℝ)) ∧
  (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
    ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
  (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, P.damMove l i ≤ 0) ∧
  (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, ∃ z : ℤ, P.operMove l i = z)

/-- Definitional formula for `IsRepairedDomain`. -/
theorem isRepairedDomain_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsRepairedDomain =
      ((∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = - (n : ℝ)) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
        ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, P.damMove l i ≤ 0) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, ∃ z : ℤ, P.operMove l i = z)) := rfl

@[simp, grind =]
theorem isRepairedDomain_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsRepairedDomain ↔
      (∀ l ∈ activeFleet, ∀ v ∈ I.surplusStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = n) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.deficitStations,
        ∀ i ∈ (route l).visitIndices (some v), ∃ n : ℕ, P.operMove l i = - (n : ℝ)) ∧
      (∀ l ∈ activeFleet, ∀ v ∈ I.damagedStations,
        ∀ i ∈ (route l).visitIndices (some v), 0 ≤ P.damMove l i) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, P.damMove l i ≤ 0) ∧
      (∀ l ∈ activeFleet, ∀ i ∈ (route l).visitIndices none, ∃ z : ℤ, P.operMove l i = z) := Iff.rfl

/-- Repaired integral loading-model feasibility (`IsRepairedFeasible`). -/
def IsRepairedFeasible [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
  P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsRepairedDomain

/-- Definitional formula for `IsRepairedFeasible`. -/
theorem isRepairedFeasible_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsRepairedFeasible =
      (P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
      P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsRepairedDomain) := rfl

@[simp, grind =]
theorem isRepairedFeasible_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsRepairedFeasible ↔
      P.IsVehicleBounded ∧ P.IsDamagedZeroAtDepot ∧ P.IsStationBounded ∧
      P.IsDepotBounded ∧ P.IsZeroOnBalancedAndUndamaged ∧ P.IsRepairedDomain := Iff.rfl

/-- Linear post-repositioning station-dock capacity constraint
$(p_v - \sum_{l, i \in I_v^l} x_i^l) + (a_v - \sum_{l, i \in I_v^l} y_i^l) \le c_v$ across all
stations $v \in V$. -/
def IsStationCapSafe (P : LoadingPlan I activeFleet route) : Prop :=
  ∀ v : V,
    ((I.stationInitOper v : ℝ) - P.nodeOperMove (some v)) +
      ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v)) ≤ I.stationCap v

/-- Definitional formula for `IsStationCapSafe`. -/
theorem isStationCapSafe_def (P : LoadingPlan I activeFleet route) :
    P.IsStationCapSafe =
      (∀ v : V,
        ((I.stationInitOper v : ℝ) - P.nodeOperMove (some v)) +
          ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v)) ≤ I.stationCap v) := rfl

@[simp, grind =]
theorem isStationCapSafe_iff (P : LoadingPlan I activeFleet route) :
    P.IsStationCapSafe ↔
      ∀ v : V,
        ((I.stationInitOper v : ℝ) - P.nodeOperMove (some v)) +
          ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v)) ≤ I.stationCap v := Iff.rfl

/-- Dock-capacity-coupled repaired Phase II feasibility (`IsRepairedFeasible ∧ IsStationCapSafe`),
guaranteeing unconditional lifting to `SSBRPSolution.IsFeasible`. -/
def IsCapRepairedFeasible [Fintype V] (P : LoadingPlan I activeFleet route) : Prop :=
  P.IsRepairedFeasible ∧ P.IsStationCapSafe

/-- Definitional formula for `IsCapRepairedFeasible`. -/
theorem isCapRepairedFeasible_def [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsCapRepairedFeasible = (P.IsRepairedFeasible ∧ P.IsStationCapSafe) := rfl

@[simp, grind =]
theorem isCapRepairedFeasible_iff [Fintype V] (P : LoadingPlan I activeFleet route) :
    P.IsCapRepairedFeasible ↔ P.IsRepairedFeasible ∧ P.IsStationCapSafe := Iff.rfl

/-- `zero` is repaired-feasible for any instance and routes. -/
theorem zero_isRepairedFeasible [Fintype V] :
    (zero I activeFleet route).IsRepairedFeasible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l _
    refine ⟨fun j _ ↦ ?_, fun hpos ↦ ?_⟩
    · simp only [leavingOperLoad_zero, leavingDamLoad_zero, Int.cast_zero, add_zero]
      exact ⟨Nat.cast_nonneg _, le_rfl⟩
    · simp [zero]
  · intro l _ j _
    simp
  · refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v _ ↦ ?_⟩
    · rw [SSBRPInstance.mem_surplusStations_iff] at hv
      simp only [nodeOperMove_zero]
      exact_mod_cast hv.le
    · rw [SSBRPInstance.mem_deficitStations_iff] at hv
      simp only [nodeOperMove_zero]
      exact_mod_cast hv.le
    · simp [nodeDamMove_zero]
  · refine ⟨by simp, fun l _ j _ ↦ by simp⟩
  · exact ⟨fun l _ v _ i _ ↦ rfl, fun l _ v _ i _ ↦ rfl⟩
  · refine ⟨fun l _ v _ i _ ↦ ⟨0, by simp⟩, fun l _ v _ i _ ↦ ⟨0, by simp⟩,
      fun l _ v _ i _ ↦ by simp, fun l _ i _ ↦ by simp, fun l _ i _ ↦ ⟨0, by simp⟩⟩

/-- `zero` satisfies `IsCapRepairedFeasible` whenever `I.IsWellPosed`. -/
theorem zero_isCapRepairedFeasible [Fintype V] (hI : I.IsWellPosed) :
    (zero I activeFleet route).IsCapRepairedFeasible := by
  refine ⟨zero_isRepairedFeasible, fun v ↦ ?_⟩
  simp only [nodeOperMove_zero, nodeDamMove_zero, Int.cast_zero, sub_zero]
  exact_mod_cast hI.stationInit_le_cap v

/-! ### Structural Analysis and Literal-Model Discrepancies -/

/-- Under `IsLiteralFeasible`, every damaged-bike movement `damMove l i` is forced to `0` along
every closed active route. -/
theorem damMove_eq_zero_of_isLiteralFeasible [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsLiteralFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {l : L} (hl : l ∈ activeFleet) (i : Fin (route l).stops.length) :
    P.damMove l i = 0 := by
  rcases hP with ⟨_, hdam0, _, _, hzero, hdom⟩
  have hnonneg : ∀ j : Fin (route l).stops.length, 0 ≤ P.damMove l j := by
    intro j
    rcases hst : (route l).stops[j] with _ | v
    · exact hdom.2.2.2 l hl j ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
    · by_cases hv : v ∈ I.damagedStations
      · exact hdom.2.2.1 l hl v hv j ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
      · exact le_of_eq
          (hzero.2 l hl v hv j ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)).symm
  have hend := (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).2
  have hsum : (∑ j ∈ Finset.univ, P.damMove l j) = 0 := by
    have hlev := hdam0 l hl ⟨(route l).stops.length - 1, by
      have := (hclosed l hl).1; omega⟩ hend
    rw [leavingDamLoad_def] at hlev
    have hIic : Finset.Iic (⟨(route l).stops.length - 1, by
        have := (hclosed l hl).1; omega⟩ : Fin (route l).stops.length) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
      have := j.isLt; omega
    rwa [hIic] at hlev
  exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j) |>.mp hsum i (Finset.mem_univ i)

/-- Corollary of `damMove_eq_zero_of_isLiteralFeasible`: in any literal feasible plan, zero
damaged bikes are removed (`nodeDamMove (some v) = 0` for all stations `v`). -/
theorem nodeDamMove_eq_zero_of_isLiteralFeasible [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsLiteralFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) (v : V) :
    P.nodeDamMove (some v) = 0 := by
  rw [nodeDamMove_def]
  refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  exact damMove_eq_zero_of_isLiteralFeasible hP hclosed hl i

/-- Under `IsLiteralFeasible`, every deficit station $v \in V_{def}$ receives nonnegative net
operative removal `0 ≤ P.nodeOperMove (some v)`, so its residual deficit cannot shrink below
`|I.initImbalance v|`. -/
theorem literal_deficit_no_reduction [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsLiteralFeasible)
    {v : V} (hv : v ∈ I.deficitStations) :
    0 ≤ P.nodeOperMove (some v) ∧
      |(I.initImbalance v : ℝ)| ≤ |(I.initImbalance v : ℝ) - P.nodeOperMove (some v)| := by
  have hnonneg : 0 ≤ P.nodeOperMove (some v) := by
    rw [nodeOperMove_def]
    refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨n, hn⟩ := hP.2.2.2.2.2.2.1 l hl v hv i hi
    rw [hn]
    exact Nat.cast_nonneg n
  have hd : (I.initImbalance v : ℝ) < 0 := by
    rw [SSBRPInstance.mem_deficitStations_iff] at hv
    exact_mod_cast hv
  have hdiff : (I.initImbalance v : ℝ) - P.nodeOperMove (some v) < 0 := by linarith
  refine ⟨hnonneg, ?_⟩
  rw [abs_of_neg hd, abs_of_neg hdiff]
  linarith

/-! ### Repaired Model Properties, Solution Lifting, and Optimality -/

/-- Under `IsRepairedFeasible`, every prefix damaged load `leavingDamLoad l j` is automatically
nonnegative along every closed active route: between consecutive depot stops (where load equals
`0`), all station damaged movements are nonnegative. -/
theorem damLoadAfter_nonneg_of_isRepairedFeasible [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {l : L} (hl : l ∈ activeFleet) (j : Fin (route l).stops.length) :
    0 ≤ P.leavingDamLoad l j := by
  have hdam0 := hP.2.1 l hl
  have hzero := hP.2.2.2.2.1.2 l hl
  have hdom := hP.2.2.2.2.2
  let zeroIdx : Fin (route l).stops.length := ⟨0, by have := (hclosed l hl).1; omega⟩
  have h0depot : zeroIdx ∈ (route l).visitIndices none :=
    (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).1
  let depotPred := (route l).visitIndices none |>.filter fun k ↦ k ≤ j
  have hne : depotPred.Nonempty := ⟨zeroIdx, Finset.mem_filter.mpr
    ⟨h0depot, Fin.le_def.mpr (Nat.zero_le j.1)⟩⟩
  let k0 : Fin (route l).stops.length := depotPred.max' hne
  have hk0_mem : k0 ∈ depotPred := Finset.max'_mem depotPred hne
  have hk0_depot : k0 ∈ (route l).visitIndices none := (Finset.mem_filter.mp hk0_mem).1
  have hk0_le : k0 ≤ j := (Finset.mem_filter.mp hk0_mem).2
  have hk0_load : P.leavingDamLoad l k0 = 0 := hdam0 k0 hk0_depot
  have hsplit : P.leavingDamLoad l j =
      P.leavingDamLoad l k0 + ∑ i ∈ Finset.Ioc k0 j, P.damMove l i := by
    simp only [leavingDamLoad_def]
    have hdisj : Disjoint (Finset.Iic k0) (Finset.Ioc k0 j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact absurd (Finset.mem_Ioc.mp hx2).1 (not_lt_of_ge (Finset.mem_Iic.mp hx1))
    have hunion : Finset.Iic k0 ∪ Finset.Ioc k0 j = Finset.Iic j :=
      Finset.Iic_union_Ioc_eq_Iic hk0_le
    rw [← Finset.sum_union hdisj, hunion]
  rw [hk0_load, zero_add] at hsplit
  rw [hsplit]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hi_gt : k0 < i := (Finset.mem_Ioc.mp hi).1
  have hi_le : i ≤ j := (Finset.mem_Ioc.mp hi).2
  have hi_not_depot : i ∉ (route l).visitIndices none := by
    intro hi_dep
    have hi_pred : i ∈ depotPred := Finset.mem_filter.mpr ⟨hi_dep, hi_le⟩
    have hi_le_k0 : i ≤ k0 := Finset.le_max' depotPred i hi_pred
    exact absurd hi_gt (not_lt_of_ge hi_le_k0)
  rcases hst : (route l).stops[i] with _ | v
  · exact absurd ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst) hi_not_depot
  · by_cases hv : v ∈ I.damagedStations
    · exact hdom.2.2.1 l hl v hv i ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
    · exact le_of_eq (hzero v hv i ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)).symm

/-- Integer operative movement extracted from an `IsRepairedFeasible` loading plan. -/
noncomputable def operMoveInt (P : LoadingPlan I activeFleet route)
    (l : L) (i : Fin (route l).stops.length) : ℤ := by
  classical exact if h : ∃ z : ℤ, P.operMove l i = z then Classical.choose h else 0

/-- Under `IsRepairedFeasible`, every active vehicle's `operMove l i` equals
`(operMoveInt l i : ℝ)`. -/
theorem operMove_eq_operMoveInt [Fintype V] {P : LoadingPlan I activeFleet route}
    (hP : P.IsRepairedFeasible) {l : L} (hl : l ∈ activeFleet)
    (i : Fin (route l).stops.length) :
    P.operMove l i = (P.operMoveInt l i : ℝ) := by
  classical
  have hzero := hP.2.2.2.2.1.1
  have hdom := hP.2.2.2.2.2
  have hex : ∃ z : ℤ, P.operMove l i = z := by
    rcases hst : (route l).stops[i] with _ | v
    · exact hdom.2.2.2.2 l hl i ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
    · rcases lt_trichotomy (I.initImbalance v) 0 with hd | hd | hd
      · have hv : v ∈ I.deficitStations := (SSBRPInstance.mem_deficitStations_iff _ _).mpr hd
        obtain ⟨n, hn⟩ := hdom.2.1 l hl v hv i
          ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
        exact ⟨-(n : ℤ), by push_cast; exact hn⟩
      · have hv : v ∈ I.balancedStations := (SSBRPInstance.mem_balancedStations_iff _ _).mpr hd
        exact ⟨0, by simp [hzero l hl v hv i
          ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)]⟩
      · have hv : v ∈ I.surplusStations := (SSBRPInstance.mem_surplusStations_iff _ _).mpr hd
        obtain ⟨n, hn⟩ := hdom.1 l hl v hv i
          ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
        exact ⟨n, by push_cast; exact hn⟩
  have hval : P.operMoveInt l i = Classical.choose hex := by
    simp [operMoveInt, hex]
  rw [hval]
  exact Classical.choose_spec hex

/-- Conservation of total operative movements along a closed active route with final unloading:
`∑ i, P.operMove l i = 0`. -/
private lemma sum_route_operMove_eq_zero_of_isVehicleBounded
    {P : LoadingPlan I activeFleet route} (hvb : P.IsVehicleBounded)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) {l : L} (hl : l ∈ activeFleet) :
    (∑ i : Fin (route l).stops.length, P.operMove l i) = 0 := by
  have hpos : 0 < (route l).stops.length := by have := (hclosed l hl).1; omega
  have hend := (hvb l hl).2 hpos
  let prev := Finset.univ.filter (fun i : Fin (route l).stops.length ↦
    i.1 < (route l).stops.length - 1)
  let lastIdx : Fin (route l).stops.length :=
    ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩
  have huniv : Finset.univ = insert lastIdx prev := by
    ext i
    simp only [prev, lastIdx, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
      true_and, Fin.ext_iff, true_iff]
    have hi := i.isLt
    omega
  have hnotmem : lastIdx ∉ prev := by
    simp [prev, lastIdx]
  rw [huniv, Finset.sum_insert hnotmem, hend, neg_add_cancel]

/-- Depot stock conservation bound for `IsDepotBounded`: along every closed active route `l`,
net depot withdrawals `∑ i ∈ visitIndices none, P.operMove l i` are bounded above by
`P.depotReserved l`. -/
theorem depot_withdrawal_le_reserved_of_isDepotBounded
    {P : LoadingPlan I activeFleet route} (hdep : P.IsDepotBounded)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) {l : L} (hl : l ∈ activeFleet) :
    (∑ i ∈ (route l).visitIndices none, P.operMove l i) ≤ P.depotReserved l := by
  have hpos : 0 < (route l).stops.length := by have := (hclosed l hl).1; omega
  let lastIdx : Fin (route l).stops.length :=
    ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hlast_mem : lastIdx ∈ (route l).visitIndices none :=
    (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).2
  have hbound := hdep.2 l hl lastIdx hlast_mem
  have hsplit : (route l).visitIndices none =
      insert lastIdx ((route l).visitIndices none |>.filter fun i ↦ i.1 < lastIdx.1) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff, lastIdx]
    constructor
    · intro hi
      have hlt := i.isLt
      rcases eq_or_lt_of_le (show i.1 ≤ (route l).stops.length - 1 by omega) with heq | hlt'
      · exact Or.inl heq
      · exact Or.inr ⟨hi, hlt'⟩
    · rintro (heq | ⟨hi, _⟩)
      · convert hlast_mem using 1; exact Fin.ext heq
      · exact hi
  rw [hsplit, Finset.sum_insert]
  · linarith
  · simp [lastIdx]

/-- Route selected for vehicle `l` when lifting `LoadingPlan` to `SSBRPSolution`. -/
noncomputable def liftedRoute (route : L → VehicleRoute V) (l : L) : VehicleRoute V := by
  classical exact if l ∈ activeFleet then route l else ⟨[none, none]⟩

@[simp, grind =]
theorem liftedRoute_of_mem {l : L} (hl : l ∈ activeFleet) :
    liftedRoute (activeFleet := activeFleet) route l = route l := by
  classical simp [liftedRoute, hl]

@[simp, grind =]
theorem liftedRoute_of_notMem {l : L} (hl : l ∉ activeFleet) :
    liftedRoute (activeFleet := activeFleet) route l = ⟨[none, none]⟩ := by
  classical simp [liftedRoute, hl]

/-- On the full fleet `Finset.univ`, `liftedRoute` returns `route l` identically. -/
theorem liftedRoute_univ [Fintype L] (route : L → VehicleRoute V) (l : L) :
    liftedRoute (activeFleet := (Finset.univ : Finset L)) route l = route l :=
  liftedRoute_of_mem (Finset.mem_univ l)

/-- Loading instruction selected for vehicle `l` when lifting `LoadingPlan` to `SSBRPSolution`. -/
noncomputable def liftedLoading (P : LoadingPlan I activeFleet route) (l : L) :
    VehicleLoading (liftedRoute (activeFleet := activeFleet) route l).stops.length := by
  classical
  exact
    if hl : l ∈ activeFleet then
      { oper := fun i ↦ P.operMoveInt l (Fin.cast (by simp [hl]) i)
        dam := fun i ↦ P.damMove l (Fin.cast (by simp [hl]) i) }
    else
      { oper := fun _ ↦ 0
        dam := fun _ ↦ 0 }

/-- Lift a loading plan `P` on `activeFleet` to a full `SSBRPSolution I` (assigning `[none, none]`
with zero loading to inactive vehicles $l \notin \overline{L}$). -/
noncomputable def toSSBRPSolution (P : LoadingPlan I activeFleet route) : SSBRPSolution I where
  route := liftedRoute (activeFleet := activeFleet) route
  loading := P.liftedLoading

/-- Route projection for `toSSBRPSolution`. -/
theorem toSSBRPSolution_route (P : LoadingPlan I activeFleet route) :
    P.toSSBRPSolution.route = liftedRoute (activeFleet := activeFleet) route := rfl

@[simp, grind =]
theorem toSSBRPSolution_route_univ [Fintype L] (P : LoadingPlan I (Finset.univ : Finset L) route) :
    P.toSSBRPSolution.route = route := by
  ext l : 1
  exact liftedRoute_univ route l

private lemma liftedLoading_oper_active
    (P : LoadingPlan I activeFleet route) {l : L} (hl : l ∈ activeFleet)
    (i : Fin (liftedRoute (activeFleet := activeFleet) route l).stops.length) :
    (P.liftedLoading l).oper i = P.operMoveInt l (Fin.cast (by simp [hl]) i) := by
  classical simp [liftedLoading, hl]

private lemma liftedLoading_dam_active
    (P : LoadingPlan I activeFleet route) {l : L} (hl : l ∈ activeFleet)
    (i : Fin (liftedRoute (activeFleet := activeFleet) route l).stops.length) :
    (P.liftedLoading l).dam i = P.damMove l (Fin.cast (by simp [hl]) i) := by
  classical simp [liftedLoading, hl]

private lemma liftedLoading_oper_inactive
    (P : LoadingPlan I activeFleet route) {l : L} (hl : l ∉ activeFleet)
    (i : Fin (liftedRoute (activeFleet := activeFleet) route l).stops.length) :
    (P.liftedLoading l).oper i = 0 := by
  classical simp [liftedLoading, hl]

private lemma liftedLoading_dam_inactive
    (P : LoadingPlan I activeFleet route) {l : L} (hl : l ∉ activeFleet)
    (i : Fin (liftedRoute (activeFleet := activeFleet) route l).stops.length) :
    (P.liftedLoading l).dam i = 0 := by
  classical simp [liftedLoading, hl]

/-- Sum of `totalNodeOper` across the fleet for `P.toSSBRPSolution` equals `P.nodeOperMove u`. -/
theorem toSSBRPSolution_sum_totalNodeOper [Fintype V] [Fintype L]
    {P : LoadingPlan I activeFleet route}
    (hP : P.IsRepairedFeasible) (u : Option V) :
    ((∑ l : L, (P.toSSBRPSolution.loading l).totalNodeOper
      (r := P.toSSBRPSolution.route l) u : ℤ) : ℝ) = P.nodeOperMove u := by
  rw [nodeOperMove_def]
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ activeFleet)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    change ((∑ i ∈ (liftedRoute (activeFleet := activeFleet) route l).visitIndices u,
      (P.liftedLoading l).oper i : ℤ) : ℝ) = ∑ i ∈ (route l).visitIndices u, P.operMove l i
    push_cast
    have hlen : (liftedRoute (activeFleet := activeFleet) route l).stops.length =
        (route l).stops.length := by simp [hl]
    refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [VehicleRoute.mem_visitIndices_iff] at hi ⊢
      have hst : (liftedRoute (activeFleet := activeFleet) route l).stops = (route l).stops := by
        simp [hl]
      simpa [hst] using hi
    · intro i _ j _ hij
      exact Fin.ext (by simpa [Fin.ext_iff] using hij)
    · intro b hb
      refine ⟨Fin.cast hlen.symm b, ?_, by ext; simp⟩
      rw [VehicleRoute.mem_visitIndices_iff] at hb ⊢
      have hst : (liftedRoute (activeFleet := activeFleet) route l).stops = (route l).stops := by
        simp [hl]
      simpa [hst] using hb
    · intro i _
      rw [P.liftedLoading_oper_active hl i]
      exact (P.operMove_eq_operMoveInt hP hl (Fin.cast hlen i)).symm
  · intro l _ hl
    have h0 : (P.toSSBRPSolution.loading l).totalNodeOper
        (r := P.toSSBRPSolution.route l) u = 0 := by
      rw [VehicleLoading.totalNodeOper_def]
      exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_oper_inactive hl i
    simp [h0]

/-- Sum of `totalNodeDam` across the fleet for `P.toSSBRPSolution` equals `P.nodeDamMove u`. -/
theorem toSSBRPSolution_sum_totalNodeDam [Fintype L]
    {P : LoadingPlan I activeFleet route} (u : Option V) :
    (∑ l : L, (P.toSSBRPSolution.loading l).totalNodeDam
      (r := P.toSSBRPSolution.route l) u) = P.nodeDamMove u := by
  rw [nodeDamMove_def]
  rw [← Finset.sum_subset (Finset.subset_univ activeFleet)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    change (∑ i ∈ (liftedRoute (activeFleet := activeFleet) route l).visitIndices u,
      (P.liftedLoading l).dam i) = ∑ i ∈ (route l).visitIndices u, P.damMove l i
    have hlen : (liftedRoute (activeFleet := activeFleet) route l).stops.length =
        (route l).stops.length := by simp [hl]
    refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [VehicleRoute.mem_visitIndices_iff] at hi ⊢
      have hst : (liftedRoute (activeFleet := activeFleet) route l).stops = (route l).stops := by
        simp [hl]
      simpa [hst] using hi
    · intro i _ j _ hij
      exact Fin.ext (by simpa [Fin.ext_iff] using hij)
    · intro b hb
      refine ⟨Fin.cast hlen.symm b, ?_, by ext; simp⟩
      rw [VehicleRoute.mem_visitIndices_iff] at hb ⊢
      have hst : (liftedRoute (activeFleet := activeFleet) route l).stops = (route l).stops := by
        simp [hl]
      simpa [hst] using hb
    · intro i _
      exact P.liftedLoading_dam_active hl i
  · intro l _ hl
    rw [VehicleLoading.totalNodeDam_def]
    exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_dam_inactive hl i

private lemma toSSBRPSolution_isRouteFeasible
    (hI : I.IsWellPosed) (P : LoadingPlan I activeFleet route)
    (hroutes : ∀ l ∈ activeFleet, (route l).IsClosed ∧ (route l).travelTime I ≤ I.maxTime) :
    P.toSSBRPSolution.IsRouteFeasible := by
  classical
  intro l
  by_cases hl : l ∈ activeFleet
  · simpa [toSSBRPSolution, hl] using hroutes l hl
  · refine ⟨⟨by simp [toSSBRPSolution, hl],
      by simp [toSSBRPSolution, hl],
      by simp [toSSBRPSolution, hl]⟩, ?_⟩
    have hrt : P.toSSBRPSolution.route l = ⟨[none, none]⟩ := by
      simp [toSSBRPSolution, hl]
    rw [hrt]
    simp only [VehicleRoute.travelTime_def, listTravelTime_cons_cons,
      listTravelTime_singleton, hI.travelTime_self, add_zero]
    exact hI.maxTime_pos.le

private lemma toSSBRPSolution_isVehicleLoadFeasible [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) :
    P.toSSBRPSolution.IsVehicleLoadFeasible := by
  classical
  intro l
  by_cases hl : l ∈ activeFleet
  · have hvb := hP.1 l hl
    have hdam0 := hP.2.1 l hl
    have hlen : (P.toSSBRPSolution.route l).stops.length = (route l).stops.length := by
      simp [toSSBRPSolution, hl]
    have hoper : ∀ j : Fin (P.toSSBRPSolution.route l).stops.length,
        ((P.toSSBRPSolution.loading l).operLoadAfter j : ℝ) =
          P.leavingOperLoad l (Fin.cast hlen j) := by
      intro j
      rw [VehicleLoading.operLoadAfter_def, leavingOperLoad_def]
      push_cast
      refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Iic, Fin.le_def] at hi ⊢; exact hi
      · intro i _ j' _ hij; exact Fin.ext (by simpa [Fin.ext_iff] using hij)
      · intro b hb
        refine ⟨Fin.cast hlen.symm b, ?_, by ext; simp⟩
        simp only [Finset.mem_Iic, Fin.le_def] at hb ⊢; exact hb
      · intro i _
        change ((P.liftedLoading l).oper i : ℝ) = P.operMove l (Fin.cast hlen i)
        rw [P.liftedLoading_oper_active hl i]
        exact (P.operMove_eq_operMoveInt hP hl (Fin.cast hlen i)).symm
    have hdam : ∀ j : Fin (P.toSSBRPSolution.route l).stops.length,
        (P.toSSBRPSolution.loading l).damLoadAfter j =
          P.leavingDamLoad l (Fin.cast hlen j) := by
      intro j
      rw [VehicleLoading.damLoadAfter_def, leavingDamLoad_def]
      refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Iic, Fin.le_def] at hi ⊢; exact hi
      · intro i _ j' _ hij; exact Fin.ext (by simpa [Fin.ext_iff] using hij)
      · intro b hb
        refine ⟨Fin.cast hlen.symm b, ?_, by ext; simp⟩
        simp only [Finset.mem_Iic, Fin.le_def] at hb ⊢; exact hb
      · intro i _; exact P.liftedLoading_dam_active hl i
    have hsum_all_oper : P.leavingOperLoad l
        ⟨(route l).stops.length - 1, by have := (hclosed l hl).1; omega⟩ = 0 := by
      have hpos : 0 < (route l).stops.length := by have := (hclosed l hl).1; omega
      rw [leavingOperLoad_def]
      have hIic : Finset.Iic (⟨(route l).stops.length - 1,
          Nat.sub_lt hpos zero_lt_one⟩ : Fin (route l).stops.length) = Finset.univ := by
        ext i; simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
        have := i.isLt; omega
      rw [hIic]
      exact sum_route_operMove_eq_zero_of_isVehicleBounded hP.1 hclosed hl
    refine ⟨fun j ↦ ?_, fun hpos ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_nonneg : 0 ≤ P.leavingDamLoad l (Fin.cast hlen j) :=
        damLoadAfter_nonneg_of_isRepairedFeasible hP hclosed hl (Fin.cast hlen j)
      by_cases hlt : j.1 < (route l).stops.length - 1
      · have hstep := hvb.1 (Fin.cast hlen j) hlt
        refine ⟨?_, by rw [hdam]; exact hj_nonneg, ?_⟩
        · have h1 := hoper j; rw [← h1] at hstep; exact_mod_cast hstep.2
        · have h1 := hoper j; have h2 := hdam j
          have htot : (((P.toSSBRPSolution.loading l).operLoadAfter j +
              (P.toSSBRPSolution.loading l).damLoadAfter j : ℤ) : ℝ) ≤ I.vehicleCap l := by
            push_cast; rw [h1, h2]; exact hstep.1
          exact_mod_cast htot
      · have hlast : Fin.cast hlen j =
            ⟨(route l).stops.length - 1, by have := (hclosed l hl).1; omega⟩ := by
          ext; have hlt_j : j.1 < (route l).stops.length := hlen ▸ j.isLt; dsimp; omega
        have hop0 : ((P.toSSBRPSolution.loading l).operLoadAfter j : ℝ) = 0 := by
          rw [hoper, hlast, hsum_all_oper]
        have hop_int : (P.toSSBRPSolution.loading l).operLoadAfter j = 0 := by
          exact_mod_cast hop0
        have hdep_end := (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).2
        have hd0 : P.leavingDamLoad l (Fin.cast hlen j) = 0 := by
          rw [hlast]; exact hdam0 _ hdep_end
        rw [hop_int, hdam, hd0, zero_add]
        exact ⟨le_rfl, le_rfl, Int.natCast_nonneg _⟩
    · have h0 : ((P.toSSBRPSolution.loading l).operLoadAfter
          ⟨(P.toSSBRPSolution.route l).stops.length - 1,
            Nat.sub_lt hpos zero_lt_one⟩ : ℝ) = 0 := by
        rw [hoper]
        have hcast : Fin.cast hlen ⟨(P.toSSBRPSolution.route l).stops.length - 1,
            Nat.sub_lt hpos zero_lt_one⟩ =
            ⟨(route l).stops.length - 1, by have := (hclosed l hl).1; omega⟩ := by
          ext; simp [hlen]
        rw [hcast, hsum_all_oper]
      exact_mod_cast h0
    · rw [hdam]
      apply hdam0
      rw [VehicleRoute.mem_visitIndices_iff] at hj ⊢
      have hst : (P.toSSBRPSolution.route l).stops = (route l).stops := by
        simp [toSSBRPSolution, hl]
      simpa [hst] using hj
  · refine ⟨fun j ↦ ?_, fun _ ↦ ?_, fun j _ ↦ ?_⟩
    · have hop : (P.toSSBRPSolution.loading l).operLoadAfter j = 0 := by
        rw [VehicleLoading.operLoadAfter_def]
        exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_oper_inactive hl i
      have hdam : (P.toSSBRPSolution.loading l).damLoadAfter j = 0 := by
        rw [VehicleLoading.damLoadAfter_def]
        exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_dam_inactive hl i
      rw [hop, hdam, zero_add]
      exact ⟨le_rfl, le_rfl, Int.natCast_nonneg _⟩
    · rw [VehicleLoading.operLoadAfter_def]
      exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_oper_inactive hl i
    · rw [VehicleLoading.damLoadAfter_def]
      exact Finset.sum_eq_zero fun i _ ↦ P.liftedLoading_dam_inactive hl i

private lemma toSSBRPSolution_isInventoryFeasible [Fintype V] [Fintype L]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    (hcap : ∀ v : V, P.toSSBRPSolution.finalOper v + P.toSSBRPSolution.finalDam v ≤
      I.stationCap v) :
    P.toSSBRPSolution.IsInventoryFeasible := by
  have hnode_op := fun u ↦ toSSBRPSolution_sum_totalNodeOper hP u
  have hnode_dam := fun u ↦ toSSBRPSolution_sum_totalNodeDam (P := P) u
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hst := hP.2.2.1
    have hzero := hP.2.2.2.2.1
    have hdom := hP.2.2.2.2.2
    have hop_ge : 0 ≤ P.toSSBRPSolution.finalOper v := by
      rw [SSBRPSolution.finalOper_def]
      have hle : ((∑ l : L, (P.toSSBRPSolution.loading l).totalNodeOper
          (r := P.toSSBRPSolution.route l) (some v) : ℤ) : ℝ) ≤ I.stationInitOper v := by
        rw [hnode_op (some v)]
        rcases lt_trichotomy (I.initImbalance v) 0 with hd | hd | hd
        · have hnonpos : P.nodeOperMove (some v) ≤ 0 := by
            rw [nodeOperMove_def]
            refine Finset.sum_nonpos fun l hl ↦ Finset.sum_nonpos fun i hi ↦ ?_
            obtain ⟨n, hn⟩ := hdom.2.1 l hl v ((SSBRPInstance.mem_deficitStations_iff _ _).mpr hd)
              i hi
            rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [Nat.cast_nonneg (α := ℝ) (I.stationInitOper v)]
        · have hv0 : P.nodeOperMove (some v) = 0 := by
            rw [nodeOperMove_def]
            refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
            exact hzero.1 l hl v ((SSBRPInstance.mem_balancedStations_iff _ _).mpr hd) i hi
          rw [hv0]; exact Nat.cast_nonneg _
        · have hbound := hst.1 v ((SSBRPInstance.mem_surplusStations_iff _ _).mpr hd)
          rw [SSBRPInstance.initImbalance_def] at hbound
          push_cast at hbound
          linarith [Nat.cast_nonneg (α := ℝ) (I.stationTarget v)]
      have hle_int : (∑ l : L, (P.toSSBRPSolution.loading l).totalNodeOper
          (r := P.toSSBRPSolution.route l) (some v)) ≤ I.stationInitOper v := by
        exact_mod_cast hle
      omega
    have hdam_ge : 0 ≤ P.toSSBRPSolution.finalDam v := by
      rw [SSBRPSolution.finalDam_def, hnode_dam (some v)]
      by_cases hv : v ∈ I.damagedStations
      · have := hst.2.2 v hv; omega
      · have hv0 : P.nodeDamMove (some v) = 0 := by
          rw [nodeDamMove_def]
          refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
          exact hzero.2 l hl v hv i hi
        rw [hv0, sub_zero]; exact Int.natCast_nonneg _
    exact ⟨hop_ge, hdam_ge, hcap v⟩
  · have hdep_le : P.nodeOperMove none ≤ I.depotInitOper := by
      rw [nodeOperMove_def]
      have h1 : (∑ l ∈ activeFleet, ∑ i ∈ (route l).visitIndices none, P.operMove l i) ≤
          ∑ l ∈ activeFleet, (P.depotReserved l : ℝ) :=
        Finset.sum_le_sum fun l hl ↦
          depot_withdrawal_le_reserved_of_isDepotBounded hP.2.2.2.1 hclosed hl
      have h2 : (∑ l ∈ activeFleet, (P.depotReserved l : ℝ)) ≤ I.depotInitOper := by
        exact_mod_cast hP.2.2.2.1.1
      exact le_trans h1 h2
    have hdep_real : ((∑ l : L, (P.toSSBRPSolution.loading l).totalNodeOper
        (r := P.toSSBRPSolution.route l) none : ℤ) : ℝ) ≤ I.depotInitOper := by
      rwa [hnode_op none]
    exact_mod_cast hdep_real

/-- Every `IsRepairedFeasible` loading plan along feasible closed routes (satisfying
`finalOper v + finalDam v ≤ c_v`) lifts to a fully `SSBRPSolution.IsFeasible` solution. -/
theorem toSSBRPSolution_isFeasible [Fintype V] [Fintype L]
    (hI : I.IsWellPosed) {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hroutes : ∀ l ∈ activeFleet, (route l).IsClosed ∧ (route l).travelTime I ≤ I.maxTime)
    (hcap : ∀ v : V, P.toSSBRPSolution.finalOper v + P.toSSBRPSolution.finalDam v ≤
      I.stationCap v) :
    (P.toSSBRPSolution).IsFeasible :=
  ⟨toSSBRPSolution_isRouteFeasible hI P hroutes,
   toSSBRPSolution_isVehicleLoadFeasible hP (fun l hl ↦ (hroutes l hl).1),
   toSSBRPSolution_isInventoryFeasible hP (fun l hl ↦ (hroutes l hl).1) hcap⟩

/-- Every `IsCapRepairedFeasible` loading plan along feasible closed routes lifts unconditionally
to a globally `SSBRPSolution.IsFeasible` solution. -/
theorem toSSBRPSolution_isFeasible_of_isCapRepairedFeasible [Fintype V] [Fintype L]
    (hI : I.IsWellPosed) {P : LoadingPlan I activeFleet route} (hP : P.IsCapRepairedFeasible)
    (hroutes : ∀ l ∈ activeFleet, (route l).IsClosed ∧ (route l).travelTime I ≤ I.maxTime) :
    P.toSSBRPSolution.IsFeasible := by
  refine toSSBRPSolution_isFeasible hI hP.1 hroutes fun v ↦ ?_
  have hop : (P.toSSBRPSolution.finalOper v : ℝ) =
      (I.stationInitOper v : ℝ) - P.nodeOperMove (some v) := by
    rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
      toSSBRPSolution_sum_totalNodeOper hP.1 (some v)]
  have hdam : (P.toSSBRPSolution.finalDam v : ℝ) =
      (I.stationInitDam v : ℝ) - P.nodeDamMove (some v) := by
    rw [SSBRPSolution.finalDam_def, toSSBRPSolution_sum_totalNodeDam (P := P) (some v)]
    push_cast; rfl
  have hreal : ((P.toSSBRPSolution.finalOper v + P.toSSBRPSolution.finalDam v : ℤ) : ℝ) ≤
      I.stationCap v := by
    push_cast; rw [hop, hdam]; exact hP.2 v
  exact_mod_cast hreal

/-- Exact $\ell^1$ reformulation of `loadingObjective`: under `IsRepairedFeasible`,
`P.loadingObjective` equals
`∑ v : V, |q_v - \hat{p}_v| + ∑ v : V, \hat{a}_v` for `S = P.toSSBRPSolution`. -/
theorem loadingObjective_eq_final_l1 [Fintype V] [Fintype L]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible) :
    P.loadingObjective =
      (∑ v : V, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) +
        (∑ v : V, (P.toSSBRPSolution.finalDam v : ℝ)) := by
  have hnode_op : ∀ v : V,
      (P.toSSBRPSolution.finalOper v : ℝ) =
        (I.stationInitOper v : ℝ) - P.nodeOperMove (some v) := by
    intro v
    rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
      toSSBRPSolution_sum_totalNodeOper hP (some v)]
  have hnode_dam : ∀ v : V,
      P.toSSBRPSolution.finalDam v = (I.stationInitDam v : ℤ) - P.nodeDamMove (some v) := by
    intro v
    rw [SSBRPSolution.finalDam_def, toSSBRPSolution_sum_totalNodeDam (P := P) (some v)]
  have himb_part :
      (∑ v : V, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) =
        (∑ v ∈ I.surplusStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) -
        (∑ v ∈ I.deficitStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v))) := by
    classical
    have hpart : (∑ v : V, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) =
        (∑ v ∈ I.balancedStations, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) +
        (∑ v ∈ I.surplusStations, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) +
        (∑ v ∈ I.deficitStations, |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) := by
      rw [← Finset.sum_union I.disjoint_balancedStations_surplusStations,
        ← Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨I.disjoint_balancedStations_deficitStations,
            I.disjoint_surplusStations_deficitStations⟩),
        I.partition_stations_univ]
    have hbal : (∑ v ∈ I.balancedStations,
        |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv0 : P.nodeOperMove (some v) = 0 := by
        rw [nodeOperMove_def]
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
        exact hP.2.2.2.2.1.1 l hl v hv i hi
      rw [hnode_op v, hv0, sub_zero]
      rw [SSBRPInstance.mem_balancedStations_iff, SSBRPInstance.initImbalance_def] at hv
      have heq : (I.stationTarget v : ℝ) = I.stationInitOper v := by
        have : (I.stationInitOper v : ℤ) = I.stationTarget v := by omega
        exact_mod_cast this.symm
      rw [heq, sub_self, abs_zero]
    have hsur : (∑ v ∈ I.surplusStations,
        |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) =
        ∑ v ∈ I.surplusStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hle := hP.2.2.1.1 v hv
      have hdiff : (I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v =
          - ((I.initImbalance v : ℝ) - P.nodeOperMove (some v)) := by
        rw [hnode_op v, SSBRPInstance.initImbalance_def]
        push_cast; ring
      rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdef : (∑ v ∈ I.deficitStations,
        |(I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v|) =
        - ∑ v ∈ I.deficitStations, ((I.initImbalance v : ℝ) - P.nodeOperMove (some v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hle := hP.2.2.1.2.1 v hv
      have hdiff : (I.stationTarget v : ℝ) - P.toSSBRPSolution.finalOper v =
          (P.nodeOperMove (some v) - (I.initImbalance v : ℝ)) := by
        rw [hnode_op v, SSBRPInstance.initImbalance_def]
        push_cast; ring
      rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    rw [hpart, hbal, hsur, hdef, zero_add, sub_eq_add_neg]
  have hdam_part :
      (∑ v : V, (P.toSSBRPSolution.finalDam v : ℝ)) =
        ∑ v ∈ I.damagedStations, ((I.stationInitDam v : ℝ) - P.nodeDamMove (some v)) := by
    classical
    have hcompl : (∑ v ∈ Finset.univ \ I.damagedStations,
        (P.toSSBRPSolution.finalDam v : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot : v ∉ I.damagedStations := (Finset.mem_sdiff.mp hv).2
      have ha0 : I.stationInitDam v = 0 := by
        rw [SSBRPInstance.mem_damagedStations_iff] at hnot; omega
      have hmv0 : P.nodeDamMove (some v) = 0 := by
        rw [nodeDamMove_def]
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
        exact hP.2.2.2.2.1.2 l hl v hnot i hi
      rw [hnode_dam v, ha0, hmv0]
      simp
    have hsplit : (∑ v : V, (P.toSSBRPSolution.finalDam v : ℝ)) =
        (∑ v ∈ I.damagedStations, (P.toSSBRPSolution.finalDam v : ℝ)) +
          ∑ v ∈ Finset.univ \ I.damagedStations, (P.toSSBRPSolution.finalDam v : ℝ) := by
      have hdisj : Disjoint I.damagedStations (Finset.univ \ I.damagedStations) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
      rw [← Finset.sum_union hdisj,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit, hcompl, add_zero]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hnode_dam v]
    push_cast; rfl
  rw [loadingObjective_def, himb_part, hdam_part]

/-- Under uniform station weights $w_v = w_0$ and $\gamma_d = \gamma_a$, `weightedObjective` of
`P.toSSBRPSolution` is an exact affine multiple of `P.loadingObjective` (so minimizing
`loadingObjective` minimizes `weightedObjective` on the fixed route set). -/
theorem weightedObjective_toSSBRPSolution_eq_affine [Fintype V] [Fintype L]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    {w0 g0 : ℝ} (hw : ∀ v : V, I.stationWeight v = w0)
    (hgd : I.weightImbalance = g0) (hga : I.weightDamaged = g0) :
    P.toSSBRPSolution.weightedObjective =
      (w0 * g0 / I.weightedNormDenom) * P.loadingObjective + P.toSSBRPSolution.timeTerm := by
  rw [SSBRPSolution.weightedObjective_def, SSBRPSolution.imbalanceTerm_def,
    SSBRPSolution.damagedTerm_def, loadingObjective_eq_final_l1 hP, hgd, hga]
  simp only [hw, ← Finset.mul_sum]
  ring

/-- Guarded order equivalence between `weightedObjective` and `loadingObjective` on any fixed
active fleet and route set: under `0 < w0`, `0 < g0`, and `0 < I.weightedNormDenom`,
`P.toSSBRPSolution.weightedObjective ≤ Q.toSSBRPSolution.weightedObjective` iff
`P.loadingObjective ≤ Q.loadingObjective`. -/
theorem weightedObjective_toSSBRPSolution_le_iff_loadingObjective_le [Fintype V] [Fintype L]
    {P Q : LoadingPlan I activeFleet route}
    (hP : P.IsRepairedFeasible) (hQ : Q.IsRepairedFeasible)
    {w0 g0 : ℝ} (hw : ∀ v : V, I.stationWeight v = w0) (hw0 : 0 < w0)
    (hgd : I.weightImbalance = g0) (hga : I.weightDamaged = g0) (hg0 : 0 < g0)
    (hden : 0 < I.weightedNormDenom) :
    P.toSSBRPSolution.weightedObjective ≤ Q.toSSBRPSolution.weightedObjective ↔
      P.loadingObjective ≤ Q.loadingObjective := by
  have h1 := weightedObjective_toSSBRPSolution_eq_affine hP hw hgd hga
  have h2 := weightedObjective_toSSBRPSolution_eq_affine hQ hw hgd hga
  have ht : P.toSSBRPSolution.timeTerm = Q.toSSBRPSolution.timeTerm := by
    simp [SSBRPSolution.timeTerm_def, toSSBRPSolution_route]
  have hpos : 0 < w0 * g0 / I.weightedNormDenom := div_pos (mul_pos hw0 hg0) hden
  rw [h1, h2, ht, add_le_add_iff_right, mul_le_mul_iff_right₀ hpos]

end LoadingPlan

end Papers.arxiv_2407_17635
