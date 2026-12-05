module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# CVRP Formulations on the Euclidean Plane

Formalizes the planar Euclidean coordinate notation and the two Capacitated Vehicle Routing
Problem (CVRP) mixed-integer linear programming formulations from Sections 3.1–3.2 of
*Towards a connection between the capacitated vehicle routing problem and the constrained
centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20) on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar coordinates and Euclidean distance**: `mkPoint`, `xCoord`, `yCoord`,
   `dist_eq_sqrt_sq_add_sq`, and `dist_sq_eq_sq_add_sq`.
2. **Vehicle-flow MILP for CVRP**: `CVRPInstance`, `IsWellPosed`, `totalDemand`,
   `minVehicleBound`, `flowObjective`, `IsFlowFeasible`,
   `totalDemand_le_numVehicles_mul_capacity`, and
   `minVehicleBound_le_numVehicles_of_isFlowFeasible`.
3. **Set-Partitioning MILP for CVRP**: `Route`, `Route.IsValid`, `walkListCost`,
   `walkListCost_append`, `Route.toFullWalk`, `routeCost`, `routeDemand`,
   `IsCapFeasibleRoute`, `routeIncidence`, `sppObjective`, and `IsSPPFeasible`.

## Main declarations

- `Papers.arxiv_2403_14013.mkPoint`, `xCoord`, `yCoord`, `dist_eq_sqrt_sq_add_sq`
- `Papers.arxiv_2403_14013.CVRPInstance`, `IsWellPosed`, `totalDemand`, `minVehicleBound`
- `Papers.arxiv_2403_14013.flowObjective`, `IsFlowFeasible`,
  `minVehicleBound_le_numVehicles_of_isFlowFeasible`
- `Papers.arxiv_2403_14013.Route`, `Route.IsValid`, `walkListCost`, `walkListCost_append`,
  `Route.toFullWalk`, `routeCost`, `routeDemand`, `IsCapFeasibleRoute`, `routeIncidence`,
  `sppObjective`, `IsSPPFeasible`

## Source correspondence

- `paper.tex`:
  - Section 3.1, Table 2: `CVRPInstance`, `Route`, `mkPoint`.
  - Section 3.2, Eqs. (1)–(7): `flowObjective`, `IsFlowFeasible`.
  - Section 3.2, Eqs. (8)–(11): `Route`, `routeCost`, `sppObjective`, `IsSPPFeasible`.
  - Section 3.3, Eq. (15): `dist_eq_sqrt_sq_add_sq`.
-/

public section

open Finset Function
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14013

/-! ### Planar Euclidean Points and Coordinate API -/

/-- Construct a planar point in `EuclideanSpace ℝ (Fin 2)` from its coordinates `(x, y)`. -/
noncomputable def mkPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional unfolding of `mkPoint`. -/
lemma mkPoint_def (x y : ℝ) : mkPoint x y = !₂[x, y] := by
  unfold mkPoint; exact Eq.refl _

/-- First coordinate of a planar point in `EuclideanSpace ℝ (Fin 2)`. -/
def xCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- Second coordinate of a planar point in `EuclideanSpace ℝ (Fin 2)`. -/
def yCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

/-- Definitional unfolding of `xCoord`. -/
lemma xCoord_def (p : EuclideanSpace ℝ (Fin 2)) : xCoord p = p 0 := by
  unfold xCoord; exact Eq.refl _

/-- Definitional unfolding of `yCoord`. -/
lemma yCoord_def (p : EuclideanSpace ℝ (Fin 2)) : yCoord p = p 1 := by
  unfold yCoord; exact Eq.refl _

@[simp, grind =]
lemma xCoord_mkPoint (x y : ℝ) : xCoord (mkPoint x y) = x := by simp [xCoord, mkPoint]

@[simp, grind =]
lemma yCoord_mkPoint (x y : ℝ) : yCoord (mkPoint x y) = y := by simp [yCoord, mkPoint]

@[simp, grind =]
lemma xCoord_zero : xCoord (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [xCoord]

@[simp, grind =]
lemma yCoord_zero : yCoord (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [yCoord]

@[simp, grind =]
lemma xCoord_add (p q : EuclideanSpace ℝ (Fin 2)) :
    xCoord (p + q) = xCoord p + xCoord q := by simp [xCoord]

@[simp, grind =]
lemma yCoord_add (p q : EuclideanSpace ℝ (Fin 2)) :
    yCoord (p + q) = yCoord p + yCoord q := by simp [yCoord]

@[simp, grind =]
lemma xCoord_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    xCoord (p - q) = xCoord p - xCoord q := by simp [xCoord]

@[simp, grind =]
lemma yCoord_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    yCoord (p - q) = yCoord p - yCoord q := by simp [yCoord]

@[simp, grind =]
lemma xCoord_smul (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    xCoord (a • p) = a * xCoord p := by simp [xCoord]

@[simp, grind =]
lemma yCoord_smul (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    yCoord (a • p) = a * yCoord p := by simp [yCoord]

@[simp, grind =]
lemma mkPoint_xCoord_yCoord (p : EuclideanSpace ℝ (Fin 2)) :
    mkPoint (xCoord p) (yCoord p) = p := by
  ext i
  fin_cases i <;> simp [xCoord, yCoord, mkPoint]

/-- Extensionality for planar points in terms of `xCoord` and `yCoord`. -/
lemma eq_iff_xCoord_yCoord (p q : EuclideanSpace ℝ (Fin 2)) :
    p = q ↔ xCoord p = xCoord q ∧ yCoord p = yCoord q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    rw [← mkPoint_xCoord_yCoord p, ← mkPoint_xCoord_yCoord q, hx, hy]

@[simp]
lemma mkPoint_zero_zero : mkPoint 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [eq_iff_xCoord_yCoord]
  simp

/-- Planar Euclidean distance formula:
$d(p, q) = \sqrt{(x_p - x_q)^2 + (y_p - y_q)^2}$. -/
theorem dist_eq_sqrt_sq_add_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, xCoord, yCoord]

/-- Squared Euclidean distance formula in planar coordinates. -/
theorem dist_sq_eq_sq_add_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by
  rw [dist_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]

@[simp]
lemma dist_mkPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPoint x₁ y₁) (mkPoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  simp [dist_eq_sqrt_sq_add_sq]

/-! ### CVRP Instances -/

/-- A planar Capacitated Vehicle Routing Problem (CVRP) instance with `n` customers indexed by
`Fin n` (embedded as `Fin.succ i : Fin (n + 1)`), depot `0 : Fin (n + 1)`, homogeneous vehicle
capacity `capacity`, and fleet size `numVehicles`. -/
@[ext]
structure CVRPInstance (n : ℕ) where
  /-- Planar coordinates for the depot (`0`) and the `n` customers (`Fin.succ i`). -/
  coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Demand at each node (with `demand 0 = 0` at the depot). -/
  demand : Fin (n + 1) → ℝ
  /-- Homogeneous vehicle capacity `Q`. -/
  capacity : ℝ
  /-- Number of available vehicles `M = |V|`. -/
  numVehicles : ℕ

/-- Well-posedness conditions for a CVRP instance: zero depot demand, nonnegative demands,
positive capacity `Q > 0`, and every single customer demand fits in one vehicle (`q_i ≤ Q`). -/
def IsWellPosed {n : ℕ} (inst : CVRPInstance n) : Prop :=
  inst.demand 0 = 0 ∧ (∀ i : Fin (n + 1), 0 ≤ inst.demand i) ∧
    0 < inst.capacity ∧ ∀ i : Fin n, inst.demand i.succ ≤ inst.capacity

lemma isWellPosed_def {n : ℕ} (inst : CVRPInstance n) :
    IsWellPosed inst = (inst.demand 0 = 0 ∧ (∀ i : Fin (n + 1), 0 ≤ inst.demand i) ∧
      0 < inst.capacity ∧ ∀ i : Fin n, inst.demand i.succ ≤ inst.capacity) := by
  unfold IsWellPosed; exact Eq.refl _

@[simp, grind =]
lemma isWellPosed_iff {n : ℕ} (inst : CVRPInstance n) :
    IsWellPosed inst ↔ inst.demand 0 = 0 ∧ (∀ i : Fin (n + 1), 0 ≤ inst.demand i) ∧
      0 < inst.capacity ∧ ∀ i : Fin n, inst.demand i.succ ≤ inst.capacity := by
  unfold IsWellPosed; exact Iff.rfl

/-- Total customer demand $\sum_{i=1}^n q_i$. -/
def totalDemand {n : ℕ} (inst : CVRPInstance n) : ℝ :=
  ∑ i : Fin n, inst.demand i.succ

lemma totalDemand_def {n : ℕ} (inst : CVRPInstance n) :
    totalDemand inst = ∑ i : Fin n, inst.demand i.succ := by
  unfold totalDemand; exact Eq.refl _

lemma totalDemand_nonneg {n : ℕ} {inst : CVRPInstance n} (h : IsWellPosed inst) :
    0 ≤ totalDemand inst := by
  exact Finset.sum_nonneg fun i _ ↦ h.2.1 i.succ

/-- Lower bound $K_0 = \lceil (\sum_{i=1}^n q_i) / Q \rceil$ on the required number of vehicles or
clusters for a homogeneous fleet of capacity `Q`. -/
noncomputable def minVehicleBound {n : ℕ} (inst : CVRPInstance n) : ℕ :=
  Nat.ceil (totalDemand inst / inst.capacity)

lemma minVehicleBound_def {n : ℕ} (inst : CVRPInstance n) :
    minVehicleBound inst = Nat.ceil (totalDemand inst / inst.capacity) := by
  unfold minVehicleBound; exact Eq.refl _

/-! ### Vehicle-Flow MILP Formulation of CVRP -/

section FlowFormulation

variable {n : ℕ}

/-- Total Euclidean travel distance
$\sum_{v=1}^M \sum_{i=0}^n \sum_{j \ne i} d_{ij} x_{ij}^v$ of a vehicle-flow assignment. -/
noncomputable def flowObjective (inst : CVRPInstance n)
    (x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  ∑ v : Fin inst.numVehicles, ∑ i : Fin (n + 1),
    ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      dist (inst.coords i) (inst.coords j) * x v i j

lemma flowObjective_def (inst : CVRPInstance n)
    (x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ) :
    flowObjective inst x = ∑ v : Fin inst.numVehicles, ∑ i : Fin (n + 1),
      ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
        dist (inst.coords i) (inst.coords j) * x v i j := by
  unfold flowObjective; exact Eq.refl _

/-- Feasibility predicate for the vehicle-flow MILP of CVRP: unique customer visit across the
fleet, at most one depot departure per vehicle, flow conservation at every customer, per-vehicle
capacity bound, subtour elimination on every customer subset `S` with `2 ≤ |S|`, and binary arc
variables on all nodes `0, …, n`. -/
def IsFlowFeasible (inst : CVRPInstance n)
    (x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ j : Fin n,
    ∑ v : Fin inst.numVehicles,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ = 1) ∧
  (∀ v : Fin inst.numVehicles, ∑ i : Fin n, x v 0 i.succ ≤ 1) ∧
  (∀ v : Fin inst.numVehicles, ∀ j : Fin n,
    (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i) = 0) ∧
  (∀ v : Fin inst.numVehicles,
    ∑ j : Fin (n + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
        inst.demand j * x v i j ≤ inst.capacity) ∧
  (∀ S : Finset (Fin n), 2 ≤ S.card →
    ∑ v : Fin inst.numVehicles, ∑ i ∈ S,
      ∑ j ∈ S.filter (fun j ↦ i ≠ j), x v i.succ j.succ ≤ (S.card : ℝ) - 1) ∧
  (∀ v : Fin inst.numVehicles, ∀ i j : Fin (n + 1), x v i j = 0 ∨ x v i j = 1)

lemma isFlowFeasible_def (inst : CVRPInstance n)
    (x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ) :
    IsFlowFeasible inst x =
      ((∀ j : Fin n,
        ∑ v : Fin inst.numVehicles,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ = 1) ∧
      (∀ v : Fin inst.numVehicles, ∑ i : Fin n, x v 0 i.succ ≤ 1) ∧
      (∀ v : Fin inst.numVehicles, ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i) = 0) ∧
      (∀ v : Fin inst.numVehicles,
        ∑ j : Fin (n + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
            inst.demand j * x v i j ≤ inst.capacity) ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        ∑ v : Fin inst.numVehicles, ∑ i ∈ S,
          ∑ j ∈ S.filter (fun j ↦ i ≠ j), x v i.succ j.succ ≤ (S.card : ℝ) - 1) ∧
      (∀ v : Fin inst.numVehicles, ∀ i j : Fin (n + 1), x v i j = 0 ∨ x v i j = 1)) := by
  unfold IsFlowFeasible; exact Eq.refl _

lemma isFlowFeasible_iff (inst : CVRPInstance n)
    (x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ) :
    IsFlowFeasible inst x ↔
      (∀ j : Fin n,
        ∑ v : Fin inst.numVehicles,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ = 1) ∧
      (∀ v : Fin inst.numVehicles, ∑ i : Fin n, x v 0 i.succ ≤ 1) ∧
      (∀ v : Fin inst.numVehicles, ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i) = 0) ∧
      (∀ v : Fin inst.numVehicles,
        ∑ j : Fin (n + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
            inst.demand j * x v i j ≤ inst.capacity) ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        ∑ v : Fin inst.numVehicles, ∑ i ∈ S,
          ∑ j ∈ S.filter (fun j ↦ i ≠ j), x v i.succ j.succ ≤ (S.card : ℝ) - 1) ∧
      (∀ v : Fin inst.numVehicles, ∀ i j : Fin (n + 1), x v i j = 0 ∨ x v i j = 1) := by
  unfold IsFlowFeasible; exact Iff.rfl

lemma flowObjective_nonneg (inst : CVRPInstance n)
    {x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hx : IsFlowFeasible inst x) : 0 ≤ flowObjective inst x := by
  refine Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg dist_nonneg ?_
  rcases hx.2.2.2.2.2 v i j with h0 | h1 <;> linarith

/-- Summing the vehicle capacity constraints across all vehicles and applying unique customer
coverage bounds `totalDemand` by `numVehicles * capacity`. -/
theorem totalDemand_le_numVehicles_mul_capacity {inst : CVRPInstance n}
    (hwp : IsWellPosed inst)
    {x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hx : IsFlowFeasible inst x) :
    totalDemand inst ≤ (inst.numVehicles : ℝ) * inst.capacity := by
  have hcap := hx.2.2.2.1
  have hsum : ∑ v : Fin inst.numVehicles,
      ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
        inst.demand j * x v i j ≤ (inst.numVehicles : ℝ) * inst.capacity := by
    calc ∑ v : Fin inst.numVehicles, _
        ≤ ∑ _v : Fin inst.numVehicles, inst.capacity := Finset.sum_le_sum fun v _ ↦ hcap v
      _ = (inst.numVehicles : ℝ) * inst.capacity := by simp
  have hrewrite : ∑ v : Fin inst.numVehicles,
      ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
        inst.demand j * x v i j = totalDemand inst := by
    calc ∑ v : Fin inst.numVehicles,
          ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
            inst.demand j * x v i j
        = ∑ v : Fin inst.numVehicles,
            ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
              inst.demand j.succ * x v i j.succ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Fin.sum_univ_succ, hwp.1, zero_mul, Finset.sum_const_zero, zero_add]
      _ = ∑ j : Fin n, ∑ v : Fin inst.numVehicles,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
              inst.demand j.succ * x v i j.succ :=
          Finset.sum_comm
      _ = ∑ j : Fin n, inst.demand j.succ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [hx.1 j, mul_one]
      _ = totalDemand inst := rfl
  linarith

/-- Whenever a flow-feasible CVRP solution exists for a well-posed instance, the fleet size
satisfies `minVehicleBound inst ≤ inst.numVehicles`. -/
theorem minVehicleBound_le_numVehicles_of_isFlowFeasible {inst : CVRPInstance n}
    (hwp : IsWellPosed inst)
    {x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hx : IsFlowFeasible inst x) :
    minVehicleBound inst ≤ inst.numVehicles := by
  rw [minVehicleBound_def, Nat.ceil_le]
  exact (div_le_iff₀ hwp.2.2.1).mpr (totalDemand_le_numVehicles_mul_capacity hwp hx)

end FlowFormulation

/-! ### Routes and Set-Partitioning Formulation of CVRP -/

section RouteAndSPP

variable {n : ℕ}

/-- A CVRP route `r` given by its ordered customer list `[c₁, …, c_m]` between depot visits. -/
@[ext]
structure Route (n : ℕ) where
  /-- Ordered sequence of customer indices visited by this route. -/
  customers : List (Fin n)
  deriving DecidableEq

/-- A route is valid if it visits at least one customer without repetition (corresponding to
total walk length exceeding `2` when including the starting and ending depot visits). -/
def Route.IsValid (r : Route n) : Prop :=
  r.customers ≠ [] ∧ r.customers.Nodup

lemma Route.isValid_def (r : Route n) :
    r.IsValid = (r.customers ≠ [] ∧ r.customers.Nodup) := by
  unfold Route.IsValid; exact Eq.refl _

@[simp, grind =]
lemma Route.isValid_iff (r : Route n) :
    r.IsValid ↔ r.customers ≠ [] ∧ r.customers.Nodup := by
  unfold Route.IsValid; exact Iff.rfl

/-- Euclidean travel length of a sequence of nodes in `Fin (n + 1)`. -/
noncomputable def walkListCost (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    List (Fin (n + 1)) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist (coords a) (coords b) + walkListCost coords (b :: rest)

@[simp]
lemma walkListCost_nil (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    walkListCost coords [] = 0 := by simp [walkListCost]

@[simp]
lemma walkListCost_singleton (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (a : Fin (n + 1)) :
    walkListCost coords [a] = 0 := by simp [walkListCost]

@[simp]
lemma walkListCost_cons_cons (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (a b : Fin (n + 1)) (rest : List (Fin (n + 1))) :
    walkListCost coords (a :: b :: rest) =
      dist (coords a) (coords b) + walkListCost coords (b :: rest) := by
  simp [walkListCost]

lemma walkListCost_nonneg (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (l : List (Fin (n + 1))) : 0 ≤ walkListCost coords l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [walkListCost_cons_cons]
      exact add_nonneg dist_nonneg ih

/-- Concatenation cost identity for two nonempty node walks `l₁` and `l₂`. -/
theorem walkListCost_append (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (l₁ l₂ : List (Fin (n + 1))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    walkListCost coords (l₁ ++ l₂) =
      walkListCost coords l₁ + dist (coords (l₁.getLast h₁)) (coords (l₂.head h₂)) +
        walkListCost coords l₂ := by
  induction l₁ with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => contradiction
      | cons b rest₂ => simp
    | cons c tail =>
      have hne : c :: tail ≠ [] := List.cons_ne_nil c tail
      have ih' := ih hne
      simp only [List.cons_append, walkListCost_cons_cons, List.getLast_cons hne] at ih' ⊢
      linarith

/-- Full walk `[0, c₁.succ, …, c_m.succ, 0]` starting and ending at the depot. -/
def Route.toFullWalk (r : Route n) : List (Fin (n + 1)) :=
  0 :: (r.customers.map Fin.succ ++ [0])

lemma Route.toFullWalk_def (r : Route n) :
    r.toFullWalk = 0 :: (r.customers.map Fin.succ ++ [0]) := by
  unfold Route.toFullWalk; exact Eq.refl _

/-- Total Euclidean travel cost $c_r$ of route `r`. -/
noncomputable def routeCost (inst : CVRPInstance n) (r : Route n) : ℝ :=
  walkListCost inst.coords r.toFullWalk

lemma routeCost_def (inst : CVRPInstance n) (r : Route n) :
    routeCost inst r = walkListCost inst.coords r.toFullWalk := by
  unfold routeCost; exact Eq.refl _

lemma routeCost_nonneg (inst : CVRPInstance n) (r : Route n) : 0 ≤ routeCost inst r := by
  exact walkListCost_nonneg inst.coords r.toFullWalk

/-- Total customer demand served along route `r`. -/
def routeDemand (inst : CVRPInstance n) (r : Route n) : ℝ :=
  (r.customers.map fun i ↦ inst.demand i.succ).sum

lemma routeDemand_def (inst : CVRPInstance n) (r : Route n) :
    routeDemand inst r = (r.customers.map fun i ↦ inst.demand i.succ).sum := by
  unfold routeDemand; exact Eq.refl _

/-- Capacity feasibility of route `r`: total demand served along `r` does not exceed `capacity`. -/
def IsCapFeasibleRoute (inst : CVRPInstance n) (r : Route n) : Prop :=
  routeDemand inst r ≤ inst.capacity

lemma isCapFeasibleRoute_def (inst : CVRPInstance n) (r : Route n) :
    IsCapFeasibleRoute inst r = (routeDemand inst r ≤ inst.capacity) := by
  unfold IsCapFeasibleRoute; exact Eq.refl _

@[simp, grind =]
lemma isCapFeasibleRoute_iff (inst : CVRPInstance n) (r : Route n) :
    IsCapFeasibleRoute inst r ↔ routeDemand inst r ≤ inst.capacity := by
  unfold IsCapFeasibleRoute; exact Iff.rfl

/-- Incidence indicator $a_{ir} \in \{0, 1\}$ (`1` if customer `i` belongs to `r`, `0`
otherwise). -/
def routeIncidence (i : Fin n) (r : Route n) : ℝ :=
  if i ∈ r.customers then 1 else 0

lemma routeIncidence_def (i : Fin n) (r : Route n) :
    routeIncidence i r = if i ∈ r.customers then 1 else 0 := by
  unfold routeIncidence; exact Eq.refl _

@[simp, grind =]
lemma routeIncidence_of_mem {i : Fin n} {r : Route n} (h : i ∈ r.customers) :
    routeIncidence i r = 1 := by simp [routeIncidence, h]

@[simp, grind =]
lemma routeIncidence_of_notMem {i : Fin n} {r : Route n} (h : i ∉ r.customers) :
    routeIncidence i r = 0 := by simp [routeIncidence, h]

/-- Set-Partitioning objective $\sum_{v \in V} \sum_{r \in R} c_r \theta_r^v$. -/
noncomputable def sppObjective (inst : CVRPInstance n) (R : Finset (Route n))
    (θ : Fin inst.numVehicles → Route n → ℝ) : ℝ :=
  ∑ v : Fin inst.numVehicles, ∑ r ∈ R, routeCost inst r * θ v r

lemma sppObjective_def (inst : CVRPInstance n) (R : Finset (Route n))
    (θ : Fin inst.numVehicles → Route n → ℝ) :
    sppObjective inst R θ =
      ∑ v : Fin inst.numVehicles, ∑ r ∈ R, routeCost inst r * θ v r := by
  unfold sppObjective; exact Eq.refl _

/-- Set-Partitioning feasibility predicate for CVRP: valid capacity-feasible routes in `R`, exact
coverage of every customer, total selected routes at most `|V|`, and binary route-selection
variables. -/
def IsSPPFeasible (inst : CVRPInstance n) (R : Finset (Route n))
    (θ : Fin inst.numVehicles → Route n → ℝ) : Prop :=
  (∀ r ∈ R, r.IsValid ∧ IsCapFeasibleRoute inst r) ∧
  (∀ i : Fin n,
    ∑ v : Fin inst.numVehicles, ∑ r ∈ R, routeIncidence i r * θ v r = 1) ∧
  (∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r ≤ (inst.numVehicles : ℝ)) ∧
  (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 0 ∨ θ v r = 1)

lemma isSPPFeasible_def (inst : CVRPInstance n) (R : Finset (Route n))
    (θ : Fin inst.numVehicles → Route n → ℝ) :
    IsSPPFeasible inst R θ =
      ((∀ r ∈ R, r.IsValid ∧ IsCapFeasibleRoute inst r) ∧
      (∀ i : Fin n,
        ∑ v : Fin inst.numVehicles, ∑ r ∈ R, routeIncidence i r * θ v r = 1) ∧
      (∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r ≤ (inst.numVehicles : ℝ)) ∧
      (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 0 ∨ θ v r = 1)) := by
  unfold IsSPPFeasible; exact Eq.refl _

lemma isSPPFeasible_iff (inst : CVRPInstance n) (R : Finset (Route n))
    (θ : Fin inst.numVehicles → Route n → ℝ) :
    IsSPPFeasible inst R θ ↔
      (∀ r ∈ R, r.IsValid ∧ IsCapFeasibleRoute inst r) ∧
      (∀ i : Fin n,
        ∑ v : Fin inst.numVehicles, ∑ r ∈ R, routeIncidence i r * θ v r = 1) ∧
      (∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r ≤ (inst.numVehicles : ℝ)) ∧
      (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 0 ∨ θ v r = 1) := by
  unfold IsSPPFeasible; exact Iff.rfl

end RouteAndSPP

end Papers.arxiv_2403_14013
