module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Problem Instances, Orders, and Factory Visits

Formalization of the static and dynamic problem primitives, well-posedness conditions,
factory visits, route plans, and service/load duration aggregates from Markó Horváth, Tamás Kis,
and Péter Györgyi, *A cost function approximation method for dynamic vehicle routing with docking
and LIFO constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2405_01915.OrderSpec`: transportation order specification
  `(f^p_i, f^d_i, t^p_i, t^d_i, q_i, h^p_i, h^d_i)`.
- `Papers.arxiv_2405_01915.RoutingInstance`: static problem instance data.
- `Papers.arxiv_2405_01915.RoutingInstance.WellPosed`: standing nonnegativity/positivity axioms.
- `Papers.arxiv_2405_01915.FactoryVisit`, `Papers.arxiv_2405_01915.RoutePlan`:
  scheduled visit tuples and vehicle route plans.
- `Papers.arxiv_2405_01915.orderListQuantity`, `Papers.arxiv_2405_01915.unloadDuration`,
  `Papers.arxiv_2405_01915.loadDuration`, `Papers.arxiv_2405_01915.visitServiceTime`:
  aggregate quantity and service durations.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3 (`\label{sec:prob}`, lines 221–377): problem data (`OrderSpec`, `RoutingInstance`),
  well-posedness (`RoutingInstance.WellPosed`), and service durations (`orderListQuantity`,
  `unloadDuration`, `loadDuration`, `visitServiceTime`).
- Section 3.1.3 (`\label{sec:SDP}`, line 585): `FactoryVisit` and `RoutePlan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section ProblemInstance

/-- Specification of a single transportation order
`(f^p_i, f^d_i, t^p_i, t^d_i, q_i, h^p_i, h^d_i)`. -/
@[ext]
structure OrderSpec (F : Type*) where
  /-- Pickup factory `f^p_i`. -/
  pickupFactory : F
  /-- Delivery factory `f^d_i`. -/
  deliveryFactory : F
  /-- Release time `t^p_i` when the order becomes known. -/
  releaseTime : ℝ
  /-- Due date `t^d_i` for on-time completion. -/
  dueDate : ℝ
  /-- Order load quantity `q_i`. -/
  quantity : ℝ
  /-- Loading duration `h^p_i`. -/
  loadTime : ℝ
  /-- Unloading duration `h^d_i`. -/
  unloadTime : ℝ

/-- Static problem instance data for the dynamic pickup and delivery problem with docking ports. -/
@[ext]
structure RoutingInstance (F O V : Type*) where
  /-- Distance between pairs of factories. -/
  dist : F → F → ℝ
  /-- Travel time between pairs of factories. -/
  travel : F → F → ℝ
  /-- Order specification map. -/
  order : O → OrderSpec F
  /-- Uniform vehicle load capacity `Q`. -/
  capacity : ℝ
  /-- Factory-independent dock approaching duration `h^{\mathrm{docking}}`. -/
  dockingTime : ℝ
  /-- Number of loading/unloading docking ports at each factory. -/
  portCount : F → ℕ
  /-- Initial factory where each vehicle starts empty. -/
  initialFactory : V → F

/-- Standing well-posedness conditions on a routing instance: positive capacity, nonnegative
docking duration, at least one docking port per factory, nonnegative zero-diagonal distances and
travel times, and nonnegative order quantities and handling durations. -/
def RoutingInstance.WellPosed {F O V : Type*} (inst : RoutingInstance F O V) : Prop :=
  0 < inst.capacity ∧
    0 ≤ inst.dockingTime ∧
    (∀ f, 0 < inst.portCount f) ∧
    (∀ f₁ f₂, 0 ≤ inst.dist f₁ f₂) ∧
    (∀ f, inst.dist f f = 0) ∧
    (∀ f₁ f₂, 0 ≤ inst.travel f₁ f₂) ∧
    (∀ f, inst.travel f f = 0) ∧
    (∀ o, 0 ≤ (inst.order o).quantity) ∧
    (∀ o, 0 ≤ (inst.order o).loadTime) ∧
    (∀ o, 0 ≤ (inst.order o).unloadTime)

/-- Definitional unfolding of `RoutingInstance.WellPosed`. -/
theorem RoutingInstance.wellPosed_def {F O V : Type*} (inst : RoutingInstance F O V) :
    inst.WellPosed =
      (0 < inst.capacity ∧
        0 ≤ inst.dockingTime ∧
        (∀ f, 0 < inst.portCount f) ∧
        (∀ f₁ f₂, 0 ≤ inst.dist f₁ f₂) ∧
        (∀ f, inst.dist f f = 0) ∧
        (∀ f₁ f₂, 0 ≤ inst.travel f₁ f₂) ∧
        (∀ f, inst.travel f f = 0) ∧
        (∀ o, 0 ≤ (inst.order o).quantity) ∧
        (∀ o, 0 ≤ (inst.order o).loadTime) ∧
        (∀ o, 0 ≤ (inst.order o).unloadTime)) := rfl

@[simp]
theorem RoutingInstance.wellPosed_iff {F O V : Type*} (inst : RoutingInstance F O V) :
    inst.WellPosed ↔
      (0 < inst.capacity ∧
        0 ≤ inst.dockingTime ∧
        (∀ f, 0 < inst.portCount f) ∧
        (∀ f₁ f₂, 0 ≤ inst.dist f₁ f₂) ∧
        (∀ f, inst.dist f f = 0) ∧
        (∀ f₁ f₂, 0 ≤ inst.travel f₁ f₂) ∧
        (∀ f, inst.travel f f = 0) ∧
        (∀ o, 0 ≤ (inst.order o).quantity) ∧
        (∀ o, 0 ≤ (inst.order o).loadTime) ∧
        (∀ o, 0 ≤ (inst.order o).unloadTime)) := Iff.rfl

section WellPosedProjections

variable {F O V : Type*} {inst : RoutingInstance F O V}

/-- Vehicle capacity is strictly positive in a well-posed instance. -/
theorem RoutingInstance.WellPosed.capacity_pos (h : inst.WellPosed) : 0 < inst.capacity := h.1

/-- Vehicle capacity is nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.capacity_nonneg (h : inst.WellPosed) : 0 ≤ inst.capacity :=
  h.1.le

/-- Dock approaching duration is nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.dockingTime_nonneg (h : inst.WellPosed) :
    0 ≤ inst.dockingTime := h.2.1

/-- Every factory has at least one docking port in a well-posed instance. -/
theorem RoutingInstance.WellPosed.portCount_pos (h : inst.WellPosed) (f : F) :
    0 < inst.portCount f := h.2.2.1 f

/-- Inter-factory distances are nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.dist_nonneg (h : inst.WellPosed) (f₁ f₂ : F) :
    0 ≤ inst.dist f₁ f₂ := h.2.2.2.1 f₁ f₂

/-- Self-distance vanishes in a well-posed instance. -/
theorem RoutingInstance.WellPosed.dist_self (h : inst.WellPosed) (f : F) :
    inst.dist f f = 0 := h.2.2.2.2.1 f

/-- Inter-factory travel times are nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.travel_nonneg (h : inst.WellPosed) (f₁ f₂ : F) :
    0 ≤ inst.travel f₁ f₂ := h.2.2.2.2.2.1 f₁ f₂

/-- Self-travel time vanishes in a well-posed instance. -/
theorem RoutingInstance.WellPosed.travel_self (h : inst.WellPosed) (f : F) :
    inst.travel f f = 0 := h.2.2.2.2.2.2.1 f

/-- Order quantities are nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.quantity_nonneg (h : inst.WellPosed) (o : O) :
    0 ≤ (inst.order o).quantity := h.2.2.2.2.2.2.2.1 o

/-- Order loading durations are nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.loadTime_nonneg (h : inst.WellPosed) (o : O) :
    0 ≤ (inst.order o).loadTime := h.2.2.2.2.2.2.2.2.1 o

/-- Order unloading durations are nonnegative in a well-posed instance. -/
theorem RoutingInstance.WellPosed.unloadTime_nonneg (h : inst.WellPosed) (o : O) :
    0 ≤ (inst.order o).unloadTime := h.2.2.2.2.2.2.2.2.2 o

end WellPosedProjections

/-- A scheduled visit `(f^j, ta^j, td^j, D^j, P^j)` in a vehicle's route plan. -/
@[ext]
structure FactoryVisit (F O : Type*) where
  /-- Visited factory `f^j`. -/
  factory : F
  /-- Arrival time `ta^j`. -/
  arrivalTime : ℝ
  /-- Earliest departure time `td^j`. -/
  departureTime : ℝ
  /-- Ordered list of orders unloaded at this visit. -/
  deliveries : List O
  /-- Ordered list of orders loaded at this visit. -/
  pickups : List O

/-- Route plan `θ` for a single vehicle: a sequence of factory visits. -/
abbrev RoutePlan (F O : Type*) : Type _ := List (FactoryVisit F O)

/-- Definitional unfolding of `RoutePlan`. -/
theorem routePlan_def (F O : Type*) : RoutePlan F O = List (FactoryVisit F O) := rfl

section ServiceAndLoad

variable {F O V : Type*}

/-- Total quantity of a list of orders under `inst`. -/
noncomputable def orderListQuantity (inst : RoutingInstance F O V) (os : List O) : ℝ :=
  (os.map fun o ↦ (inst.order o).quantity).sum

/-- Definitional unfolding of `orderListQuantity`. -/
theorem orderListQuantity_def (inst : RoutingInstance F O V) (os : List O) :
    orderListQuantity inst os = (os.map fun o ↦ (inst.order o).quantity).sum := rfl

@[simp, grind =]
theorem orderListQuantity_nil (inst : RoutingInstance F O V) :
    orderListQuantity inst [] = 0 := by
  simp [orderListQuantity_def]

@[simp, grind =]
theorem orderListQuantity_cons (inst : RoutingInstance F O V) (o : O) (os : List O) :
    orderListQuantity inst (o :: os) =
      (inst.order o).quantity + orderListQuantity inst os := by
  simp [orderListQuantity_def]

@[simp, grind =]
theorem orderListQuantity_append (inst : RoutingInstance F O V) (os₁ os₂ : List O) :
    orderListQuantity inst (os₁ ++ os₂) =
      orderListQuantity inst os₁ + orderListQuantity inst os₂ := by
  simp [orderListQuantity_def]

/-- Total quantity is invariant under list permutation. -/
theorem orderListQuantity_perm (inst : RoutingInstance F O V) {os₁ os₂ : List O}
    (h : os₁.Perm os₂) : orderListQuantity inst os₁ = orderListQuantity inst os₂ :=
  (h.map _).sum_eq

/-- Total quantity of any order list is nonnegative when `inst` is well-posed. -/
theorem orderListQuantity_nonneg {inst : RoutingInstance F O V} (h : inst.WellPosed)
    (os : List O) : 0 ≤ orderListQuantity inst os := by
  rw [orderListQuantity_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨o, _, rfl⟩
    exact h.quantity_nonneg o

/-- Total unloading duration of a list of orders under `inst`. -/
noncomputable def unloadDuration (inst : RoutingInstance F O V) (os : List O) : ℝ :=
  (os.map fun o ↦ (inst.order o).unloadTime).sum

/-- Definitional unfolding of `unloadDuration`. -/
theorem unloadDuration_def (inst : RoutingInstance F O V) (os : List O) :
    unloadDuration inst os = (os.map fun o ↦ (inst.order o).unloadTime).sum := rfl

@[simp, grind =]
theorem unloadDuration_nil (inst : RoutingInstance F O V) :
    unloadDuration inst [] = 0 := by
  simp [unloadDuration_def]

@[simp, grind =]
theorem unloadDuration_cons (inst : RoutingInstance F O V) (o : O) (os : List O) :
    unloadDuration inst (o :: os) = (inst.order o).unloadTime + unloadDuration inst os := by
  simp [unloadDuration_def]

@[simp, grind =]
theorem unloadDuration_append (inst : RoutingInstance F O V) (os₁ os₂ : List O) :
    unloadDuration inst (os₁ ++ os₂) =
      unloadDuration inst os₁ + unloadDuration inst os₂ := by
  simp [unloadDuration_def]

/-- Total unloading duration is invariant under list permutation. -/
theorem unloadDuration_perm (inst : RoutingInstance F O V) {os₁ os₂ : List O}
    (h : os₁.Perm os₂) : unloadDuration inst os₁ = unloadDuration inst os₂ :=
  (h.map _).sum_eq

/-- Total unloading duration is nonnegative when `inst` is well-posed. -/
theorem unloadDuration_nonneg {inst : RoutingInstance F O V} (h : inst.WellPosed)
    (os : List O) : 0 ≤ unloadDuration inst os := by
  rw [unloadDuration_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨o, _, rfl⟩
    exact h.unloadTime_nonneg o

/-- Total loading duration of a list of orders under `inst`. -/
noncomputable def loadDuration (inst : RoutingInstance F O V) (os : List O) : ℝ :=
  (os.map fun o ↦ (inst.order o).loadTime).sum

/-- Definitional unfolding of `loadDuration`. -/
theorem loadDuration_def (inst : RoutingInstance F O V) (os : List O) :
    loadDuration inst os = (os.map fun o ↦ (inst.order o).loadTime).sum := rfl

@[simp, grind =]
theorem loadDuration_nil (inst : RoutingInstance F O V) :
    loadDuration inst [] = 0 := by
  simp [loadDuration_def]

@[simp, grind =]
theorem loadDuration_cons (inst : RoutingInstance F O V) (o : O) (os : List O) :
    loadDuration inst (o :: os) = (inst.order o).loadTime + loadDuration inst os := by
  simp [loadDuration_def]

@[simp, grind =]
theorem loadDuration_append (inst : RoutingInstance F O V) (os₁ os₂ : List O) :
    loadDuration inst (os₁ ++ os₂) = loadDuration inst os₁ + loadDuration inst os₂ := by
  simp [loadDuration_def]

/-- Total loading duration is invariant under list permutation. -/
theorem loadDuration_perm (inst : RoutingInstance F O V) {os₁ os₂ : List O}
    (h : os₁.Perm os₂) : loadDuration inst os₁ = loadDuration inst os₂ :=
  (h.map _).sum_eq

/-- Total loading duration is nonnegative when `inst` is well-posed. -/
theorem loadDuration_nonneg {inst : RoutingInstance F O V} (h : inst.WellPosed)
    (os : List O) : 0 ≤ loadDuration inst os := by
  rw [loadDuration_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨o, _, rfl⟩
    exact h.loadTime_nonneg o

/-- Total service time at a factory visit: dock approaching plus unloading plus loading. -/
noncomputable def visitServiceTime (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) : ℝ :=
  inst.dockingTime + unloadDuration inst vis.deliveries + loadDuration inst vis.pickups

/-- Definitional unfolding of `visitServiceTime`. -/
theorem visitServiceTime_def (inst : RoutingInstance F O V) (vis : FactoryVisit F O) :
    visitServiceTime inst vis =
      inst.dockingTime + unloadDuration inst vis.deliveries + loadDuration inst vis.pickups := rfl

@[simp, grind =]
theorem visitServiceTime_mk (inst : RoutingInstance F O V) (f : F) (ta td : ℝ)
    (ds ps : List O) :
    visitServiceTime inst ⟨f, ta, td, ds, ps⟩ =
      inst.dockingTime + unloadDuration inst ds + loadDuration inst ps := rfl

/-- Total service time at any visit is nonnegative when `inst` is well-posed. -/
theorem visitServiceTime_nonneg {inst : RoutingInstance F O V} (h : inst.WellPosed)
    (vis : FactoryVisit F O) : 0 ≤ visitServiceTime inst vis := by
  rw [visitServiceTime_def]
  linarith [h.dockingTime_nonneg, unloadDuration_nonneg h vis.deliveries,
    loadDuration_nonneg h vis.pickups]

/-- Service time at any visit is at least the dock approaching time when `inst` is well-posed. -/
theorem dockingTime_le_visitServiceTime {inst : RoutingInstance F O V} (h : inst.WellPosed)
    (vis : FactoryVisit F O) : inst.dockingTime ≤ visitServiceTime inst vis := by
  rw [visitServiceTime_def]
  linarith [unloadDuration_nonneg h vis.deliveries, loadDuration_nonneg h vis.pickups]

end ServiceAndLoad

end ProblemInstance

end Papers.arxiv_2405_01915
