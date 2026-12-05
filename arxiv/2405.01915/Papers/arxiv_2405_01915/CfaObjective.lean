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

public import Papers.arxiv_2405_01915.SdpModel
public import Papers.arxiv_2405_01915.RouteFeasibility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CFA Reward Functions, Solution Objective, and Vehicle Committed Time

Formalization of inter-factory distance (`routeChainDistance`, `vehicleActionDistance`,
`totalDistance`), visit and route-plan tardiness (`visitTardiness`, `routePlanTardiness`,
`totalTardiness`), docking waiting time (`totalWaitingTime`), idle vehicle count
(`isIdleVehicle`, `idleVehicleCount`), original SDP reward `R_0` (`reward₀`), perturbed Cost
Function Approximation (CFA) reward `R` (`cfaReward`), global solution objective `cost(x)`
(`solutionCost`), and vehicle committed time (`committedTime`) from Markó Horváth, Tamás Kis, and
Péter Györgyi, *A cost function approximation method for dynamic vehicle routing with docking and
LIFO constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Distances & tardiness**: `Papers.arxiv_2405_01915.routeChainDistance`,
  `Papers.arxiv_2405_01915.vehicleActionDistance`, `Papers.arxiv_2405_01915.totalDistance`,
  `Papers.arxiv_2405_01915.visitTardiness`, `Papers.arxiv_2405_01915.routePlanTardiness`,
  `Papers.arxiv_2405_01915.totalTardiness`.
- **CFA penalties, rewards & committed time**: `Papers.arxiv_2405_01915.totalWaitingTime`,
  `Papers.arxiv_2405_01915.IsFeasibleAction.totalWaitingTime_nonneg`,
  `Papers.arxiv_2405_01915.isIdleVehicle`, `Papers.arxiv_2405_01915.idleVehicleCount`,
  `Papers.arxiv_2405_01915.reward₀`, `Papers.arxiv_2405_01915.cfaReward`,
  `Papers.arxiv_2405_01915.solutionCost`, `Papers.arxiv_2405_01915.committedTime`,
  `Papers.arxiv_2405_01915.cfaReward_zero_penalties`,
  `Papers.arxiv_2405_01915.reward₀_le_cfaReward`,
  `Papers.arxiv_2405_01915.solutionCost_eq_reward₀_initial`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1 (`\label{sec:SDP}`, lines 470–644): reward `R_0` (`totalDistance`,
  `totalTardiness`, `reward₀`, eq. `\label{eq:reward_0}`) and objective `cost(x)` (`solutionCost`,
  eq. `\label{eq:obj}`).
- Section 4.1 (`\label{sec:CFA_cost}`, lines 830–856): waiting penalty `\mathbf{f}_3`
  (`totalWaitingTime`), idle vehicle count `\mathbf{f}_4` (`isIdleVehicle`, `idleVehicleCount`),
  and perturbed CFA reward `R` (`cfaReward`, eq. `\label{eq:obj:manipulated}`).
- Section 5.3.1 (lines 1612–1615): vehicle committed time (`committedTime`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section RewardsAndCommittedTime

variable {F O V : Type*}

/-- Sum of inter-factory distances between consecutive visits in a route plan `\theta`. -/
noncomputable def routeChainDistance (inst : RoutingInstance F O V) : RoutePlan F O → ℝ
  | [] | [_] => 0
  | vis₁ :: vis₂ :: rest =>
      inst.dist vis₁.factory vis₂.factory + routeChainDistance inst (vis₂ :: rest)

/-- Definitional unfolding of `routeChainDistance`. -/
theorem routeChainDistance_def (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    routeChainDistance inst θ = match θ with
      | [] | [_] => 0
      | vis₁ :: vis₂ :: rest =>
          inst.dist vis₁.factory vis₂.factory + routeChainDistance inst (vis₂ :: rest) := by
  cases θ with | nil => rfl | cons _ rest => cases rest <;> rfl

@[simp, grind =]
theorem routeChainDistance_nil (inst : RoutingInstance F O V) :
    routeChainDistance inst [] = 0 := rfl

@[simp, grind =]
theorem routeChainDistance_singleton (inst : RoutingInstance F O V) (vis : FactoryVisit F O) :
    routeChainDistance inst [vis] = 0 := rfl

@[simp, grind =]
theorem routeChainDistance_cons_cons (inst : RoutingInstance F O V)
    (vis₁ vis₂ : FactoryVisit F O) (rest : RoutePlan F O) :
    routeChainDistance inst (vis₁ :: vis₂ :: rest) =
      inst.dist vis₁.factory vis₂.factory + routeChainDistance inst (vis₂ :: rest) := rfl

/-- Consecutive route-plan distance is nonnegative in a well-posed instance. -/
theorem routeChainDistance_nonneg {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    (θ : RoutePlan F O) : 0 ≤ routeChainDistance inst θ := by
  induction θ with
  | nil => simp
  | cons vis₁ rest ih => cases rest with
    | nil => simp
    | cons vis₂ _ =>
        rw [routeChainDistance_cons_cons]
        exact add_nonneg (hwp.dist_nonneg vis₁.factory vis₂.factory) ih

/-- Distance contributed by a single vehicle under status `vs` and route plan `\theta`. -/
noncomputable def vehicleActionDistance (inst : RoutingInstance F O V)
    (vs : VehicleStatus F O) (θ : RoutePlan F O) : ℝ :=
  (match vs.curr, θ with
    | some (f₀, _), vis₁ :: _ => inst.dist f₀ vis₁.factory
    | _, _ => 0) + routeChainDistance inst θ

/-- Definitional unfolding of `vehicleActionDistance`. -/
theorem vehicleActionDistance_def (inst : RoutingInstance F O V)
    (vs : VehicleStatus F O) (θ : RoutePlan F O) :
    vehicleActionDistance inst vs θ = (match vs.curr, θ with
      | some (f₀, _), vis₁ :: _ => inst.dist f₀ vis₁.factory
      | _, _ => 0) + routeChainDistance inst θ := rfl

@[simp, grind =]
theorem vehicleActionDistance_nil (inst : RoutingInstance F O V) (vs : VehicleStatus F O) :
    vehicleActionDistance inst vs [] = 0 := by
  rw [vehicleActionDistance_def, routeChainDistance_nil]; cases vs.curr <;> simp

@[simp, grind =]
theorem vehicleActionDistance_none (inst : RoutingInstance F O V) (c : List O)
    (p θ : RoutePlan F O) :
    vehicleActionDistance inst ⟨none, c, p⟩ θ = routeChainDistance inst θ := by
  rw [vehicleActionDistance_def]; simp

@[simp, grind =]
theorem vehicleActionDistance_some_cons (inst : RoutingInstance F O V) (f : F) (td₀ : ℝ)
    (c : List O) (p : RoutePlan F O) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O) :
    vehicleActionDistance inst ⟨some (f, td₀), c, p⟩ (vis₁ :: rest) =
      inst.dist f vis₁.factory + routeChainDistance inst (vis₁ :: rest) := rfl

/-- Single-vehicle action distance is nonnegative in a well-posed instance. -/
theorem vehicleActionDistance_nonneg {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    (vs : VehicleStatus F O) (θ : RoutePlan F O) : 0 ≤ vehicleActionDistance inst vs θ := by
  rw [vehicleActionDistance_def]; refine add_nonneg ?_ (routeChainDistance_nonneg hwp θ)
  cases vs.curr with
  | none => exact le_rfl
  | some p =>
      cases θ with
      | nil => exact le_rfl
      | cons vis₁ _ => exact hwp.dist_nonneg p.1 vis₁.factory

/-- Total distance `\mathbf{f}_1(s_k, x_k)` traveled across the fleet. -/
noncomputable def totalDistance [Fintype V] (inst : RoutingInstance F O V)
    (s : SDPState F O V) (x : Action F O V) : ℝ :=
  ∑ v : V, vehicleActionDistance inst (s.vehicles v) (x v)

/-- Definitional unfolding of `totalDistance`. -/
theorem totalDistance_def [Fintype V] (inst : RoutingInstance F O V)
    (s : SDPState F O V) (x : Action F O V) :
    totalDistance inst s x = ∑ v : V, vehicleActionDistance inst (s.vehicles v) (x v) := rfl

/-- Total distance `\mathbf{f}_1(s, x)` is nonnegative in a well-posed instance. -/
theorem totalDistance_nonneg [Fintype V] {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    (s : SDPState F O V) (x : Action F O V) : 0 ≤ totalDistance inst s x := by
  rw [totalDistance_def]
  exact Finset.sum_nonneg fun v _ ↦ vehicleActionDistance_nonneg hwp (s.vehicles v) (x v)

/-- Tardiness `\sum_{o \in D^j} \max(0, ta^j - t^d_o)` at a single factory visit. -/
noncomputable def visitTardiness (inst : RoutingInstance F O V) (vis : FactoryVisit F O) : ℝ :=
  (vis.deliveries.map fun o ↦ max 0 (vis.arrivalTime - (inst.order o).dueDate)).sum

/-- Definitional unfolding of `visitTardiness`. -/
theorem visitTardiness_def (inst : RoutingInstance F O V) (vis : FactoryVisit F O) :
    visitTardiness inst vis =
      (vis.deliveries.map fun o ↦ max 0 (vis.arrivalTime - (inst.order o).dueDate)).sum := rfl

/-- Single-visit tardiness is unconditionally nonnegative. -/
theorem visitTardiness_nonneg (inst : RoutingInstance F O V) (vis : FactoryVisit F O) :
    0 ≤ visitTardiness inst vis := by
  rw [visitTardiness_def]
  exact List.sum_nonneg fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨o, _, rfl⟩; exact le_max_left 0 _

/-- Total tardiness `\sum_j \sum_{o \in D^j} \max(0, ta^j - t^d_o)` of a route plan `\theta`. -/
noncomputable def routePlanTardiness (inst : RoutingInstance F O V) (θ : RoutePlan F O) : ℝ :=
  (θ.map (visitTardiness inst)).sum

/-- Definitional unfolding of `routePlanTardiness`. -/
theorem routePlanTardiness_def (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    routePlanTardiness inst θ = (θ.map (visitTardiness inst)).sum := rfl

@[simp, grind =]
theorem routePlanTardiness_nil (inst : RoutingInstance F O V) :
    routePlanTardiness inst [] = 0 := by simp [routePlanTardiness_def]

@[simp, grind =]
theorem routePlanTardiness_cons (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    routePlanTardiness inst (vis :: θ) =
      visitTardiness inst vis + routePlanTardiness inst θ := by simp [routePlanTardiness_def]

/-- Route-plan tardiness is unconditionally nonnegative. -/
theorem routePlanTardiness_nonneg (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    0 ≤ routePlanTardiness inst θ := by
  rw [routePlanTardiness_def]
  exact List.sum_nonneg fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨vis, _, rfl⟩; exact visitTardiness_nonneg inst vis

/-- Total anticipated tardiness `\mathbf{f}_2(s_k, x_k)` across the fleet. -/
noncomputable def totalTardiness [Fintype V] (inst : RoutingInstance F O V)
    (x : Action F O V) : ℝ := ∑ v : V, routePlanTardiness inst (x v)

/-- Definitional unfolding of `totalTardiness`. -/
theorem totalTardiness_def [Fintype V] (inst : RoutingInstance F O V) (x : Action F O V) :
    totalTardiness inst x = ∑ v : V, routePlanTardiness inst (x v) := rfl

/-- Total tardiness `\mathbf{f}_2` is unconditionally nonnegative. -/
theorem totalTardiness_nonneg [Fintype V] (inst : RoutingInstance F O V)
    (x : Action F O V) : 0 ≤ totalTardiness inst x := by
  rw [totalTardiness_def]; exact Finset.sum_nonneg fun v _ ↦ routePlanTardiness_nonneg inst (x v)

/-- Total waiting time `\mathbf{f}_3(s_k, x_k)` for docking ports across the fleet. -/
noncomputable def totalWaitingTime [Fintype V] (waiting : V → List ℝ) : ℝ :=
  ∑ v : V, (waiting v).sum

/-- Definitional unfolding of `totalWaitingTime`. -/
theorem totalWaitingTime_def [Fintype V] (waiting : V → List ℝ) :
    totalWaitingTime waiting = ∑ v : V, (waiting v).sum := rfl

/-- Total waiting time `\mathbf{f}_3` is nonnegative when every entry is nonnegative. -/
theorem totalWaitingTime_nonneg [Fintype V] {waiting : V → List ℝ}
    (h : ∀ v, ∀ w ∈ waiting v, 0 ≤ w) : 0 ≤ totalWaitingTime waiting := by
  rw [totalWaitingTime_def]; exact Finset.sum_nonneg fun v _ ↦ List.sum_nonneg (h v)

/-- Total waiting time is nonnegative for every feasible action. -/
theorem IsFeasibleAction.totalWaitingTime_nonneg [Fintype V] [DecidableEq O]
    {inst : RoutingInstance F O V} {s : SDPState F O V} {x : Action F O V}
    {waiting : V → List ℝ} (h : IsFeasibleAction inst s x waiting) :
    0 ≤ totalWaitingTime waiting := by
  refine Papers.arxiv_2405_01915.totalWaitingTime_nonneg fun v w hw ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hsb := (h.feasibleInState v).satisfiesRoutingConstraints.2
  exact (hsb.getElem (hsb.length_eq ▸ hj)).1

/-- Predicate characterizing an idle vehicle: `\theta = []` and at a factory with
`td < \tau_{next}`. -/
def isIdleVehicle (vs : VehicleStatus F O) (τ_next : ℝ) (θ : RoutePlan F O) : Prop :=
  θ = [] ∧ ∃ f td, vs.curr = some (f, td) ∧ td < τ_next

/-- Definitional unfolding of `isIdleVehicle`. -/
theorem isIdleVehicle_def (vs : VehicleStatus F O) (τ_next : ℝ) (θ : RoutePlan F O) :
    isIdleVehicle vs τ_next θ = (θ = [] ∧ ∃ f td, vs.curr = some (f, td) ∧ td < τ_next) := rfl

@[simp, grind =]
theorem isIdleVehicle_iff (vs : VehicleStatus F O) (τ_next : ℝ) (θ : RoutePlan F O) :
    isIdleVehicle vs τ_next θ ↔ θ = [] ∧ ∃ f td, vs.curr = some (f, td) ∧ td < τ_next :=
  Iff.rfl

/-- Total number `\mathbf{f}_4(s_k, x_k)` of idle vehicles against `\tau_{k+1} = s.time + Δ`. -/
noncomputable def idleVehicleCount [Fintype V] (s : SDPState F O V) (Δ : ℝ)
    (x : Action F O V) : ℕ :=
  (@Finset.filter V (fun v ↦ isIdleVehicle (s.vehicles v) (s.time + Δ) (x v))
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `idleVehicleCount`. -/
theorem idleVehicleCount_def [Fintype V] (s : SDPState F O V) (Δ : ℝ) (x : Action F O V) :
    idleVehicleCount s Δ x = (@Finset.filter V
      (fun v ↦ isIdleVehicle (s.vehicles v) (s.time + Δ) (x v))
      (Classical.decPred _) Finset.univ).card := rfl

/-- If every vehicle has a nonempty planned route, the idle vehicle count is zero. -/
theorem idleVehicleCount_eq_zero_of_forall_ne_nil [Fintype V] (s : SDPState F O V) (Δ : ℝ)
    (x : Action F O V) (h : ∀ v, x v ≠ []) : idleVehicleCount s Δ x = 0 := by
  rw [idleVehicleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv; rw [@Finset.mem_filter, isIdleVehicle_iff] at hv; exact h v hv.2.1

/-- Original SDP reward `R_0(s_k, x_k)` (eq. `\label{eq:reward_0}`). -/
noncomputable def reward₀ [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) (s : SDPState F O V) (x : Action F O V) : ℝ :=
  lam₁ * totalDistance inst s x + lam₂ * totalTardiness inst x

/-- Definitional unfolding of `reward₀`. -/
theorem reward₀_def [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) (s : SDPState F O V) (x : Action F O V) :
    reward₀ inst lam₁ lam₂ s x =
      lam₁ * totalDistance inst s x + lam₂ * totalTardiness inst x := rfl

/-- Original reward `R_0` is nonnegative for nonnegative weights and a well-posed instance. -/
theorem reward₀_nonneg [Fintype V] {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (s : SDPState F O V) (x : Action F O V) : 0 ≤ reward₀ inst lam₁ lam₂ s x := by
  rw [reward₀_def]
  exact add_nonneg (mul_nonneg h₁ (totalDistance_nonneg hwp s x))
    (mul_nonneg h₂ (totalTardiness_nonneg inst x))

/-- Perturbed CFA reward `R(s_k, x_k)` (eq. `\label{eq:obj:manipulated}`). -/
noncomputable def cfaReward [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ lam₃ lam₄ : ℝ) (s : SDPState F O V) (Δ : ℝ)
    (x : Action F O V) (waiting : V → List ℝ) : ℝ :=
  lam₁ * totalDistance inst s x + lam₂ * totalTardiness inst x +
    lam₃ * totalWaitingTime waiting + lam₄ * (idleVehicleCount s Δ x : ℝ)

/-- Definitional unfolding of `cfaReward`. -/
theorem cfaReward_def [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ lam₃ lam₄ : ℝ) (s : SDPState F O V) (Δ : ℝ)
    (x : Action F O V) (waiting : V → List ℝ) :
    cfaReward inst lam₁ lam₂ lam₃ lam₄ s Δ x waiting =
      lam₁ * totalDistance inst s x + lam₂ * totalTardiness inst x +
        lam₃ * totalWaitingTime waiting + lam₄ * (idleVehicleCount s Δ x : ℝ) := rfl

/-- Perturbed CFA reward `R` is nonnegative under nonnegative multipliers, well-posed instance,
and nonnegative waiting times. -/
theorem cfaReward_nonneg [Fintype V] {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    {lam₁ lam₂ lam₃ lam₄ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (s : SDPState F O V) (Δ : ℝ) (x : Action F O V) {waiting : V → List ℝ}
    (hw : ∀ v, ∀ w ∈ waiting v, 0 ≤ w) :
    0 ≤ cfaReward inst lam₁ lam₂ lam₃ lam₄ s Δ x waiting := by
  rw [cfaReward_def]
  have hr₀ := reward₀_nonneg hwp h₁ h₂ s x; rw [reward₀_def] at hr₀
  exact add_nonneg (add_nonneg hr₀ (mul_nonneg h₃ (totalWaitingTime_nonneg hw)))
    (mul_nonneg h₄ (Nat.cast_nonneg _))

/-- With `\lambda_3 = \lambda_4 = 0`, `cfaReward` reduces to `reward₀`. -/
theorem cfaReward_zero_penalties [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) {lam₃ lam₄ : ℝ} (h₃ : lam₃ = 0) (h₄ : lam₄ = 0)
    (s : SDPState F O V) (Δ : ℝ) (x : Action F O V) (waiting : V → List ℝ) :
    cfaReward inst lam₁ lam₂ lam₃ lam₄ s Δ x waiting = reward₀ inst lam₁ lam₂ s x := by
  rw [cfaReward_def, reward₀_def, h₃, h₄]; ring

/-- For nonnegative CFA penalties `\lambda_3, \lambda_4 ≥ 0` and nonnegative waiting times,
`reward₀ ≤ cfaReward`. -/
theorem reward₀_le_cfaReward [Fintype V] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) {lam₃ lam₄ : ℝ} (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (s : SDPState F O V) (Δ : ℝ) (x : Action F O V) {waiting : V → List ℝ}
    (hw : ∀ v, ∀ w ∈ waiting v, 0 ≤ w) :
    reward₀ inst lam₁ lam₂ s x ≤ cfaReward inst lam₁ lam₂ lam₃ lam₄ s Δ x waiting := by
  rw [reward₀_def, cfaReward_def]
  linarith [mul_nonneg h₃ (totalWaitingTime_nonneg hw),
    mul_nonneg h₄ (Nat.cast_nonneg (idleVehicleCount s Δ x) : (0 : ℝ) ≤ _)]

/-- Global solution objective `\mathit{cost}(x) = R_0(s_0, x)` (eq. `\label{eq:obj}`). -/
noncomputable def solutionCost [Fintype V] [Fintype O] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) (x : Action F O V) : ℝ := reward₀ inst lam₁ lam₂ (initialSDPState inst) x

/-- `solutionCost` coincides with `reward₀` evaluated at `initialSDPState inst`. -/
theorem solutionCost_eq_reward₀_initial [Fintype V] [Fintype O] (inst : RoutingInstance F O V)
    (lam₁ lam₂ : ℝ) (x : Action F O V) :
    solutionCost inst lam₁ lam₂ x = reward₀ inst lam₁ lam₂ (initialSDPState inst) x := rfl

/-- Under initial-factory anchoring and well-posedness, `solutionCost` equals the weighted sum
of `routeChainDistance` and `totalTardiness`. -/
theorem solutionCost_eq_chainDistance_of_initialFactory [Fintype V] [Fintype O]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) (lam₁ lam₂ : ℝ) {x : Action F O V}
    (hinit : ∀ v vis rest, x v = vis :: rest → vis.factory = inst.initialFactory v) :
    solutionCost inst lam₁ lam₂ x =
      lam₁ * (∑ v : V, routeChainDistance inst (x v)) + lam₂ * totalTardiness inst x := by
  rw [solutionCost_eq_reward₀_initial, reward₀_def, totalDistance_def]
  congr 1; congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [initialSDPState_vehicles]
  cases hx : x v with
  | nil => simp
  | cons vis₁ rest =>
      rw [vehicleActionDistance_def]; simp only [hinit v vis₁ rest hx, hwp.dist_self, zero_add]

/-- Committed time of a vehicle at update time `\tau`. -/
noncomputable def committedTime (τ : ℝ) (vs : VehicleStatus F O) : ℝ :=
  match vs.curr with
  | some (_, td) => max 0 (td - τ)
  | none => match vs.plan with | vis₁ :: _ => max 0 (vis₁.departureTime - τ) | [] => 0

/-- Definitional unfolding of `committedTime`. -/
theorem committedTime_def (τ : ℝ) (vs : VehicleStatus F O) :
    committedTime τ vs = match vs.curr with
      | some (_, td) => max 0 (td - τ)
      | none => match vs.plan with | vis₁ :: _ => max 0 (vis₁.departureTime - τ) | [] => 0 :=
  rfl

@[simp, grind =]
theorem committedTime_some (τ : ℝ) (f : F) (td : ℝ) (c : List O) (p : RoutePlan F O) :
    committedTime τ ⟨some (f, td), c, p⟩ = max 0 (td - τ) := rfl

@[simp, grind =]
theorem committedTime_none_cons (τ : ℝ) (c : List O) (vis₁ : FactoryVisit F O)
    (rest : RoutePlan F O) :
    committedTime τ ⟨none, c, vis₁ :: rest⟩ = max 0 (vis₁.departureTime - τ) := rfl

@[simp, grind =]
theorem committedTime_none_nil (τ : ℝ) (c : List O) :
    committedTime τ (⟨none, c, []⟩ : VehicleStatus F O) = 0 := rfl

/-- Committed time is unconditionally nonnegative. -/
theorem committedTime_nonneg (τ : ℝ) (vs : VehicleStatus F O) : 0 ≤ committedTime τ vs := by
  rw [committedTime_def]
  cases vs.curr with
  | some _ => exact le_max_left 0 _
  | none => cases vs.plan with | nil => exact le_rfl | cons _ _ => exact le_max_left 0 _

/-- When `vs.curr = some (f, td)` and `\tau ≤ td`, committed time equals `td - \tau`. -/
theorem committedTime_some_of_le {τ td : ℝ} (h : τ ≤ td) (f : F) (c : List O)
    (p : RoutePlan F O) : committedTime τ ⟨some (f, td), c, p⟩ = td - τ := by
  rw [committedTime_some, max_eq_right (sub_nonneg.mpr h)]

/-- When `vs.curr = none`, `vs.plan = vis₁ :: rest`, and `\tau ≤ vis₁.departureTime`, committed
time equals `vis₁.departureTime - \tau`. -/
theorem committedTime_none_cons_of_le {τ : ℝ} {vis₁ : FactoryVisit F O}
    (h : τ ≤ vis₁.departureTime) (c : List O) (rest : RoutePlan F O) :
    committedTime τ ⟨none, c, vis₁ :: rest⟩ = vis₁.departureTime - τ := by
  rw [committedTime_none_cons, max_eq_right (sub_nonneg.mpr h)]

end RewardsAndCommittedTime

end Papers.arxiv_2405_01915
