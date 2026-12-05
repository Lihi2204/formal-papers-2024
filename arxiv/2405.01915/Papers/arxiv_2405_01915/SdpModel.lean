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

public import Papers.arxiv_2405_01915.RouteFeasibility
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Decision Process Epochs, Realizations, States, and Feasible Actions

Formalization of update epochs (`epochTime`), dynamic order realizations (`epochRealization`),
vehicle status (`VehicleStatus`), SDP states (`SDPState`, `initialSDPState`), routing actions
(`Action`), first-visit commitment (`IsFirstVisitCommitted`), and action feasibility
(`IsFeasibleAction`) from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function
approximation method for dynamic vehicle routing with docking and LIFO constraints*
(`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Epochs & realizations**: `Papers.arxiv_2405_01915.epochTime`,
  `Papers.arxiv_2405_01915.epochTime_mono`, `Papers.arxiv_2405_01915.epochRealization`,
  `Papers.arxiv_2405_01915.epochRealization_disjoint`,
  `Papers.arxiv_2405_01915.mem_biUnion_epochRealization_iff`.
- **States, vehicles & actions**: `Papers.arxiv_2405_01915.VehicleStatus`,
  `Papers.arxiv_2405_01915.SDPState`, `Papers.arxiv_2405_01915.initialSDPState`,
  `Papers.arxiv_2405_01915.Action`, `Papers.arxiv_2405_01915.IsFirstVisitCommitted`,
  `Papers.arxiv_2405_01915.IsFeasibleAction`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1 (`\label{sec:SDP}`, lines 470–644): epochs (`epochTime`), dynamic realizations
  (`epochRealization`), vehicle status (`VehicleStatus`), states (`SDPState`, `initialSDPState`),
  actions (`Action`), first-visit commitment (`IsFirstVisitCommitted`), and feasible actions
  (`IsFeasibleAction`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section EpochsAndRealizations

variable {F O V : Type*}

/-- Update time `\tau_k = k \cdot \Delta` of epoch `k` for epoch length `Δ`. -/
def epochTime (Δ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * Δ

/-- Definitional unfolding of `epochTime`. -/
theorem epochTime_def (Δ : ℝ) (k : ℕ) : epochTime Δ k = (k : ℝ) * Δ := rfl

@[simp, grind =]
theorem epochTime_zero (Δ : ℝ) : epochTime Δ 0 = 0 := by simp [epochTime_def]

@[simp, grind =]
theorem epochTime_succ (Δ : ℝ) (k : ℕ) : epochTime Δ (k + 1) = epochTime Δ k + Δ := by
  rw [epochTime_def, epochTime_def, Nat.cast_succ]; ring

/-- Epoch times are nonnegative when `0 ≤ Δ`. -/
theorem epochTime_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℕ) : 0 ≤ epochTime Δ k := by
  rw [epochTime_def]; exact mul_nonneg (Nat.cast_nonneg k) hΔ

/-- Epoch times are monotonically nondecreasing when `0 ≤ Δ`. -/
theorem epochTime_mono {Δ : ℝ} (hΔ : 0 ≤ Δ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    epochTime Δ k₁ ≤ epochTime Δ k₂ := by
  rw [epochTime_def, epochTime_def]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔ

/-- Epoch times are strictly increasing when `0 < Δ`. -/
theorem epochTime_strictMono {Δ : ℝ} (hΔ : 0 < Δ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    epochTime Δ k₁ < epochTime Δ k₂ := by
  rw [epochTime_def, epochTime_def]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) hΔ

/-- Dynamic realization `\omega_k` at epoch `k`: orders with `t^p_o ≤ 0` at `k = 0`, and orders
with `\tau_n < t^p_o ≤ \tau_{n+1}` at `k = n + 1`. -/
noncomputable def epochRealization [Fintype O] (inst : RoutingInstance F O V)
    (Δ : ℝ) : ℕ → Finset O
  | 0 => @Finset.filter O (fun o ↦ (inst.order o).releaseTime ≤ 0)
      (Classical.decPred _) Finset.univ
  | n + 1 => @Finset.filter O
      (fun o ↦ epochTime Δ n < (inst.order o).releaseTime ∧
        (inst.order o).releaseTime ≤ epochTime Δ (n + 1))
      (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `epochRealization` at epoch `0`. -/
theorem epochRealization_zero_def [Fintype O] (inst : RoutingInstance F O V) (Δ : ℝ) :
    epochRealization inst Δ 0 = @Finset.filter O (fun o ↦ (inst.order o).releaseTime ≤ 0)
      (Classical.decPred _) Finset.univ := rfl

/-- Definitional unfolding of `epochRealization` at epoch `n + 1`. -/
theorem epochRealization_succ_def [Fintype O] (inst : RoutingInstance F O V) (Δ : ℝ) (n : ℕ) :
    epochRealization inst Δ (n + 1) = @Finset.filter O
      (fun o ↦ epochTime Δ n < (inst.order o).releaseTime ∧
        (inst.order o).releaseTime ≤ epochTime Δ (n + 1))
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_epochRealization_zero [Fintype O] (inst : RoutingInstance F O V) (Δ : ℝ) (o : O) :
    o ∈ epochRealization inst Δ 0 ↔ (inst.order o).releaseTime ≤ 0 := by
  rw [epochRealization_zero_def, @Finset.mem_filter]; exact ⟨(·.2), (⟨Finset.mem_univ o, ·⟩)⟩

@[simp, grind =]
theorem mem_epochRealization_succ [Fintype O] (inst : RoutingInstance F O V)
    (Δ : ℝ) (n : ℕ) (o : O) :
    o ∈ epochRealization inst Δ (n + 1) ↔
      epochTime Δ n < (inst.order o).releaseTime ∧
        (inst.order o).releaseTime ≤ epochTime Δ (n + 1) := by
  rw [epochRealization_succ_def, @Finset.mem_filter]; exact ⟨(·.2), (⟨Finset.mem_univ o, ·⟩)⟩

/-- For nonnegative release times, `epochRealization inst Δ 0` holds iff `releaseTime = 0`. -/
theorem mem_epochRealization_zero_of_nonneg [Fintype O] (inst : RoutingInstance F O V)
    (Δ : ℝ) {o : O} (ho : 0 ≤ (inst.order o).releaseTime) :
    o ∈ epochRealization inst Δ 0 ↔ (inst.order o).releaseTime = 0 := by
  rw [mem_epochRealization_zero]; exact ⟨fun h ↦ le_antisymm h ho, fun h ↦ h.le⟩

/-- Distinct epochs have disjoint dynamic order realizations when `0 < Δ`. -/
theorem epochRealization_disjoint [Fintype O] (inst : RoutingInstance F O V)
    {Δ : ℝ} (hΔ : 0 < Δ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (epochRealization inst Δ k₁) (epochRealization inst Δ k₂) := by
  rw [Finset.disjoint_left]; intro o ho₁ ho₂
  cases k₁ with
  | zero => cases k₂ with
    | zero => exact hk rfl
    | succ n₂ =>
        rw [mem_epochRealization_zero] at ho₁; rw [mem_epochRealization_succ] at ho₂
        linarith [epochTime_nonneg hΔ.le n₂]
  | succ n₁ => cases k₂ with
    | zero =>
        rw [mem_epochRealization_succ] at ho₁; rw [mem_epochRealization_zero] at ho₂
        linarith [epochTime_nonneg hΔ.le n₁]
    | succ n₂ =>
        rw [mem_epochRealization_succ] at ho₁ ho₂
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hk (congrArg Nat.succ h)) with hlt | hlt
        · linarith [epochTime_mono hΔ.le (Nat.succ_le_of_lt hlt)]
        · linarith [epochTime_mono hΔ.le (Nat.succ_le_of_lt hlt)]

/-- An order belongs to the union of dynamic realizations over epochs `0, ..., K` iff its
release time is at most `\tau_K`. -/
theorem mem_biUnion_epochRealization_iff [Fintype O] [DecidableEq O]
    (inst : RoutingInstance F O V) {Δ : ℝ} (hΔ : 0 < Δ) (K : ℕ) (o : O) :
    o ∈ (Finset.range (K + 1)).biUnion (epochRealization inst Δ) ↔
      (inst.order o).releaseTime ≤ epochTime Δ K := by
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨k, hk, ho⟩
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero =>
        rw [mem_epochRealization_zero] at ho
        exact le_trans ho (by simpa using epochTime_mono hΔ.le (Nat.zero_le K))
    | succ n =>
        rw [mem_epochRealization_succ] at ho; exact le_trans ho.2 (epochTime_mono hΔ.le hk_le)
  · intro hle
    induction K with
    | zero =>
        rw [epochTime_zero] at hle
        exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0),
          (mem_epochRealization_zero inst Δ o).mpr hle⟩
    | succ n ih =>
        by_cases hprev : (inst.order o).releaseTime ≤ epochTime Δ n
        · obtain ⟨k, hk, ho⟩ := ih hprev
          exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), ho⟩
        · exact ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)),
            (mem_epochRealization_succ inst Δ n o).mpr ⟨lt_of_not_ge hprev, hle⟩⟩

/-- When `0 < Δ`, every order eventually appears in some epoch realization. -/
theorem exists_epochRealization [Fintype O] (inst : RoutingInstance F O V)
    {Δ : ℝ} (hΔ : 0 < Δ) (o : O) : ∃ k, o ∈ epochRealization inst Δ k := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((inst.order o).releaseTime / Δ)
  have hle : (inst.order o).releaseTime ≤ epochTime Δ K := by
    rw [epochTime_def]; exact ((div_lt_iff₀ hΔ).mp hK).le
  obtain ⟨k, _, ho⟩ :=
    Finset.mem_biUnion.mp ((mem_biUnion_epochRealization_iff inst hΔ K o).mpr hle)
  exact ⟨k, ho⟩

end EpochsAndRealizations

section StatesAndActions

variable {F O V : Type*}

/-- Status `\Phi_{k,v} = (\phi^{\curr}_{k,v}, \mathcal{C}_{k,v}, \theta_{k,v})` of a
vehicle. -/
@[ext]
structure VehicleStatus (F O : Type*) where
  /-- Current factory and earliest departure time if at a factory, or `none` if en route. -/
  curr : Option (F × ℝ)
  /-- Orders currently carried by the vehicle, sorted in loading order. -/
  carried : List O
  /-- Current planned sequence of factory visits. -/
  plan : RoutePlan F O

/-- State `s_k = (\tau_k, \Phi_k, \tilde{\omega}_k)` of the sequential decision process. -/
@[ext]
structure SDPState (F O V : Type*) where
  /-- Epoch index `k`. -/
  epoch : ℕ
  /-- Current decision time `\tau_k`. -/
  time : ℝ
  /-- Status of every vehicle in the fleet. -/
  vehicles : V → VehicleStatus F O
  /-- Pool `\tilde{\omega}_k` of revealed but not yet picked up orders. -/
  unprocessed : Finset O

/-- Initial SDP state `s_0` at `\tau_0 = 0`. -/
noncomputable def initialSDPState [Fintype O] (inst : RoutingInstance F O V) :
    SDPState F O V where
  epoch := 0
  time := 0
  vehicles v := ⟨some (inst.initialFactory v, 0), [], []⟩
  unprocessed := epochRealization inst 0 0

/-- Definitional unfolding of `initialSDPState`. -/
theorem initialSDPState_def [Fintype O] (inst : RoutingInstance F O V) :
    initialSDPState inst =
      ⟨0, 0, fun v ↦ ⟨some (inst.initialFactory v, 0), [], []⟩,
        epochRealization inst 0 0⟩ := rfl

@[simp, grind =]
theorem initialSDPState_epoch [Fintype O] (inst : RoutingInstance F O V) :
    (initialSDPState inst).epoch = 0 := rfl

@[simp, grind =]
theorem initialSDPState_time [Fintype O] (inst : RoutingInstance F O V) :
    (initialSDPState inst).time = 0 := rfl

@[simp, grind =]
theorem initialSDPState_vehicles [Fintype O] (inst : RoutingInstance F O V) (v : V) :
    (initialSDPState inst).vehicles v = ⟨some (inst.initialFactory v, 0), [], []⟩ := rfl

@[simp, grind =]
theorem initialSDPState_unprocessed [Fintype O] (inst : RoutingInstance F O V) :
    (initialSDPState inst).unprocessed = epochRealization inst 0 0 := rfl

/-- Membership characterization for the initial unprocessed order pool. -/
theorem mem_initialSDPState_unprocessed [Fintype O] (inst : RoutingInstance F O V) (o : O) :
    o ∈ (initialSDPState inst).unprocessed ↔ (inst.order o).releaseTime ≤ 0 := by
  rw [initialSDPState_unprocessed, mem_epochRealization_zero]

/-- Action `x_k = (\theta^x_{k,v} : v \in \mathcal{V})` assigning a route plan to each vehicle. -/
abbrev Action (F O V : Type*) : Type _ := V → RoutePlan F O

/-- Definitional unfolding of `Action`. -/
theorem action_def (F O V : Type*) : Action F O V = (V → RoutePlan F O) := rfl

/-- Commitment constraint between the current plan `prev` and a new action plan `next`. -/
def IsFirstVisitCommitted (prev next : RoutePlan F O) : Prop :=
  match prev with
  | [] => True
  | vis₀ :: _ => ∃ vis₁ rest, next = vis₁ :: rest ∧ vis₁.factory = vis₀.factory ∧
      vis₁.arrivalTime = vis₀.arrivalTime ∧ vis₁.deliveries = vis₀.deliveries

/-- Definitional unfolding of `IsFirstVisitCommitted`. -/
theorem isFirstVisitCommitted_def (prev next : RoutePlan F O) :
    IsFirstVisitCommitted prev next = (match prev with
      | [] => True
      | vis₀ :: _ => ∃ vis₁ rest, next = vis₁ :: rest ∧ vis₁.factory = vis₀.factory ∧
          vis₁.arrivalTime = vis₀.arrivalTime ∧ vis₁.deliveries = vis₀.deliveries) := rfl

@[simp, grind =]
theorem isFirstVisitCommitted_iff (prev next : RoutePlan F O) :
    IsFirstVisitCommitted prev next ↔ match prev with
      | [] => True
      | vis₀ :: _ => ∃ vis₁ rest, next = vis₁ :: rest ∧ vis₁.factory = vis₀.factory ∧
          vis₁.arrivalTime = vis₀.arrivalTime ∧ vis₁.deliveries = vis₀.deliveries := Iff.rfl

/-- Any route plan satisfies `IsFirstVisitCommitted` after an empty plan. -/
theorem isFirstVisitCommitted_nil (next : RoutePlan F O) :
    IsFirstVisitCommitted ([] : RoutePlan F O) next := trivial

/-- Every route plan satisfies `IsFirstVisitCommitted` with respect to itself. -/
theorem isFirstVisitCommitted_refl (θ : RoutePlan F O) : IsFirstVisitCommitted θ θ := by
  cases θ with | nil => simp | cons vis rest => exact ⟨vis, rest, rfl, rfl, rfl, rfl⟩

/-- Feasibility of an action `(x, waiting)` in SDP state `s`. -/
def IsFeasibleAction [DecidableEq O] (inst : RoutingInstance F O V)
    (s : SDPState F O V) (x : Action F O V) (waiting : V → List ℝ) : Prop :=
  (∀ v, RoutePlan.IsFeasibleInState inst (s.vehicles v).curr (s.vehicles v).carried
    s.unprocessed (x v) (waiting v)) ∧
  IsMutuallyCompatiblePlans (fun v ↦ (s.vehicles v).carried) x ∧
  ∀ v, IsFirstVisitCommitted (s.vehicles v).plan (x v)

/-- Definitional unfolding of `IsFeasibleAction`. -/
theorem isFeasibleAction_def [DecidableEq O] (inst : RoutingInstance F O V)
    (s : SDPState F O V) (x : Action F O V) (waiting : V → List ℝ) :
    IsFeasibleAction inst s x waiting =
      ((∀ v, RoutePlan.IsFeasibleInState inst (s.vehicles v).curr (s.vehicles v).carried
          s.unprocessed (x v) (waiting v)) ∧
        IsMutuallyCompatiblePlans (fun v ↦ (s.vehicles v).carried) x ∧
        ∀ v, IsFirstVisitCommitted (s.vehicles v).plan (x v)) := rfl

@[simp, grind =]
theorem isFeasibleAction_iff [DecidableEq O] (inst : RoutingInstance F O V)
    (s : SDPState F O V) (x : Action F O V) (waiting : V → List ℝ) :
    IsFeasibleAction inst s x waiting ↔
      ((∀ v, RoutePlan.IsFeasibleInState inst (s.vehicles v).curr (s.vehicles v).carried
          s.unprocessed (x v) (waiting v)) ∧
        IsMutuallyCompatiblePlans (fun v ↦ (s.vehicles v).carried) x ∧
        ∀ v, IsFirstVisitCommitted (s.vehicles v).plan (x v)) := Iff.rfl

namespace IsFeasibleAction

variable [DecidableEq O] {inst : RoutingInstance F O V} {s : SDPState F O V}
  {x : Action F O V} {waiting : V → List ℝ}

/-- Extracts per-vehicle state feasibility from `IsFeasibleAction`. -/
theorem feasibleInState (h : IsFeasibleAction inst s x waiting) (v : V) :
    RoutePlan.IsFeasibleInState inst (s.vehicles v).curr (s.vehicles v).carried
      s.unprocessed (x v) (waiting v) := h.1 v

/-- Extracts mutual compatibility across the fleet from `IsFeasibleAction`. -/
theorem mutuallyCompatible (h : IsFeasibleAction inst s x waiting) :
    IsMutuallyCompatiblePlans (fun v ↦ (s.vehicles v).carried) x := h.2.1

/-- Extracts first-visit commitment from `IsFeasibleAction`. -/
theorem firstVisitCommitted (h : IsFeasibleAction inst s x waiting) (v : V) :
    IsFirstVisitCommitted (s.vehicles v).plan (x v) := h.2.2 v

/-- Extracts well-formed order structure for vehicle `v` from `IsFeasibleAction`. -/
theorem wellFormedOrders (h : IsFeasibleAction inst s x waiting) (v : V) :
    RoutePlan.IsWellFormedOrders (s.vehicles v).carried (x v) :=
  (h.feasibleInState v).wellFormedOrders

/-- Extracts pickup availability in `s.unprocessed` for vehicle `v` from `IsFeasibleAction`. -/
theorem availablePickups (h : IsFeasibleAction inst s x waiting) (v : V) :
    RoutePlan.IsAvailablePickups s.unprocessed (x v) :=
  (h.feasibleInState v).availablePickups

/-- Extracts LIFO stack acceptance for vehicle `v` from `IsFeasibleAction`. -/
theorem runLifoStack_eq_some_nil (h : IsFeasibleAction inst s x waiting) (v : V) :
    runLifoStack (s.vehicles v).carried.reverse (RoutePlan.eventsOf (x v)) = some [] :=
  (h.feasibleInState v).runLifoStack_eq_some_nil

end IsFeasibleAction

end StatesAndActions

end Papers.arxiv_2405_01915
