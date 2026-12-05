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

public import Papers.arxiv_2405_01915.DockingQueue
public import Papers.arxiv_2405_01915.LifoCombinatorics
public import Papers.arxiv_2405_01915.ProblemInstance
public import Papers.arxiv_2405_01915.RouteCapacityAndTiming
public import Papers.arxiv_2405_01915.RoutePlanConstraints
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Route Plan Timing Monotonicity, State Feasibility, and Solution Feasibility

Formalization of arrival/departure monotonicity along routing-feasible plans, state feasibility of
single-vehicle route plans (`RoutePlan.IsFeasibleInState`), fleet mutual compatibility
(`IsMutuallyCompatiblePlans`), and complete solution feasibility (`IsFeasibleSolution`,
`IsFeasibleSolutionWithInitialFactory`) from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost
function approximation method for dynamic vehicle routing with docking and LIFO constraints*
(`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Timing monotonicity**:
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesServiceBounds.arrival_le_departure`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesTravelTimes.departure_le_next_arrival`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.arrival_le_departure`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.departure_le_next_arrival`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.arrival_mono`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.departure_mono`.
- **State & solution feasibility and non-vacuity witness**:
  `Papers.arxiv_2405_01915.RoutePlan.IsFeasibleInState`,
  `Papers.arxiv_2405_01915.IsMutuallyCompatiblePlans`,
  `Papers.arxiv_2405_01915.IsFeasibleSolution`,
  `Papers.arxiv_2405_01915.IsFeasibleSolutionWithInitialFactory`,
  `Papers.arxiv_2405_01915.twoVehicle_feasibleSolution_witness`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.3 (lines 585–590) and Section 3.1.7 (lines 636–643): vehicle route plans and
  initial-factory anchoring of complete solutions (`IsFeasibleSolutionWithInitialFactory`).
- Appendix B (`\label{sec:apx:feasibility}`, lines 1881–1922): feasibility of route plans in
  states (`RoutePlan.IsFeasibleInState`, `IsMutuallyCompatiblePlans`).
- Appendix D (`\label{sec:apx:feas_solution}`, lines 1972–2018): feasibility of complete
  solutions (`IsFeasibleSolution`) and the concrete two-vehicle witness
  (`twoVehicle_feasibleSolution_witness`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section TimingMonotonicity

variable {F O V : Type*}

/-- At every visit in a service-bounded plan on a well-posed instance, arrival time is at most
departure time. -/
theorem RoutePlan.SatisfiesServiceBounds.arrival_le_departure {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {θ : RoutePlan F O} {waiting : List ℝ}
    (hsb : RoutePlan.SatisfiesServiceBounds inst θ waiting) {j : ℕ} (hj : j < θ.length) :
    θ[j].arrivalTime ≤ θ[j].departureTime := by
  obtain ⟨hw0, hbd⟩ := hsb.getElem hj
  linarith [visitServiceTime_nonneg hwp θ[j]]

/-- Across every leg of a travel-time-consistent plan on a well-posed instance, departure time at
visit `j` is at most arrival time at visit `j + 1`. -/
theorem RoutePlan.SatisfiesTravelTimes.departure_le_next_arrival {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {curr : Option (F × ℝ)} {θ : RoutePlan F O}
    (htt : RoutePlan.SatisfiesTravelTimes inst curr θ) {j : ℕ} (hj : j + 1 < θ.length) :
    θ[j].departureTime ≤ θ[j + 1].arrivalTime := by
  have heq := htt.2 j hj
  linarith [hwp.travel_nonneg θ[j].factory θ[j + 1].factory]

/-- At every visit of a routing-feasible plan on a well-posed instance, arrival time is at most
departure time. -/
theorem RoutePlan.SatisfiesRoutingConstraints.arrival_le_departure {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {curr : Option (F × ℝ)} {θ : RoutePlan F O} {waiting : List ℝ}
    (hrc : RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) {j : ℕ}
    (hj : j < θ.length) :
    θ[j].arrivalTime ≤ θ[j].departureTime :=
  hrc.2.arrival_le_departure hwp hj

/-- Across every leg of a routing-feasible plan on a well-posed instance, departure time is at most
the next arrival time. -/
theorem RoutePlan.SatisfiesRoutingConstraints.departure_le_next_arrival
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {curr : Option (F × ℝ)}
    {θ : RoutePlan F O} {waiting : List ℝ}
    (hrc : RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) {j : ℕ}
    (hj : j + 1 < θ.length) :
    θ[j].departureTime ≤ θ[j + 1].arrivalTime :=
  hrc.1.departure_le_next_arrival hwp hj

/-- Arrival times are monotonically nondecreasing along a routing-feasible plan on a well-posed
instance. -/
theorem RoutePlan.SatisfiesRoutingConstraints.arrival_mono {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {curr : Option (F × ℝ)} {θ : RoutePlan F O} {waiting : List ℝ}
    (hrc : RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) {i j : ℕ}
    (hi : i < θ.length) (hj : j < θ.length) (hij : i ≤ j) :
    θ[i].arrivalTime ≤ θ[j].arrivalTime := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hj_lt : j < θ.length := Nat.lt_of_succ_lt hj
      have h1 := ih hj_lt (Nat.le_of_lt_succ hlt)
      have h2 := hrc.arrival_le_departure hwp hj_lt
      have h3 := hrc.departure_le_next_arrival hwp hj
      linarith

/-- Departure times are monotonically nondecreasing along a routing-feasible plan on a well-posed
instance. -/
theorem RoutePlan.SatisfiesRoutingConstraints.departure_mono {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {curr : Option (F × ℝ)} {θ : RoutePlan F O} {waiting : List ℝ}
    (hrc : RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) {i j : ℕ}
    (hi : i < θ.length) (hj : j < θ.length) (hij : i ≤ j) :
    θ[i].departureTime ≤ θ[j].departureTime := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h1 := hrc.departure_le_next_arrival hwp (Nat.lt_of_le_of_lt hlt hj)
    have h2 := hrc.arrival_mono hwp (Nat.lt_of_le_of_lt hlt hj) hj hlt
    have h3 := hrc.arrival_le_departure hwp hj
    linarith

end TimingMonotonicity

section StateAndSolutionFeasibility

variable {F O V : Type*}

/-- Appendix B feasibility of a single vehicle's route plan `θ` in a state with current status
`curr`, carried orders `carried`, available order pool `available`, and waiting times `waiting`. -/
def RoutePlan.IsFeasibleInState [DecidableEq O] (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (carried : List O) (available : Finset O)
    (θ : RoutePlan F O) (waiting : List ℝ) : Prop :=
  RoutePlan.IsWellFormedOrders carried θ ∧
    RoutePlan.IsAvailablePickups available θ ∧
    IsLifoPosition (RoutePlan.unsignedSeq carried θ)
      (RoutePlan.unsignedSeq carried θ).toFinset ∧
    RoutePlan.SatisfiesCapacity inst carried θ ∧
    RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting

/-- Definitional unfolding of `RoutePlan.IsFeasibleInState`. -/
theorem RoutePlan.isFeasibleInState_def [DecidableEq O] (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (carried : List O) (available : Finset O)
    (θ : RoutePlan F O) (waiting : List ℝ) :
    RoutePlan.IsFeasibleInState inst curr carried available θ waiting =
      (RoutePlan.IsWellFormedOrders carried θ ∧
        RoutePlan.IsAvailablePickups available θ ∧
        IsLifoPosition (RoutePlan.unsignedSeq carried θ)
          (RoutePlan.unsignedSeq carried θ).toFinset ∧
        RoutePlan.SatisfiesCapacity inst carried θ ∧
        RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) := rfl

@[simp, grind =]
theorem RoutePlan.isFeasibleInState_iff [DecidableEq O] (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (carried : List O) (available : Finset O)
    (θ : RoutePlan F O) (waiting : List ℝ) :
    RoutePlan.IsFeasibleInState inst curr carried available θ waiting ↔
      (RoutePlan.IsWellFormedOrders carried θ ∧
        RoutePlan.IsAvailablePickups available θ ∧
        IsLifoPosition (RoutePlan.unsignedSeq carried θ)
          (RoutePlan.unsignedSeq carried θ).toFinset ∧
        RoutePlan.SatisfiesCapacity inst carried θ ∧
        RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting) := Iff.rfl

namespace RoutePlan.IsFeasibleInState

variable [DecidableEq O] {inst : RoutingInstance F O V} {curr : Option (F × ℝ)}
  {carried : List O} {available : Finset O} {θ : RoutePlan F O} {waiting : List ℝ}

/-- Extracts `IsWellFormedOrders` from `IsFeasibleInState`. -/
theorem wellFormedOrders (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    RoutePlan.IsWellFormedOrders carried θ := h.1

/-- Extracts `IsAvailablePickups` from `IsFeasibleInState`. -/
theorem availablePickups (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    RoutePlan.IsAvailablePickups available θ := h.2.1

/-- Extracts `IsLifoPosition` from `IsFeasibleInState`. -/
theorem lifoPosition (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    IsLifoPosition (RoutePlan.unsignedSeq carried θ)
      (RoutePlan.unsignedSeq carried θ).toFinset := h.2.2.1

/-- Extracts `SatisfiesCapacity` from `IsFeasibleInState`. -/
theorem satisfiesCapacity (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    RoutePlan.SatisfiesCapacity inst carried θ := h.2.2.2.1

/-- Extracts `SatisfiesRoutingConstraints` from `IsFeasibleInState`. -/
theorem satisfiesRoutingConstraints
    (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting := h.2.2.2.2

/-- A state-feasible route plan empties the deterministic LIFO stack machine from
`carried.reverse`. -/
theorem runLifoStack_eq_some_nil
    (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    runLifoStack carried.reverse (RoutePlan.eventsOf θ) = some [] :=
  (RoutePlan.isLifoPosition_iff_runLifoStack h.wellFormedOrders).mp h.lifoPosition

/-- Under a well-posed instance, every prefix load of a state-feasible route plan is nonnegative.
-/
theorem prefixLoad_nonneg (hwp : inst.WellPosed)
    (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) (ℓ : ℕ) :
    0 ≤ RoutePlan.prefixLoad inst carried θ ℓ :=
  RoutePlan.prefixLoad_nonneg_of_runLifoStack_nil hwp h.runLifoStack_eq_some_nil ℓ

/-- Every state-feasible route plan has zero net load after completing all visits. -/
theorem prefixLoad_length_eq_zero
    (h : RoutePlan.IsFeasibleInState inst curr carried available θ waiting) :
    RoutePlan.prefixLoad inst carried θ θ.length = 0 :=
  RoutePlan.prefixLoad_length_eq_zero_of_runLifoStack inst h.runLifoStack_eq_some_nil

end RoutePlan.IsFeasibleInState

/-- Mutual compatibility across the fleet: distinct vehicles serve disjoint sets of orders. -/
def IsMutuallyCompatiblePlans (fleetCarried : V → List O) (plans : V → RoutePlan F O) : Prop :=
  ∀ v w, v ≠ w →
    List.Disjoint
      (RoutePlan.servedOrderList (fleetCarried v) (plans v))
      (RoutePlan.servedOrderList (fleetCarried w) (plans w))

/-- Definitional unfolding of `IsMutuallyCompatiblePlans`. -/
theorem isMutuallyCompatiblePlans_def (fleetCarried : V → List O) (plans : V → RoutePlan F O) :
    IsMutuallyCompatiblePlans fleetCarried plans =
      (∀ v w, v ≠ w →
        List.Disjoint
          (RoutePlan.servedOrderList (fleetCarried v) (plans v))
          (RoutePlan.servedOrderList (fleetCarried w) (plans w))) := rfl

@[simp, grind =]
theorem isMutuallyCompatiblePlans_iff (fleetCarried : V → List O) (plans : V → RoutePlan F O) :
    IsMutuallyCompatiblePlans fleetCarried plans ↔
      (∀ v w, v ≠ w →
        List.Disjoint
          (RoutePlan.servedOrderList (fleetCarried v) (plans v))
          (RoutePlan.servedOrderList (fleetCarried w) (plans w))) := Iff.rfl

/-- Mutually compatible well-formed plans also have disjoint delivery order lists across distinct
vehicles. -/
theorem IsMutuallyCompatiblePlans.disjoint_deliveryOrderList {fleetCarried : V → List O}
    {plans : V → RoutePlan F O} (hcomp : IsMutuallyCompatiblePlans fleetCarried plans)
    (hWF : ∀ v, RoutePlan.IsWellFormedOrders (fleetCarried v) (plans v))
    {v w : V} (hne : v ≠ w) :
    List.Disjoint (RoutePlan.deliveryOrderList (plans v))
      (RoutePlan.deliveryOrderList (plans w)) := by
  intro o hov how
  exact hcomp v w hne ((hWF v).delivery_mem_iff_served o |>.mp hov)
    ((hWF w).delivery_mem_iff_served o |>.mp how)

/-- Appendix D feasibility of a complete solution `(plans, waiting)`: every vehicle has a
well-formed, LIFO-feasible, capacity-feasible, routing-feasible route plan with no initial cargo,
distinct vehicles serve disjoint orders, and every order is served by some vehicle. -/
def IsFeasibleSolution [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) : Prop :=
  (∀ v, RoutePlan.IsWellFormedOrders [] (plans v)) ∧
    IsMutuallyCompatiblePlans (fun _ ↦ []) plans ∧
    (∀ o : O, ∃ v : V, o ∈ RoutePlan.pickupOrderList (plans v)) ∧
    (∀ v, IsLifoPosition (RoutePlan.unsignedSeq [] (plans v))
      (RoutePlan.unsignedSeq [] (plans v)).toFinset) ∧
    (∀ v, RoutePlan.SatisfiesCapacity inst [] (plans v)) ∧
    (∀ v, RoutePlan.SatisfiesRoutingConstraints inst none (plans v) (waiting v))

/-- Definitional unfolding of `IsFeasibleSolution`. -/
theorem isFeasibleSolution_def [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) :
    IsFeasibleSolution inst plans waiting =
      ((∀ v, RoutePlan.IsWellFormedOrders [] (plans v)) ∧
        IsMutuallyCompatiblePlans (fun _ ↦ []) plans ∧
        (∀ o : O, ∃ v : V, o ∈ RoutePlan.pickupOrderList (plans v)) ∧
        (∀ v, IsLifoPosition (RoutePlan.unsignedSeq [] (plans v))
          (RoutePlan.unsignedSeq [] (plans v)).toFinset) ∧
        (∀ v, RoutePlan.SatisfiesCapacity inst [] (plans v)) ∧
        (∀ v, RoutePlan.SatisfiesRoutingConstraints inst none (plans v) (waiting v))) := rfl

@[simp, grind =]
theorem isFeasibleSolution_iff [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) :
    IsFeasibleSolution inst plans waiting ↔
      ((∀ v, RoutePlan.IsWellFormedOrders [] (plans v)) ∧
        IsMutuallyCompatiblePlans (fun _ ↦ []) plans ∧
        (∀ o : O, ∃ v : V, o ∈ RoutePlan.pickupOrderList (plans v)) ∧
        (∀ v, IsLifoPosition (RoutePlan.unsignedSeq [] (plans v))
          (RoutePlan.unsignedSeq [] (plans v)).toFinset) ∧
        (∀ v, RoutePlan.SatisfiesCapacity inst [] (plans v)) ∧
        (∀ v, RoutePlan.SatisfiesRoutingConstraints inst none (plans v) (waiting v))) := Iff.rfl

/-- Every vehicle plan in a feasible solution satisfies `RoutePlan.IsFeasibleInState` relative to
any order pool `available` covering its pickups. -/
theorem IsFeasibleSolution.toIsFeasibleInState [DecidableEq O] {inst : RoutingInstance F O V}
    {plans : V → RoutePlan F O} {waiting : V → List ℝ}
    (hsol : IsFeasibleSolution inst plans waiting) {available : Finset O}
    (hcov : ∀ v o, o ∈ RoutePlan.pickupOrderList (plans v) → o ∈ available) (v : V) :
    RoutePlan.IsFeasibleInState inst none [] available (plans v) (waiting v) :=
  ⟨hsol.1 v, hcov v, hsol.2.2.2.1 v, hsol.2.2.2.2.1 v, hsol.2.2.2.2.2 v⟩

/-- In a feasible solution over a finite order type, every vehicle plan is state-feasible relative
to `Finset.univ`. -/
theorem IsFeasibleSolution.toIsFeasibleInState_univ [DecidableEq O] [Fintype O]
    {inst : RoutingInstance F O V} {plans : V → RoutePlan F O} {waiting : V → List ℝ}
    (hsol : IsFeasibleSolution inst plans waiting) (v : V) :
    RoutePlan.IsFeasibleInState inst none [] Finset.univ (plans v) (waiting v) :=
  hsol.toIsFeasibleInState (fun _ o _ ↦ Finset.mem_univ o) v

/-- Constructs `IsFeasibleSolution` from per-vehicle `IsFeasibleInState` together with fleet
mutual compatibility and global order coverage. -/
theorem IsFeasibleSolution.of_isFeasibleInState [DecidableEq O] {inst : RoutingInstance F O V}
    {plans : V → RoutePlan F O} {waiting : V → List ℝ} {available : V → Finset O}
    (hfeas : ∀ v, RoutePlan.IsFeasibleInState inst none [] (available v) (plans v) (waiting v))
    (hcomp : IsMutuallyCompatiblePlans (fun _ ↦ []) plans)
    (hcov : ∀ o : O, ∃ v : V, o ∈ RoutePlan.pickupOrderList (plans v)) :
    IsFeasibleSolution inst plans waiting :=
  ⟨fun v ↦ (hfeas v).wellFormedOrders, hcomp, hcov, fun v ↦ (hfeas v).lifoPosition,
    fun v ↦ (hfeas v).satisfiesCapacity, fun v ↦ (hfeas v).satisfiesRoutingConstraints⟩

/-- In a feasible solution, every vehicle's route plan empties the deterministic LIFO stack
machine. -/
theorem IsFeasibleSolution.runLifoStack_eq_some_nil [DecidableEq O]
    {inst : RoutingInstance F O V} {plans : V → RoutePlan F O} {waiting : V → List ℝ}
    (hsol : IsFeasibleSolution inst plans waiting) (v : V) :
    runLifoStack [] (RoutePlan.eventsOf (plans v)) = some [] := by
  simpa using (RoutePlan.isLifoPosition_iff_runLifoStack (hsol.1 v)).mp (hsol.2.2.2.1 v)

/-- In a feasible solution, every vehicle finishes with zero net load. -/
theorem IsFeasibleSolution.prefixLoad_length_eq_zero [DecidableEq O]
    {inst : RoutingInstance F O V} {plans : V → RoutePlan F O} {waiting : V → List ℝ}
    (hsol : IsFeasibleSolution inst plans waiting) (v : V) :
    RoutePlan.prefixLoad inst [] (plans v) (plans v).length = 0 :=
  RoutePlan.prefixLoad_length_eq_zero_of_runLifoStack inst
    (by simpa using hsol.runLifoStack_eq_some_nil v)

/-- Section 3.1.7 and Appendix D feasibility of a complete solution `(plans, waiting)` anchored at
each vehicle's initial factory: every nonempty route plan begins at `inst.initialFactory v`. -/
def IsFeasibleSolutionWithInitialFactory [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) : Prop :=
  IsFeasibleSolution inst plans waiting ∧
    ∀ v vis rest, plans v = vis :: rest → vis.factory = inst.initialFactory v

/-- Definitional unfolding of `IsFeasibleSolutionWithInitialFactory`. -/
theorem isFeasibleSolutionWithInitialFactory_def [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) :
    IsFeasibleSolutionWithInitialFactory inst plans waiting =
      (IsFeasibleSolution inst plans waiting ∧
        ∀ v vis rest, plans v = vis :: rest → vis.factory = inst.initialFactory v) := rfl

@[simp, grind =]
theorem isFeasibleSolutionWithInitialFactory_iff [DecidableEq O] (inst : RoutingInstance F O V)
    (plans : V → RoutePlan F O) (waiting : V → List ℝ) :
    IsFeasibleSolutionWithInitialFactory inst plans waiting ↔
      (IsFeasibleSolution inst plans waiting ∧
        ∀ v vis rest, plans v = vis :: rest → vis.factory = inst.initialFactory v) := Iff.rfl

private noncomputable def twoVehicleWitnessInst : RoutingInstance (Fin 3) (Fin 2) (Fin 2) where
  dist f₁ f₂ := if f₁ = f₂ then 0 else 5
  travel f₁ f₂ := if f₁ = f₂ then 0 else 5
  order
    | 0 => ⟨0, 2, 0, 50, 3, 2, 1⟩
    | 1 => ⟨1, 2, 0, 50, 4, 3, 2⟩
  capacity := 10
  dockingTime := 2
  portCount _ := 1
  initialFactory
    | 0 => 0
    | 1 => 1

private def twoVehicleWitnessPlans : Fin 2 → RoutePlan (Fin 3) (Fin 2)
  | 0 => [⟨0, 0, 5, [], [0]⟩, ⟨2, 10, 14, [0], []⟩]
  | 1 => [⟨1, 0, 7, [], [1]⟩, ⟨2, 12, 18, [1], []⟩]

private noncomputable def twoVehicleWitnessWaiting : Fin 2 → List ℝ
  | 0 => [1, 1]
  | 1 => [2, 2]

/-- Intended-domain non-vacuity witness: a well-posed instance with `3` factories (`Fin 3`),
`2` orders (`Fin 2`), and `2` vehicles (`Fin 2`) together with a complete feasible solution
satisfying `IsFeasibleSolutionWithInitialFactory`, order-factory matching, and strictly positive
service, waiting, and inter-factory travel times. -/
theorem twoVehicle_feasibleSolution_witness :
    ∃ (inst : RoutingInstance (Fin 3) (Fin 2) (Fin 2))
      (plans : Fin 2 → RoutePlan (Fin 3) (Fin 2))
      (waiting : Fin 2 → List ℝ),
      inst.WellPosed ∧
        IsFeasibleSolutionWithInitialFactory inst plans waiting ∧
        (∀ v, RoutePlan.MatchesOrderFactories inst (plans v)) ∧
        (∀ v j (hj : j < (plans v).length), 0 < visitServiceTime inst (plans v)[j]) ∧
        (∀ v j (hj : j < (waiting v).length), 0 < (waiting v)[j]) ∧
        (∀ v j (hj : j + 1 < (plans v).length),
          0 < inst.travel (plans v)[j].factory (plans v)[j + 1].factory) := by
  refine ⟨twoVehicleWitnessInst, twoVehicleWitnessPlans, twoVehicleWitnessWaiting, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [RoutingInstance.wellPosed_iff]
    refine ⟨by norm_num [twoVehicleWitnessInst], by norm_num [twoVehicleWitnessInst],
      fun f ↦ by norm_num [twoVehicleWitnessInst], fun f₁ f₂ ↦ ?_, fun f ↦ ?_,
      fun f₁ f₂ ↦ ?_, fun f ↦ ?_, fun o ↦ ?_, fun o ↦ ?_, fun o ↦ ?_⟩
    · fin_cases f₁ <;> fin_cases f₂ <;> norm_num [twoVehicleWitnessInst]
    · fin_cases f <;> norm_num [twoVehicleWitnessInst]
    · fin_cases f₁ <;> fin_cases f₂ <;> norm_num [twoVehicleWitnessInst]
    · fin_cases f <;> norm_num [twoVehicleWitnessInst]
    · fin_cases o <;> norm_num [twoVehicleWitnessInst]
    · fin_cases o <;> norm_num [twoVehicleWitnessInst]
    · fin_cases o <;> norm_num [twoVehicleWitnessInst]
  · rw [isFeasibleSolutionWithInitialFactory_iff, isFeasibleSolution_iff]
    have hWF : ∀ v, RoutePlan.IsWellFormedOrders [] (twoVehicleWitnessPlans v) := by
      intro v
      fin_cases v <;> rw [RoutePlan.isWellFormedOrders_iff]
      · refine ⟨by decide, by simp [twoVehicleWitnessPlans], by simp [twoVehicleWitnessPlans],
          by simp, fun o ↦ ?_, fun j₁ hj₁ o ho ↦ ?_⟩
        · fin_cases o <;> simp [twoVehicleWitnessPlans]
        · rcases j₁ with _ | _ | j₁'
          · exact ⟨1, by simp [twoVehicleWitnessPlans], by omega,
              by simpa [twoVehicleWitnessPlans] using ho⟩
          · simp [twoVehicleWitnessPlans] at ho
          · simp [twoVehicleWitnessPlans] at hj₁; omega
      · refine ⟨by decide, by simp [twoVehicleWitnessPlans], by simp [twoVehicleWitnessPlans],
          by simp, fun o ↦ ?_, fun j₁ hj₁ o ho ↦ ?_⟩
        · fin_cases o <;> simp [twoVehicleWitnessPlans]
        · rcases j₁ with _ | _ | j₁'
          · exact ⟨1, by simp [twoVehicleWitnessPlans], by omega,
              by simpa [twoVehicleWitnessPlans] using ho⟩
          · simp [twoVehicleWitnessPlans] at ho
          · simp [twoVehicleWitnessPlans] at hj₁; omega
    refine ⟨⟨hWF, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v w hne
      fin_cases v <;> fin_cases w
      · exact absurd rfl hne
      · simp [twoVehicleWitnessPlans]
      · simp [twoVehicleWitnessPlans]
      · exact absurd rfl hne
    · intro o
      fin_cases o
      · exact ⟨0, by simp [twoVehicleWitnessPlans]⟩
      · exact ⟨1, by simp [twoVehicleWitnessPlans]⟩
    · intro v
      rw [RoutePlan.isLifoPosition_iff_runLifoStack (hWF v)]
      fin_cases v <;> simp [twoVehicleWitnessPlans]
    · intro v
      rw [RoutePlan.satisfiesCapacity_iff]
      refine ⟨by norm_num [twoVehicleWitnessInst], fun ℓ hℓ ↦ ?_⟩
      fin_cases v <;> rcases ℓ with _ | _ | _ | ℓ'
      · norm_num [RoutePlan.prefixLoad_def, twoVehicleWitnessInst]
      · simp [RoutePlan.prefixLoad_def, twoVehicleWitnessPlans, twoVehicleWitnessInst]; norm_num
      · simp [RoutePlan.prefixLoad_def, twoVehicleWitnessPlans, twoVehicleWitnessInst]
      · simp [twoVehicleWitnessPlans] at hℓ
      · norm_num [RoutePlan.prefixLoad_def, twoVehicleWitnessInst]
      · simp [RoutePlan.prefixLoad_def, twoVehicleWitnessPlans, twoVehicleWitnessInst]; norm_num
      · simp [RoutePlan.prefixLoad_def, twoVehicleWitnessPlans, twoVehicleWitnessInst]
      · simp [twoVehicleWitnessPlans] at hℓ
    · intro v
      rw [RoutePlan.satisfiesRoutingConstraints_iff]
      fin_cases v
      · refine ⟨?_, ?_⟩
        · rw [RoutePlan.satisfiesTravelTimes_iff]
          refine ⟨trivial, fun j hj ↦ ?_⟩
          rcases j with _ | j'
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst]; norm_num
          · simp [twoVehicleWitnessPlans] at hj; omega
        · rw [RoutePlan.satisfiesServiceBounds_iff]
          refine ⟨by simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting], fun j hj hw ↦ ?_⟩
          rcases j with _ | _ | j'
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting, twoVehicleWitnessInst,
              visitServiceTime_def]; norm_num
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting, twoVehicleWitnessInst,
              visitServiceTime_def]; norm_num
          · simp [twoVehicleWitnessPlans] at hj; omega
      · refine ⟨?_, ?_⟩
        · rw [RoutePlan.satisfiesTravelTimes_iff]
          refine ⟨trivial, fun j hj ↦ ?_⟩
          rcases j with _ | j'
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst]; norm_num
          · simp [twoVehicleWitnessPlans] at hj; omega
        · rw [RoutePlan.satisfiesServiceBounds_iff]
          refine ⟨by simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting], fun j hj hw ↦ ?_⟩
          rcases j with _ | _ | j'
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting, twoVehicleWitnessInst,
              visitServiceTime_def]; norm_num
          · simp [twoVehicleWitnessPlans, twoVehicleWitnessWaiting, twoVehicleWitnessInst,
              visitServiceTime_def]; norm_num
          · simp [twoVehicleWitnessPlans] at hj; omega
    · intro v vis rest hv
      fin_cases v
      · change [⟨0, 0, 5, [], [0]⟩, ⟨2, 10, 14, [0], []⟩] = vis :: rest at hv
        cases hv; rfl
      · change [⟨1, 0, 7, [], [1]⟩, ⟨2, 12, 18, [1], []⟩] = vis :: rest at hv
        cases hv; rfl
  · intro v
    fin_cases v <;> simp [RoutePlan.matchesOrderFactories_iff, twoVehicleWitnessPlans,
      twoVehicleWitnessInst]
  · intro v j hj
    fin_cases v <;> rcases j with _ | _ | j'
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst, visitServiceTime_def]
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst, visitServiceTime_def]; norm_num
    · simp [twoVehicleWitnessPlans] at hj; omega
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst, visitServiceTime_def]; norm_num
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst, visitServiceTime_def]
    · simp [twoVehicleWitnessPlans] at hj; omega
  · intro v j hj
    fin_cases v <;> rcases j with _ | _ | j'
    · simp [twoVehicleWitnessWaiting]
    · simp [twoVehicleWitnessWaiting]
    · simp [twoVehicleWitnessWaiting] at hj; omega
    · simp [twoVehicleWitnessWaiting]
    · simp [twoVehicleWitnessWaiting]
    · simp [twoVehicleWitnessWaiting] at hj; omega
  · intro v j hj
    fin_cases v <;> rcases j with _ | j'
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst]
    · simp [twoVehicleWitnessPlans] at hj; omega
    · simp [twoVehicleWitnessPlans, twoVehicleWitnessInst]
    · simp [twoVehicleWitnessPlans] at hj; omega

end StateAndSolutionFeasibility

end Papers.arxiv_2405_01915
