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

/-!
# Discrete-Event Simulation States, Priority Queue, and Termination

Formalization of the discrete-event priority queue, simulation state, cost accumulators, state
initialization, single-event transitions, multi-step execution, and work-potential termination
from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation method for
dynamic vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Priority event queue**: `Papers.arxiv_2405_01915.SimEventKind`,
  `Papers.arxiv_2405_01915.SimEvent`, `Papers.arxiv_2405_01915.IsSortedEvents`,
  `Papers.arxiv_2405_01915.insertSimEvent`, `Papers.arxiv_2405_01915.perm_insertSimEvent`,
  `Papers.arxiv_2405_01915.IsSortedEvents.insertSimEvent`,
  `Papers.arxiv_2405_01915.popMinEvent`.
- **Simulation state & transitions**: `Papers.arxiv_2405_01915.SimState`,
  `Papers.arxiv_2405_01915.evalVisitTardiness`, `Papers.arxiv_2405_01915.routeTardiness`,
  `Papers.arxiv_2405_01915.routeDistance`, `Papers.arxiv_2405_01915.emptySimState`,
  `Papers.arxiv_2405_01915.initVehicleStep`, `Papers.arxiv_2405_01915.initSimState`,
  `Papers.arxiv_2405_01915.stepDeparture`, `Papers.arxiv_2405_01915.stepArrival`,
  `Papers.arxiv_2405_01915.stepSimState`, `Papers.arxiv_2405_01915.runSim`.
- **Termination**: `Papers.arxiv_2405_01915.simWork`,
  `Papers.arxiv_2405_01915.simWork_stepSimState_lt`,
  `Papers.arxiv_2405_01915.runSim_terminates`,
  `Papers.arxiv_2405_01915.runSim_eq_of_simWork_le`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.4 & Section 4.1: `evalVisitTardiness`, `routeTardiness`, `routeDistance`.
- Appendix A (`\label{sec:apx:serving}`, lines 1788–1880): FCFS docking queue integration in
  `stepDeparture`, `stepArrival`, `stepSimState`.
- Appendix E (`\label{sec:apx:eval}`, lines 2019–2042): `initSimState`, `stepSimState`, `runSim`,
  `runSim_terminates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section SimulationEvents

/-- Classification of simulation events as factory arrivals or departures. -/
inductive SimEventKind
  /-- Arrival of a vehicle at a factory. -/ | arrival
  /-- Departure of a vehicle from a factory after docking service. -/ | departure
  deriving DecidableEq, Repr

/-- An event in the discrete-event simulation priority queue. -/
@[ext] structure SimEvent (F V : Type*) where
  /-- Event timestamp. -/ time : ℝ
  /-- Whether the event is an arrival or a departure. -/ kind : SimEventKind
  /-- Vehicle undergoing the event. -/ vehicle : V
  /-- Factory at which the event occurs. -/ factory : F

variable {F V : Type*}

/-- Predicate asserting that an event list is sorted in non-decreasing timestamp order. -/
def IsSortedEvents (q : List (SimEvent F V)) : Prop := q.Pairwise fun a b ↦ a.time ≤ b.time

/-- Definitional unfolding of `IsSortedEvents`. -/
theorem isSortedEvents_def (q : List (SimEvent F V)) :
    IsSortedEvents q = q.Pairwise fun a b ↦ a.time ≤ b.time := rfl

@[simp, grind =] theorem isSortedEvents_iff (q : List (SimEvent F V)) :
    IsSortedEvents q ↔ q.Pairwise fun a b ↦ a.time ≤ b.time := Iff.rfl

/-- Removing the head of a sorted event list preserves sortedness. -/
theorem IsSortedEvents.of_cons {ev : SimEvent F V} {q : List (SimEvent F V)}
    (h : IsSortedEvents (ev :: q)) : IsSortedEvents q := (List.pairwise_cons.mp h).2

/-- Every event in the tail of a sorted event list occurs no earlier than the head event. -/
theorem IsSortedEvents.rel_of_cons {ev : SimEvent F V} {q : List (SimEvent F V)}
    (h : IsSortedEvents (ev :: q)) {e : SimEvent F V} (he : e ∈ q) : ev.time ≤ e.time :=
  (List.pairwise_cons.mp h).1 e he

/-- Ordered insertion into an event priority queue, preserving FCFS order on equal timestamps. -/
noncomputable def insertSimEvent (ev : SimEvent F V) : List (SimEvent F V) → List (SimEvent F V)
  | [] => [ev]
  | b :: q => @ite (List (SimEvent F V)) (ev.time < b.time)
      (Classical.propDecidable _) (ev :: b :: q) (b :: insertSimEvent ev q)

/-- Definitional unfolding of `insertSimEvent`. -/
theorem insertSimEvent_def (ev : SimEvent F V) (q : List (SimEvent F V)) :
    insertSimEvent ev q = match q with
      | [] => [ev]
      | b :: tail => @ite (List (SimEvent F V)) (ev.time < b.time)
          (Classical.propDecidable _) (ev :: b :: tail) (b :: insertSimEvent ev tail) := by
  cases q <;> rfl

@[simp, grind =] theorem insertSimEvent_nil (ev : SimEvent F V) :
    insertSimEvent ev [] = [ev] := rfl

/-- Evaluating `insertSimEvent` on `b :: q` when `ev` occurs strictly before `b`. -/
theorem insertSimEvent_cons_of_lt {ev b : SimEvent F V} (q : List (SimEvent F V))
    (h : ev.time < b.time) : insertSimEvent ev (b :: q) = ev :: b :: q :=
  ite_eq_left (α := List (SimEvent F V)) (h := Classical.propDecidable _) h

/-- Evaluating `insertSimEvent` on `b :: q` when `b` occurs no later than `ev`. -/
theorem insertSimEvent_cons_of_le {ev b : SimEvent F V} (q : List (SimEvent F V))
    (h : b.time ≤ ev.time) : insertSimEvent ev (b :: q) = b :: insertSimEvent ev q :=
  ite_eq_right (α := List (SimEvent F V)) (h := Classical.propDecidable _) (not_lt.mpr h)

/-- `insertSimEvent ev q` is a permutation of `ev :: q`. -/
theorem perm_insertSimEvent (ev : SimEvent F V) (q : List (SimEvent F V)) :
    (insertSimEvent ev q).Perm (ev :: q) := by
  induction q with
  | nil => simp
  | cons b tail ih =>
      by_cases h : ev.time < b.time
      · simp [insertSimEvent_cons_of_lt tail h]
      · rw [insertSimEvent_cons_of_le tail (not_lt.mp h)]
        exact (ih.cons b).trans (List.Perm.swap ev b tail)

@[simp, grind =] theorem length_insertSimEvent (ev : SimEvent F V) (q : List (SimEvent F V)) :
    (insertSimEvent ev q).length = q.length + 1 := by
  simpa using (perm_insertSimEvent ev q).length_eq

@[simp, grind =] theorem mem_insertSimEvent_iff {x ev : SimEvent F V} {q : List (SimEvent F V)} :
    x ∈ insertSimEvent ev q ↔ x = ev ∨ x ∈ q := by simpa using (perm_insertSimEvent ev q).mem_iff

/-- Ordered insertion preserves sortedness of an event priority queue. -/
theorem IsSortedEvents.insertSimEvent {ev : SimEvent F V} {q : List (SimEvent F V)}
    (h : IsSortedEvents q) : IsSortedEvents (insertSimEvent ev q) := by
  induction q with
  | nil => simp
  | cons b tail ih =>
      rw [isSortedEvents_iff] at h; obtain ⟨hb, htail⟩ := List.pairwise_cons.mp h
      by_cases hlt : ev.time < b.time
      · rw [insertSimEvent_cons_of_lt tail hlt, isSortedEvents_iff, List.pairwise_cons]
        exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hlt.le) (le_trans hlt.le ∘ hb x),
          List.pairwise_cons.mpr ⟨hb, htail⟩⟩
      · have hle : b.time ≤ ev.time := not_lt.mp hlt
        rw [insertSimEvent_cons_of_le tail hle, isSortedEvents_iff, List.pairwise_cons]
        exact ⟨fun x hx ↦ (mem_insertSimEvent_iff.mp hx).elim (· ▸ hle) (hb x), ih htail⟩

/-- Pops the earliest event from a sorted event queue, returning `none` when empty. -/
def popMinEvent (q : List (SimEvent F V)) : Option (SimEvent F V × List (SimEvent F V)) :=
  match q with | [] => none | ev :: rest => some (ev, rest)

/-- Definitional unfolding of `popMinEvent`. -/
theorem popMinEvent_def (q : List (SimEvent F V)) :
    popMinEvent q = match q with | [] => none | ev :: rest => some (ev, rest) := rfl

@[simp, grind =] theorem popMinEvent_nil : popMinEvent ([] : List (SimEvent F V)) = none := rfl

@[simp, grind =] theorem popMinEvent_cons (ev : SimEvent F V) (rest : List (SimEvent F V)) :
    popMinEvent (ev :: rest) = some (ev, rest) := rfl

end SimulationEvents

section ObjectiveAndSimulationState

/-- Complete state of the Appendix E event-based simulation evaluator. -/
@[ext] structure SimState (F O V : Type*) where
  /-- Time-ordered priority queue of pending events. -/ queue : List (SimEvent F V)
  /-- Per-factory sorted docking reservation lists. -/
  reservations : F → List (ReservationEntry V)
  /-- Future un-simulated visits per vehicle. -/ remaining : V → List (FactoryVisit F O)
  /-- Visit currently in transit per vehicle. -/ activeVisit : V → Option (FactoryVisit F O)
  /-- Completed visits per vehicle. -/ completed : V → RoutePlan F O
  /-- Computed FCFS docking waiting times per vehicle. -/ waitingTimes : V → List ℝ
  /-- Accumulated total docking waiting time. -/ totalWaiting : ℝ
  /-- Accumulated total delivery tardiness. -/ totalTardiness : ℝ
  /-- Accumulated total travel distance. -/ totalDistance : ℝ
  /-- Timestamp of the most recently processed event. -/ lastTime : ℝ

section CostHelpers

variable {F O V : Type*}

/-- Total tardiness of delivering `ds` at arrival time `ta`. -/
noncomputable def evalVisitTardiness (inst : RoutingInstance F O V) (ta : ℝ) (ds : List O) : ℝ :=
  (ds.map fun o ↦ max 0 (ta - (inst.order o).dueDate)).sum

/-- Definitional unfolding of `evalVisitTardiness`. -/
theorem evalVisitTardiness_def (inst : RoutingInstance F O V) (ta : ℝ) (ds : List O) :
    evalVisitTardiness inst ta ds =
      (ds.map fun o ↦ max 0 (ta - (inst.order o).dueDate)).sum := rfl

@[simp, grind =] theorem evalVisitTardiness_nil (inst : RoutingInstance F O V) (ta : ℝ) :
    evalVisitTardiness inst ta [] = 0 := by simp [evalVisitTardiness_def]

@[simp, grind =] theorem evalVisitTardiness_cons (inst : RoutingInstance F O V) (ta : ℝ)
    (o : O) (ds : List O) : evalVisitTardiness inst ta (o :: ds) =
      max 0 (ta - (inst.order o).dueDate) + evalVisitTardiness inst ta ds := by
  simp [evalVisitTardiness_def]

/-- Total tardiness along a route plan `θ`. -/
noncomputable def routeTardiness (inst : RoutingInstance F O V) (θ : RoutePlan F O) : ℝ :=
  (θ.map fun vis ↦ evalVisitTardiness inst vis.arrivalTime vis.deliveries).sum

/-- Definitional unfolding of `routeTardiness`. -/
theorem routeTardiness_def (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    routeTardiness inst θ =
      (θ.map fun vis ↦ evalVisitTardiness inst vis.arrivalTime vis.deliveries).sum := rfl

@[simp, grind =] theorem routeTardiness_nil (inst : RoutingInstance F O V) :
    routeTardiness inst ([] : RoutePlan F O) = 0 := by simp [routeTardiness_def]

@[simp, grind =] theorem routeTardiness_cons (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) (θ : RoutePlan F O) : routeTardiness inst (vis :: θ) =
      evalVisitTardiness inst vis.arrivalTime vis.deliveries + routeTardiness inst θ := by
  simp [routeTardiness_def]

@[simp, grind =] theorem routeTardiness_append (inst : RoutingInstance F O V)
    (θ₁ θ₂ : RoutePlan F O) : routeTardiness inst (θ₁ ++ θ₂) =
      routeTardiness inst θ₁ + routeTardiness inst θ₂ := by simp [routeTardiness_def]

/-- Total travel distance along a route plan `θ` starting from optional current status `curr`. -/
noncomputable def routeDistance (inst : RoutingInstance F O V) :
    Option (F × ℝ) → RoutePlan F O → ℝ
  | _, [] => 0
  | none, vis :: rest => routeDistance inst (some (vis.factory, vis.departureTime)) rest
  | some (f₀, _), vis :: rest =>
      inst.dist f₀ vis.factory + routeDistance inst (some (vis.factory, vis.departureTime)) rest

/-- Definitional unfolding of `routeDistance`. -/
theorem routeDistance_def (inst : RoutingInstance F O V) (curr : Option (F × ℝ))
    (θ : RoutePlan F O) : routeDistance inst curr θ = match curr, θ with
      | _, [] => 0
      | none, vis :: rest => routeDistance inst (some (vis.factory, vis.departureTime)) rest
      | some (f₀, _), vis :: rest => inst.dist f₀ vis.factory +
          routeDistance inst (some (vis.factory, vis.departureTime)) rest := by
  cases curr <;> cases θ <;> rfl

@[simp, grind =] theorem routeDistance_nil (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) : routeDistance inst curr [] = 0 := by cases curr <;> rfl

@[simp, grind =] theorem routeDistance_none_cons (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) (rest : RoutePlan F O) : routeDistance inst none (vis :: rest) =
      routeDistance inst (some (vis.factory, vis.departureTime)) rest := rfl

@[simp, grind =] theorem routeDistance_some_cons (inst : RoutingInstance F O V) (f₀ : F)
    (td₀ : ℝ) (vis : FactoryVisit F O) (rest : RoutePlan F O) :
    routeDistance inst (some (f₀, td₀)) (vis :: rest) = inst.dist f₀ vis.factory +
      routeDistance inst (some (vis.factory, vis.departureTime)) rest := rfl

/-- Total travel distance is independent of the timestamp stored in `curr`. -/
theorem routeDistance_some_irrel (inst : RoutingInstance F O V) (f₀ : F) (t₁ t₂ : ℝ)
    (θ : RoutePlan F O) :
    routeDistance inst (some (f₀, t₁)) θ = routeDistance inst (some (f₀, t₂)) θ := by
  cases θ <;> simp

end CostHelpers

section InitializationAndStep

variable {F O V : Type*}

/-- Empty simulation state anchored at update time `τ₀`. -/
def emptySimState (τ₀ : ℝ) : SimState F O V where
  queue := []; reservations := fun _ ↦ []; remaining := fun _ ↦ []
  activeVisit := fun _ ↦ none; completed := fun _ ↦ []; waitingTimes := fun _ ↦ []
  totalWaiting := 0; totalTardiness := 0; totalDistance := 0; lastTime := τ₀

/-- Definitional unfolding of `emptySimState`. -/
theorem emptySimState_def (τ₀ : ℝ) : (emptySimState τ₀ : SimState F O V) =
    ⟨[], fun _ ↦ [], fun _ ↦ [], fun _ ↦ none, fun _ ↦ [], fun _ ↦ [], 0, 0, 0, τ₀⟩ := rfl

/-- Step 1 per-vehicle initialization update at epoch time `τ₀`. -/
noncomputable def initVehicleStep [DecidableEq F] [DecidableEq V] (τ₀ : ℝ)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O)
    (st : SimState F O V) (v : V) : SimState F O V :=
  match curr v with
  | some (f₀, td₀) => if τ₀ < td₀ then
        { st with queue := insertSimEvent ⟨td₀, .departure, v, f₀⟩ st.queue
                  reservations := fun f ↦
                    if f = f₀ then insertReservation ⟨v, td₀⟩ (st.reservations f)
                    else st.reservations f
                  remaining := fun u ↦ if u = v then plans v else st.remaining u }
      else match plans v with
        | [] => st
        | _ :: _ =>
            { st with queue := insertSimEvent ⟨max τ₀ td₀, .departure, v, f₀⟩ st.queue
                      remaining := fun u ↦ if u = v then plans v else st.remaining u }
  | none => match plans v with
      | [] => st
      | vis₁ :: tail =>
          { st with queue := insertSimEvent
                      ⟨(nextArrival v).getD vis₁.arrivalTime, .arrival, v, vis₁.factory⟩ st.queue
                    remaining := fun u ↦ if u = v then tail else st.remaining u
                    activeVisit := fun u ↦ if u = v then some vis₁ else st.activeVisit u }

/-- Definitional unfolding of `initVehicleStep`. -/
theorem initVehicleStep_def [DecidableEq F] [DecidableEq V] (τ₀ : ℝ)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O)
    (st : SimState F O V) (v : V) :
    initVehicleStep τ₀ curr nextArrival plans st v =
      match curr v with
      | some (f₀, td₀) => if τ₀ < td₀ then
            { st with queue := insertSimEvent ⟨td₀, .departure, v, f₀⟩ st.queue
                      reservations := fun f ↦
                        if f = f₀ then insertReservation ⟨v, td₀⟩ (st.reservations f)
                        else st.reservations f
                      remaining := fun u ↦ if u = v then plans v else st.remaining u }
          else match plans v with
            | [] => st
            | _ :: _ =>
                { st with queue := insertSimEvent ⟨max τ₀ td₀, .departure, v, f₀⟩ st.queue
                          remaining := fun u ↦ if u = v then plans v else st.remaining u }
      | none => match plans v with
          | [] => st
          | vis₁ :: tail =>
              { st with queue := insertSimEvent
                          ⟨(nextArrival v).getD vis₁.arrivalTime, .arrival, v, vis₁.factory⟩
                          st.queue
                        remaining := fun u ↦ if u = v then tail else st.remaining u
                        activeVisit := fun u ↦ if u = v then some vis₁ else st.activeVisit u } :=
  rfl

/-- Appendix E Step 1 initialization over a fleet list `vehicles` at update time `τ₀`. -/
noncomputable def initSimState [DecidableEq F] [DecidableEq V] (τ₀ : ℝ) (vehicles : List V)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O) :
    SimState F O V :=
  vehicles.foldl (initVehicleStep τ₀ curr nextArrival plans) (emptySimState τ₀)

/-- Definitional unfolding of `initSimState`. -/
theorem initSimState_def [DecidableEq F] [DecidableEq V] (τ₀ : ℝ) (vehicles : List V)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O) :
    initSimState τ₀ vehicles curr nextArrival plans =
      vehicles.foldl (initVehicleStep τ₀ curr nextArrival plans) (emptySimState τ₀) := rfl

@[simp, grind =] theorem initSimState_nil [DecidableEq F] [DecidableEq V] (τ₀ : ℝ)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O) :
    initSimState τ₀ [] curr nextArrival plans = emptySimState τ₀ := rfl

/-- Step 2 transition for a popped departure event `ev` with remaining queue `rest`. -/
noncomputable def stepDeparture [DecidableEq F] [DecidableEq V] (inst : RoutingInstance F O V)
    (ev : SimEvent F V) (rest : List (SimEvent F V)) (st : SimState F O V) : SimState F O V :=
  let resF := (st.reservations ev.factory).filter fun r ↦ decide (r.vehicle ≠ ev.vehicle)
  let newRes := fun f ↦ if f = ev.factory then resF else st.reservations f
  match st.remaining ev.vehicle with
  | [] => { st with queue := rest, reservations := newRes, lastTime := ev.time }
  | vis :: tail =>
      { st with queue := insertSimEvent
                  ⟨ev.time + inst.travel ev.factory vis.factory, .arrival, ev.vehicle, vis.factory⟩
                  rest
                reservations := newRes
                remaining := fun u ↦ if u = ev.vehicle then tail else st.remaining u
                activeVisit := fun u ↦ if u = ev.vehicle then some vis else st.activeVisit u
                totalDistance := st.totalDistance + inst.dist ev.factory vis.factory
                lastTime := ev.time }

/-- Definitional unfolding of `stepDeparture`. -/
theorem stepDeparture_def [DecidableEq F] [DecidableEq V] (inst : RoutingInstance F O V)
    (ev : SimEvent F V) (rest : List (SimEvent F V)) (st : SimState F O V) :
    stepDeparture inst ev rest st =
      let resF := (st.reservations ev.factory).filter fun r ↦ decide (r.vehicle ≠ ev.vehicle)
      let newRes := fun f ↦ if f = ev.factory then resF else st.reservations f
      match st.remaining ev.vehicle with
      | [] => { st with queue := rest, reservations := newRes, lastTime := ev.time }
      | vis :: tail =>
          { st with queue := insertSimEvent
                      ⟨ev.time + inst.travel ev.factory vis.factory, .arrival, ev.vehicle,
                        vis.factory⟩
                      rest
                    reservations := newRes
                    remaining := fun u ↦ if u = ev.vehicle then tail else st.remaining u
                    activeVisit := fun u ↦ if u = ev.vehicle then some vis else st.activeVisit u
                    totalDistance := st.totalDistance + inst.dist ev.factory vis.factory
                    lastTime := ev.time } := rfl

/-- Step 2 transition for a popped arrival event `ev` with remaining queue `rest`. -/
noncomputable def stepArrival [DecidableEq F] [DecidableEq V] (inst : RoutingInstance F O V)
    (ev : SimEvent F V) (rest : List (SimEvent F V)) (st : SimState F O V) : SimState F O V :=
  match st.activeVisit ev.vehicle with
  | none => { st with queue := rest, lastTime := ev.time }
  | some vis =>
      let res := arriveAtFactory (inst.portCount ev.factory)
        (pruneFinishedReservations ev.time (st.reservations ev.factory))
        ev.vehicle ev.time (visitServiceTime inst vis)
      let recVis : FactoryVisit F O := ⟨ev.factory, ev.time, res.2.1, vis.deliveries, vis.pickups⟩
      { st with queue := insertSimEvent ⟨res.2.1, .departure, ev.vehicle, ev.factory⟩ rest
                reservations := fun f ↦ if f = ev.factory then res.2.2 else st.reservations f
                activeVisit := fun u ↦ if u = ev.vehicle then none else st.activeVisit u
                completed := fun u ↦
                  if u = ev.vehicle then st.completed u ++ [recVis] else st.completed u
                waitingTimes := fun u ↦
                  if u = ev.vehicle then st.waitingTimes u ++ [res.1] else st.waitingTimes u
                totalWaiting := st.totalWaiting + res.1
                totalTardiness :=
                  st.totalTardiness + evalVisitTardiness inst ev.time vis.deliveries
                lastTime := ev.time }

/-- Definitional unfolding of `stepArrival`. -/
theorem stepArrival_def [DecidableEq F] [DecidableEq V] (inst : RoutingInstance F O V)
    (ev : SimEvent F V) (rest : List (SimEvent F V)) (st : SimState F O V) :
    stepArrival inst ev rest st =
      match st.activeVisit ev.vehicle with
      | none => { st with queue := rest, lastTime := ev.time }
      | some vis =>
          let res := arriveAtFactory (inst.portCount ev.factory)
            (pruneFinishedReservations ev.time (st.reservations ev.factory))
            ev.vehicle ev.time (visitServiceTime inst vis)
          let recVis : FactoryVisit F O :=
            ⟨ev.factory, ev.time, res.2.1, vis.deliveries, vis.pickups⟩
          { st with queue := insertSimEvent ⟨res.2.1, .departure, ev.vehicle, ev.factory⟩ rest
                    reservations := fun f ↦ if f = ev.factory then res.2.2 else st.reservations f
                    activeVisit := fun u ↦ if u = ev.vehicle then none else st.activeVisit u
                    completed := fun u ↦
                      if u = ev.vehicle then st.completed u ++ [recVis] else st.completed u
                    waitingTimes := fun u ↦
                      if u = ev.vehicle then st.waitingTimes u ++ [res.1] else st.waitingTimes u
                    totalWaiting := st.totalWaiting + res.1
                    totalTardiness :=
                      st.totalTardiness + evalVisitTardiness inst ev.time vis.deliveries
                    lastTime := ev.time } := rfl

/-- Appendix E Step 2 single-event transition. -/
noncomputable def stepSimState [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) (st : SimState F O V) : SimState F O V :=
  match popMinEvent st.queue with
  | none => st
  | some (ev, rest) => match ev.kind with
      | .departure => stepDeparture inst ev rest st | .arrival => stepArrival inst ev rest st

/-- Definitional unfolding of `stepSimState`. -/
theorem stepSimState_def [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) (st : SimState F O V) :
    stepSimState inst st = match popMinEvent st.queue with
      | none => st
      | some (ev, rest) => match ev.kind with
          | .departure => stepDeparture inst ev rest st
          | .arrival => stepArrival inst ev rest st := rfl

@[simp, grind =] theorem stepSimState_of_queue_nil [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V} (h : st.queue = []) :
    stepSimState inst st = st := by rw [stepSimState_def, h, popMinEvent_nil]

/-- Reduction of `stepSimState` when the queue head is a departure event. -/
theorem stepSimState_cons_departure [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V} {ev : SimEvent F V}
    {rest : List (SimEvent F V)} (hq : st.queue = ev :: rest) (hk : ev.kind = .departure) :
    stepSimState inst st = stepDeparture inst ev rest st := by
  simp only [stepSimState_def, hq, popMinEvent_cons, hk]

/-- Reduction of `stepSimState` when the queue head is an arrival event. -/
theorem stepSimState_cons_arrival [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V} {ev : SimEvent F V}
    {rest : List (SimEvent F V)} (hq : st.queue = ev :: rest) (hk : ev.kind = .arrival) :
    stepSimState inst st = stepArrival inst ev rest st := by
  simp only [stepSimState_def, hq, popMinEvent_cons, hk]

/-- Iterated event-simulation runner for `fuel` discrete steps. -/
noncomputable def runSim [DecidableEq F] [DecidableEq V]
    (fuel : ℕ) (inst : RoutingInstance F O V) (st : SimState F O V) : SimState F O V :=
  match fuel with | 0 => st | n + 1 => runSim n inst (stepSimState inst st)

/-- Definitional unfolding of `runSim`. -/
theorem runSim_def [DecidableEq F] [DecidableEq V]
    (fuel : ℕ) (inst : RoutingInstance F O V) (st : SimState F O V) :
    runSim fuel inst st =
      match fuel with | 0 => st | n + 1 => runSim n inst (stepSimState inst st) := by
  cases fuel <;> rfl

@[simp, grind =] theorem runSim_zero [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) (st : SimState F O V) : runSim 0 inst st = st := rfl

@[simp, grind =] theorem runSim_succ [DecidableEq F] [DecidableEq V]
    (n : ℕ) (inst : RoutingInstance F O V) (st : SimState F O V) :
    runSim (n + 1) inst st = runSim n inst (stepSimState inst st) := rfl

/-- Additive composition law for `runSim`. -/
theorem runSim_add [DecidableEq F] [DecidableEq V] (m n : ℕ) (inst : RoutingInstance F O V)
    (st : SimState F O V) : runSim (m + n) inst st = runSim m inst (runSim n inst st) := by
  induction n generalizing st with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, runSim_succ, ih, runSim_succ]

/-- Once the event queue is empty, further `runSim` steps leave the state unchanged. -/
theorem runSim_of_queue_nil [DecidableEq F] [DecidableEq V] (fuel : ℕ)
    (inst : RoutingInstance F O V) {st : SimState F O V} (h : st.queue = []) :
    runSim fuel inst st = st := by
  induction fuel with
  | zero => rfl
  | succ _ ih => rw [runSim_succ, stepSimState_of_queue_nil inst h, ih]

end InitializationAndStep

end ObjectiveAndSimulationState

section Termination

variable {F O V : Type*}

/-- Decreasing work potential for simulation termination. -/
def simWork [Fintype V] (st : SimState F O V) : ℕ :=
  st.queue.length + 2 * ∑ v : V, (st.remaining v).length +
    ∑ v : V, if (st.activeVisit v).isSome then 1 else 0

/-- Definitional unfolding of `simWork`. -/
theorem simWork_def [Fintype V] (st : SimState F O V) : simWork st = st.queue.length +
    2 * ∑ v : V, (st.remaining v).length +
    ∑ v : V, if (st.activeVisit v).isSome then 1 else 0 := rfl

private lemma sum_update_nat [Fintype V] [DecidableEq V] (g : V → ℕ) (v : V) (c : ℕ) :
    ∑ u : V, (if u = v then c else g u) + g v = c + ∑ u : V, g u := by
  have h1 : ∑ u : V, (if u = v then c else g u) = c + ∑ u ∈ Finset.univ.erase v, g u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ite_eq_left rfl]
    exact congrArg (c + ·)
      (Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.ne_of_mem_erase hu))
  have h2 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)).symm
  omega

/-- Every step from a non-empty event queue strictly decreases `simWork`. -/
theorem simWork_stepSimState_lt [Fintype V] [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V} (hq : st.queue ≠ []) :
    simWork (stepSimState inst st) < simWork st := by
  have hact_sum : ∀ (v : V) (o : Option (FactoryVisit F O)),
      ∑ u : V, (if (if u = v then o else st.activeVisit u).isSome then 1 else 0) =
        ∑ u : V, (if u = v then (if o.isSome then 1 else 0)
          else if (st.activeVisit u).isSome then 1 else 0) := fun v o ↦
    Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u = v <;> simp [hu]
  cases hqe : st.queue with
  | nil => exact absurd hqe hq
  | cons ev rest =>
      cases hkind : ev.kind with
      | departure =>
          rw [stepSimState_cons_departure inst hqe hkind, simWork_def, simWork_def,
            stepDeparture_def]
          cases hrem : st.remaining ev.vehicle with
          | nil => simp only [hqe, List.length_cons]; omega
          | cons vis tail =>
              simp only [length_insertSimEvent, hqe, List.length_cons,
                hact_sum ev.vehicle (some vis), Option.isSome_some, ↓reduceIte]
              have hc1 : ∑ u : V, (if u = ev.vehicle then tail else st.remaining u).length =
                  ∑ u : V, (if u = ev.vehicle then tail.length else (st.remaining u).length) :=
                Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl
              have hsum1 := sum_update_nat (fun u ↦ (st.remaining u).length) ev.vehicle tail.length
              have hsum2 := sum_update_nat
                (fun u ↦ if (st.activeVisit u).isSome then 1 else 0) ev.vehicle 1
              have hle : (if (st.activeVisit ev.vehicle).isSome then 1 else 0) ≤ 1 := by
                split_ifs <;> omega
              rw [hrem, List.length_cons] at hsum1; rw [hc1]; omega
      | arrival =>
          rw [stepSimState_cons_arrival inst hqe hkind, simWork_def, simWork_def, stepArrival_def]
          cases hact : st.activeVisit ev.vehicle with
          | none => simp only [hqe, List.length_cons]; omega
          | some vis =>
              simp only [length_insertSimEvent, hqe, List.length_cons, hact_sum ev.vehicle none,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              have hsum2 := sum_update_nat
                (fun u ↦ if (st.activeVisit u).isSome then 1 else 0) ev.vehicle 0
              rw [show (if (st.activeVisit ev.vehicle).isSome then 1 else 0) = 1 by simp [hact]]
                at hsum2
              omega

private lemma runSim_terminates_aux [Fintype V] [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) :
    ∀ k (st : SimState F O V), simWork st ≤ k → (runSim k inst st).queue = [] := by
  intro k; induction k with
  | zero => intro st hk; rw [runSim_zero]
            exact List.length_eq_zero_iff.mp (by rw [simWork_def] at hk; omega)
  | succ k ih =>
      intro st hk; by_cases hq : st.queue = []
      · rwa [runSim_of_queue_nil (k + 1) inst hq]
      · rw [runSim_succ]
        exact ih (stepSimState inst st) (by have := simWork_stepSimState_lt inst hq; omega)

/-- Running `runSim` with fuel `simWork st` always drains the event queue to `[]`. -/
theorem runSim_terminates [Fintype V] [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) (st : SimState F O V) :
    (runSim (simWork st) inst st).queue = [] := runSim_terminates_aux inst (simWork st) st le_rfl

/-- Any fuel `≥ simWork st` reaches the exact same terminal state as `simWork st`. -/
theorem runSim_eq_of_simWork_le [Fintype V] [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V} {fuel : ℕ} (h : simWork st ≤ fuel) :
    runSim fuel inst st = runSim (simWork st) inst st := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, runSim_add]; exact runSim_of_queue_nil d inst (runSim_terminates inst st)

end Termination

end Papers.arxiv_2405_01915
