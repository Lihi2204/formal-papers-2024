module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "Self-Calibrated Transit
   Service Monitoring Using Automated Collected Data", arXiv:2401.03121,
   https://arxiv.org/abs/2401.03121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Event-Based Transit Simulation Model

This module formalizes the event-based transit simulation model from Section 3.3
(`\label{sec_sim}`, Algorithm 1 `\label{alg_overall}`, and Sections 3.3.1–3.3.5) of Hongyu Guo,
*Self-Calibrated Transit Service Monitoring Using Automated Collected Data* (`arXiv:2401.03121`):

1. **Events, paths, and operational inputs ($\boldsymbol{C}$)**: train arrival and departure
   events (`EventKind`, `TransitEvent`), ride legs and route paths (`RideLeg`, `PathSpec`), and
   operational parameters (`TransitOps`) specifying path layouts, train capacities, and station
   access, transfer, and egress times.
2. **Passengers, platform queues, and simulation state**: demand entries (`PassengerEntry`),
   queued passengers tagged by status (`QueueKind`: `leftBehind`, `newTapIn`, `transfer`),
   onboard passengers (`OnboardPassenger`), completed trips with tap-out and journey times
   (`CompletedTrip`), and network state (`SimState`).
3. **Sequential event processing (Algorithm 1)**: entering-passenger assignment
   (`assignEntering`), train arrival offloading with destination egress or transfer queuing
   (`processArrival`), and FCFS train departure boarding up to available capacity with left-behind
   re-queuing (`processDeparture`), assembled into `stepEvent` and `runSimulation`.
4. **Structural invariants and stochastic pushforward**: proofs of train capacity preservation,
   exact passenger conservation across unassigned/queued/onboard/completed pools, completed-trip
   monotonicity, nonnegativity of journey times under nondecreasing event schedules, strict FCFS
   no-queue-jumping on departure, and the `PMF` pushforward (`stochasticSimPMF`) under
   independent passenger path-choice distributions.

## Main declarations

- `Papers.arxiv_2401_03121.EventKind`, `Papers.arxiv_2401_03121.TransitEvent`,
  `Papers.arxiv_2401_03121.RideLeg`, `Papers.arxiv_2401_03121.PathSpec`,
  `Papers.arxiv_2401_03121.TransitOps`: operational and network inputs ($\boldsymbol{C}$).
- `Papers.arxiv_2401_03121.PassengerEntry`, `Papers.arxiv_2401_03121.QueueKind`,
  `Papers.arxiv_2401_03121.QueuedPassenger`, `Papers.arxiv_2401_03121.OnboardPassenger`,
  `Papers.arxiv_2401_03121.CompletedTrip`, `Papers.arxiv_2401_03121.SimState`:
  simulation entities and state.
- `Papers.arxiv_2401_03121.assignEntering`, `Papers.arxiv_2401_03121.processArrival`,
  `Papers.arxiv_2401_03121.processDeparture`, `Papers.arxiv_2401_03121.stepEvent`,
  `Papers.arxiv_2401_03121.runSimulation`: Algorithm 1 event-based simulator.
- `Papers.arxiv_2401_03121.capacityInvariant_runSimulation`,
  `Papers.arxiv_2401_03121.totalPassengers_runSimulation`,
  `Papers.arxiv_2401_03121.journeyTime_nonneg_of_runSimulation`,
  `Papers.arxiv_2401_03121.fcfs_no_queue_jump`: exact simulator invariants.
- `Papers.arxiv_2401_03121.jointPathPMF`, `Papers.arxiv_2401_03121.stochasticSimPMF`:
  stochastic path-assignment distribution and simulator pushforward.

## Source correspondence

- `main.tex` (`arXiv:2401.03121`), Section 3.3:
  - Algorithm 1: `stepEvent`, `runSimulation`.
  - Section 3.3.1: `TransitOps`, `PassengerEntry`, `stochasticSimPMF`.
  - Section 3.3.2: `EventKind`, `TransitEvent`.
  - Section 3.3.3: `assignEntering`.
  - Section 3.3.4: `processArrival`.
  - Section 3.3.5: `processDeparture`, `fcfs_no_queue_jump`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_03121

/-! ### Network, Timetable Events, and Operational Parameters -/

section CoreTypes

/-- Kind of transit schedule event: train arrival or train departure (Section 3.3.2). -/
inductive EventKind where
  | arrival
  | departure
  deriving DecidableEq, Repr

/-- Scheduled or AVL-recorded train event (Section 3.3.2): train ID, occurrence time,
platform location, and event kind. -/
@[ext]
structure TransitEvent (Train Platform : Type*) where
  /-- Identifier of the train executing the event. -/
  train : Train
  /-- Event occurrence time. -/
  time : ℝ
  /-- Platform at which the arrival or departure occurs. -/
  platform : Platform
  /-- Arrival or departure tag. -/
  kind : EventKind

/-- Single transit ride leg from a boarding platform to an alighting platform. -/
@[ext]
structure RideLeg (Platform : Type*) where
  /-- Boarding platform for this ride leg. -/
  boardPlatform : Platform
  /-- Alighting platform for this ride leg. -/
  alightPlatform : Platform
  deriving DecidableEq

/-- Route specification of a path: origin/destination stations, station set, and sequence of
ride legs. -/
@[ext]
structure PathSpec (Station Platform : Type*) where
  /-- Origin station of the path. -/
  origin : Station
  /-- Destination station of the path. -/
  dest : Station
  /-- Finite set of stations traversed by the path (used for overlap commonality). -/
  stations : Finset Station
  /-- Ordered sequence of boarding/alighting legs along the path. -/
  legs : List (RideLeg Platform)

/-- Operational and network parameters $\boldsymbol{C}$ (Section 3.3.1): path layouts,
train capacities, and station access, transfer, and egress walking times. -/
structure TransitOps (Station Platform Train Path : Type*) where
  /-- Route specification of each path ID. -/
  pathSpec : Path → PathSpec Station Platform
  /-- Maximum passenger capacity of each train. -/
  trainCapacity : Train → ℕ
  /-- Gate-to-platform access walking time at each station. -/
  accessTime : Station → ℝ
  /-- Platform-to-platform transfer walking time. -/
  transferTime : Platform → Platform → ℝ
  /-- Platform-to-gate egress walking time at each station. -/
  egressTime : Station → ℝ

/-- Nonnegativity of all access, transfer, and egress walking times in `ops`. -/
def IsNonnegWalkTimes {Station Platform Train Path : Type*}
    (ops : TransitOps Station Platform Train Path) : Prop :=
  (∀ s, 0 ≤ ops.accessTime s) ∧
  (∀ p₁ p₂, 0 ≤ ops.transferTime p₁ p₂) ∧
  (∀ s, 0 ≤ ops.egressTime s)

@[simp, grind =]
lemma isNonnegWalkTimes_iff {Station Platform Train Path : Type*}
    (ops : TransitOps Station Platform Train Path) :
    IsNonnegWalkTimes ops ↔
      (∀ s, 0 ≤ ops.accessTime s) ∧
      (∀ p₁ p₂, 0 ≤ ops.transferTime p₁ p₂) ∧
      (∀ s, 0 ≤ ops.egressTime s) :=
  Iff.rfl

end CoreTypes

/-! ### Passenger Entities and Simulation State -/

section SimEntities

/-- Status of a passenger waiting in a platform queue (Section 3.3): left-behind from an earlier
train, newly tapped-in from station gates, or transferring from another line. -/
inductive QueueKind where
  | leftBehind
  | newTapIn
  | transfer
  deriving DecidableEq, Repr

/-- Passenger entry demand record with assigned path (Sections 3.3.1 and 3.3.3). -/
@[ext]
structure PassengerEntry (Station Path : Type*) where
  /-- Unique passenger identifier. -/
  pid : ℕ
  /-- Origin station. -/
  origin : Station
  /-- Destination station. -/
  dest : Station
  /-- Smart-card tap-in timestamp. -/
  tapInTime : ℝ
  /-- Assigned transit path. -/
  assignedPath : Path

/-- Passenger record without a chosen path, used when sampling path assignments from a choice
distribution. -/
@[ext]
structure DemandEntry (Station : Type*) where
  /-- Unique passenger identifier. -/
  pid : ℕ
  /-- Origin station. -/
  origin : Station
  /-- Destination station. -/
  dest : Station
  /-- Smart-card tap-in timestamp. -/
  tapInTime : ℝ

/-- Attach a path assignment function to an indexed list of demand entries. -/
def attachPaths {Station Path : Type*} (demand : List (DemandEntry Station))
    (assign : Fin demand.length → Path) : List (PassengerEntry Station Path) :=
  List.ofFn fun i : Fin demand.length ↦
    let d := demand[i]
    ⟨d.pid, d.origin, d.dest, d.tapInTime, assign i⟩

@[simp]
lemma length_attachPaths {Station Path : Type*} (demand : List (DemandEntry Station))
    (assign : Fin demand.length → Path) :
    (attachPaths demand assign).length = demand.length := by
  simp [attachPaths]

/-- Passenger waiting in a platform queue. -/
@[ext]
structure QueuedPassenger (Station Path : Type*) where
  /-- Queue category (`leftBehind`, `newTapIn`, or `transfer`). -/
  kind : QueueKind
  /-- Platform arrival time used for FCFS ordering. -/
  arrivalTime : ℝ
  /-- Passenger identifier (used for deterministic FCFS tie-breaking). -/
  pid : ℕ
  /-- Origin station. -/
  origin : Station
  /-- Destination station. -/
  dest : Station
  /-- Original tap-in time. -/
  tapInTime : ℝ
  /-- Assigned transit path. -/
  path : Path
  /-- Index of the next ride leg to board. -/
  legIdx : ℕ

/-- Passenger currently riding onboard a train. -/
@[ext]
structure OnboardPassenger (Station Path : Type*) where
  /-- Passenger identifier. -/
  pid : ℕ
  /-- Origin station. -/
  origin : Station
  /-- Destination station. -/
  dest : Station
  /-- Original tap-in time. -/
  tapInTime : ℝ
  /-- Assigned transit path. -/
  path : Path
  /-- Index of the current ride leg. -/
  legIdx : ℕ

/-- Completed trip record produced when a passenger exits at their destination. -/
@[ext]
structure CompletedTrip (Station Path : Type*) where
  /-- Passenger identifier. -/
  pid : ℕ
  /-- Origin station. -/
  origin : Station
  /-- Destination station. -/
  dest : Station
  /-- Original tap-in time. -/
  tapInTime : ℝ
  /-- Recorded tap-out time (arrival time plus egress time). -/
  tapOutTime : ℝ
  /-- Assigned transit path. -/
  path : Path

/-- Simulated passenger journey time `tapOutTime - tapInTime`. -/
def CompletedTrip.journeyTime {Station Path : Type*} (c : CompletedTrip Station Path) : ℝ :=
  c.tapOutTime - c.tapInTime

lemma CompletedTrip.journeyTime_def {Station Path : Type*}
    (c : CompletedTrip Station Path) :
    c.journeyTime = c.tapOutTime - c.tapInTime :=
  rfl

/-- Mutable state of the event-based transit simulation: train loads, platform queues, completed
trips, and unassigned entering demand. -/
@[ext]
structure SimState (Station Platform Train Path : Type*) where
  /-- Passengers currently onboard each train. -/
  onboard : Train → List (OnboardPassenger Station Path)
  /-- Waiting queue at each platform. -/
  queues : Platform → List (QueuedPassenger Station Path)
  /-- Trips completed so far. -/
  completed : List (CompletedTrip Station Path)
  /-- Entering passengers not yet admitted to an initial platform queue. -/
  unassigned : List (PassengerEntry Station Path)

/-- Initial simulation state with empty trains, empty platform queues, no completed trips, and
all entering passengers in `unassigned`. -/
def initialSimState {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) :
    SimState Station Platform Train Path where
  onboard _ := []
  queues _ := []
  completed := []
  unassigned := demand

lemma initialSimState_def {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) :
    initialSimState (Platform := Platform) (Train := Train) demand =
      { onboard := fun _ ↦ []
        queues := fun _ ↦ []
        completed := []
        unassigned := demand } :=
  rfl

@[simp]
lemma initialSimState_onboard {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) (tr : Train) :
    (initialSimState (Platform := Platform) demand).onboard tr = [] :=
  rfl

@[simp]
lemma initialSimState_queues {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) (pl : Platform) :
    (initialSimState (Train := Train) demand).queues pl = [] :=
  rfl

@[simp]
lemma initialSimState_completed {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) :
    (initialSimState (Platform := Platform) (Train := Train) demand).completed = [] :=
  rfl

@[simp]
lemma initialSimState_unassigned {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) :
    (initialSimState (Platform := Platform) (Train := Train) demand).unassigned = demand :=
  rfl

end SimEntities

/-! ### FCFS Queue Ordering and Event Processing (Algorithm 1) -/

section EventProcessing

/-- FCFS total preorder key on `QueuedPassenger`: earlier `arrivalTime` precedes later, with ties
broken by `pid`. -/
noncomputable def fcfsLe {Station Path : Type*}
    (a b : QueuedPassenger Station Path) : Bool :=
  if @decide (a.arrivalTime < b.arrivalTime) (Classical.propDecidable _) then true
  else if @decide (b.arrivalTime < a.arrivalTime) (Classical.propDecidable _) then false
  else decide (a.pid ≤ b.pid)

lemma fcfsLe_def {Station Path : Type*} (a b : QueuedPassenger Station Path) :
    fcfsLe a b =
      if @decide (a.arrivalTime < b.arrivalTime) (Classical.propDecidable _) then true
      else if @decide (b.arrivalTime < a.arrivalTime) (Classical.propDecidable _) then false
      else decide (a.pid ≤ b.pid) :=
  rfl

lemma fcfsLe_of_arrivalTime_lt {Station Path : Type*}
    {a b : QueuedPassenger Station Path} (h : a.arrivalTime < b.arrivalTime) :
    fcfsLe a b = true := by
  classical
  simp [fcfsLe, h]

lemma fcfsLe_false_of_arrivalTime_lt {Station Path : Type*}
    {a b : QueuedPassenger Station Path} (h : b.arrivalTime < a.arrivalTime) :
    fcfsLe a b = false := by
  classical
  have hnot : ¬ a.arrivalTime < b.arrivalTime := not_lt_of_gt h
  simp [fcfsLe, h, hnot]

lemma fcfsLe_of_arrivalTime_eq {Station Path : Type*}
    {a b : QueuedPassenger Station Path} (heq : a.arrivalTime = b.arrivalTime) :
    fcfsLe a b = decide (a.pid ≤ b.pid) := by
  classical
  simp [fcfsLe, heq]

lemma arrivalTime_le_of_fcfsLe {Station Path : Type*}
    {a b : QueuedPassenger Station Path} (h : fcfsLe a b = true) :
    a.arrivalTime ≤ b.arrivalTime := by
  classical
  by_contra! hgt
  have hf := fcfsLe_false_of_arrivalTime_lt hgt
  rw [h] at hf
  exact Bool.noConfusion hf

/-- Insert a `QueuedPassenger` into a queue list preserving `fcfsLe` order. -/
def insertQueueSorted {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertQueueSorted le x ys

@[simp]
lemma insertQueueSorted_nil {α : Type*} (le : α → α → Bool) (x : α) :
    insertQueueSorted le x [] = [x] :=
  rfl

lemma insertQueueSorted_cons {α : Type*} (le : α → α → Bool) (x y : α) (ys : List α) :
    insertQueueSorted le x (y :: ys) =
      if le x y then x :: y :: ys else y :: insertQueueSorted le x ys :=
  rfl

lemma length_insertQueueSorted {α : Type*} (le : α → α → Bool) (x : α) (xs : List α) :
    (insertQueueSorted le x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    dsimp [insertQueueSorted]
    split_ifs <;> simp [ih]

/-- Enqueue a `QueuedPassenger` into platform `pl` in FCFS order. -/
noncomputable def enqueueAt {Station Platform Train Path : Type*} [DecidableEq Platform]
    (st : SimState Station Platform Train Path) (pl : Platform)
    (qp : QueuedPassenger Station Path) : SimState Station Platform Train Path :=
  { st with
    queues := Function.update st.queues pl (insertQueueSorted fcfsLe qp (st.queues pl)) }

lemma enqueueAt_def {Station Platform Train Path : Type*} [DecidableEq Platform]
    (st : SimState Station Platform Train Path) (pl : Platform)
    (qp : QueuedPassenger Station Path) :
    enqueueAt st pl qp =
      { st with
        queues := Function.update st.queues pl (insertQueueSorted fcfsLe qp (st.queues pl)) } :=
  rfl

lemma queues_enqueueAt_self {Station Platform Train Path : Type*} [DecidableEq Platform]
    (st : SimState Station Platform Train Path) (pl : Platform)
    (qp : QueuedPassenger Station Path) :
    (enqueueAt st pl qp).queues pl = insertQueueSorted fcfsLe qp (st.queues pl) := by
  simp [enqueueAt]

lemma queues_enqueueAt_ne {Station Platform Train Path : Type*} [DecidableEq Platform]
    (st : SimState Station Platform Train Path) {pl pl' : Platform} (hne : pl' ≠ pl)
    (qp : QueuedPassenger Station Path) :
    (enqueueAt st pl qp).queues pl' = st.queues pl' := by
  simp [enqueueAt, Function.update_of_ne hne]

/-- Enqueue an entering passenger onto the initial platform of their assigned path (or complete
immediately if the path has zero legs). -/
noncomputable def admitOneEntering {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (p : PassengerEntry Station Path) : SimState Station Platform Train Path :=
  match (ops.pathSpec p.assignedPath).legs with
  | [] =>
    { st with
      completed :=
        ⟨p.pid, p.origin, p.dest, p.tapInTime,
          p.tapInTime + ops.accessTime p.origin + ops.egressTime p.dest,
          p.assignedPath⟩ :: st.completed }
  | leg₀ :: _ =>
    enqueueAt st leg₀.boardPlatform
      ⟨.newTapIn, p.tapInTime + ops.accessTime p.origin, p.pid,
        p.origin, p.dest, p.tapInTime, p.assignedPath, 0⟩

lemma admitOneEntering_def {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (p : PassengerEntry Station Path) :
    admitOneEntering ops st p =
      match (ops.pathSpec p.assignedPath).legs with
      | [] =>
        { st with
          completed :=
            ⟨p.pid, p.origin, p.dest, p.tapInTime,
              p.tapInTime + ops.accessTime p.origin + ops.egressTime p.dest,
              p.assignedPath⟩ :: st.completed }
      | leg₀ :: _ =>
        enqueueAt st leg₀.boardPlatform
          ⟨.newTapIn, p.tapInTime + ops.accessTime p.origin, p.pid,
            p.origin, p.dest, p.tapInTime, p.assignedPath, 0⟩ :=
  rfl

/-- Entering passengers whose tap-in time is at or before `eventTime`. -/
noncomputable def enteringPassengers {Station Path : Type*}
    (unassigned : List (PassengerEntry Station Path)) (eventTime : ℝ) :
    List (PassengerEntry Station Path) :=
  unassigned.filter (fun p ↦ @decide (p.tapInTime ≤ eventTime) (Classical.propDecidable _))

lemma enteringPassengers_def {Station Path : Type*}
    (unassigned : List (PassengerEntry Station Path)) (eventTime : ℝ) :
    enteringPassengers unassigned eventTime =
      unassigned.filter (fun p ↦ @decide (p.tapInTime ≤ eventTime) (Classical.propDecidable _)) :=
  rfl

/-- Passengers whose tap-in time is strictly after `eventTime`. -/
noncomputable def remainingPassengers {Station Path : Type*}
    (unassigned : List (PassengerEntry Station Path)) (eventTime : ℝ) :
    List (PassengerEntry Station Path) :=
  unassigned.filter (fun p ↦ @decide (¬ p.tapInTime ≤ eventTime) (Classical.propDecidable _))

lemma remainingPassengers_def {Station Path : Type*}
    (unassigned : List (PassengerEntry Station Path)) (eventTime : ℝ) :
    remainingPassengers unassigned eventTime =
      unassigned.filter
        (fun p ↦ @decide (¬ p.tapInTime ≤ eventTime) (Classical.propDecidable _)) :=
  rfl

/-- Partition entering passengers with `tapInTime ≤ eventTime` and assign them to their
initial platform queues (Algorithm 1 line 5, Section 3.3.3). -/
noncomputable def assignEntering {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (eventTime : ℝ) : SimState Station Platform Train Path :=
  let entering := enteringPassengers st.unassigned eventTime
  let remaining := remainingPassengers st.unassigned eventTime
  let stBase : SimState Station Platform Train Path := { st with unassigned := remaining }
  entering.foldl (admitOneEntering ops) stBase

lemma assignEntering_def {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (eventTime : ℝ) :
    assignEntering ops st eventTime =
      (enteringPassengers st.unassigned eventTime).foldl (admitOneEntering ops)
        { st with unassigned := remainingPassengers st.unassigned eventTime } :=
  rfl

@[simp]
lemma assignEntering_of_unassigned_nil {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (h : st.unassigned = []) (eventTime : ℝ) :
    assignEntering ops st eventTime = st := by
  cases st
  dsimp at h
  subst h
  rfl

/-- Convert a queued passenger to an onboard passenger record upon boarding. -/
def QueuedPassenger.toOnboard {Station Path : Type*}
    (qp : QueuedPassenger Station Path) : OnboardPassenger Station Path :=
  ⟨qp.pid, qp.origin, qp.dest, qp.tapInTime, qp.path, qp.legIdx⟩

lemma QueuedPassenger.toOnboard_def {Station Path : Type*}
    (qp : QueuedPassenger Station Path) :
    qp.toOnboard = ⟨qp.pid, qp.origin, qp.dest, qp.tapInTime, qp.path, qp.legIdx⟩ :=
  rfl

/-- Process one offloading passenger during a train arrival event (Section 3.3.4). -/
noncomputable def offloadOne {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    (st : SimState Station Platform Train Path)
    (p : OnboardPassenger Station Path) : SimState Station Platform Train Path :=
  match (ops.pathSpec p.path).legs[p.legIdx + 1]? with
  | none =>
    { st with
      completed :=
        ⟨p.pid, p.origin, p.dest, p.tapInTime, e.time + ops.egressTime p.dest, p.path⟩ ::
          st.completed }
  | some nextLeg =>
    enqueueAt st nextLeg.boardPlatform
      ⟨.transfer, e.time + ops.transferTime e.platform nextLeg.boardPlatform,
        p.pid, p.origin, p.dest, p.tapInTime, p.path, p.legIdx + 1⟩

lemma offloadOne_def {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    (st : SimState Station Platform Train Path) (p : OnboardPassenger Station Path) :
    offloadOne ops e st p =
      match (ops.pathSpec p.path).legs[p.legIdx + 1]? with
      | none =>
        { st with
          completed :=
            ⟨p.pid, p.origin, p.dest, p.tapInTime, e.time + ops.egressTime p.dest, p.path⟩ ::
              st.completed }
      | some nextLeg =>
        enqueueAt st nextLeg.boardPlatform
          ⟨.transfer, e.time + ops.transferTime e.platform nextLeg.boardPlatform,
            p.pid, p.origin, p.dest, p.tapInTime, p.path, p.legIdx + 1⟩ :=
  rfl

/-- Predicate testing whether an onboard passenger's current leg alights at event `e`'s
platform. -/
def shouldOffloadPassenger {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    (p : OnboardPassenger Station Path) : Bool :=
  match (ops.pathSpec p.path).legs[p.legIdx]? with
  | some leg => decide (leg.alightPlatform = e.platform)
  | none => false

lemma shouldOffloadPassenger_def {Station Platform Train Path : Type*} [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    (p : OnboardPassenger Station Path) :
    shouldOffloadPassenger ops e p =
      match (ops.pathSpec p.path).legs[p.legIdx]? with
      | some leg => decide (leg.alightPlatform = e.platform)
      | none => false :=
  rfl

/-- Process a train arrival event (Algorithm 1 line 7, Section 3.3.4): offload passengers
reaching their destination or transfer point, update train load, record tap-out times, and
queue transfer passengers at their next boarding platform. -/
noncomputable def processArrival {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (e : TransitEvent Train Platform) : SimState Station Platform Train Path :=
  let curr := st.onboard e.train
  let offloading := curr.filter (shouldOffloadPassenger ops e)
  let staying := curr.filter (fun p ↦ !shouldOffloadPassenger ops e p)
  let stAfterTrain : SimState Station Platform Train Path :=
    { st with onboard := Function.update st.onboard e.train staying }
  offloading.foldl (offloadOne ops e) stAfterTrain

lemma processArrival_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    processArrival ops st e =
      ((st.onboard e.train).filter (shouldOffloadPassenger ops e)).foldl (offloadOne ops e)
        { st with
          onboard := Function.update st.onboard e.train
            ((st.onboard e.train).filter (fun p ↦ !shouldOffloadPassenger ops e p)) } :=
  rfl

/-- Queued passengers whose platform arrival time is at or before `eventTime`. -/
noncomputable def readyQueue {Station Path : Type*}
    (q : List (QueuedPassenger Station Path)) (eventTime : ℝ) :
    List (QueuedPassenger Station Path) :=
  q.filter (fun p ↦ @decide (p.arrivalTime ≤ eventTime) (Classical.propDecidable _))

lemma readyQueue_def {Station Path : Type*}
    (q : List (QueuedPassenger Station Path)) (eventTime : ℝ) :
    readyQueue q eventTime =
      q.filter (fun p ↦ @decide (p.arrivalTime ≤ eventTime) (Classical.propDecidable _)) :=
  rfl

/-- Queued passengers whose platform arrival time is strictly after `eventTime`. -/
noncomputable def notReadyQueue {Station Path : Type*}
    (q : List (QueuedPassenger Station Path)) (eventTime : ℝ) :
    List (QueuedPassenger Station Path) :=
  q.filter (fun p ↦ @decide (¬ p.arrivalTime ≤ eventTime) (Classical.propDecidable _))

lemma notReadyQueue_def {Station Path : Type*}
    (q : List (QueuedPassenger Station Path)) (eventTime : ℝ) :
    notReadyQueue q eventTime =
      q.filter (fun p ↦ @decide (¬ p.arrivalTime ≤ eventTime) (Classical.propDecidable _)) :=
  rfl

/-- Process a train departure event (Algorithm 1 line 9, Section 3.3.5): board ready queued
passengers in FCFS order up to available capacity and keep denied passengers at the head of
the queue tagged `leftBehind`. -/
noncomputable def processDeparture {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (e : TransitEvent Train Platform) : SimState Station Platform Train Path :=
  let curr := st.onboard e.train
  let avail := ops.trainCapacity e.train - curr.length
  let q := st.queues e.platform
  let ready := readyQueue q e.time
  let notReady := notReadyQueue q e.time
  let boarding := ready.take avail
  let leftBehind := (ready.drop avail).map (fun p ↦ { p with kind := .leftBehind })
  { st with
    onboard := Function.update st.onboard e.train (curr ++ boarding.map QueuedPassenger.toOnboard)
    queues := Function.update st.queues e.platform (leftBehind ++ notReady) }

lemma processDeparture_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    processDeparture ops st e =
      let curr := st.onboard e.train
      let avail := ops.trainCapacity e.train - curr.length
      let q := st.queues e.platform
      let ready := readyQueue q e.time
      let notReady := notReadyQueue q e.time
      { st with
        onboard := Function.update st.onboard e.train
          (curr ++ (ready.take avail).map QueuedPassenger.toOnboard)
        queues := Function.update st.queues e.platform
          ((ready.drop avail).map (fun p ↦ { p with kind := .leftBehind }) ++ notReady) } :=
  rfl

/-- Single iteration of Algorithm 1: assign entering passengers up to
`e.time`, then dispatch arrival or departure processing. -/
noncomputable def stepEvent {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (e : TransitEvent Train Platform) : SimState Station Platform Train Path :=
  let stAssigned := assignEntering ops st e.time
  match e.kind with
  | .arrival => processArrival ops stAssigned e
  | .departure => processDeparture ops stAssigned e

lemma stepEvent_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    stepEvent ops st e =
      match e.kind with
      | .arrival => processArrival ops (assignEntering ops st e.time) e
      | .departure => processDeparture ops (assignEntering ops st e.time) e :=
  rfl

/-- Run the event-based transit simulator sequentially across a list of events
(Algorithm 1 `\label{alg_overall}`). -/
noncomputable def runSimulation {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (init : SimState Station Platform Train Path)
    (events : List (TransitEvent Train Platform)) :
    SimState Station Platform Train Path :=
  events.foldl (stepEvent ops) init

lemma runSimulation_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (init : SimState Station Platform Train Path)
    (events : List (TransitEvent Train Platform)) :
    runSimulation ops init events = events.foldl (stepEvent ops) init :=
  rfl

lemma runSimulation_nil {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (init : SimState Station Platform Train Path) :
    runSimulation ops init [] = init :=
  rfl

lemma runSimulation_cons {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (init : SimState Station Platform Train Path)
    (e : TransitEvent Train Platform) (es : List (TransitEvent Train Platform)) :
    runSimulation ops init (e :: es) = runSimulation ops (stepEvent ops init e) es :=
  rfl

end EventProcessing

/-! ### Simulator Invariants: Capacity, Passenger Conservation, Monotonicity, and FCFS -/

section Invariants

private lemma length_filter_add_filter_not {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x ↦ !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x
    · simp [List.filter, hpx]; omega
    · simp [List.filter, hpx]; omega

private lemma length_entering_add_remaining {Station Path : Type*}
    (xs : List (PassengerEntry Station Path)) (eventTime : ℝ) :
    (enteringPassengers xs eventTime).length + (remainingPassengers xs eventTime).length =
      xs.length := by
  let p : PassengerEntry Station Path → Bool :=
    fun x ↦ @decide (x.tapInTime ≤ eventTime) (Classical.propDecidable _)
  have h1 : enteringPassengers xs eventTime = xs.filter p := rfl
  have h2 : remainingPassengers xs eventTime = xs.filter (fun x ↦ !p x) := by
    dsimp [remainingPassengers, p]
    refine List.filter_congr fun x _ ↦ ?_
    by_cases hx : x.tapInTime ≤ eventTime
    · simp [hx]
    · simp [hx]
  rw [h1, h2]
  exact length_filter_add_filter_not p xs

private lemma length_ready_add_notReady {Station Path : Type*}
    (q : List (QueuedPassenger Station Path)) (eventTime : ℝ) :
    (readyQueue q eventTime).length + (notReadyQueue q eventTime).length = q.length := by
  let p : QueuedPassenger Station Path → Bool :=
    fun x ↦ @decide (x.arrivalTime ≤ eventTime) (Classical.propDecidable _)
  have h1 : readyQueue q eventTime = q.filter p := rfl
  have h2 : notReadyQueue q eventTime = q.filter (fun x ↦ !p x) := by
    dsimp [notReadyQueue, p]
    refine List.filter_congr fun x _ ↦ ?_
    by_cases hx : x.arrivalTime ≤ eventTime
    · simp [hx]
    · simp [hx]
  rw [h1, h2]
  exact length_filter_add_filter_not p q

/-- Every train in `st` carries at most its operational capacity. -/
def CapacityInvariant {Station Platform Train Path : Type*}
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) : Prop :=
  ∀ tr, (st.onboard tr).length ≤ ops.trainCapacity tr

lemma capacityInvariant_initial {Station Platform Train Path : Type*}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (PassengerEntry Station Path)) :
    CapacityInvariant ops (initialSimState demand) := by
  intro tr
  simp

private lemma capacityInvariant_enqueueAt {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (pl : Platform) (qp : QueuedPassenger Station Path) :
    CapacityInvariant ops (enqueueAt st pl qp) :=
  hcap

private lemma capacityInvariant_admitOneEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (p : PassengerEntry Station Path) :
    CapacityInvariant ops (admitOneEntering ops st p) := by
  dsimp [admitOneEntering]
  cases (ops.pathSpec p.assignedPath).legs with
  | nil => exact hcap
  | cons leg₀ _ => exact capacityInvariant_enqueueAt ops hcap _ _

lemma capacityInvariant_assignEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (eventTime : ℝ) :
    CapacityInvariant ops (assignEntering ops st eventTime) := by
  dsimp [assignEntering]
  set entering := enteringPassengers st.unassigned eventTime
  set stBase : SimState Station Platform Train Path :=
    { st with unassigned := remainingPassengers st.unassigned eventTime }
  have hbase : CapacityInvariant ops stBase := hcap
  clear_value entering stBase
  induction entering generalizing stBase with
  | nil => exact hbase
  | cons p ps ih =>
    dsimp [List.foldl]
    exact ih _ (capacityInvariant_admitOneEntering ops hbase p)

private lemma capacityInvariant_offloadOne {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (p : OnboardPassenger Station Path) :
    CapacityInvariant ops (offloadOne ops e st p) := by
  dsimp [offloadOne]
  cases (ops.pathSpec p.path).legs[p.legIdx + 1]? with
  | none => exact hcap
  | some _ => exact capacityInvariant_enqueueAt ops hcap _ _

lemma capacityInvariant_processArrival {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (e : TransitEvent Train Platform) :
    CapacityInvariant ops (processArrival ops st e) := by
  dsimp [processArrival]
  let staying := (st.onboard e.train).filter (fun p ↦ !shouldOffloadPassenger ops e p)
  set stBase : SimState Station Platform Train Path :=
    { st with onboard := Function.update st.onboard e.train staying }
  have hbase : CapacityInvariant ops stBase := by
    intro tr
    rcases eq_or_ne tr e.train with rfl | htr
    · dsimp [stBase]
      rw [Function.update_self]
      exact (List.length_filter_le _ _).trans (hcap e.train)
    · dsimp [stBase]
      rw [Function.update_of_ne htr]
      exact hcap tr
  set offloading := (st.onboard e.train).filter (shouldOffloadPassenger ops e)
  clear_value offloading stBase
  induction offloading generalizing stBase with
  | nil => exact hbase
  | cons p ps ih =>
    dsimp [List.foldl]
    exact ih _ (capacityInvariant_offloadOne ops e hbase p)

lemma capacityInvariant_processDeparture {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (e : TransitEvent Train Platform) :
    CapacityInvariant ops (processDeparture ops st e) := by
  intro tr
  dsimp [processDeparture]
  rcases eq_or_ne tr e.train with rfl | htr
  · rw [Function.update_self, List.length_append, List.length_map, List.length_take]
    have hle : (st.onboard e.train).length ≤ ops.trainCapacity e.train := hcap e.train
    omega
  · rw [Function.update_of_ne htr]
    exact hcap tr

lemma capacityInvariant_stepEvent {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    {st : SimState Station Platform Train Path} (hcap : CapacityInvariant ops st)
    (e : TransitEvent Train Platform) :
    CapacityInvariant ops (stepEvent ops st e) := by
  dsimp [stepEvent]
  have h1 := capacityInvariant_assignEntering ops hcap e.time
  cases e.kind with
  | arrival => exact capacityInvariant_processArrival ops h1 e
  | departure => exact capacityInvariant_processDeparture ops h1 e

/-- Train capacity invariant across the entire simulation run: starting from any state satisfying
`CapacityInvariant`, every train load remains at or below `ops.trainCapacity` throughout
`runSimulation`. -/
theorem capacityInvariant_runSimulation {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    {init : SimState Station Platform Train Path} (hcap : CapacityInvariant ops init)
    (events : List (TransitEvent Train Platform)) :
    CapacityInvariant ops (runSimulation ops init events) := by
  induction events generalizing init with
  | nil => exact hcap
  | cons e es ih =>
    rw [runSimulation_cons]
    exact ih (capacityInvariant_stepEvent ops hcap e)

/-- Total number of passengers in the transit network across unassigned demand, platform queues,
train onboard lists, and completed trips. -/
def totalPassengers {Station Platform Train Path : Type*}
    [Fintype Platform] [Fintype Train]
    (st : SimState Station Platform Train Path) : ℕ :=
  st.unassigned.length +
  (∑ pl : Platform, (st.queues pl).length) +
  (∑ tr : Train, (st.onboard tr).length) +
  st.completed.length

private lemma totalPassengers_enqueueAt {Station Platform Train Path : Type*}
    [DecidableEq Platform] [Fintype Platform] [Fintype Train]
    (st : SimState Station Platform Train Path) (pl : Platform)
    (qp : QueuedPassenger Station Path) :
    totalPassengers (enqueueAt st pl qp) = totalPassengers st + 1 := by
  dsimp [totalPassengers, enqueueAt]
  have hsum :
      ∑ p : Platform, (Function.update st.queues pl
        (insertQueueSorted fcfsLe qp (st.queues pl)) p).length =
      (∑ p : Platform, (st.queues p).length) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pl)]
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ (st.queues p).length) (Finset.mem_univ pl)]
    simp only [Function.update_self, length_insertQueueSorted]
    have hrest :
        ∑ p ∈ Finset.univ.erase pl,
          (Function.update st.queues pl
            (insertQueueSorted fcfsLe qp (st.queues pl)) p).length =
        ∑ p ∈ Finset.univ.erase pl, (st.queues p).length := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hrest]
    omega
  rw [hsum]
  omega

private lemma totalPassengers_admitOneEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path)
    (p : PassengerEntry Station Path) :
    totalPassengers (admitOneEntering ops st p) = totalPassengers st + 1 := by
  dsimp [admitOneEntering]
  cases (ops.pathSpec p.assignedPath).legs with
  | nil =>
    dsimp [totalPassengers]
    omega
  | cons leg₀ _ =>
    exact totalPassengers_enqueueAt st leg₀.boardPlatform _

lemma totalPassengers_assignEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (eventTime : ℝ) :
    totalPassengers (assignEntering ops st eventTime) = totalPassengers st := by
  dsimp [assignEntering]
  have hlen := length_entering_add_remaining st.unassigned eventTime
  set entering := enteringPassengers st.unassigned eventTime
  set remaining := remainingPassengers st.unassigned eventTime
  set stBase : SimState Station Platform Train Path := { st with unassigned := remaining }
  have hfold (xs : List (PassengerEntry Station Path))
      (s : SimState Station Platform Train Path) :
      totalPassengers (xs.foldl (admitOneEntering ops) s) = totalPassengers s + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons, ih, totalPassengers_admitOneEntering]
      omega
  rw [hfold entering stBase]
  dsimp [totalPassengers, stBase]
  omega

private lemma totalPassengers_offloadOne {Station Platform Train Path : Type*}
    [DecidableEq Platform] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path) (e : TransitEvent Train Platform)
    (st : SimState Station Platform Train Path) (p : OnboardPassenger Station Path) :
    totalPassengers (offloadOne ops e st p) = totalPassengers st + 1 := by
  dsimp [offloadOne]
  cases (ops.pathSpec p.path).legs[p.legIdx + 1]? with
  | none =>
    dsimp [totalPassengers]
    omega
  | some _ =>
    exact totalPassengers_enqueueAt st _ _

lemma totalPassengers_processArrival {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    totalPassengers (processArrival ops st e) = totalPassengers st := by
  dsimp [processArrival]
  set offloading := (st.onboard e.train).filter (shouldOffloadPassenger ops e)
  set staying := (st.onboard e.train).filter (fun p ↦ !shouldOffloadPassenger ops e p)
  set stBase : SimState Station Platform Train Path :=
    { st with onboard := Function.update st.onboard e.train staying }
  have hfold (xs : List (OnboardPassenger Station Path))
      (s : SimState Station Platform Train Path) :
      totalPassengers (xs.foldl (offloadOne ops e) s) = totalPassengers s + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons, ih, totalPassengers_offloadOne]
      omega
  rw [hfold offloading stBase]
  have hlen : offloading.length + staying.length = (st.onboard e.train).length :=
    length_filter_add_filter_not (shouldOffloadPassenger ops e) (st.onboard e.train)
  have hsum :
      ∑ tr : Train, (stBase.onboard tr).length + offloading.length =
        ∑ tr : Train, (st.onboard tr).length := by
    dsimp [stBase]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.train)]
    rw [← Finset.add_sum_erase Finset.univ (fun tr ↦ (st.onboard tr).length)
      (Finset.mem_univ e.train)]
    simp only [Function.update_self]
    have hrest :
        ∑ tr ∈ Finset.univ.erase e.train,
          (Function.update st.onboard e.train staying tr).length =
        ∑ tr ∈ Finset.univ.erase e.train, (st.onboard tr).length := by
      refine Finset.sum_congr rfl fun tr htr ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase htr)]
    rw [hrest]
    omega
  dsimp [totalPassengers, stBase] at hsum ⊢
  omega

lemma totalPassengers_processDeparture {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    totalPassengers (processDeparture ops st e) = totalPassengers st := by
  dsimp [processDeparture]
  have hlen := length_ready_add_notReady (st.queues e.platform) e.time
  set ready := readyQueue (st.queues e.platform) e.time
  set notReady := notReadyQueue (st.queues e.platform) e.time
  set avail := ops.trainCapacity e.train - (st.onboard e.train).length
  set boardingLen := (ready.take avail).length
  set leftLen := (ready.drop avail).length
  have htake_drop : boardingLen + leftLen = ready.length := by
    dsimp [boardingLen, leftLen]
    simp only [List.length_take, List.length_drop]
    omega
  have hqsum :
      ∑ pl : Platform,
        (Function.update st.queues e.platform
          ((ready.drop avail).map (fun q ↦ { q with kind := .leftBehind }) ++ notReady)
          pl).length =
      (∑ pl : Platform, (st.queues pl).length) - boardingLen := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.platform)]
    rw [← Finset.add_sum_erase Finset.univ (fun pl ↦ (st.queues pl).length)
      (Finset.mem_univ e.platform)]
    simp only [Function.update_self, List.length_append, List.length_map]
    have hrest :
        ∑ pl ∈ Finset.univ.erase e.platform,
          (Function.update st.queues e.platform
            ((ready.drop avail).map (fun q ↦ { q with kind := .leftBehind }) ++ notReady)
            pl).length =
        ∑ pl ∈ Finset.univ.erase e.platform, (st.queues pl).length := by
      refine Finset.sum_congr rfl fun pl hpl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hpl)]
    rw [hrest]
    omega
  have htrsum :
      ∑ tr : Train,
        (Function.update st.onboard e.train
          (st.onboard e.train ++ (ready.take avail).map QueuedPassenger.toOnboard) tr).length =
      (∑ tr : Train, (st.onboard tr).length) + boardingLen := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.train)]
    rw [← Finset.add_sum_erase Finset.univ (fun tr ↦ (st.onboard tr).length)
      (Finset.mem_univ e.train)]
    simp only [Function.update_self, List.length_append, List.length_map]
    have hrest :
        ∑ tr ∈ Finset.univ.erase e.train,
          (Function.update st.onboard e.train
            (st.onboard e.train ++ (ready.take avail).map QueuedPassenger.toOnboard) tr).length =
        ∑ tr ∈ Finset.univ.erase e.train, (st.onboard tr).length := by
      refine Finset.sum_congr rfl fun tr htr ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase htr)]
    rw [hrest]
    omega
  have hble : boardingLen ≤ ∑ pl : Platform, (st.queues pl).length := by
    have h1 : boardingLen ≤ (st.queues e.platform).length := by omega
    have h2 : (st.queues e.platform).length ≤ ∑ pl : Platform, (st.queues pl).length :=
      Finset.single_le_sum (f := fun pl ↦ (st.queues pl).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e.platform)
    exact h1.trans h2
  dsimp [totalPassengers]
  rw [hqsum, htrsum]
  omega

lemma totalPassengers_stepEvent {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform) :
    totalPassengers (stepEvent ops st e) = totalPassengers st := by
  dsimp [stepEvent]
  cases e.kind with
  | arrival =>
    rw [totalPassengers_processArrival, totalPassengers_assignEntering]
  | departure =>
    rw [totalPassengers_processDeparture, totalPassengers_assignEntering]

/-- Exact passenger conservation across the entire simulation run: `totalPassengers` is
invariant under `runSimulation`. -/
theorem totalPassengers_runSimulation {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Platform] [Fintype Train]
    (ops : TransitOps Station Platform Train Path)
    (init : SimState Station Platform Train Path)
    (events : List (TransitEvent Train Platform)) :
    totalPassengers (runSimulation ops init events) = totalPassengers init := by
  induction events generalizing init with
  | nil => rfl
  | cons e es ih =>
    rw [runSimulation_cons, ih, totalPassengers_stepEvent]

/-- Journey-time soundness invariant on `SimState`: every unassigned, queued, onboard, and
completed passenger has timestamps bounded below by `tapInTime`. -/
structure TimeSoundState {Station Platform Train Path : Type*}
    (st : SimState Station Platform Train Path) : Prop where
  queued_ge : ∀ pl, ∀ q ∈ st.queues pl, q.tapInTime ≤ q.arrivalTime
  completed_ge : ∀ c ∈ st.completed, c.tapInTime ≤ c.tapOutTime

lemma timeSoundState_initial {Station Platform Train Path : Type*}
    (demand : List (PassengerEntry Station Path)) :
    TimeSoundState (Platform := Platform) (Train := Train) (initialSimState demand) where
  queued_ge pl q hq := by simp at hq
  completed_ge c hc := by simp at hc

private lemma mem_insertQueueSorted {α : Type*} (le : α → α → Bool) (x : α) (xs : List α)
    {z : α} (hz : z ∈ insertQueueSorted le x xs) : z = x ∨ z ∈ xs := by
  induction xs with
  | nil =>
    simp only [insertQueueSorted, List.mem_singleton] at hz
    exact Or.inl hz
  | cons y ys ih =>
    dsimp [insertQueueSorted] at hz
    split_ifs at hz
    · simpa [List.mem_cons] using hz
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hmem with rfl | hys
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hys)

private lemma timeSoundState_enqueueAt {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {st : SimState Station Platform Train Path} (hs : TimeSoundState st)
    (pl : Platform) {qp : QueuedPassenger Station Path} (hqp : qp.tapInTime ≤ qp.arrivalTime) :
    TimeSoundState (enqueueAt st pl qp) where
  queued_ge pl' q hq := by
    dsimp [enqueueAt] at hq
    rcases eq_or_ne pl' pl with rfl | hpl
    · rw [Function.update_self] at hq
      rcases mem_insertQueueSorted fcfsLe qp (st.queues pl') hq with rfl | hmem
      · exact hqp
      · exact hs.queued_ge pl' q hmem
    · rw [Function.update_of_ne hpl] at hq
      exact hs.queued_ge pl' q hq
  completed_ge := hs.completed_ge

private lemma timeSoundState_admitOneEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {st : SimState Station Platform Train Path} (hs : TimeSoundState st)
    (p : PassengerEntry Station Path) :
    TimeSoundState (admitOneEntering ops st p) := by
  dsimp [admitOneEntering]
  cases (ops.pathSpec p.assignedPath).legs with
  | nil =>
    refine ⟨hs.queued_ge, fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · linarith [hops.1 p.origin, hops.2.2 p.dest]
    · exact hs.completed_ge c hmem
  | cons leg₀ _ =>
    exact timeSoundState_enqueueAt hs leg₀.boardPlatform (by linarith [hops.1 p.origin])

lemma timeSoundState_assignEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {st : SimState Station Platform Train Path} (hs : TimeSoundState st)
    (eventTime : ℝ) :
    TimeSoundState (assignEntering ops st eventTime) := by
  dsimp [assignEntering]
  set stBase : SimState Station Platform Train Path :=
    { st with unassigned := remainingPassengers st.unassigned eventTime }
  have hbase : TimeSoundState stBase := ⟨hs.queued_ge, hs.completed_ge⟩
  set entering := enteringPassengers st.unassigned eventTime
  clear_value entering stBase
  induction entering generalizing stBase with
  | nil => exact hbase
  | cons p ps ih =>
    dsimp [List.foldl]
    exact ih _ (timeSoundState_admitOneEntering hops hbase p)

private lemma timeSoundState_offloadOne {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {e : TransitEvent Train Platform}
    {st : SimState Station Platform Train Path} (hs : TimeSoundState st)
    {p : OnboardPassenger Station Path} (hp : p.tapInTime ≤ e.time) :
    TimeSoundState (offloadOne ops e st p) := by
  dsimp [offloadOne]
  cases (ops.pathSpec p.path).legs[p.legIdx + 1]? with
  | none =>
    refine ⟨hs.queued_ge, fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · linarith [hops.2.2 p.dest]
    · exact hs.completed_ge c hmem
  | some nextLeg =>
    exact timeSoundState_enqueueAt hs nextLeg.boardPlatform
      (by linarith [hops.2.1 e.platform nextLeg.boardPlatform])

/-- Combined timestamp monotonicity invariant: queued arrivals and completed tap-outs satisfy
`tapInTime ≤ ·`, and every onboard passenger boarded at or before `horizon`. -/
structure MonotoneSimState {Station Platform Train Path : Type*}
    (st : SimState Station Platform Train Path) (horizon : ℝ) : Prop where
  timeSound : TimeSoundState st
  onboard_le : ∀ tr, ∀ p ∈ st.onboard tr, p.tapInTime ≤ horizon

private lemma monotoneSimState_enqueueAt {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {st : SimState Station Platform Train Path} {horizon : ℝ}
    (hs : MonotoneSimState st horizon) (pl : Platform)
    {qp : QueuedPassenger Station Path} (hqp : qp.tapInTime ≤ qp.arrivalTime) :
    MonotoneSimState (enqueueAt st pl qp) horizon where
  timeSound := timeSoundState_enqueueAt hs.timeSound pl hqp
  onboard_le := hs.onboard_le

private lemma monotoneSimState_admitOneEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {st : SimState Station Platform Train Path} {horizon : ℝ}
    (hs : MonotoneSimState st horizon) (p : PassengerEntry Station Path) :
    MonotoneSimState (admitOneEntering ops st p) horizon where
  timeSound := timeSoundState_admitOneEntering hops hs.timeSound p
  onboard_le := by
    dsimp [admitOneEntering]
    cases (ops.pathSpec p.assignedPath).legs with
    | nil => exact hs.onboard_le
    | cons _ _ => exact hs.onboard_le

lemma monotoneSimState_assignEntering {Station Platform Train Path : Type*}
    [DecidableEq Platform]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {st : SimState Station Platform Train Path} {horizon : ℝ}
    (hs : MonotoneSimState st horizon) (eventTime : ℝ) :
    MonotoneSimState (assignEntering ops st eventTime) horizon := by
  dsimp [assignEntering]
  set stBase : SimState Station Platform Train Path :=
    { st with unassigned := remainingPassengers st.unassigned eventTime }
  have hbase : MonotoneSimState stBase horizon :=
    ⟨⟨hs.timeSound.queued_ge, hs.timeSound.completed_ge⟩, hs.onboard_le⟩
  set entering := enteringPassengers st.unassigned eventTime
  clear_value entering stBase
  induction entering generalizing stBase with
  | nil => exact hbase
  | cons p ps ih =>
    dsimp [List.foldl]
    exact ih _ (monotoneSimState_admitOneEntering hops hbase p)

lemma monotoneSimState_processArrival {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {st : SimState Station Platform Train Path} {horizon : ℝ}
    (hs : MonotoneSimState st horizon) {e : TransitEvent Train Platform} (he : horizon ≤ e.time) :
    MonotoneSimState (processArrival ops st e) e.time := by
  dsimp [processArrival]
  let staying := (st.onboard e.train).filter (fun p ↦ !shouldOffloadPassenger ops e p)
  set stBase : SimState Station Platform Train Path :=
    { st with onboard := Function.update st.onboard e.train staying }
  have hbase : MonotoneSimState stBase e.time := by
    refine ⟨⟨hs.timeSound.queued_ge, hs.timeSound.completed_ge⟩, fun tr p hp ↦ ?_⟩
    rcases eq_or_ne tr e.train with rfl | htr
    · dsimp [stBase] at hp
      rw [Function.update_self, List.mem_filter] at hp
      exact (hs.onboard_le e.train p hp.1).trans he
    · dsimp [stBase] at hp
      rw [Function.update_of_ne htr] at hp
      exact (hs.onboard_le tr p hp).trans he
  set offloading := (st.onboard e.train).filter (shouldOffloadPassenger ops e)
  have hoff : ∀ p ∈ offloading, p.tapInTime ≤ e.time := fun p hp ↦
    ((hs.onboard_le e.train p (List.mem_filter.mp hp).1).trans he)
  clear_value offloading stBase
  induction offloading generalizing stBase with
  | nil => exact hbase
  | cons p ps ih =>
    dsimp [List.foldl]
    have hp := hoff p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.tapInTime ≤ e.time := fun q hq ↦ hoff q (List.mem_cons_of_mem _ hq)
    have hstep : MonotoneSimState (offloadOne ops e stBase p) e.time := by
      refine ⟨timeSoundState_offloadOne hops hbase.timeSound hp, ?_⟩
      dsimp [offloadOne]
      cases (ops.pathSpec p.path).legs[p.legIdx + 1]? with
      | none => exact hbase.onboard_le
      | some _ => exact hbase.onboard_le
    exact ih _ hstep hps

lemma monotoneSimState_processDeparture {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    {st : SimState Station Platform Train Path} {horizon : ℝ}
    (hs : MonotoneSimState st horizon) {e : TransitEvent Train Platform} (he : horizon ≤ e.time)
    (ops : TransitOps Station Platform Train Path) :
    MonotoneSimState (processDeparture ops st e) e.time := by
  dsimp [processDeparture]
  constructor
  · constructor
    · intro pl q hq
      rcases eq_or_ne pl e.platform with rfl | hpl
      · dsimp only at hq
        rw [Function.update_self, List.mem_append] at hq
        rcases hq with hlb | hnr
        · rw [List.mem_map] at hlb
          rcases hlb with ⟨q', hdrop, rfl⟩
          have hmem : q' ∈ readyQueue (st.queues e.platform) e.time :=
            List.mem_of_mem_drop hdrop
          dsimp [readyQueue] at hmem
          exact hs.timeSound.queued_ge e.platform q' (List.mem_filter.mp hmem).1
        · dsimp [notReadyQueue] at hnr
          exact hs.timeSound.queued_ge e.platform q (List.mem_filter.mp hnr).1
      · dsimp only at hq
        rw [Function.update_of_ne hpl] at hq
        exact hs.timeSound.queued_ge pl q hq
    · exact hs.timeSound.completed_ge
  · intro tr p hp
    rcases eq_or_ne tr e.train with rfl | htr
    · dsimp only at hp
      rw [Function.update_self, List.mem_append] at hp
      rcases hp with hcurr | hboard
      · exact (hs.onboard_le e.train p hcurr).trans he
      · rw [List.mem_map] at hboard
        rcases hboard with ⟨q, htake, rfl⟩
        have hmem := List.mem_of_mem_take htake
        dsimp [readyQueue] at hmem
        have hflt := List.mem_filter.mp hmem
        have hq_sound : q.tapInTime ≤ q.arrivalTime := hs.timeSound.queued_ge e.platform q hflt.1
        have hq_ready : q.arrivalTime ≤ e.time :=
          @of_decide_eq_true (q.arrivalTime ≤ e.time) (Classical.propDecidable _) hflt.2
        exact hq_sound.trans hq_ready
    · dsimp only at hp
      rw [Function.update_of_ne htr] at hp
      exact (hs.onboard_le tr p hp).trans he

/-- Under nonnegative access, transfer, and egress times and a time-sorted event list starting at
or after `horizon`, every completed trip produced by `runSimulation` has nonnegative journey time
`0 ≤ c.journeyTime`. -/
theorem journeyTime_nonneg_of_runSimulation {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    {init : SimState Station Platform Train Path} {horizon : ℝ}
    (hinit : MonotoneSimState init horizon)
    {events : List (TransitEvent Train Platform)}
    (hsort : events.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time))
    (hstart : ∀ e ∈ events, horizon ≤ e.time) :
    ∀ c ∈ (runSimulation ops init events).completed, 0 ≤ c.journeyTime := by
  have hfinal :
      ∀ c ∈ (runSimulation ops init events).completed, c.tapInTime ≤ c.tapOutTime := by
    induction events generalizing init horizon with
    | nil => exact hinit.timeSound.completed_ge
    | cons e es ih =>
      rw [runSimulation_cons]
      have he : horizon ≤ e.time := hstart e (List.mem_cons_self ..)
      have h1 := monotoneSimState_assignEntering hops hinit e.time
      have hstep : MonotoneSimState (stepEvent ops init e) e.time := by
        dsimp [stepEvent]
        cases e.kind with
        | arrival => exact monotoneSimState_processArrival hops h1 he
        | departure => exact monotoneSimState_processDeparture h1 he ops
      have hpair := List.pairwise_cons.mp hsort
      exact ih hstep hpair.2 hpair.1
  intro c hc
  rw [CompletedTrip.journeyTime_def, sub_nonneg]
  exact hfinal c hc

/-- Specialization of `journeyTime_nonneg_of_runSimulation` starting from `initialSimState`. -/
theorem journeyTime_nonneg_of_initial {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    {ops : TransitOps Station Platform Train Path} (hops : IsNonnegWalkTimes ops)
    (demand : List (PassengerEntry Station Path))
    {events : List (TransitEvent Train Platform)}
    (hsort : events.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time)) :
    ∀ c ∈ (runSimulation ops (initialSimState demand) events).completed, 0 ≤ c.journeyTime := by
  rcases events with _ | ⟨e₀, es⟩
  · simp [runSimulation_nil]
  · have hpair := List.pairwise_cons.mp hsort
    have hinit : MonotoneSimState (initialSimState (Platform := Platform) (Train := Train) demand)
        e₀.time :=
      ⟨timeSoundState_initial demand, fun tr p hp ↦ by simp at hp⟩
    refine journeyTime_nonneg_of_runSimulation hops hinit hsort ?_
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact le_rfl
    · exact hpair.1 e hmem

/-- FCFS no-queue-jumping guarantee at departure: if the waiting queue at `e.platform` is sorted
by `fcfsLe` and index `j` in `readyQueue (st.queues e.platform) e.time` boards at departure
(`avail`), then every earlier passenger `i < j` also boards and has `arrivalTime` at most that of
passenger `j`. -/
theorem fcfs_no_queue_jump {Station Platform Train Path : Type*}
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform)
    (avail : ℕ)
    (hfcfs : (st.queues e.platform).Pairwise (fun a b ↦ fcfsLe a b = true))
    {i j : ℕ} (hij : i < j)
    (hj_boards : j < ((readyQueue (st.queues e.platform) e.time).take avail).length) :
    i < ((readyQueue (st.queues e.platform) e.time).take avail).length ∧
      ((readyQueue (st.queues e.platform) e.time)[i]'(by
          have : ((readyQueue (st.queues e.platform) e.time).take avail).length ≤
              (readyQueue (st.queues e.platform) e.time).length := by
            rw [List.length_take]; exact Nat.min_le_right ..
          omega)).arrivalTime ≤
        ((readyQueue (st.queues e.platform) e.time)[j]'(by
          have : ((readyQueue (st.queues e.platform) e.time).take avail).length ≤
              (readyQueue (st.queues e.platform) e.time).length := by
            rw [List.length_take]; exact Nat.min_le_right ..
          omega)).arrivalTime := by
  have hlen_le :
      ((readyQueue (st.queues e.platform) e.time).take avail).length ≤
        (readyQueue (st.queues e.platform) e.time).length := by
    rw [List.length_take]
    exact Nat.min_le_right ..
  have hready_pair :
      (readyQueue (st.queues e.platform) e.time).Pairwise (fun a b ↦ fcfsLe a b = true) :=
    hfcfs.filter _
  have hi_len : i < (readyQueue (st.queues e.platform) e.time).length := by omega
  have hj_len : j < (readyQueue (st.queues e.platform) e.time).length := by omega
  exact ⟨lt_trans hij hj_boards,
    arrivalTime_le_of_fcfsLe (List.pairwise_iff_getElem.mp hready_pair i j hi_len hj_len hij)⟩

/-- Left-behind priority after departure: every ready passenger in `readyQueue` at event `e`
has strictly earlier arrival time than every non-ready passenger in `notReadyQueue`. -/
theorem leftBehind_priority_at_departure {Station Platform Train Path : Type*}
    (st : SimState Station Platform Train Path) (e : TransitEvent Train Platform)
    {q₁ q₂ : QueuedPassenger Station Path}
    (hq₁ : q₁ ∈ readyQueue (st.queues e.platform) e.time)
    (hq₂ : q₂ ∈ notReadyQueue (st.queues e.platform) e.time) :
    q₁.arrivalTime < q₂.arrivalTime := by
  dsimp [readyQueue] at hq₁
  dsimp [notReadyQueue] at hq₂
  have h1 : q₁.arrivalTime ≤ e.time :=
    @of_decide_eq_true (q₁.arrivalTime ≤ e.time) (Classical.propDecidable _)
      (List.mem_filter.mp hq₁).2
  have h2 : ¬ q₂.arrivalTime ≤ e.time :=
    @of_decide_eq_true (¬ q₂.arrivalTime ≤ e.time) (Classical.propDecidable _)
      (List.mem_filter.mp hq₂).2
  linarith

end Invariants

/-! ### Stochastic Path Assignment and Simulator Pushforward -/

section StochasticPushforward

/-- Independent product distribution over path assignments for `n` passengers given individual
path-choice PMFs `choice : Fin n → PMF Path`. -/
noncomputable def jointPathPMF {Path : Type*} :
    (n : ℕ) → (Fin n → PMF Path) → PMF (Fin n → Path)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, choice =>
    (choice 0).bind fun p₀ ↦
      (jointPathPMF n (fun k ↦ choice k.succ)).map fun rest ↦
        Fin.cons p₀ rest

/-- Stochastic transit simulation `Transit simulation(β; D, C)` (Equation (3), Section 3.3.1):
pushes forward the independent product C-logit path-choice distribution `jointPathPMF` through
the deterministic event-based simulator `runSimulation`. -/
noncomputable def stochasticSimPMF {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (choice : Fin demand.length → PMF Path)
    (events : List (TransitEvent Train Platform)) :
    PMF (SimState Station Platform Train Path) :=
  (jointPathPMF demand.length choice).map fun assign ↦
    runSimulation ops (initialSimState (attachPaths demand assign)) events

lemma stochasticSimPMF_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (choice : Fin demand.length → PMF Path)
    (events : List (TransitEvent Train Platform)) :
    stochasticSimPMF ops demand choice events =
      (jointPathPMF demand.length choice).map fun assign ↦
        runSimulation ops (initialSimState (attachPaths demand assign)) events :=
  rfl

end StochasticPushforward

end Papers.arxiv_2401_03121
