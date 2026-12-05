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

public import Papers.arxiv_2405_01915.SimulationEvents

import Mathlib.Tactic.Linarith

/-!
# Event-Queue and Docking-Reservation Invariants for Discrete-Event Simulation

Formalization of event-queue sortedness, docking-reservation sortedness, timestamp monotonicity,
and queue/reservation consistency invariants (`SimState.IsQueueConsistent`) for the discrete-event
simulator from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation method
for dynamic vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Sortedness & timestamp monotonicity**:
  `Papers.arxiv_2405_01915.stepSimState_preserves_sorted_reservations`,
  `Papers.arxiv_2405_01915.runSim_preserves_sorted_reservations`,
  `Papers.arxiv_2405_01915.stepSimState_preserves_sorted_events`,
  `Papers.arxiv_2405_01915.runSim_preserves_sorted_events`,
  `Papers.arxiv_2405_01915.stepSimState_lastTime_mono`.
- **Queue & reservation invariant**: `Papers.arxiv_2405_01915.SimState.IsQueueConsistent`,
  `Papers.arxiv_2405_01915.SimState.IsQueueConsistent.eq_of_mem_queue_same_vehicle`,
  `Papers.arxiv_2405_01915.SimState.IsQueueConsistent.not_mem_reservations_of_arrival`,
  `Papers.arxiv_2405_01915.stepSimState_isQueueConsistent`,
  `Papers.arxiv_2405_01915.runSim_isQueueConsistent`,
  `Papers.arxiv_2405_01915.initSimState_isQueueConsistent`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Appendix A (`\label{sec:apx:serving}`, lines 1788–1880): reservation sortedness and activity
  preservation across arrival and departure steps.
- Appendix E (`\label{sec:apx:eval}`, lines 2019–2042): initialization and step preservation of
  `SimState.IsQueueConsistent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section SortednessAndMonotonicity

variable {F O V : Type*}

/-- Single-step preservation of sortedness across every factory reservation list. -/
theorem stepSimState_preserves_sorted_reservations [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V}
    (hsort : ∀ f, IsSortedReservation (st.reservations f)) :
    ∀ f, IsSortedReservation ((stepSimState inst st).reservations f) := by
  intro f; cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]; exact hsort f
  | cons ev rest => cases hk : ev.kind with
      | departure =>
          rw [stepSimState_cons_departure inst hqe hk, stepDeparture_def]
          have hfilt : IsSortedReservation ((st.reservations ev.factory).filter
              fun r ↦ decide (r.vehicle ≠ ev.vehicle)) := (isSortedReservation_iff _).mpr
            (((isSortedReservation_iff _).mp (hsort ev.factory)).sublist List.filter_sublist)
          cases st.remaining ev.vehicle <;> simp only <;>
            split_ifs <;> first | exact hfilt | exact hsort f
      | arrival =>
          rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def]
          cases st.activeVisit ev.vehicle with
          | none => exact hsort f
          | some vis =>
              simp only; split_ifs
              · exact ((hsort ev.factory).pruneFinishedReservations ev.time).arriveAtFactory
                  (inst.portCount ev.factory) ev.vehicle ev.time (visitServiceTime inst vis)
              · exact hsort f

/-- Multi-step preservation of sortedness across every factory reservation list. -/
theorem runSim_preserves_sorted_reservations [DecidableEq F] [DecidableEq V] (fuel : ℕ)
    (inst : RoutingInstance F O V) {st : SimState F O V}
    (hsort : ∀ f, IsSortedReservation (st.reservations f)) :
    ∀ f, IsSortedReservation ((runSim fuel inst st).reservations f) := by
  induction fuel generalizing st with
  | zero => exact hsort
  | succ _ ih => exact ih (stepSimState_preserves_sorted_reservations inst hsort)

/-- Single-step preservation of event-queue sortedness. -/
theorem stepSimState_preserves_sorted_events [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V}
    (hsort : IsSortedEvents st.queue) : IsSortedEvents (stepSimState inst st).queue := by
  cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]; exact hsort
  | cons ev rest =>
      have hrest : IsSortedEvents rest := (hqe ▸ hsort).of_cons
      cases hk : ev.kind with
      | departure => rw [stepSimState_cons_departure inst hqe hk, stepDeparture_def]
                     cases st.remaining ev.vehicle <;> [exact hrest; exact hrest.insertSimEvent]
      | arrival => rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def]
                   cases st.activeVisit ev.vehicle <;> [exact hrest; exact hrest.insertSimEvent]

/-- Multi-step preservation of event-queue sortedness. -/
theorem runSim_preserves_sorted_events [DecidableEq F] [DecidableEq V] (fuel : ℕ)
    (inst : RoutingInstance F O V) {st : SimState F O V} (hsort : IsSortedEvents st.queue) :
    IsSortedEvents (runSim fuel inst st).queue := by
  induction fuel generalizing st with
  | zero => exact hsort | succ _ ih => exact ih (stepSimState_preserves_sorted_events inst hsort)

/-- Monotonicity of `lastTime` across a chronological step. -/
theorem stepSimState_lastTime_mono [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {st : SimState F O V}
    (hlast : ∀ e ∈ st.queue, st.lastTime ≤ e.time) :
    st.lastTime ≤ (stepSimState inst st).lastTime := by
  cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]
  | cons ev rest =>
      have hev := hlast ev (hqe ▸ List.mem_cons_self)
      cases hk : ev.kind with
      | departure => rw [stepSimState_cons_departure inst hqe hk, stepDeparture_def]
                     cases st.remaining ev.vehicle <;> exact hev
      | arrival => rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def]
                   cases st.activeVisit ev.vehicle <;> exact hev

end SortednessAndMonotonicity

section QueueInvariant

variable {F O V : Type*}

/-- Queue, reservation, chronological, and uniqueness invariant of `SimState`. -/
def SimState.IsQueueConsistent (st : SimState F O V) : Prop :=
  IsSortedEvents st.queue ∧ (∀ f, IsSortedReservation (st.reservations f)) ∧
    (∀ e ∈ st.queue, st.lastTime ≤ e.time) ∧
    (∀ f, IsActiveReservationAt st.lastTime (st.reservations f)) ∧
    (∀ f r, r ∈ st.reservations f → ⟨r.departureTime, .departure, r.vehicle, f⟩ ∈ st.queue) ∧
    (st.queue.map SimEvent.vehicle).Nodup ∧
    (∀ f, ((st.reservations f).map ReservationEntry.vehicle).Nodup)

/-- Definitional unfolding of `SimState.IsQueueConsistent`. -/
theorem SimState.isQueueConsistent_def (st : SimState F O V) :
    st.IsQueueConsistent = (IsSortedEvents st.queue ∧
      (∀ f, IsSortedReservation (st.reservations f)) ∧ (∀ e ∈ st.queue, st.lastTime ≤ e.time) ∧
      (∀ f, IsActiveReservationAt st.lastTime (st.reservations f)) ∧
      (∀ f r, r ∈ st.reservations f → ⟨r.departureTime, .departure, r.vehicle, f⟩ ∈ st.queue) ∧
      (st.queue.map SimEvent.vehicle).Nodup ∧
      (∀ f, ((st.reservations f).map ReservationEntry.vehicle).Nodup)) := rfl

@[simp, grind =] theorem SimState.isQueueConsistent_iff (st : SimState F O V) :
    st.IsQueueConsistent ↔ (IsSortedEvents st.queue ∧
      (∀ f, IsSortedReservation (st.reservations f)) ∧ (∀ e ∈ st.queue, st.lastTime ≤ e.time) ∧
      (∀ f, IsActiveReservationAt st.lastTime (st.reservations f)) ∧
      (∀ f r, r ∈ st.reservations f → ⟨r.departureTime, .departure, r.vehicle, f⟩ ∈ st.queue) ∧
      (st.queue.map SimEvent.vehicle).Nodup ∧
      (∀ f, ((st.reservations f).map ReservationEntry.vehicle).Nodup)) := Iff.rfl

private lemma nodup_map_vehicle_insertSimEvent {ev : SimEvent F V} {q : List (SimEvent F V)}
    (hnod : (q.map SimEvent.vehicle).Nodup) (hmem : ev.vehicle ∉ q.map SimEvent.vehicle) :
    ((insertSimEvent ev q).map SimEvent.vehicle).Nodup :=
  ((perm_insertSimEvent ev q).map SimEvent.vehicle).nodup_iff.mpr (List.nodup_cons.mpr ⟨hmem, hnod⟩)

private lemma nodup_map_vehicle_insertReservation {r : ReservationEntry V}
    {L : List (ReservationEntry V)} (hnod : (L.map ReservationEntry.vehicle).Nodup)
    (hmem : r.vehicle ∉ L.map ReservationEntry.vehicle) :
    ((insertReservation r L).map ReservationEntry.vehicle).Nodup :=
  ((perm_insertReservation r L).map ReservationEntry.vehicle).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hmem, hnod⟩)

/-- Two events in a queue-consistent state's event queue with the same vehicle must coincide. -/
theorem SimState.IsQueueConsistent.eq_of_mem_queue_same_vehicle {st : SimState F O V}
    (hc : st.IsQueueConsistent) {e₁ e₂ : SimEvent F V}
    (h₁ : e₁ ∈ st.queue) (h₂ : e₂ ∈ st.queue) (hv : e₁.vehicle = e₂.vehicle) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have hij : i = j := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hc.2.2.2.2.2.1
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simp [hv]))
  subst hij; rfl

/-- In a queue-consistent state, an arrival event's vehicle is not in any reservation list. -/
theorem SimState.IsQueueConsistent.not_mem_reservations_of_arrival {st : SimState F O V}
    (hc : st.IsQueueConsistent) {ev : SimEvent F V} (hev : ev ∈ st.queue)
    (hk : ev.kind = .arrival) (f : F) :
    ev.vehicle ∉ (st.reservations f).map ReservationEntry.vehicle := by
  intro hmem; rcases List.mem_map.mp hmem with ⟨r, hr, hrveh⟩
  have heq := hc.eq_of_mem_queue_same_vehicle (hc.2.2.2.2.1 f r hr) hev hrveh
  cases (hk ▸ congrArg SimEvent.kind heq : SimEventKind.departure = .arrival)

private lemma SimState.IsQueueConsistent.active_at_head {st : SimState F O V}
    (hc : st.IsQueueConsistent) {ev : SimEvent F V} {rest : List (SimEvent F V)}
    (hq : st.queue = ev :: rest) (f : F) : IsActiveReservationAt ev.time (st.reservations f) := by
  rw [isActiveReservationAt_iff]; intro r hr
  have hdep := hc.2.2.2.2.1 f r hr; rw [hq, List.mem_cons] at hdep
  rcases hdep with rfl | hmem <;> [exact le_rfl; exact (hq ▸ hc.1).rel_of_cons hmem]

private lemma stepDeparture_isQueueConsistent [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {st : SimState F O V}
    (hc : st.IsQueueConsistent) {ev : SimEvent F V} {rest : List (SimEvent F V)}
    (hq : st.queue = ev :: rest) : (stepDeparture inst ev rest st).IsQueueConsistent := by
  have hactHead := fun f ↦ hc.active_at_head hq f; have hsortQ_cons := hq ▸ hc.1
  have hnodQ := hc.2.2.2.2.2.1; rw [hq, List.map_cons, List.nodup_cons] at hnodQ
  let resF := (st.reservations ev.factory).filter fun r ↦ decide (r.vehicle ≠ ev.vehicle)
  have hsub : resF.Sublist (st.reservations ev.factory) := List.filter_sublist
  have hsort_res : ∀ f, IsSortedReservation (if f = ev.factory then resF else st.reservations f) :=
    fun f ↦ by
      split_ifs
      · exact (isSortedReservation_iff _).mpr
          (((isSortedReservation_iff _).mp (hc.2.1 ev.factory)).sublist hsub)
      · exact hc.2.1 f
  have hnod_res : ∀ f, ((if f = ev.factory then resF else st.reservations f).map
      ReservationEntry.vehicle).Nodup := fun f ↦ by
    split_ifs <;> [exact (hc.2.2.2.2.2.2 ev.factory).sublist (hsub.map _); exact hc.2.2.2.2.2.2 f]
  have hact_res : ∀ f, IsActiveReservationAt ev.time
      (if f = ev.factory then resF else st.reservations f) := fun f ↦ by
    split_ifs <;> [exact fun r hr ↦ hactHead ev.factory r (hsub.mem hr); exact hactHead f]
  have hmem_res : ∀ f r, r ∈ (if f = ev.factory then resF else st.reservations f) →
      (⟨r.departureTime, .departure, r.vehicle, f⟩ : SimEvent F V) ∈ rest := fun f r hr ↦ by
    have hr' : r ∈ st.reservations f ∧ (f ≠ ev.factory ∨ r.vehicle ≠ ev.vehicle) := by
      split_ifs at hr with hf
      · subst hf; simp only [resF, List.mem_filter, decide_eq_true_eq] at hr
        exact ⟨hr.1, Or.inr hr.2⟩
      · exact ⟨hr, Or.inl hf⟩
    exact (List.mem_cons.mp (hq ▸ hc.2.2.2.2.1 f r hr'.1)).resolve_left fun heq ↦
      hr'.2.elim (absurd (congrArg SimEvent.factory heq)) (absurd (congrArg SimEvent.vehicle heq))
  rw [stepDeparture_def]; cases st.remaining ev.vehicle with
  | nil => exact ⟨hsortQ_cons.of_cons, hsort_res, fun _ ↦ hsortQ_cons.rel_of_cons,
      hact_res, hmem_res, hnodQ.2, hnod_res⟩
  | cons vis _ =>
      refine ⟨hsortQ_cons.of_cons.insertSimEvent, hsort_res, fun e he ↦ ?_, hact_res,
        fun f r hr ↦ mem_insertSimEvent_iff.mpr (Or.inr (hmem_res f r hr)),
        nodup_map_vehicle_insertSimEvent hnodQ.2 hnodQ.1, hnod_res⟩
      rw [mem_insertSimEvent_iff] at he; rcases he with rfl | he <;>
        [linarith [hwp.travel_nonneg ev.factory vis.factory]; exact hsortQ_cons.rel_of_cons he]

private lemma stepArrival_isQueueConsistent [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {st : SimState F O V}
    (hc : st.IsQueueConsistent) {ev : SimEvent F V} {rest : List (SimEvent F V)}
    (hq : st.queue = ev :: rest) (hk : ev.kind = .arrival) :
    (stepArrival inst ev rest st).IsQueueConsistent ∧
      (∀ v w, w ∈ (stepArrival inst ev rest st).waitingTimes v →
        w ∈ st.waitingTimes v ∨ 0 ≤ w) := by
  have hactHead := fun f ↦ hc.active_at_head hq f; have hsortQ_cons := hq ▸ hc.1
  have hnodQ := hc.2.2.2.2.2.1; rw [hq, List.map_cons, List.nodup_cons] at hnodQ
  have hnot_head : ∀ {e : SimEvent F V}, e ∈ ev :: rest → e.kind = .departure → e ∈ rest :=
    fun hm hkd ↦ (List.mem_cons.mp hm).resolve_left fun heq ↦ by
      cases (hk ▸ hkd.symm.trans (congrArg SimEvent.kind heq) : SimEventKind.departure = .arrival)
  rw [stepArrival_def]; cases hactv : st.activeVisit ev.vehicle with
  | none => exact ⟨⟨hsortQ_cons.of_cons, hc.2.1, fun _ ↦ hsortQ_cons.rel_of_cons, hactHead,
      fun f r hr ↦ hnot_head (hq ▸ hc.2.2.2.2.1 f r hr) rfl, hnodQ.2, hc.2.2.2.2.2.2⟩,
      fun _ _ ↦ Or.inl⟩
  | some vis =>
      dsimp only
      have hspec := prune_then_arriveAtFactory_spec (c := inst.portCount ev.factory)
        (L := st.reservations ev.factory) (t := ev.time) ev.vehicle
        (visitServiceTime_nonneg hwp vis) (hc.2.1 ev.factory)
      have hnotmem_ev := hc.not_mem_reservations_of_arrival (hq ▸ List.mem_cons_self) hk ev.factory
      have hsub_act := pruneFinishedReservations_sublist ev.time (st.reservations ev.factory)
      refine ⟨⟨hsortQ_cons.of_cons.insertSimEvent,
        fun f ↦ by dsimp only; split_ifs <;> [exact hspec.2.2.1; exact hc.2.1 f],
        fun e he ↦ ?_,
        fun f ↦ by dsimp only; split_ifs <;> [exact hspec.2.2.2; exact hactHead f],
        fun f r hr ↦ ?_, nodup_map_vehicle_insertSimEvent hnodQ.2 hnodQ.1, fun f ↦ ?_⟩,
        fun v w hw ↦ ?_⟩
      · rw [mem_insertSimEvent_iff] at he; rcases he with rfl | he
        · linarith [hspec.2.1, visitServiceTime_nonneg hwp vis]
        · exact hsortQ_cons.rel_of_cons he
      · dsimp only at hr; rw [mem_insertSimEvent_iff]; split_ifs at hr with hf
        · subst hf; rw [arriveAtFactory_snd_snd, mem_insertReservation_iff] at hr
          exact hr.elim (fun h ↦ Or.inl (h ▸ rfl)) fun h ↦ Or.inr (hnot_head
            (hq ▸ hc.2.2.2.2.1 ev.factory r (mem_pruneFinishedReservations_iff.mp h).1) rfl)
        · exact Or.inr (hnot_head (hq ▸ hc.2.2.2.2.1 f r hr) rfl)
      · dsimp only; split_ifs
        · rw [arriveAtFactory_snd_snd]
          exact nodup_map_vehicle_insertReservation
            ((hc.2.2.2.2.2.2 ev.factory).sublist (hsub_act.map _))
            (fun hm ↦ hnotmem_ev ((hsub_act.map _).mem hm))
        · exact hc.2.2.2.2.2.2 f
      · split_ifs at hw
        · rw [List.mem_append, List.mem_singleton] at hw
          exact hw.elim Or.inl (fun h ↦ Or.inr (h ▸ hspec.1))
        · exact Or.inl hw

/-- Single-step preservation of `SimState.IsQueueConsistent`, `lastTime` monotonicity, and
nonnegativity of all generated waiting times on well-posed instances. -/
theorem stepSimState_isQueueConsistent [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {st : SimState F O V}
    (hc : st.IsQueueConsistent) :
    (stepSimState inst st).IsQueueConsistent ∧ st.lastTime ≤ (stepSimState inst st).lastTime ∧
      (∀ v w, w ∈ (stepSimState inst st).waitingTimes v → w ∈ st.waitingTimes v ∨ 0 ≤ w) := by
  have hmono := stepSimState_lastTime_mono inst hc.2.2.1
  cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]; exact ⟨hc, le_rfl, fun _ _ hw ↦ Or.inl hw⟩
  | cons ev rest => cases hk : ev.kind with
      | departure =>
          rw [stepSimState_cons_departure inst hqe hk]
          refine ⟨stepDeparture_isQueueConsistent hwp hc hqe,
            by rw [← stepSimState_cons_departure inst hqe hk]; exact hmono, fun v w hw ↦ ?_⟩
          rw [stepDeparture_def] at hw
          cases hrem : st.remaining ev.vehicle <;> simp only [hrem] at hw <;> exact Or.inl hw
      | arrival =>
          rw [stepSimState_cons_arrival inst hqe hk]
          have h := stepArrival_isQueueConsistent hwp hc hqe hk
          exact ⟨h.1, by rw [← stepSimState_cons_arrival inst hqe hk]; exact hmono, h.2⟩

/-- Multi-step preservation of `SimState.IsQueueConsistent`, `lastTime` monotonicity, and
waiting-time nonnegativity along `runSim`. -/
theorem runSim_isQueueConsistent [DecidableEq F] [DecidableEq V] (fuel : ℕ)
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {st : SimState F O V}
    (hc : st.IsQueueConsistent) :
    (runSim fuel inst st).IsQueueConsistent ∧ st.lastTime ≤ (runSim fuel inst st).lastTime ∧
      (∀ v w, w ∈ (runSim fuel inst st).waitingTimes v → w ∈ st.waitingTimes v ∨ 0 ≤ w) := by
  induction fuel generalizing st with
  | zero => exact ⟨hc, le_rfl, fun _ _ hw ↦ Or.inl hw⟩
  | succ _ ih =>
      obtain ⟨hc1, hm1, hw1⟩ := stepSimState_isQueueConsistent hwp hc
      obtain ⟨hcn, hmn, hwn⟩ := ih hc1
      exact ⟨hcn, le_trans hm1 hmn, fun v w hw ↦ (hwn v w hw).elim (hw1 v w) Or.inr⟩

/-- Frame properties preserved for non-target vehicles and accumulators during
`initVehicleStep`. -/
theorem initVehicleStep_frame [DecidableEq F] [DecidableEq V]
    (τ₀ : ℝ) (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ)
    (plans : V → RoutePlan F O) (st : SimState F O V) (v : V) :
    let st' := initVehicleStep τ₀ curr nextArrival plans st v
    st'.completed = st.completed ∧ st'.waitingTimes = st.waitingTimes ∧
      st'.totalWaiting = st.totalWaiting ∧ st'.totalTardiness = st.totalTardiness ∧
      st'.totalDistance = st.totalDistance ∧ st'.lastTime = st.lastTime ∧
      (∀ u ≠ v, st'.remaining u = st.remaining u ∧ st'.activeVisit u = st.activeVisit u ∧
        (∀ f, u ∉ (st.reservations f).map ReservationEntry.vehicle →
          u ∉ (st'.reservations f).map ReservationEntry.vehicle)) ∧
      (∀ e ∈ st.queue, e ∈ st'.queue) ∧ (∀ e ∈ st'.queue, e ∈ st.queue ∨ e.vehicle = v) := by
  intro st'; dsimp only [st']; rw [initVehicleStep_def]
  have hins : ∀ {ev : SimEvent F V}, ev.vehicle = v → (∀ e ∈ st.queue,
      e ∈ insertSimEvent ev st.queue) ∧
      (∀ e ∈ insertSimEvent ev st.queue, e ∈ st.queue ∨ e.vehicle = v) := fun hev ↦
    ⟨fun e he ↦ mem_insertSimEvent_iff.mpr (Or.inr he), fun e he ↦ by
      rw [mem_insertSimEvent_iff] at he; exact he.elim (fun h ↦ Or.inr (h ▸ hev)) Or.inl⟩
  have hid : st.completed = st.completed ∧ st.waitingTimes = st.waitingTimes ∧
      st.totalWaiting = st.totalWaiting ∧ st.totalTardiness = st.totalTardiness ∧
      st.totalDistance = st.totalDistance ∧ st.lastTime = st.lastTime ∧
      (∀ u ≠ v, st.remaining u = st.remaining u ∧ st.activeVisit u = st.activeVisit u ∧
        ∀ f, u ∉ (st.reservations f).map ReservationEntry.vehicle →
          u ∉ (st.reservations f).map ReservationEntry.vehicle) ∧
      (∀ e ∈ st.queue, e ∈ st.queue) ∧ ∀ e ∈ st.queue, e ∈ st.queue ∨ e.vehicle = v :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl, fun _ h ↦ h⟩, fun _ h ↦ h, fun _ ↦ Or.inl⟩
  cases curr v with
  | none =>
      dsimp only; cases plans v
      · exact hid
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
          fun u hne ↦ ⟨by simp [hne], by simp [hne], fun _ h ↦ h⟩, (hins rfl).1, (hins rfl).2⟩
  | some p =>
      dsimp only; by_cases hlt : τ₀ < p.2
      · rw [ite_eq_left hlt]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun u hne ↦ ⟨by simp [hne], rfl, fun f hu hm ↦ ?_⟩,
          (hins rfl).1, (hins rfl).2⟩
        dsimp only at hm; split_ifs at hm
        · rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩; rw [mem_insertReservation_iff] at hr
          exact hr.elim (fun h ↦ hne (h ▸ rfl)) (fun h ↦ hu (List.mem_map_of_mem h))
        · exact hu hm
      · rw [ite_eq_right hlt]; cases plans v
        · exact hid
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun u hne ↦ ⟨by simp [hne], rfl, fun _ h ↦ h⟩,
            (hins rfl).1, (hins rfl).2⟩

private lemma initVehicleStep_isQueueConsistent [DecidableEq F] [DecidableEq V]
    (τ₀ : ℝ) (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ)
    (plans : V → RoutePlan F O) {st : SimState F O V} (hc : st.IsQueueConsistent)
    (hlast : st.lastTime = τ₀) {v : V} (hvq : v ∉ st.queue.map SimEvent.vehicle)
    (hvr : ∀ f, v ∉ (st.reservations f).map ReservationEntry.vehicle)
    (harr : ∀ vis rest, curr v = none → plans v = vis :: rest →
      τ₀ ≤ (nextArrival v).getD vis.arrivalTime) :
    (initVehicleStep τ₀ curr nextArrival plans st v).IsQueueConsistent ∧
      (initVehicleStep τ₀ curr nextArrival plans st v).lastTime = τ₀ := by
  have hpure : ∀ {ev : SimEvent F V}, τ₀ ≤ ev.time → ev.vehicle = v →
      IsSortedEvents (insertSimEvent ev st.queue) ∧
        (∀ e ∈ insertSimEvent ev st.queue, st.lastTime ≤ e.time) ∧
        (∀ f r, r ∈ st.reservations f →
          ⟨r.departureTime, .departure, r.vehicle, f⟩ ∈ insertSimEvent ev st.queue) ∧
        ((insertSimEvent ev st.queue).map SimEvent.vehicle).Nodup := fun hte hve ↦
    ⟨hc.1.insertSimEvent, fun e he ↦ by
      rw [mem_insertSimEvent_iff] at he
      rcases he with rfl | he <;> [exact hlast ▸ hte; exact hc.2.2.1 e he],
      fun f r hr ↦ mem_insertSimEvent_iff.mpr (Or.inr (hc.2.2.2.2.1 f r hr)),
      nodup_map_vehicle_insertSimEvent hc.2.2.2.2.2.1 (hve ▸ hvq)⟩
  rw [initVehicleStep_def]; cases hcv : curr v with
  | none =>
      dsimp only; cases hpv : plans v with
      | nil => exact ⟨hc, hlast⟩
      | cons vis₁ tail =>
          have hp := hpure
            (ev := ⟨(nextArrival v).getD vis₁.arrivalTime, .arrival, v, vis₁.factory⟩)
            (harr vis₁ tail hcv hpv) rfl
          exact ⟨⟨hp.1, hc.2.1, hp.2.1, hc.2.2.2.1, hp.2.2.1, hp.2.2.2, hc.2.2.2.2.2.2⟩, hlast⟩
  | some p =>
      dsimp only; by_cases hlt : τ₀ < p.2
      · rw [ite_eq_left hlt]
        have hp := hpure (ev := ⟨p.2, .departure, v, p.1⟩) hlt.le rfl
        refine ⟨⟨hp.1, fun f ↦ ?_, hp.2.1, fun f ↦ ?_, fun f r hr ↦ ?_,
          hp.2.2.2, fun f ↦ ?_⟩, hlast⟩
        · dsimp only; split_ifs <;> [exact (hc.2.1 f).insertReservation; exact hc.2.1 f]
        · dsimp only; split_ifs
          · rw [hlast, isActiveReservationAt_insertReservation_iff]
            exact ⟨hlt.le, hlast ▸ hc.2.2.2.1 f⟩
          · exact hc.2.2.2.1 f
        · dsimp only at hr; rw [mem_insertSimEvent_iff]; split_ifs at hr with hf
          · subst hf; rw [mem_insertReservation_iff] at hr
            exact hr.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr (hc.2.2.2.2.1 p.1 r h))
          · exact Or.inr (hc.2.2.2.2.1 f r hr)
        · dsimp only; split_ifs
          · exact nodup_map_vehicle_insertReservation (hc.2.2.2.2.2.2 f) (hvr f)
          · exact hc.2.2.2.2.2.2 f
      · rw [ite_eq_right hlt]; cases plans v with
        | nil => exact ⟨hc, hlast⟩
        | cons _ _ =>
            have hp := hpure (ev := ⟨max τ₀ p.2, .departure, v, p.1⟩) (le_max_left τ₀ p.2) rfl
            exact ⟨⟨hp.1, hc.2.1, hp.2.1, hc.2.2.2.1, hp.2.2.1, hp.2.2.2, hc.2.2.2.2.2.2⟩, hlast⟩

/-- Initialization `initSimState` produces a queue-consistent state whenever `vehicles` is
duplicate-free and en-route initial arrivals are at or after `τ₀`. -/
theorem initSimState_isQueueConsistent [DecidableEq F] [DecidableEq V]
    (τ₀ : ℝ) {vehicles : List V} (hnd : vehicles.Nodup) (curr : V → Option (F × ℝ))
    (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O)
    (harr : ∀ v ∈ vehicles, ∀ vis rest, curr v = none → plans v = vis :: rest →
      τ₀ ≤ (nextArrival v).getD vis.arrivalTime) :
    (initSimState τ₀ vehicles curr nextArrival plans).IsQueueConsistent ∧
      (initSimState τ₀ vehicles curr nextArrival plans).lastTime = τ₀ := by
  have hgen : ∀ (vs : List V) (st : SimState F O V), vs.Nodup → st.IsQueueConsistent →
      st.lastTime = τ₀ → (∀ v ∈ vs, v ∉ st.queue.map SimEvent.vehicle ∧
        ∀ f, v ∉ (st.reservations f).map ReservationEntry.vehicle) →
      (∀ v ∈ vs, ∀ vis rest, curr v = none → plans v = vis :: rest →
        τ₀ ≤ (nextArrival v).getD vis.arrivalTime) →
      (vs.foldl (initVehicleStep τ₀ curr nextArrival plans) st).IsQueueConsistent ∧
        (vs.foldl (initVehicleStep τ₀ curr nextArrival plans) st).lastTime = τ₀ := by
    intro vs; induction vs with
    | nil => intro st _ hc hl _ _; exact ⟨hc, hl⟩
    | cons v rest ih =>
        intro st hnd' hc hl hunseen harr'
        obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.mp hnd'
        obtain ⟨hvq, hvr⟩ := hunseen v List.mem_cons_self
        obtain ⟨hc1, hl1⟩ := initVehicleStep_isQueueConsistent τ₀ curr nextArrival plans hc hl
          hvq hvr (harr' v List.mem_cons_self)
        refine ih _ hrest_nd hc1 hl1 (fun u hu ↦ ?_)
          (fun u hu ↦ harr' u (List.mem_cons_of_mem v hu))
        have hne : u ≠ v := fun heq ↦ hv_not (heq ▸ hu)
        obtain ⟨huq, hur⟩ := hunseen u (List.mem_cons_of_mem v hu)
        have hf := initVehicleStep_frame τ₀ curr nextArrival plans st v
        refine ⟨fun hm ↦ ?_, fun f hm ↦ (hf.2.2.2.2.2.2.1 u hne).2.2 f (hur f) hm⟩
        rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
        exact (hf.2.2.2.2.2.2.2.2 e he).elim (fun h ↦ huq (List.mem_map_of_mem h)) hne
  rw [initSimState_def]
  exact hgen vehicles (emptySimState τ₀) hnd
    (by simp [SimState.isQueueConsistent_iff, emptySimState_def, isSortedEvents_iff,
        isSortedReservation_iff, isActiveReservationAt_iff])
    rfl (fun _ _ ↦ by simp [emptySimState_def]) harr

end QueueInvariant

end Papers.arxiv_2405_01915
