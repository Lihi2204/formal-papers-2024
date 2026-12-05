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

public import Papers.arxiv_2405_01915.SimulationInvariants
public import Papers.arxiv_2405_01915.CfaObjective

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Event Simulation Correctness, Zero-Waiting Specialization, and CFA Bridges

Formalization of simulation correctness (`runSim_initSimState_spec`, `runSim_fromInitial_spec`),
zero-waiting specialization under abundant docking ports, the concrete two-vehicle one-port
bottleneck witness, and direct accumulator bridges to the Cost Function Approximation (CFA)
objective (`cfaReward`) from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function
approximation method for dynamic vehicle routing with docking and LIFO constraints*
(`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Simulation correctness & exact service times**:
  `Papers.arxiv_2405_01915.routeAnchor`, `Papers.arxiv_2405_01915.effectiveCurr`,
  `Papers.arxiv_2405_01915.RoutePlan.HasExactServiceTimes`,
  `Papers.arxiv_2405_01915.visitShape`, `Papers.arxiv_2405_01915.pendingDistance`,
  `Papers.arxiv_2405_01915.SimState.IsVehicleConsistent`,
  `Papers.arxiv_2405_01915.SimState.IsCostConsistent`,
  `Papers.arxiv_2405_01915.runSim_initSimState_spec`,
  `Papers.arxiv_2405_01915.runSim_fromInitial_spec`.
- **Zero-waiting & bottleneck witness**:
  `Papers.arxiv_2405_01915.stepSimState_arrival_waitingTime_eq_zero_of_card_le_ports`,
  `Papers.arxiv_2405_01915.runSim_waitingTimes_eq_zero_of_card_le_ports`,
  `Papers.arxiv_2405_01915.runSim_initSimState_totalWaiting_eq_zero_of_card_le_ports`,
  `Papers.arxiv_2405_01915.bottleneckInst`, `Papers.arxiv_2405_01915.bottleneckPlans`,
  `Papers.arxiv_2405_01915.bottleneck_simulation_witness`.
- **CFA objective bridges**: `Papers.arxiv_2405_01915.evalVisitTardiness_eq_visitTardiness`,
  `Papers.arxiv_2405_01915.routeTardiness_eq_routePlanTardiness`,
  `Papers.arxiv_2405_01915.routeDistance_eq_vehicleActionDistance`,
  `Papers.arxiv_2405_01915.runSim_initSimState_cfa_bridge`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.4 & Section 4.1 (`\label{sec:CFA_cost}`, lines 830–856): accumulator bridges
  `evalVisitTardiness_eq_visitTardiness`, `routeTardiness_eq_routePlanTardiness`,
  `routeDistance_eq_vehicleActionDistance`, `runSim_initSimState_cfa_bridge`.
- Appendix E (`\label{sec:apx:eval}`, lines 2019–2042): `runSim_initSimState_spec`,
  `runSim_fromInitial_spec`, zero-waiting specialization, and `bottleneck_simulation_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section RouteFeasibilityAndObjectives

variable {F O V : Type*}

/-- Anchor `(factory, departureTime)` at the end of `θ` starting from optional status `curr`. -/
def routeAnchor (curr : Option (F × ℝ)) (θ : RoutePlan F O) : Option (F × ℝ) :=
  match θ.getLast? with | some vis => some (vis.factory, vis.departureTime) | none => curr
/-- Effective initial status at epoch `τ₀`, clamping parked departure times up to `τ₀`. -/
def effectiveCurr (τ₀ : ℝ) (curr : V → Option (F × ℝ)) (v : V) : Option (F × ℝ) :=
  match curr v with | some (f₀, td₀) => some (f₀, max τ₀ td₀) | none => none
/-- Exact service-time equality and nonnegativity of waiting times along `θ`. -/
def RoutePlan.HasExactServiceTimes (inst : RoutingInstance F O V) (θ : RoutePlan F O)
    (waiting : List ℝ) : Prop :=
  waiting.length = θ.length ∧
    ∀ j (hj : j < θ.length) (hw : j < waiting.length), 0 ≤ waiting[j] ∧
      θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] = θ[j].departureTime
/-- Definitional unfolding of `RoutePlan.HasExactServiceTimes`. -/
theorem RoutePlan.hasExactServiceTimes_def (inst : RoutingInstance F O V) (θ : RoutePlan F O)
    (waiting : List ℝ) :
    RoutePlan.HasExactServiceTimes inst θ waiting = (waiting.length = θ.length ∧
      ∀ j (hj : j < θ.length) (hw : j < waiting.length), 0 ≤ waiting[j] ∧
        θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] = θ[j].departureTime) := rfl
@[simp, grind =] theorem RoutePlan.hasExactServiceTimes_iff (inst : RoutingInstance F O V)
    (θ : RoutePlan F O) (waiting : List ℝ) :
    RoutePlan.HasExactServiceTimes inst θ waiting ↔ (waiting.length = θ.length ∧
      ∀ j (hj : j < θ.length) (hw : j < waiting.length), 0 ≤ waiting[j] ∧
        θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] = θ[j].departureTime) := Iff.rfl
/-- Exact service-time equality implies `RoutePlan.SatisfiesServiceBounds`. -/
theorem RoutePlan.HasExactServiceTimes.toSatisfiesServiceBounds {inst : RoutingInstance F O V}
    {θ : RoutePlan F O} {waiting : List ℝ} (h : RoutePlan.HasExactServiceTimes inst θ waiting) :
    RoutePlan.SatisfiesServiceBounds inst θ waiting := by
  rw [RoutePlan.satisfiesServiceBounds_iff]
  exact ⟨h.1, fun j hj hw ↦ ⟨(h.2 j hj hw).1, (h.2 j hj hw).2.le⟩⟩
private lemma satisfiesTravelTimes_append_singleton {inst : RoutingInstance F O V}
    {curr : Option (F × ℝ)} {θ : RoutePlan F O} {vis : FactoryVisit F O}
    (htt : RoutePlan.SatisfiesTravelTimes inst curr θ)
    (hanchor : match routeAnchor curr θ with
      | some (f₀, td₀) => vis.arrivalTime - td₀ = inst.travel f₀ vis.factory | none => True) :
    RoutePlan.SatisfiesTravelTimes inst curr (θ ++ [vis]) := by
  rw [RoutePlan.satisfiesTravelTimes_iff] at htt ⊢; refine ⟨?_, fun j hj ↦ ?_⟩
  · cases hθ : θ with
    | nil => rw [hθ] at hanchor; rcases curr with _ | ⟨f₀, td₀⟩ <;>
               [trivial; simpa [routeAnchor] using hanchor]
    | cons _ _ => rw [hθ] at htt; rcases curr with _ | ⟨f₀, td₀⟩ <;>
                    [trivial; (rw [List.cons_append]; exact htt.1)]
  · rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j + 1 < θ.length
    · rw [List.getElem_append_left (by omega : j < θ.length), List.getElem_append_left hlt]
      exact htt.2 j hlt
    · have hlen : j + 1 = θ.length := by omega
      have hlast : θ.getLast? = some θ[j] := by
        rw [List.getLast?_eq_getElem?]; simp [show θ.length - 1 = j by omega]
      rw [routeAnchor, hlast] at hanchor
      rw [List.getElem_append_left (by omega : j < θ.length),
        List.getElem_append_right (by omega : θ.length ≤ j + 1)]
      simpa [hlen] using hanchor
private lemma hasExactServiceTimes_append_singleton {inst : RoutingInstance F O V}
    {θ : RoutePlan F O} {ws : List ℝ} {vis : FactoryVisit F O} {w : ℝ}
    (hs : RoutePlan.HasExactServiceTimes inst θ ws) (hw0 : 0 ≤ w)
    (heq : vis.arrivalTime + w + visitServiceTime inst vis = vis.departureTime) :
    RoutePlan.HasExactServiceTimes inst (θ ++ [vis]) (ws ++ [w]) := by
  rw [RoutePlan.hasExactServiceTimes_iff] at hs ⊢
  refine ⟨by simp [hs.1], fun j hj hw ↦ ?_⟩; rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < θ.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (hs.1 ▸ hlt)]
    exact hs.2 j hlt (hs.1 ▸ hlt)
  · have hjeq : j = θ.length := by omega
    subst hjeq
    rw [List.getElem_append_right (le_refl θ.length), List.getElem_append_right (by rw [hs.1])]
    simpa [hs.1] using ⟨hw0, heq⟩
/-- Projection of a factory visit ignoring computed arrival and departure timestamps. -/
def visitShape (vis : FactoryVisit F O) : F × List O × List O :=
  (vis.factory, vis.deliveries, vis.pickups)
/-- Pending travel distance from `anchor` through `active` and `rem`. -/
noncomputable def pendingDistance (inst : RoutingInstance F O V)
    (anchor : Option (F × ℝ)) (active : Option (FactoryVisit F O))
    (rem : List (FactoryVisit F O)) : ℝ :=
  match active with
  | some vis => routeDistance inst (some (vis.factory, vis.departureTime)) rem
  | none => routeDistance inst anchor rem
/-- Per-vehicle consistency invariant linking completed visits, active visit, remaining visits,
and pending queue events. -/
def SimState.IsVehicleConsistent (inst : RoutingInstance F O V) (curr : V → Option (F × ℝ))
    (st : SimState F O V) (v : V) : Prop :=
  RoutePlan.SatisfiesTravelTimes inst (curr v) (st.completed v) ∧
    RoutePlan.HasExactServiceTimes inst (st.completed v) (st.waitingTimes v) ∧
    ((∃ vis ta, st.activeVisit v = some vis ∧ ⟨ta, .arrival, v, vis.factory⟩ ∈ st.queue ∧
        match routeAnchor (curr v) (st.completed v) with
        | some (f₀, td₀) => ta - td₀ = inst.travel f₀ vis.factory | none => True) ∨
      (st.activeVisit v = none ∧ ∃ f td, routeAnchor (curr v) (st.completed v) = some (f, td) ∧
          ⟨td, .departure, v, f⟩ ∈ st.queue) ∨
      (st.activeVisit v = none ∧ st.remaining v = [] ∧ ∀ e ∈ st.queue, e.vehicle ≠ v))
private lemma vehicleConsistent_of_other {inst : RoutingInstance F O V}
    {curr : V → Option (F × ℝ)} {st st' : SimState F O V} {v : V}
    (hvc : st.IsVehicleConsistent inst curr v)
    (hc : st'.completed v = st.completed v) (hw : st'.waitingTimes v = st.waitingTimes v)
    (hr : st'.remaining v = st.remaining v) (ha : st'.activeVisit v = st.activeVisit v)
    (hq1 : ∀ e ∈ st.queue, e.vehicle = v → e ∈ st'.queue)
    (hq2 : ∀ e ∈ st'.queue, e.vehicle = v → e ∈ st.queue) :
    st'.IsVehicleConsistent inst curr v := by
  obtain ⟨htt, hse, hst⟩ := hvc; refine ⟨hc ▸ htt, hc ▸ hw ▸ hse, ?_⟩
  rcases hst with ⟨vis, ta, hva, hqe, hmatch⟩ | ⟨hva, f, td, hanc, hqe⟩ | ⟨hva, hvr, hno⟩
  · exact Or.inl ⟨vis, ta, ha ▸ hva, hq1 _ hqe rfl, hc ▸ hmatch⟩
  · exact Or.inr (Or.inl ⟨ha ▸ hva, f, td, hc ▸ hanc, hq1 _ hqe rfl⟩)
  · exact Or.inr (Or.inr ⟨ha ▸ hva, hr ▸ hvr, fun e he hve ↦ hno e (hq2 e he hve) hve⟩)
private lemma stepDeparture_preserves_vehicleConsistent [DecidableEq F] [DecidableEq V]
    (inst : RoutingInstance F O V) {curr : V → Option (F × ℝ)} {st : SimState F O V}
    (hc : st.IsQueueConsistent) (hvc : ∀ v, st.IsVehicleConsistent inst curr v)
    {ev : SimEvent F V} {rest : List (SimEvent F V)}
    (hq : st.queue = ev :: rest) (hk : ev.kind = .departure) :
    ∀ v, (stepDeparture inst ev rest st).IsVehicleConsistent inst curr v := by
  intro v; have hnodQ := hc.2.2.2.2.2.1; rw [hq, List.map_cons, List.nodup_cons] at hnodQ
  have hmem_rest : ∀ e ∈ rest, e.vehicle ≠ ev.vehicle :=
    fun e he hve ↦ hnodQ.1 (hve ▸ List.mem_map_of_mem he)
  have hev_mem : ev ∈ st.queue := hq ▸ List.mem_cons_self
  by_cases hv : v = ev.vehicle
  · subst hv; obtain ⟨htt, hse, hst⟩ := hvc ev.vehicle
    rcases hst with ⟨_, _, _, hqev, _⟩ | ⟨hact_none, f, td, hanc, hqev⟩ | ⟨_, _, hno⟩
    · cases (hk ▸ congrArg SimEvent.kind
        (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl) : SimEventKind.arrival = .departure)
    · have heq := hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl
      have htd : td = ev.time := congrArg SimEvent.time heq
      have hf : f = ev.factory := congrArg SimEvent.factory heq
      subst htd hf; rw [stepDeparture_def]; cases hrem : st.remaining ev.vehicle with
      | nil => dsimp only; exact ⟨htt, hse, Or.inr (Or.inr ⟨hact_none, hrem, hmem_rest⟩)⟩
      | cons vis tail =>
          dsimp only; exact ⟨htt, hse, Or.inl ⟨vis, ev.time + inst.travel ev.factory vis.factory,
            by simp, mem_insertSimEvent_iff.mpr (Or.inl rfl), by rw [hanc]; ring⟩⟩
    · exact absurd rfl (hno ev hev_mem)
  · rw [stepDeparture_def]; cases hrem : st.remaining ev.vehicle with
    | nil =>
        dsimp only; refine vehicleConsistent_of_other (hvc v) rfl rfl rfl rfl (fun e he hve ↦ ?_)
          (fun e he _ ↦ hq ▸ List.mem_cons_of_mem ev he)
        rw [hq, List.mem_cons] at he; exact he.resolve_left (fun h ↦ hv (h ▸ hve.symm))
    | cons _ _ =>
        dsimp only
        refine vehicleConsistent_of_other (hvc v) rfl rfl (by simp [hv]) (by simp [hv])
          (fun e he hve ↦ ?_) (fun e he hve ↦ ?_)
        · rw [hq, List.mem_cons] at he
          exact mem_insertSimEvent_iff.mpr (Or.inr (he.resolve_left (fun h ↦ hv (h ▸ hve.symm))))
        · rw [mem_insertSimEvent_iff] at he
          rcases he with rfl | he <;>
            [exact absurd hve.symm hv; exact hq ▸ List.mem_cons_of_mem ev he]
private lemma stepArrival_preserves_vehicleConsistent [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {curr : V → Option (F × ℝ)}
    {st : SimState F O V} (hc : st.IsQueueConsistent)
    (hvc : ∀ v, st.IsVehicleConsistent inst curr v) {ev : SimEvent F V}
    {rest : List (SimEvent F V)} (hq : st.queue = ev :: rest) (hk : ev.kind = .arrival) :
    ∀ v, (stepArrival inst ev rest st).IsVehicleConsistent inst curr v := by
  intro v; have hev_mem : ev ∈ st.queue := hq ▸ List.mem_cons_self
  by_cases hv : v = ev.vehicle
  · subst hv; obtain ⟨htt, hse, hst⟩ := hvc ev.vehicle
    rcases hst with ⟨vis, ta, hactv, hqev, hmatch⟩ | ⟨_, _, _, _, hqev⟩ | ⟨_, _, hno⟩
    · have heq := hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl
      have hta : ta = ev.time := congrArg SimEvent.time heq
      have hf : vis.factory = ev.factory := congrArg SimEvent.factory heq
      subst hta; rw [stepArrival_def, hactv]; dsimp only
      set active := pruneFinishedReservations ev.time (st.reservations ev.factory)
      set res := arriveAtFactory (inst.portCount ev.factory) active
        ev.vehicle ev.time (visitServiceTime inst vis)
      let recVis : FactoryVisit F O := ⟨ev.factory, ev.time, res.2.1, vis.deliveries, vis.pickups⟩
      have hspec := prune_then_arriveAtFactory_spec (c := inst.portCount ev.factory)
        (L := st.reservations ev.factory) (t := ev.time) ev.vehicle
        (visitServiceTime_nonneg hwp vis) (hc.2.1 ev.factory)
      have heq_td : recVis.arrivalTime + res.1 + visitServiceTime inst recVis =
          recVis.departureTime := by
        simp only [recVis, visitServiceTime_mk]
        have := dockingDepartureTime_eq_add_waitingTime (inst.portCount ev.factory) active
          ev.time (visitServiceTime inst vis)
        rw [← arriveAtFactory_fst (inst.portCount ev.factory) active ev.vehicle ev.time
            (visitServiceTime inst vis),
          ← arriveAtFactory_snd_fst (inst.portCount ev.factory) active ev.vehicle ev.time
            (visitServiceTime inst vis)] at this
        simpa [visitServiceTime_def, res] using this.symm
      rw [hf] at hmatch
      refine ⟨by dsimp only; rw [ite_eq_left rfl]
                 exact satisfiesTravelTimes_append_singleton htt hmatch,
        by dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
           exact hasExactServiceTimes_append_singleton hse hspec.1 heq_td,
        Or.inr (Or.inl ⟨by simp, ⟨ev.factory, res.2.1,
          by dsimp only; rw [ite_eq_left rfl]; simp [routeAnchor],
          by simp [mem_insertSimEvent_iff]⟩⟩)⟩
    · cases (hk ▸ congrArg SimEvent.kind
        (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl) : SimEventKind.departure = .arrival)
    · exact absurd rfl (hno ev hev_mem)
  · rw [stepArrival_def]; cases hactv : st.activeVisit ev.vehicle with
    | none =>
        dsimp only; refine vehicleConsistent_of_other (hvc v) rfl rfl rfl rfl (fun e he hve ↦ ?_)
          (fun e he _ ↦ hq ▸ List.mem_cons_of_mem ev he)
        rw [hq, List.mem_cons] at he; exact he.resolve_left (fun h ↦ hv (h ▸ hve.symm))
    | some _ =>
        dsimp only
        refine vehicleConsistent_of_other (hvc v) (by simp [hv]) (by simp [hv]) rfl (by simp [hv])
          (fun e he hve ↦ ?_) (fun e he hve ↦ ?_)
        · rw [hq, List.mem_cons] at he
          exact mem_insertSimEvent_iff.mpr (Or.inr (he.resolve_left (fun h ↦ hv (h ▸ hve.symm))))
        · rw [mem_insertSimEvent_iff] at he
          rcases he with rfl | he <;>
            [exact absurd hve.symm hv; exact hq ▸ List.mem_cons_of_mem ev he]
private lemma stepSimState_preserves_vehicleConsistent [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {curr : V → Option (F × ℝ)}
    {st : SimState F O V} (hc : st.IsQueueConsistent)
    (hvc : ∀ v, st.IsVehicleConsistent inst curr v) :
    ∀ v, (stepSimState inst st).IsVehicleConsistent inst curr v := by
  cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]; exact hvc
  | cons ev rest => cases hk : ev.kind with
      | departure => rw [stepSimState_cons_departure inst hqe hk]
                     exact stepDeparture_preserves_vehicleConsistent inst hc hvc hqe hk
      | arrival => rw [stepSimState_cons_arrival inst hqe hk]
                   exact stepArrival_preserves_vehicleConsistent hwp hc hvc hqe hk
private lemma sum_update_real [Fintype V] [DecidableEq V] (g : V → ℝ) (v : V) (c : ℝ) :
    ∑ u : V, (if u = v then c else g u) = (∑ u : V, g u) - g v + c := by
  have h1 : ∑ u : V, (if u = v then c else g u) = c + ∑ u ∈ Finset.univ.erase v, g u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ite_eq_left rfl]
    exact congrArg (c + ·)
      (Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.ne_of_mem_erase hu))
  have h2 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)).symm
  linarith
/-- Cost, shape, and distance conservation invariant along simulation steps. -/
def SimState.IsCostConsistent [Fintype V] (inst : RoutingInstance F O V)
    (curr : V → Option (F × ℝ)) (plans : V → RoutePlan F O) (st : SimState F O V) : Prop :=
  st.totalWaiting = ∑ v : V, (st.waitingTimes v).sum ∧
    st.totalTardiness = ∑ v : V, routeTardiness inst (st.completed v) ∧
    st.totalDistance + ∑ v : V, pendingDistance inst (routeAnchor (curr v) (st.completed v))
        (st.activeVisit v) (st.remaining v) = ∑ v : V, routeDistance inst (curr v) (plans v) ∧
    ∀ v, (st.completed v).map visitShape ++ (st.activeVisit v).toList.map visitShape ++
      (st.remaining v).map visitShape = (plans v).map visitShape
private lemma stepSimState_preserves_costConsistent [Fintype V] [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} {curr : V → Option (F × ℝ)} {plans : V → RoutePlan F O}
    {st : SimState F O V} (hc : st.IsQueueConsistent)
    (hvc : ∀ v, st.IsVehicleConsistent inst curr v) (hcc : st.IsCostConsistent inst curr plans) :
    (stepSimState inst st).IsCostConsistent inst curr plans := by
  cases hqe : st.queue with
  | nil => rw [stepSimState_of_queue_nil inst hqe]; exact hcc
  | cons ev rest =>
      have hev_mem : ev ∈ st.queue := hqe ▸ List.mem_cons_self
      cases hk : ev.kind with
      | departure =>
          rw [stepSimState_cons_departure inst hqe hk, stepDeparture_def]
          obtain ⟨_, _, hst⟩ := hvc ev.vehicle
          rcases hst with ⟨_, _, _, hqev, _⟩ | ⟨hact_none, f, td, hanc, hqev⟩ | ⟨_, _, hno⟩
          · cases (hk ▸ congrArg SimEvent.kind
              (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl) :
              SimEventKind.arrival = .departure)
          · have hf : f = ev.factory := congrArg SimEvent.factory
              (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl)
            subst hf; cases hrem : st.remaining ev.vehicle with
            | nil => exact hcc
            | cons vis tail =>
                refine ⟨hcc.1, hcc.2.1, ?_, fun v ↦ ?_⟩
                · dsimp only
                  have hsum := sum_update_real
                    (fun u ↦ pendingDistance inst (routeAnchor (curr u) (st.completed u))
                      (st.activeVisit u) (st.remaining u))
                    ev.vehicle (routeDistance inst (some (vis.factory, vis.departureTime)) tail)
                  have hcongr : ∑ u : V, pendingDistance inst (routeAnchor (curr u)
                      (st.completed u)) (if u = ev.vehicle then some vis else st.activeVisit u)
                      (if u = ev.vehicle then tail else st.remaining u) =
                      ∑ u : V, (if u = ev.vehicle then
                        routeDistance inst (some (vis.factory, vis.departureTime)) tail
                      else pendingDistance inst (routeAnchor (curr u) (st.completed u))
                        (st.activeVisit u) (st.remaining u)) :=
                    Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> [simp [pendingDistance]; rfl]
                  have hold : pendingDistance inst (routeAnchor (curr ev.vehicle)
                      (st.completed ev.vehicle)) (st.activeVisit ev.vehicle)
                      (st.remaining ev.vehicle) = inst.dist ev.factory vis.factory +
                        routeDistance inst (some (vis.factory, vis.departureTime)) tail := by
                    dsimp only [pendingDistance]
                    rw [hact_none, hanc, hrem, routeDistance_some_cons]
                  rw [hcongr, hsum]; linarith [hcc.2.2.1]
                · dsimp only; split_ifs with hv
                  · subst hv; simpa [hact_none, hrem, List.append_assoc] using hcc.2.2.2 ev.vehicle
                  · exact hcc.2.2.2 v
          · exact absurd rfl (hno ev hev_mem)
      | arrival =>
          rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def]
          obtain ⟨_, _, hst⟩ := hvc ev.vehicle
          rcases hst with ⟨vis, ta, hactv, hqev, _⟩ | ⟨_, _, _, _, hqev⟩ | ⟨_, _, hno⟩
          · have hf : vis.factory = ev.factory := congrArg SimEvent.factory
              (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl)
            rw [hactv]; dsimp only
            set res := arriveAtFactory (inst.portCount ev.factory)
              (pruneFinishedReservations ev.time (st.reservations ev.factory))
              ev.vehicle ev.time (visitServiceTime inst vis)
            let recVis : FactoryVisit F O :=
              ⟨ev.factory, ev.time, res.2.1, vis.deliveries, vis.pickups⟩
            refine ⟨?_, ?_, ?_, fun v ↦ ?_⟩
            · have hcongr : ∑ u : V, (if u = ev.vehicle then st.waitingTimes u ++ [res.1]
                  else st.waitingTimes u).sum = ∑ u : V, (if u = ev.vehicle then
                    (st.waitingTimes ev.vehicle).sum + res.1 else (st.waitingTimes u).sum) :=
                Finset.sum_congr rfl fun u _ ↦ by split_ifs with hu <;> simp [hu]
              rw [hcongr, sum_update_real]; linarith [hcc.1]
            · have hcongr : ∑ u : V, routeTardiness inst (if u = ev.vehicle then
                  st.completed u ++ [recVis] else st.completed u) = ∑ u : V, (if u = ev.vehicle
                  then routeTardiness inst (st.completed ev.vehicle) +
                    evalVisitTardiness inst ev.time vis.deliveries
                  else routeTardiness inst (st.completed u)) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                split_ifs with hu <;> [subst hu; rfl]
                simp [recVis]
              rw [hcongr, sum_update_real]; linarith [hcc.2.1]
            · have hcongr : ∑ u : V, pendingDistance inst (routeAnchor (curr u)
                  (if u = ev.vehicle then st.completed u ++ [recVis] else st.completed u))
                  (if u = ev.vehicle then none else st.activeVisit u) (st.remaining u) =
                  ∑ u : V, pendingDistance inst (routeAnchor (curr u) (st.completed u))
                    (st.activeVisit u) (st.remaining u) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hu
                · subst hu; dsimp only [pendingDistance]
                  rw [hactv, routeAnchor, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  dsimp only [recVis]; rw [hf]
                  exact routeDistance_some_irrel inst ev.factory res.2.1 vis.departureTime _
                · rfl
              rw [hcongr]; exact hcc.2.2.1
            · dsimp only; split_ifs with hv
              · subst hv; have hsh := hcc.2.2.2 ev.vehicle
                have hshape : visitShape recVis = visitShape vis := by simp [visitShape, recVis, hf]
                simp only [hactv, Option.toList_some, List.map_cons, List.map_nil] at hsh
                rw [List.map_append, List.map_singleton, hshape, Option.toList_none, List.map_nil,
                  List.append_nil, List.append_assoc]
                simpa using hsh
              · exact hcc.2.2.2 v
          · cases (hk ▸ congrArg SimEvent.kind
              (hc.eq_of_mem_queue_same_vehicle hqev hev_mem rfl) :
              SimEventKind.departure = .arrival)
          · exact absurd rfl (hno ev hev_mem)
private lemma runSim_preserves_all [Fintype V] [DecidableEq F] [DecidableEq V] (fuel : ℕ)
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {curr : V → Option (F × ℝ)}
    {plans : V → RoutePlan F O} {st : SimState F O V} (hc : st.IsQueueConsistent)
    (hvc : ∀ v, st.IsVehicleConsistent inst curr v) (hcc : st.IsCostConsistent inst curr plans) :
    (runSim fuel inst st).IsQueueConsistent ∧
      (∀ v, (runSim fuel inst st).IsVehicleConsistent inst curr v) ∧
      (runSim fuel inst st).IsCostConsistent inst curr plans := by
  induction fuel generalizing st with
  | zero => exact ⟨hc, hvc, hcc⟩
  | succ _ ih =>
      rw [runSim_succ]
      exact ih (stepSimState_isQueueConsistent hwp hc).1
        (stepSimState_preserves_vehicleConsistent hwp hc hvc)
        (stepSimState_preserves_costConsistent hc hvc hcc)
private lemma initVehicleStep_target_spec [DecidableEq F] [DecidableEq V]
    (τ₀ : ℝ) (inst : RoutingInstance F O V) (curr : V → Option (F × ℝ))
    (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O) {st : SimState F O V} {v : V}
    (hvq : v ∉ st.queue.map SimEvent.vehicle) (hvrem : st.remaining v = [])
    (hvact : st.activeVisit v = none) (hcomp : st.completed v = [])
    (hwait : st.waitingTimes v = []) :
    let st' := initVehicleStep τ₀ curr nextArrival plans st v
    st'.IsVehicleConsistent inst (effectiveCurr τ₀ curr) v ∧
      (st'.completed v).map visitShape ++ (st'.activeVisit v).toList.map visitShape ++
        (st'.remaining v).map visitShape = (plans v).map visitShape ∧
      pendingDistance inst (routeAnchor (effectiveCurr τ₀ curr v) (st'.completed v))
        (st'.activeVisit v) (st'.remaining v) =
        routeDistance inst (effectiveCurr τ₀ curr v) (plans v) := by
  have hnil : st.IsVehicleConsistent inst (effectiveCurr τ₀ curr) v ∧
      (st.completed v).map visitShape ++ (st.activeVisit v).toList.map visitShape ++
        (st.remaining v).map visitShape = ([] : RoutePlan F O).map visitShape ∧
      pendingDistance inst (routeAnchor (effectiveCurr τ₀ curr v) (st.completed v))
        (st.activeVisit v) (st.remaining v) =
        routeDistance inst (effectiveCurr τ₀ curr v) [] :=
    ⟨⟨by simp [hcomp], by simp [hcomp, hwait], Or.inr (Or.inr ⟨hvact, hvrem,
      fun e he hve ↦ hvq (hve ▸ List.mem_map_of_mem he)⟩)⟩,
      by simp [hcomp, hvact, hvrem], by simp [pendingDistance, hvact, hvrem]⟩
  dsimp only; rw [initVehicleStep_def]; cases hcv : curr v with
  | none =>
      dsimp only; cases plans v with
      | nil => exact hnil
      | cons vis₁ _ => exact ⟨⟨by simp [hcomp], by simp [hcomp, hwait], Or.inl ⟨vis₁, _, by simp,
          mem_insertSimEvent_iff.mpr (Or.inl rfl),
          by simp [effectiveCurr, routeAnchor, hcv, hcomp]⟩⟩,
          by simp [hcomp], by simp [pendingDistance, effectiveCurr, hcv]⟩
  | some p =>
      dsimp only; by_cases hlt : τ₀ < p.2
      · rw [ite_eq_left hlt]
        exact ⟨⟨by simp [hcomp], by simp [hcomp, hwait], Or.inr (Or.inl ⟨hvact, p.1, p.2,
          by simp [effectiveCurr, routeAnchor, hcv, hcomp, max_eq_right hlt.le],
          mem_insertSimEvent_iff.mpr (Or.inl rfl)⟩)⟩, by simp [hcomp, hvact],
          by simp [pendingDistance, effectiveCurr, routeAnchor, hcv, hcomp, hvact,
            max_eq_right hlt.le]⟩
      · rw [ite_eq_right hlt]; cases plans v with
        | nil => exact hnil
        | cons _ _ => exact ⟨⟨by simp [hcomp], by simp [hcomp, hwait],
            Or.inr (Or.inl ⟨hvact, p.1, max τ₀ p.2,
              by simp [effectiveCurr, routeAnchor, hcv, hcomp],
              mem_insertSimEvent_iff.mpr (Or.inl rfl)⟩)⟩, by simp [hcomp, hvact],
            by simp [pendingDistance, effectiveCurr, routeAnchor, hcv, hcomp, hvact]⟩
private lemma initSimState_vehicle_and_cost [Fintype V] [DecidableEq F] [DecidableEq V]
    (τ₀ : ℝ) (inst : RoutingInstance F O V) {vehicles : List V} (hnd : vehicles.Nodup)
    (hcov : ∀ v, v ∈ vehicles) (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ)
    (plans : V → RoutePlan F O) :
    (∀ v, (initSimState τ₀ vehicles curr nextArrival plans).IsVehicleConsistent inst
        (effectiveCurr τ₀ curr) v) ∧
      (initSimState τ₀ vehicles curr nextArrival plans).IsCostConsistent inst
        (effectiveCurr τ₀ curr) plans ∧
      (∀ v, (initSimState τ₀ vehicles curr nextArrival plans).waitingTimes v = []) ∧
      (initSimState τ₀ vehicles curr nextArrival plans).totalWaiting = 0 := by
  have hfold : ∀ (vs : List V) (st : SimState F O V), vs.Nodup →
      (∀ u ∈ vs, u ∉ st.queue.map SimEvent.vehicle ∧
        st.remaining u = [] ∧ st.activeVisit u = none) →
      (∀ u, u ∉ vs → st.IsVehicleConsistent inst (effectiveCurr τ₀ curr) u ∧
        (st.completed u).map visitShape ++ (st.activeVisit u).toList.map visitShape ++
          (st.remaining u).map visitShape = (plans u).map visitShape ∧
        pendingDistance inst (routeAnchor (effectiveCurr τ₀ curr u) (st.completed u))
          (st.activeVisit u) (st.remaining u) =
          routeDistance inst (effectiveCurr τ₀ curr u) (plans u)) →
      (∀ u, st.completed u = [] ∧ st.waitingTimes u = []) →
      st.totalWaiting = 0 ∧ st.totalTardiness = 0 ∧ st.totalDistance = 0 →
      let fin := vs.foldl (initVehicleStep τ₀ curr nextArrival plans) st
      (∀ u, fin.IsVehicleConsistent inst (effectiveCurr τ₀ curr) u) ∧
        (∀ u, (fin.completed u).map visitShape ++ (fin.activeVisit u).toList.map visitShape ++
          (fin.remaining u).map visitShape = (plans u).map visitShape) ∧
        (∀ u, pendingDistance inst (routeAnchor (effectiveCurr τ₀ curr u) (fin.completed u))
          (fin.activeVisit u) (fin.remaining u) =
          routeDistance inst (effectiveCurr τ₀ curr u) (plans u)) ∧
        (∀ u, fin.completed u = [] ∧ fin.waitingTimes u = []) ∧
        fin.totalWaiting = 0 ∧ fin.totalTardiness = 0 ∧ fin.totalDistance = 0 := by
    intro vs; induction vs with
    | nil => intro st _ _ hdone hcw hzero; exact ⟨fun u ↦ (hdone u (by simp)).1,
        fun u ↦ (hdone u (by simp)).2.1, fun u ↦ (hdone u (by simp)).2.2, hcw, hzero⟩
    | cons v rest ih =>
        intro st hnd' hunseen hdone hcw hzero
        obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.mp hnd'
        obtain ⟨hvq, hvrem, hvact⟩ := hunseen v List.mem_cons_self
        have hf := initVehicleStep_frame τ₀ curr nextArrival plans st v
        have hv_vc := initVehicleStep_target_spec τ₀ inst curr nextArrival plans
          hvq hvrem hvact (hcw v).1 (hcw v).2
        refine ih _ hrest_nd (fun u hu ↦ ?_) (fun u hu ↦ ?_)
          (fun u ↦ ⟨congrFun hf.1 u ▸ (hcw u).1, congrFun hf.2.1 u ▸ (hcw u).2⟩)
          ⟨hf.2.2.1.trans hzero.1, hf.2.2.2.1.trans hzero.2.1, hf.2.2.2.2.1.trans hzero.2.2⟩
        · have hne : u ≠ v := fun heq ↦ hv_not (heq ▸ hu)
          obtain ⟨huq, hurem, huact⟩ := hunseen u (List.mem_cons_of_mem v hu)
          have hfu := hf.2.2.2.2.2.2.1 u hne
          refine ⟨fun hm ↦ ?_, hfu.1.trans hurem, hfu.2.1.trans huact⟩
          rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
          exact (hf.2.2.2.2.2.2.2.2 e he).elim (fun h ↦ huq (List.mem_map_of_mem h)) hne
        · by_cases huv : u = v
          · subst huv; exact hv_vc
          · obtain ⟨huc, hush, hupend⟩ := hdone u (fun hm ↦ (List.mem_cons.mp hm).elim huv hu)
            have hfu := hf.2.2.2.2.2.2.1 u huv
            exact ⟨vehicleConsistent_of_other huc (congrFun hf.1 u) (congrFun hf.2.1 u)
                hfu.1 hfu.2.1 (fun e he _ ↦ hf.2.2.2.2.2.2.2.1 e he) (fun e he hve ↦
                  (hf.2.2.2.2.2.2.2.2 e he).elim id (fun h ↦ absurd (hve.symm.trans h) huv)),
              by rw [congrFun hf.1 u, hfu.2.1, hfu.1]; exact hush,
              by rw [congrFun hf.1 u, hfu.2.1, hfu.1]; exact hupend⟩
  obtain ⟨hvc, hsh, hpend, hcw, hw0, ht0, hd0⟩ := hfold vehicles (emptySimState τ₀) hnd
    (fun u _ ↦ by simp [emptySimState_def]) (fun u hu ↦ absurd (hcov u) hu)
    (fun u ↦ by simp [emptySimState_def]) (by simp [emptySimState_def])
  rw [← initSimState_def] at hvc hsh hpend hcw hw0 ht0 hd0
  exact ⟨hvc, ⟨hw0 ▸ by simp [fun u ↦ (hcw u).2], ht0 ▸ by simp [fun u ↦ (hcw u).1],
    hd0 ▸ by rw [zero_add]; exact Finset.sum_congr rfl fun v _ ↦ hpend v, hsh⟩,
    fun v ↦ (hcw v).2, hw0⟩
/-- **Main simulation correctness theorem**: starting from `initSimState` on a well-posed instance
with duplicate-free `vehicles` covering `V`, `runSim` drains the event queue and reservations,
satisfies `RoutePlan.SatisfiesRoutingConstraints` with exact departure times, preserves visit
shapes, and matches the waiting, tardiness, and travel-distance objective accumulators. -/
theorem runSim_initSimState_spec [Fintype V] [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) (τ₀ : ℝ) {vehicles : List V}
    (hnd : vehicles.Nodup) (hcov : ∀ v, v ∈ vehicles) (curr : V → Option (F × ℝ))
    (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O)
    (hcurr : ∀ v f₀ td₀, curr v = some (f₀, td₀) → τ₀ ≤ td₀)
    (harr : ∀ v vis rest, curr v = none → plans v = vis :: rest →
      τ₀ ≤ (nextArrival v).getD vis.arrivalTime) :
    let init := initSimState τ₀ vehicles curr nextArrival plans
    let final := runSim (simWork init) inst init
    final.queue = [] ∧ (∀ f, final.reservations f = []) ∧
      (∀ v, RoutePlan.SatisfiesRoutingConstraints inst (curr v)
        (final.completed v) (final.waitingTimes v)) ∧
      (∀ v, RoutePlan.HasExactServiceTimes inst (final.completed v) (final.waitingTimes v)) ∧
      (∀ v, (final.completed v).map visitShape = (plans v).map visitShape) ∧
      final.totalWaiting = ∑ v : V, (final.waitingTimes v).sum ∧
      final.totalTardiness = ∑ v : V, routeTardiness inst (final.completed v) ∧
      final.totalDistance = ∑ v : V, routeDistance inst (curr v) (plans v) := by
  intro init final
  have heff : effectiveCurr τ₀ curr = curr := funext fun v ↦ by
    rw [effectiveCurr]; rcases hcv : curr v with _ | ⟨f₀, td₀⟩ <;>
      [rfl; simp [max_eq_right (hcurr v f₀ td₀ hcv)]]
  obtain ⟨hc0, _⟩ := initSimState_isQueueConsistent τ₀ hnd curr nextArrival plans (fun v _ ↦ harr v)
  obtain ⟨hvc0, hcc0, _, _⟩ := initSimState_vehicle_and_cost τ₀ inst hnd hcov curr nextArrival plans
  rw [heff] at hvc0 hcc0
  obtain ⟨hcf, hvcf, hccf⟩ := runSim_preserves_all (simWork init) hwp hc0 hvc0 hcc0
  have hqnil : final.queue = [] := runSim_terminates inst init
  have hres_nil : ∀ f, final.reservations f = [] := fun f ↦ by
    by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨r, hr⟩
    have hmem := hcf.2.2.2.2.1 f r hr; rw [hqnil] at hmem; cases hmem
  have hdone : ∀ v, final.activeVisit v = none ∧ final.remaining v = [] := fun v ↦ by
    obtain ⟨_, _, hst⟩ := hvcf v
    rcases hst with ⟨_, _, _, hmem, _⟩ | ⟨_, _, _, _, hmem⟩ | ⟨ha, hr, _⟩ <;>
      first | (rw [hqnil] at hmem; cases hmem) | exact ⟨ha, hr⟩
  have hsum0 : ∑ v : V, pendingDistance inst (routeAnchor (curr v) (final.completed v))
      (final.activeVisit v) (final.remaining v) = 0 := Finset.sum_eq_zero fun v _ ↦ by
    rw [(hdone v).1, (hdone v).2, pendingDistance, routeDistance_nil]
  refine ⟨hqnil, hres_nil, fun v ↦ (RoutePlan.satisfiesRoutingConstraints_iff _ _ _ _).mpr
    ⟨(hvcf v).1, (hvcf v).2.1.toSatisfiesServiceBounds⟩, fun v ↦ (hvcf v).2.1, fun v ↦ ?_,
    hccf.1, hccf.2.1, by linarith [hccf.2.2.1, hsum0]⟩
  have hsh := hccf.2.2.2 v; rw [(hdone v).1, (hdone v).2] at hsh; simpa using hsh
/-- Corollary for initial-state simulation from `curr v = some (inst.initialFactory v, τ₀)`. -/
theorem runSim_fromInitial_spec [Fintype V] [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) (τ₀ : ℝ) {vehicles : List V}
    (hnd : vehicles.Nodup) (hcov : ∀ v, v ∈ vehicles) (plans : V → RoutePlan F O) :
    let curr := fun v ↦ some (inst.initialFactory v, τ₀)
    let init := initSimState τ₀ vehicles curr (fun _ ↦ none) plans
    let final := runSim (simWork init) inst init
    final.queue = [] ∧ (∀ f, final.reservations f = []) ∧
      (∀ v, RoutePlan.SatisfiesRoutingConstraints inst (curr v)
        (final.completed v) (final.waitingTimes v)) ∧
      (∀ v, RoutePlan.HasExactServiceTimes inst (final.completed v) (final.waitingTimes v)) ∧
      (∀ v, (final.completed v).map visitShape = (plans v).map visitShape) ∧
      final.totalWaiting = ∑ v : V, (final.waitingTimes v).sum ∧
      final.totalTardiness = ∑ v : V, routeTardiness inst (final.completed v) ∧
      final.totalDistance = ∑ v : V, routeDistance inst (curr v) (plans v) :=
  runSim_initSimState_spec hwp τ₀ hnd hcov (fun v ↦ some (inst.initialFactory v, τ₀))
    (fun _ ↦ none) plans (fun _ _ _ h ↦ by cases h; exact le_rfl) (fun _ _ _ h ↦ by cases h)
end RouteFeasibilityAndObjectives

section ZeroWaitingAndBottleneckWitness

variable {F O V : Type*}

/-- Single-step zero-waiting specialization when `Fintype.card V ≤ inst.portCount ev.factory`. -/
theorem stepSimState_arrival_waitingTime_eq_zero_of_card_le_ports
    [Fintype V] [DecidableEq F] [DecidableEq V] (inst : RoutingInstance F O V)
    {st : SimState F O V} {ev : SimEvent F V} {rest : List (SimEvent F V)}
    {vis : FactoryVisit F O} (hq : st.queue = ev :: rest) (hk : ev.kind = .arrival)
    (hact : st.activeVisit ev.vehicle = some vis)
    (hcard : Fintype.card V ≤ inst.portCount ev.factory)
    (hnodup : ((st.reservations ev.factory).map ReservationEntry.vehicle).Nodup)
    (hmem : ev.vehicle ∉ (st.reservations ev.factory).map ReservationEntry.vehicle) :
    (stepSimState inst st).waitingTimes ev.vehicle = st.waitingTimes ev.vehicle ++ [0] ∧
      (stepSimState inst st).totalWaiting = st.totalWaiting ∧
      (stepSimState inst st).completed ev.vehicle = st.completed ev.vehicle ++
        [⟨ev.factory, ev.time, ev.time + visitServiceTime inst vis,
          vis.deliveries, vis.pickups⟩] := by
  have hsub := pruneFinishedReservations_sublist ev.time (st.reservations ev.factory)
  have hzw := inst.dockingWaitingTime_eq_zero_of_card_le_portCount ev.factory ev.time
    (visitServiceTime inst vis) hcard (hnodup.sublist (hsub.map _))
    (fun hm ↦ hmem ((hsub.map _).mem hm))
  rw [stepSimState_cons_arrival inst hq hk, stepArrival_def, hact]; dsimp only
  rw [arriveAtFactory_fst, arriveAtFactory_snd_fst]; simp [hzw.2.1, hzw.2.2]
/-- In any queue-consistent state where every factory has at least `Fintype.card V` ports, all
newly generated waiting times during `runSim` are zero. -/
theorem runSim_waitingTimes_eq_zero_of_card_le_ports [Fintype V] [DecidableEq F] [DecidableEq V]
    (fuel : ℕ) {inst : RoutingInstance F O V} (hwp : inst.WellPosed)
    (hcard : ∀ f, Fintype.card V ≤ inst.portCount f) {st : SimState F O V}
    (hc : st.IsQueueConsistent) : (runSim fuel inst st).totalWaiting = st.totalWaiting ∧
      ∀ v w, w ∈ (runSim fuel inst st).waitingTimes v → w ∈ st.waitingTimes v ∨ w = 0 := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl, fun _ _ hw ↦ Or.inl hw⟩
  | succ _ ih =>
      have hstep : (stepSimState inst st).totalWaiting = st.totalWaiting ∧
          ∀ v w, w ∈ (stepSimState inst st).waitingTimes v → w ∈ st.waitingTimes v ∨ w = 0 := by
        cases hqe : st.queue with
        | nil => rw [stepSimState_of_queue_nil inst hqe]; exact ⟨rfl, fun _ _ hw ↦ Or.inl hw⟩
        | cons ev rest => cases hk : ev.kind with
            | departure => rw [stepSimState_cons_departure inst hqe hk, stepDeparture_def]
                           cases st.remaining ev.vehicle <;> exact ⟨rfl, fun _ _ hw ↦ Or.inl hw⟩
            | arrival => cases hact : st.activeVisit ev.vehicle with
                | none => rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def, hact]
                          exact ⟨rfl, fun _ _ hw ↦ Or.inl hw⟩
                | some vis =>
                    have hzw := stepSimState_arrival_waitingTime_eq_zero_of_card_le_ports inst
                      hqe hk hact (hcard ev.factory) (hc.2.2.2.2.2.2 ev.factory)
                      (hc.not_mem_reservations_of_arrival (hqe ▸ List.mem_cons_self) hk ev.factory)
                    refine ⟨hzw.2.1, fun v w hw ↦ ?_⟩
                    by_cases hv : v = ev.vehicle
                    · subst hv; rw [hzw.1, List.mem_append, List.mem_singleton] at hw; exact hw
                    · rw [stepSimState_cons_arrival inst hqe hk, stepArrival_def, hact] at hw
                      dsimp only at hw; rw [ite_eq_right hv] at hw; exact Or.inl hw
      obtain ⟨hc1, _, _⟩ := stepSimState_isQueueConsistent hwp hc
      obtain ⟨htot, hwt⟩ := ih hc1
      exact ⟨htot.trans hstep.1, fun v w hw ↦ (hwt v w hw).elim (hstep.2 v w) (fun h ↦ Or.inr h)⟩
/-- When initialized via `initSimState` and every factory has at least `Fintype.card V` ports,
the total waiting time after `runSim` is zero. -/
theorem runSim_initSimState_totalWaiting_eq_zero_of_card_le_ports
    [Fintype V] [DecidableEq F] [DecidableEq V] {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) (hcard : ∀ f, Fintype.card V ≤ inst.portCount f) (τ₀ : ℝ)
    {vehicles : List V} (hnd : vehicles.Nodup) (hcov : ∀ v, v ∈ vehicles)
    (curr : V → Option (F × ℝ)) (nextArrival : V → Option ℝ) (plans : V → RoutePlan F O)
    (harr : ∀ v vis rest, curr v = none → plans v = vis :: rest →
      τ₀ ≤ (nextArrival v).getD vis.arrivalTime) :
    let init := initSimState τ₀ vehicles curr nextArrival plans
    let final := runSim (simWork init) inst init
    final.totalWaiting = 0 ∧ ∀ v w, w ∈ final.waitingTimes v → w = 0 := by
  intro init final
  obtain ⟨hc0, _⟩ := initSimState_isQueueConsistent τ₀ hnd curr nextArrival plans (fun v _ ↦ harr v)
  obtain ⟨_, _, hw0, htot0⟩ := initSimState_vehicle_and_cost τ₀ inst hnd hcov curr nextArrival plans
  obtain ⟨htot, hwt⟩ := runSim_waitingTimes_eq_zero_of_card_le_ports (simWork init) hwp hcard hc0
  exact ⟨htot.trans htot0, fun v w hw ↦ (hwt v w hw).elim (by simp [hw0 v]) id⟩
/-- Concrete 2-vehicle, 2-factory, 1-port routing instance for the bottleneck witness. -/
noncomputable def bottleneckInst : RoutingInstance (Fin 2) (Fin 2) (Fin 2) where
  dist f₁ f₂ := if f₁ = f₂ then 0 else 5; travel f₁ f₂ := if f₁ = f₂ then 0 else 1
  order | 0 => ⟨1, 0, 0, 4, 2, 2, 1⟩ | 1 => ⟨0, 1, 0, 4, 2, 1, 1⟩
  capacity := 5; dockingTime := 1; portCount _ := 1; initialFactory | 0 => 1 | 1 => 0
/-- Route plans for the concrete 2-vehicle bottleneck simulation witness. -/
def bottleneckPlans : Fin 2 → RoutePlan (Fin 2) (Fin 2)
  | 0 => [⟨1, 0, 0, [], [0]⟩] | 1 => [⟨1, 0, 0, [1], []⟩]
/-- Concrete 2-vehicle, 2-factory, 1-port bottleneck simulation witness producing positive waiting
time `totalWaiting = 2 > 0` while satisfying `RoutePlan.SatisfiesRoutingConstraints`. -/
theorem bottleneck_simulation_witness :
    let curr : Fin 2 → Option (Fin 2 × ℝ) := fun v ↦ some (bottleneckInst.initialFactory v, 0)
    let init := initSimState 0 [0, 1] curr (fun _ ↦ none) bottleneckPlans
    let final := runSim (simWork init) bottleneckInst init
    bottleneckInst.WellPosed ∧ final.queue = [] ∧ 0 < final.totalWaiting ∧
      final.waitingTimes 1 = [2] ∧
      ∀ v, RoutePlan.SatisfiesRoutingConstraints bottleneckInst (curr v)
        (final.completed v) (final.waitingTimes v) := by
  have hwp : bottleneckInst.WellPosed := by
    rw [RoutingInstance.wellPosed_iff]
    refine ⟨by norm_num [bottleneckInst], by norm_num [bottleneckInst],
      fun f ↦ by norm_num [bottleneckInst], fun f₁ f₂ ↦ ?_, fun f ↦ ?_,
      fun f₁ f₂ ↦ ?_, fun f ↦ ?_, fun o ↦ ?_, fun o ↦ ?_, fun o ↦ ?_⟩ <;>
      first | (fin_cases f₁ <;> fin_cases f₂ <;> norm_num [bottleneckInst])
            | (fin_cases f <;> norm_num [bottleneckInst])
            | (fin_cases o <;> norm_num [bottleneckInst])
  let curr : Fin 2 → Option (Fin 2 × ℝ) := fun v ↦ some (bottleneckInst.initialFactory v, 0)
  have hspec := runSim_fromInitial_spec hwp 0 (by decide : ([0, 1] : List (Fin 2)).Nodup)
    (fun v ↦ by fin_cases v <;> simp) bottleneckPlans
  dsimp only at hspec; let init := initSimState 0 [0, 1] curr (fun _ ↦ none) bottleneckPlans
  have hinit : init =
      { queue := [⟨0, .departure, 0, 1⟩, ⟨0, .departure, 1, 0⟩], reservations := fun _ ↦ []
        remaining := bottleneckPlans, activeVisit := fun _ ↦ none, completed := fun _ ↦ []
        waitingTimes := fun _ ↦ [], totalWaiting := 0, totalTardiness := 0
        totalDistance := 0, lastTime := 0 } := by
    simp only [init, initSimState_def, List.foldl_cons, List.foldl_nil, initVehicleStep_def, curr,
      bottleneckInst, bottleneckPlans, emptySimState_def, max_self]
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), insertSimEvent_nil]; dsimp only
    rw [insertSimEvent_cons_of_le [] (by norm_num : (0 : ℝ) ≤ 0), insertSimEvent_nil]
    exact SimState.ext rfl rfl (funext fun x ↦ by fin_cases x <;> rfl) rfl rfl rfl rfl rfl rfl rfl
  have hsum2 : ∀ (g : Fin 2 → ℕ), ∑ i : Fin 2, g i = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  have hwork : simWork init = 6 := by
    rw [hinit, simWork_def, hsum2, hsum2]; norm_num [bottleneckPlans]
  let s1 := stepSimState bottleneckInst init
  have hs1 : s1.queue = [⟨0, .departure, 1, 0⟩, ⟨0, .arrival, 0, 1⟩] ∧
      (∀ f, s1.reservations f = []) ∧ s1.remaining 0 = [] ∧
      s1.remaining 1 = [⟨1, 0, 0, [1], []⟩] ∧ s1.activeVisit 0 = some ⟨1, 0, 0, [], [0]⟩ ∧
      s1.activeVisit 1 = none ∧ s1.waitingTimes 1 = [] ∧ s1.totalWaiting = 0 := by
    dsimp only [s1]; rw [stepSimState_cons_departure bottleneckInst (by rw [hinit]) rfl,
      stepDeparture_def, hinit]
    simp only [bottleneckPlans, List.filter_nil, bottleneckInst, ↓reduceIte, add_zero]
    rw [insertSimEvent_cons_of_le [] (by norm_num : (0 : ℝ) ≤ 0), insertSimEvent_nil]
    exact ⟨by simp, fun f ↦ by fin_cases f <;> rfl, by simp, by simp, by simp, by simp,
      by simp, by simp⟩
  let s2 := stepSimState bottleneckInst s1
  have hs2 : s2.queue = [⟨0, .arrival, 0, 1⟩, ⟨1, .arrival, 1, 1⟩] ∧ s2.reservations 1 = [] ∧
      s2.remaining 0 = [] ∧ s2.activeVisit 0 = some ⟨1, 0, 0, [], [0]⟩ ∧
      s2.activeVisit 1 = some ⟨1, 0, 0, [1], []⟩ ∧
      s2.waitingTimes 1 = [] ∧ s2.totalWaiting = 0 := by
    dsimp only [s2]; rw [stepSimState_cons_departure bottleneckInst hs1.1 rfl, stepDeparture_def,
      hs1.2.2.2.1]; dsimp only; simp only [bottleneckInst, zero_add]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      insertSimEvent_cons_of_le [] (by norm_num : (0 : ℝ) ≤ 1), insertSimEvent_nil]
    exact ⟨rfl, by simp [hs1.2.1 1], by simp [hs1.2.2.1], by simp [hs1.2.2.2.2.1], by simp,
      hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2⟩
  let s3 := stepSimState bottleneckInst s2
  have hs3 : s3.queue = [⟨1, .arrival, 1, 1⟩, ⟨3, .departure, 0, 1⟩] ∧
      s3.reservations 1 = [⟨0, 3⟩] ∧ s3.activeVisit 1 = some ⟨1, 0, 0, [1], []⟩ ∧
      s3.remaining 0 = [] ∧ s3.waitingTimes 1 = [] ∧ s3.totalWaiting = 0 := by
    have hst0 : visitServiceTime bottleneckInst ⟨1, 0, 0, [], [0]⟩ = 3 := by
      simp [visitServiceTime_def, bottleneckInst]; norm_num
    dsimp only [s3]; rw [stepSimState_cons_arrival bottleneckInst hs2.1 rfl, stepArrival_def,
      hs2.2.2.2.1]; dsimp only
    rw [hs2.2.1, pruneFinishedReservations_nil, arriveAtFactory_def, dockingWaitingTime_nil,
      dockingDepartureTime_nil, hst0, zero_add, insertReservation_nil,
      insertSimEvent_cons_of_le [] (by norm_num : (1 : ℝ) ≤ 3), insertSimEvent_nil]
    exact ⟨rfl, by simp, by simp [hs2.2.2.2.2.1], hs2.2.2.1, by simp [hs2.2.2.2.2.2.1],
      by simp [hs2.2.2.2.2.2.2]⟩
  let s4 := stepSimState bottleneckInst s3
  have hs4 : s4.queue = [⟨3, .departure, 0, 1⟩, ⟨5, .departure, 1, 1⟩] ∧
      s4.remaining 0 = [] ∧ s4.waitingTimes 1 = [2] ∧ s4.totalWaiting = 2 := by
    have hwt1 : dockingWaitingTime (bottleneckInst.portCount 1)
        ([⟨0, 3⟩] : List (ReservationEntry (Fin 2))) 1 = 2 := by
      rw [dockingWaitingTime_of_le 1 (by decide : 0 < bottleneckInst.portCount 1)
        (by simp [bottleneckInst])]; simp; norm_num
    have hst1 : visitServiceTime bottleneckInst ⟨1, 0, 0, [1], []⟩ = 2 := by
      simp [visitServiceTime_def, bottleneckInst]; norm_num
    have hp1 : pruneFinishedReservations (1 : ℝ)
        ([⟨0, 3⟩] : List (ReservationEntry (Fin 2))) = [⟨0, 3⟩] := by
      rw [pruneFinishedReservations_cons_of_lt [] (by norm_num : (1 : ℝ) < 3),
        pruneFinishedReservations_nil]
    dsimp only [s4]; rw [stepSimState_cons_arrival bottleneckInst hs3.1 rfl, stepArrival_def,
      hs3.2.2.1]; dsimp only
    rw [hs3.2.1, hp1, arriveAtFactory_def, hst1, dockingDepartureTime_eq_add_waitingTime, hwt1]
    norm_num only; rw [insertSimEvent_cons_of_le [] (by norm_num : (3 : ℝ) ≤ 5), insertSimEvent_nil]
    exact ⟨rfl, hs3.2.2.2.1, by simp [hs3.2.2.2.2.1], by rw [hs3.2.2.2.2.2, zero_add]⟩
  have hwt_step : ∀ (st : SimState (Fin 2) (Fin 2) (Fin 2)) (ev : SimEvent (Fin 2) (Fin 2))
      (rest : List (SimEvent (Fin 2) (Fin 2))), st.queue = ev :: rest → ev.kind = .departure →
      (stepSimState bottleneckInst st).waitingTimes 1 = st.waitingTimes 1 ∧
      (stepSimState bottleneckInst st).totalWaiting = st.totalWaiting := fun st ev rest hq hk ↦ by
    rw [stepSimState_cons_departure bottleneckInst hq hk, stepDeparture_def]
    cases st.remaining ev.vehicle <;> exact ⟨rfl, rfl⟩
  have hq5 : (stepSimState bottleneckInst s4).queue = [⟨5, .departure, 1, 1⟩] := by
    rw [stepSimState_cons_departure bottleneckInst hs4.1 (by simp), stepDeparture_def, hs4.2.1]
  have hw45 := hwt_step s4 _ _ hs4.1 (by simp); have hw56 := hwt_step _ _ _ hq5 (by simp)
  have hfinal_eq : runSim (simWork init) bottleneckInst init =
      stepSimState bottleneckInst (stepSimState bottleneckInst s4) := by rw [hwork]; rfl
  exact ⟨hwp, hspec.1, by rw [hfinal_eq, hw56.2, hw45.2, hs4.2.2.2]; norm_num,
    by rw [hfinal_eq, hw56.1, hw45.1, hs4.2.2.1], hspec.2.2.1⟩
end ZeroWaitingAndBottleneckWitness

section CfaObjectiveBridges

variable {F O V : Type*}

/-- Simulation visit tardiness agrees definitionally with `visitTardiness`. -/
theorem evalVisitTardiness_eq_visitTardiness (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) :
    evalVisitTardiness inst vis.arrivalTime vis.deliveries = visitTardiness inst vis := rfl
/-- Simulation route tardiness agrees definitionally with `routePlanTardiness`. -/
theorem routeTardiness_eq_routePlanTardiness (inst : RoutingInstance F O V)
    (θ : RoutePlan F O) : routeTardiness inst θ = routePlanTardiness inst θ := rfl
private lemma routeDistance_some_eq_routeChainDistance (inst : RoutingInstance F O V)
    (f₀ : F) (td₀ : ℝ) (θ : RoutePlan F O) :
    routeDistance inst (some (f₀, td₀)) θ =
      (match θ with | [] => 0 | vis₁ :: _ => inst.dist f₀ vis₁.factory) +
        routeChainDistance inst θ := by
  induction θ generalizing f₀ td₀ with
  | nil => simp
  | cons vis₁ rest ih =>
      rw [routeDistance_some_cons, ih]
      cases rest with | nil => simp | cons vis₂ rest' => simp
/-- Simulation route distance from `vs.curr` agrees with `vehicleActionDistance`. -/
theorem routeDistance_eq_vehicleActionDistance (inst : RoutingInstance F O V)
    (vs : VehicleStatus F O) (θ : RoutePlan F O) :
    routeDistance inst vs.curr θ = vehicleActionDistance inst vs θ := by
  cases θ with
  | nil => simp
  | cons vis₁ rest =>
      cases hcurr : vs.curr with
      | none =>
          rw [routeDistance_none_cons, routeDistance_some_eq_routeChainDistance,
            vehicleActionDistance_def, hcurr, zero_add]
          cases rest <;> simp
      | some p =>
          rw [routeDistance_some_cons, routeDistance_some_eq_routeChainDistance,
            vehicleActionDistance_def, hcurr]
          cases rest <;> simp
/-- Direct bridge connecting terminal discrete-event simulation accumulators from an SDP state `s`
and action `x` to `totalWaitingTime`, `totalTardiness`, `totalDistance`, and `cfaReward`. -/
theorem runSim_initSimState_cfa_bridge [Fintype V] [DecidableEq F] [DecidableEq V]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {vehicles : List V}
    (hnd : vehicles.Nodup) (hcov : ∀ v, v ∈ vehicles) (lam₁ lam₂ lam₃ lam₄ : ℝ)
    (s : SDPState F O V) (Δ : ℝ) (x : Action F O V)
    (hcurr : ∀ v f₀ td₀, (s.vehicles v).curr = some (f₀, td₀) → s.time ≤ td₀)
    (harr : ∀ v vis rest, (s.vehicles v).curr = none → x v = vis :: rest →
      s.time ≤ vis.arrivalTime) :
    let init := initSimState s.time vehicles (fun v ↦ (s.vehicles v).curr) (fun _ ↦ none) x
    let final := runSim (simWork init) inst init
    final.totalWaiting = totalWaitingTime final.waitingTimes ∧
      final.totalTardiness = totalTardiness inst final.completed ∧
      final.totalDistance = totalDistance inst s x ∧
      lam₁ * final.totalDistance + lam₂ * final.totalTardiness +
        lam₃ * final.totalWaiting + lam₄ * (idleVehicleCount s Δ x : ℝ) =
        cfaReward inst lam₁ lam₂ lam₃ lam₄ s Δ final.completed final.waitingTimes := by
  intro init final
  have hspec := runSim_initSimState_spec hwp s.time hnd hcov
    (fun v ↦ (s.vehicles v).curr) (fun _ ↦ none) x hcurr
    (fun v vis rest hc hx ↦ by simpa using harr v vis rest hc hx)
  have hwait : final.totalWaiting = totalWaitingTime final.waitingTimes :=
    hspec.2.2.2.2.2.1.trans (totalWaitingTime_def final.waitingTimes).symm
  have htard : final.totalTardiness = totalTardiness inst final.completed := by
    rw [hspec.2.2.2.2.2.2.1, totalTardiness_def]
    exact Finset.sum_congr rfl fun v _ ↦ routeTardiness_eq_routePlanTardiness inst _
  have hdist : final.totalDistance = totalDistance inst s x := by
    rw [hspec.2.2.2.2.2.2.2, totalDistance_def]
    exact Finset.sum_congr rfl fun v _ ↦ routeDistance_eq_vehicleActionDistance inst _ _
  have hdist_shape : ∀ (curr : Option (F × ℝ)) (θ₁ θ₂ : RoutePlan F O),
      θ₁.map visitShape = θ₂.map visitShape →
      routeDistance inst curr θ₁ = routeDistance inst curr θ₂ := by
    intro curr θ₁; induction θ₁ generalizing curr with
    | nil => intro θ₂ h; cases θ₂ <;> simp at h ⊢
    | cons a as ih =>
        intro θ₂ h; cases θ₂ with
        | nil => simp at h
        | cons b bs =>
            simp only [List.map_cons, List.cons.injEq, visitShape] at h
            have hfab : a.factory = b.factory := congrArg Prod.fst h.1
            cases curr with
            | none =>
                rw [routeDistance_none_cons, routeDistance_none_cons, hfab,
                  routeDistance_some_irrel inst b.factory a.departureTime b.departureTime]
                exact ih _ bs h.2
            | some p =>
                rw [routeDistance_some_cons, routeDistance_some_cons, hfab,
                  routeDistance_some_irrel inst b.factory a.departureTime b.departureTime]
                exact congrArg (inst.dist p.1 b.factory + ·) (ih _ bs h.2)
  have hdist_comp : totalDistance inst s final.completed = totalDistance inst s x := by
    rw [totalDistance_def, totalDistance_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← routeDistance_eq_vehicleActionDistance, ← routeDistance_eq_vehicleActionDistance]
    exact hdist_shape _ _ _ (hspec.2.2.2.2.1 v)
  have hidle_comp : idleVehicleCount s Δ final.completed = idleVehicleCount s Δ x := by
    rw [idleVehicleCount_def, idleVehicleCount_def]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIdleVehicle_iff]
    have hsh := hspec.2.2.2.2.1 v
    have hnil_iff : final.completed v = [] ↔ x v = [] := by
      cases h1 : final.completed v <;> cases h2 : x v <;> rw [h1, h2] at hsh <;> simp at hsh ⊢
    rw [hnil_iff]
  refine ⟨hwait, htard, hdist, ?_⟩
  rw [hwait, htard, hdist, ← hdist_comp, ← hidle_comp, cfaReward_def]
end CfaObjectiveBridges

end Papers.arxiv_2405_01915
