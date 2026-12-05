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
public import Papers.arxiv_2405_01915.CfaObjective

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Decision Process State Transitions and Invariant Preservation

Formalization of the five Appendix C state-transition cases (Cases 1, 2a, 2b, 3, and 4), vehicle
and full SDP state transition operators (`classifyTransition`, `transitionVehicle`,
`vehiclePickedUpAtTransition`, `transitionState`), and transition preservation of well-formedness,
LIFO stack/position feasibility, capacity feasibility, mutual compatibility, and pickup availability
from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation method for dynamic
vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Transition classification & operators**: `Papers.arxiv_2405_01915.TransitionCase`,
  `Papers.arxiv_2405_01915.classifyTransition`, `Papers.arxiv_2405_01915.transitionVehicle`,
  `Papers.arxiv_2405_01915.vehiclePickedUpAtTransition`,
  `Papers.arxiv_2405_01915.transitionState`.
- **Transition invariant preservation**:
  `Papers.arxiv_2405_01915.transitionVehicle_isWellFormedOrders`,
  `Papers.arxiv_2405_01915.transitionVehicle_stack_invariant`,
  `Papers.arxiv_2405_01915.transitionVehicle_isLifoPosition`,
  `Papers.arxiv_2405_01915.transitionVehicle_satisfiesCapacity`,
  `Papers.arxiv_2405_01915.transitionState_mutuallyCompatible`,
  `Papers.arxiv_2405_01915.transitionState_isAvailablePickups`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.5 (`\label{sec:prob:transition}`, lines 625–633) and Appendix C
  (`\label{sec:apx:transition}`, lines 1923–1971): Cases 1, 2a, 2b, 3,
  and 4 (`TransitionCase`, `classifyTransition`, `transitionVehicle`,
  `vehiclePickedUpAtTransition`, `transitionState`, `transitionVehicle_stack_invariant`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section StateTransitions

variable {F O V : Type*}

/-- The five Appendix C transition cases between epochs. -/
inductive TransitionCase
  | stayAtFactory | parkIdle | departToNext | stillEnRoute | arrivedAtDest
  deriving DecidableEq, Repr

/-- Classifies a vehicle's transition under `\tau_{next}` and action plan `\theta_x`. -/
noncomputable def classifyTransition (vs : VehicleStatus F O) (τ_next : ℝ)
    (θx : RoutePlan F O) : TransitionCase :=
  match vs.curr with
  | some (_, td) => @ite TransitionCase (τ_next < td) (Classical.propDecidable _)
      .stayAtFactory (match θx with | [] => .parkIdle | _ :: _ => .departToNext)
  | none => match θx with
      | [] => .stillEnRoute
      | vis₁ :: _ => @ite TransitionCase (τ_next < vis₁.arrivalTime) (Classical.propDecidable _)
          .stillEnRoute .arrivedAtDest

/-- Definitional unfolding of `classifyTransition`. -/
theorem classifyTransition_def (vs : VehicleStatus F O) (τ_next : ℝ) (θx : RoutePlan F O) :
    classifyTransition vs τ_next θx = match vs.curr with
      | some (_, td) => @ite TransitionCase (τ_next < td) (Classical.propDecidable _)
          .stayAtFactory (match θx with | [] => .parkIdle | _ :: _ => .departToNext)
      | none => match θx with
          | [] => .stillEnRoute
          | vis₁ :: _ => @ite TransitionCase (τ_next < vis₁.arrivalTime)
              (Classical.propDecidable _) .stillEnRoute .arrivedAtDest := rfl

/-- Case 1 classification: at factory with `\tau_{next} < td`. -/
theorem classifyTransition_stayAtFactory {vs : VehicleStatus F O} {τ_next : ℝ}
    {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hlt : τ_next < td)
    (θx : RoutePlan F O) : classifyTransition vs τ_next θx = .stayAtFactory := by
  rw [classifyTransition_def, hcurr]; exact ite_eq_left hlt

/-- Case 2a classification: at factory with `td ≤ \tau_{next}` and empty action plan. -/
theorem classifyTransition_parkIdle {vs : VehicleStatus F O} {τ_next : ℝ}
    {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hle : td ≤ τ_next) :
    classifyTransition vs τ_next [] = .parkIdle := by
  rw [classifyTransition_def, hcurr]; exact ite_eq_right (not_lt.mpr hle)

/-- Case 2b classification: at factory with `td ≤ \tau_{next}` and nonempty action plan. -/
theorem classifyTransition_departToNext {vs : VehicleStatus F O} {τ_next : ℝ}
    {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hle : td ≤ τ_next)
    (vis₁ : FactoryVisit F O) (rest : RoutePlan F O) :
    classifyTransition vs τ_next (vis₁ :: rest) = .departToNext := by
  rw [classifyTransition_def, hcurr]; exact ite_eq_right (not_lt.mpr hle)

/-- Case 3 classification: en route with `\tau_{next} < vis₁.arrivalTime`. -/
theorem classifyTransition_stillEnRoute {vs : VehicleStatus F O} {τ_next : ℝ}
    (hcurr : vs.curr = none) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O)
    (hlt : τ_next < vis₁.arrivalTime) :
    classifyTransition vs τ_next (vis₁ :: rest) = .stillEnRoute := by
  rw [classifyTransition_def, hcurr]; exact ite_eq_left hlt

/-- Case 3 fallback classification when en route with an empty action plan. -/
theorem classifyTransition_stillEnRoute_nil {vs : VehicleStatus F O} (τ_next : ℝ)
    (hcurr : vs.curr = none) : classifyTransition vs τ_next [] = .stillEnRoute := by
  rw [classifyTransition_def, hcurr]

/-- Case 4 classification: en route with `vis₁.arrivalTime ≤ \tau_{next}`. -/
theorem classifyTransition_arrivedAtDest {vs : VehicleStatus F O} {τ_next : ℝ}
    (hcurr : vs.curr = none) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O)
    (hle : vis₁.arrivalTime ≤ τ_next) :
    classifyTransition vs τ_next (vis₁ :: rest) = .arrivedAtDest := by
  rw [classifyTransition_def, hcurr]; exact ite_eq_right (not_lt.mpr hle)

/-- Single-vehicle state transition (Appendix C). -/
noncomputable def transitionVehicle [DecidableEq O] (vs : VehicleStatus F O)
    (τ_next : ℝ) (θx : RoutePlan F O) : VehicleStatus F O :=
  match classifyTransition vs τ_next θx, vs.curr, θx with
  | .stayAtFactory, _, _ => ⟨vs.curr, vs.carried, θx⟩
  | .parkIdle, some (f, _), _ => ⟨some (f, τ_next), vs.carried, []⟩
  | .departToNext, _, _ => ⟨none, vs.carried, θx⟩
  | .stillEnRoute, _, _ => ⟨none, vs.carried, θx⟩
  | .arrivedAtDest, _, vis₁ :: rest => ⟨some (vis₁.factory, vis₁.departureTime),
      (vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups, rest⟩
  | _, _, _ => ⟨vs.curr, vs.carried, θx⟩

/-- Definitional unfolding of `transitionVehicle`. -/
theorem transitionVehicle_def [DecidableEq O] (vs : VehicleStatus F O)
    (τ_next : ℝ) (θx : RoutePlan F O) :
    transitionVehicle vs τ_next θx =
      match classifyTransition vs τ_next θx, vs.curr, θx with
      | .stayAtFactory, _, _ => ⟨vs.curr, vs.carried, θx⟩
      | .parkIdle, some (f, _), _ => ⟨some (f, τ_next), vs.carried, []⟩
      | .departToNext, _, _ => ⟨none, vs.carried, θx⟩
      | .stillEnRoute, _, _ => ⟨none, vs.carried, θx⟩
      | .arrivedAtDest, _, vis₁ :: rest => ⟨some (vis₁.factory, vis₁.departureTime),
          (vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups, rest⟩
      | _, _, _ => ⟨vs.curr, vs.carried, θx⟩ := rfl

/-- Evaluating `transitionVehicle` in Case 1 (`stayAtFactory`). -/
theorem transitionVehicle_stayAtFactory [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hlt : τ_next < td)
    (θx : RoutePlan F O) : transitionVehicle vs τ_next θx = ⟨some (f, td), vs.carried, θx⟩ := by
  rw [transitionVehicle_def, classifyTransition_stayAtFactory hcurr hlt θx, hcurr]

/-- Evaluating `transitionVehicle` in Case 2a (`parkIdle`). -/
theorem transitionVehicle_parkIdle [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hle : td ≤ τ_next) :
    transitionVehicle vs τ_next [] = ⟨some (f, τ_next), vs.carried, []⟩ := by
  rw [transitionVehicle_def, classifyTransition_parkIdle hcurr hle, hcurr]

/-- Evaluating `transitionVehicle` in Case 2b (`departToNext`). -/
theorem transitionVehicle_departToNext [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} {f : F} {td : ℝ} (hcurr : vs.curr = some (f, td)) (hle : td ≤ τ_next)
    (vis₁ : FactoryVisit F O) (rest : RoutePlan F O) :
    transitionVehicle vs τ_next (vis₁ :: rest) = ⟨none, vs.carried, vis₁ :: rest⟩ := by
  rw [transitionVehicle_def, classifyTransition_departToNext hcurr hle vis₁ rest, hcurr]

/-- Evaluating `transitionVehicle` in Case 3 (`stillEnRoute`). -/
theorem transitionVehicle_stillEnRoute [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} (hcurr : vs.curr = none) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O)
    (hlt : τ_next < vis₁.arrivalTime) :
    transitionVehicle vs τ_next (vis₁ :: rest) = ⟨none, vs.carried, vis₁ :: rest⟩ := by
  rw [transitionVehicle_def, classifyTransition_stillEnRoute hcurr vis₁ rest hlt, hcurr]

/-- Evaluating `transitionVehicle` when en route with an empty action plan. -/
theorem transitionVehicle_stillEnRoute_nil [DecidableEq O] {vs : VehicleStatus F O}
    (τ_next : ℝ) (hcurr : vs.curr = none) :
    transitionVehicle vs τ_next [] = ⟨none, vs.carried, []⟩ := by
  rw [transitionVehicle_def, classifyTransition_stillEnRoute_nil τ_next hcurr, hcurr]

/-- Evaluating `transitionVehicle` in Case 4 (`arrivedAtDest`). -/
theorem transitionVehicle_arrivedAtDest [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} (hcurr : vs.curr = none) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O)
    (hle : vis₁.arrivalTime ≤ τ_next) :
    transitionVehicle vs τ_next (vis₁ :: rest) = ⟨some (vis₁.factory, vis₁.departureTime),
      (vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups, rest⟩ := by
  rw [transitionVehicle_def, classifyTransition_arrivedAtDest hcurr vis₁ rest hle, hcurr]

/-- Orders newly picked up by a vehicle during transition (Case 4 `vis₁.pickups`, else `∅`). -/
noncomputable def vehiclePickedUpAtTransition [DecidableEq O] (vs : VehicleStatus F O)
    (τ_next : ℝ) (θx : RoutePlan F O) : Finset O :=
  match classifyTransition vs τ_next θx, θx with
  | .arrivedAtDest, vis₁ :: _ => vis₁.pickups.toFinset | _, _ => ∅

/-- Definitional unfolding of `vehiclePickedUpAtTransition`. -/
theorem vehiclePickedUpAtTransition_def [DecidableEq O] (vs : VehicleStatus F O)
    (τ_next : ℝ) (θx : RoutePlan F O) :
    vehiclePickedUpAtTransition vs τ_next θx =
      match classifyTransition vs τ_next θx, θx with
      | .arrivedAtDest, vis₁ :: _ => vis₁.pickups.toFinset | _, _ => ∅ := rfl

/-- Any order in `vehiclePickedUpAtTransition` belongs to `RoutePlan.pickupOrderList θx`. -/
theorem mem_pickupOrderList_of_mem_vehiclePickedUp [DecidableEq O]
    {vs : VehicleStatus F O} {τ_next : ℝ} {θx : RoutePlan F O} {o : O}
    (ho : o ∈ vehiclePickedUpAtTransition vs τ_next θx) :
    o ∈ RoutePlan.pickupOrderList θx := by
  rw [vehiclePickedUpAtTransition_def] at ho
  cases θx with
  | nil => cases classifyTransition vs τ_next [] <;> simp at ho
  | cons vis₁ rest =>
      cases hc : classifyTransition vs τ_next (vis₁ :: rest) <;> rw [hc] at ho
      · simp at ho
      · simp at ho
      · simp at ho
      · simp at ho
      · simp only [List.mem_toFinset] at ho
        rw [RoutePlan.pickupOrderList_cons]; exact List.mem_append_left _ ho

/-- In Case 4 (`arrivedAtDest`), `vehiclePickedUpAtTransition` equals `vis₁.pickups.toFinset`. -/
theorem vehiclePickedUpAtTransition_arrivedAtDest [DecidableEq O] {vs : VehicleStatus F O}
    {τ_next : ℝ} (hcurr : vs.curr = none) (vis₁ : FactoryVisit F O) (rest : RoutePlan F O)
    (hle : vis₁.arrivalTime ≤ τ_next) :
    vehiclePickedUpAtTransition vs τ_next (vis₁ :: rest) = vis₁.pickups.toFinset := by
  rw [vehiclePickedUpAtTransition_def, classifyTransition_arrivedAtDest hcurr vis₁ rest hle]

/-- Full SDP state transition from `s` at `s.time` to `s_{k+1}` at `s.time + Δ` under `x`. -/
noncomputable def transitionState [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V)
    (x : Action F O V) : SDPState F O V where
  epoch := s.epoch + 1
  time := s.time + Δ
  vehicles v := transitionVehicle (s.vehicles v) (s.time + Δ) (x v)
  unprocessed := (s.unprocessed \ Finset.univ.biUnion fun v ↦
      vehiclePickedUpAtTransition (s.vehicles v) (s.time + Δ) (x v)) ∪
    epochRealization inst Δ (s.epoch + 1)

/-- Definitional unfolding of `transitionState`. -/
theorem transitionState_def [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) (x : Action F O V) :
    transitionState inst Δ s x =
      ⟨s.epoch + 1, s.time + Δ,
        fun v ↦ transitionVehicle (s.vehicles v) (s.time + Δ) (x v),
        (s.unprocessed \ Finset.univ.biUnion fun v ↦
            vehiclePickedUpAtTransition (s.vehicles v) (s.time + Δ) (x v)) ∪
          epochRealization inst Δ (s.epoch + 1)⟩ := rfl

@[simp, grind =]
theorem transitionState_epoch [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) (x : Action F O V) :
    (transitionState inst Δ s x).epoch = s.epoch + 1 := rfl

@[simp, grind =]
theorem transitionState_time [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) (x : Action F O V) :
    (transitionState inst Δ s x).time = s.time + Δ := rfl

@[simp, grind =]
theorem transitionState_vehicles [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) (x : Action F O V) (v : V) :
    (transitionState inst Δ s x).vehicles v =
      transitionVehicle (s.vehicles v) (s.time + Δ) (x v) := rfl

@[simp, grind =]
theorem transitionState_unprocessed [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) (x : Action F O V) :
    (transitionState inst Δ s x).unprocessed =
      (s.unprocessed \ Finset.univ.biUnion fun v ↦
        vehiclePickedUpAtTransition (s.vehicles v) (s.time + Δ) (x v)) ∪
      epochRealization inst Δ (s.epoch + 1) := rfl

private lemma runLifoStack_map_delivery_eq [DecidableEq O] :
    ∀ (ds : List O) {s stk₁ : List O},
      runLifoStack s (ds.map SignedOrder.delivery) = some stk₁ → s = ds ++ stk₁
  | [], _, _, h => by simp only [List.map_nil, runLifoStack_nil, Option.some.injEq] at h; simp [h]
  | d :: ds, s, stk₁, h => by
      rw [List.map_cons] at h
      cases s with
      | nil => rw [runLifoStack_cons_delivery_nil] at h; cases h
      | cons x xs =>
          by_cases hxd : x = d
          · subst hxd; rw [runLifoStack_cons_delivery_eq] at h
            simpa using congrArg (x :: ·) (runLifoStack_map_delivery_eq ds h)
          · rw [runLifoStack_cons_delivery_ne hxd] at h; cases h

private lemma filter_notMem_reverse_eq [DecidableEq O] {carried ds stk₁ : List O}
    (hnodup : carried.Nodup) (hrev : carried.reverse = ds ++ stk₁) :
    (carried.filter (· ∉ ds)).reverse = stk₁ := by
  have hdisj := (List.nodup_append.mp (hrev ▸ List.nodup_reverse.mpr hnodup)).2.2
  have hds_nil : ds.filter (fun x ↦ decide (x ∉ ds)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hx]
  have hstk_eq : stk₁.filter (fun x ↦ decide (x ∉ ds)) = stk₁ :=
    List.filter_eq_self.mpr fun x hx ↦ by
      have hnot : x ∉ ds := fun hxd ↦ hdisj x hxd x hx rfl; simp [hnot]
  rw [← List.filter_reverse, hrev, List.filter_append, hds_nil, hstk_eq, List.nil_append]

private lemma arrivedAtDest_isWellFormedOrders [DecidableEq O]
    {carried : List O} {vis₁ : FactoryVisit F O} {rest : RoutePlan F O}
    (hWF : RoutePlan.IsWellFormedOrders carried (vis₁ :: rest)) :
    RoutePlan.IsWellFormedOrders
      ((carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups) rest := by
  rw [RoutePlan.isWellFormedOrders_iff]
  have hc_nod := hWF.carried_nodup; have hp_nod := hWF.pickupOrderList_nodup
  have hd_nod := hWF.deliveryOrderList_nodup; have hdisj_cp := hWF.disjoint_carried_pickupOrderList
  rw [RoutePlan.pickupOrderList_cons, List.nodup_append] at hp_nod
  rw [RoutePlan.deliveryOrderList_cons, List.nodup_append] at hd_nod
  rw [RoutePlan.pickupOrderList_cons] at hdisj_cp
  refine ⟨?_, hp_nod.2.1, hd_nod.2.1, ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hc_nod.filter _, hp_nod.1, fun o₁ ho₁ o₂ ho₂ heq ↦ ?_⟩
    exact hdisj_cp (List.mem_of_mem_filter ho₁) (List.mem_append_left _ (heq ▸ ho₂))
  · intro o hoc hop
    rcases List.mem_append.mp hoc with ho_filt | ho_vis₁
    · exact hdisj_cp (List.mem_of_mem_filter ho_filt) (List.mem_append_right _ hop)
    · exact hp_nod.2.2 o ho_vis₁ o hop rfl
  · intro o; rw [RoutePlan.mem_servedOrderList_iff, List.mem_append, List.mem_filter]; constructor
    · intro hod
      have ho_not_d1 : o ∉ vis₁.deliveries := fun hd1 ↦ hd_nod.2.2 o hd1 o hod rfl
      have hserv := (hWF.delivery_mem_iff_served o).mp
        (by rw [RoutePlan.deliveryOrderList_cons]; exact List.mem_append_right _ hod)
      rw [RoutePlan.mem_servedOrderList_iff, RoutePlan.pickupOrderList_cons,
        List.mem_append] at hserv
      rcases hserv with ho_c | (ho_p1 | ho_pr)
      · exact Or.inl (Or.inl ⟨ho_c, by simp [ho_not_d1]⟩)
      · exact Or.inl (Or.inr ho_p1)
      · exact Or.inr ho_pr
    · rintro ((⟨ho_c, ho_not⟩ | ho_p1) | ho_pr)
      · have hdel := (hWF.delivery_mem_iff_served o).mpr
          (by rw [RoutePlan.mem_servedOrderList_iff]; exact Or.inl ho_c)
        rw [RoutePlan.deliveryOrderList_cons, List.mem_append] at hdel
        exact hdel.resolve_left (by simpa using ho_not)
      · obtain ⟨j₂, hj₂, hlt, hod⟩ :=
          hWF.pickup_lt_delivery (j₁ := 0) (by simp) (by simpa using ho_p1)
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlt) with ⟨j₂', rfl⟩
        rw [RoutePlan.mem_deliveryOrderList_iff]
        exact ⟨rest[j₂']'(Nat.succ_lt_succ_iff.mp hj₂), List.getElem_mem _, by simpa using hod⟩
      · rcases (RoutePlan.mem_pickupOrderList_iff rest o).mp ho_pr with ⟨vis, hvis, ho_vis⟩
        rcases List.mem_iff_getElem.mp hvis with ⟨j₁', hj₁', rfl⟩
        obtain ⟨j₂, hj₂, hlt, hod⟩ :=
          hWF.pickup_lt_delivery (j₁ := j₁' + 1) (Nat.succ_lt_succ hj₁') (by simpa using ho_vis)
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : j₂ ≠ 0) with ⟨j₂', rfl⟩
        rw [RoutePlan.mem_deliveryOrderList_iff]
        exact ⟨rest[j₂']'(Nat.succ_lt_succ_iff.mp hj₂), List.getElem_mem _, by simpa using hod⟩
  · intro j₁ hj₁ o ho
    obtain ⟨j₂, hj₂, hlt, hod⟩ :=
      hWF.pickup_lt_delivery (j₁ := j₁ + 1) (Nat.succ_lt_succ hj₁) (by simpa using ho)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j₂ ≠ 0) with ⟨j₂', rfl⟩
    exact ⟨j₂', Nat.succ_lt_succ_iff.mp hj₂, Nat.succ_lt_succ_iff.mp hlt, by simpa using hod⟩

private lemma transitionVehicle_cases [DecidableEq O] (vs : VehicleStatus F O) (τ_next : ℝ)
    (θx : RoutePlan F O) :
    (classifyTransition vs τ_next θx ≠ .arrivedAtDest ∧
        (transitionVehicle vs τ_next θx).carried = vs.carried ∧
        (transitionVehicle vs τ_next θx).plan = θx) ∨
      (∃ vis₁ rest, vs.curr = none ∧ θx = vis₁ :: rest ∧ vis₁.arrivalTime ≤ τ_next ∧
        classifyTransition vs τ_next θx = .arrivedAtDest ∧
        transitionVehicle vs τ_next θx = ⟨some (vis₁.factory, vis₁.departureTime),
          (vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups, rest⟩) := by
  cases hcurr : vs.curr with
  | some p =>
      by_cases hlt : τ_next < p.2
      · left; simp [classifyTransition_stayAtFactory hcurr hlt θx,
          transitionVehicle_stayAtFactory hcurr hlt θx]
      · cases θx with
        | nil => left; simp [classifyTransition_parkIdle hcurr (not_lt.mp hlt),
            transitionVehicle_parkIdle hcurr (not_lt.mp hlt)]
        | cons vis₁ rest => left; simp [classifyTransition_departToNext hcurr (not_lt.mp hlt),
            transitionVehicle_departToNext hcurr (not_lt.mp hlt)]
  | none =>
      cases θx with
      | nil => left; simp [classifyTransition_stillEnRoute_nil τ_next hcurr,
          transitionVehicle_stillEnRoute_nil τ_next hcurr]
      | cons vis₁ rest =>
          by_cases hlt : τ_next < vis₁.arrivalTime
          · left; simp [classifyTransition_stillEnRoute hcurr vis₁ rest hlt,
              transitionVehicle_stillEnRoute hcurr vis₁ rest hlt]
          · right; exact ⟨vis₁, rest, rfl, rfl, not_lt.mp hlt,
              classifyTransition_arrivedAtDest hcurr vis₁ rest (not_lt.mp hlt),
              transitionVehicle_arrivedAtDest hcurr vis₁ rest (not_lt.mp hlt)⟩

/-- Well-formedness of `(carried, plan)` is preserved across every Appendix C transition case. -/
theorem transitionVehicle_isWellFormedOrders [DecidableEq O]
    (vs : VehicleStatus F O) (τ_next : ℝ) (θx : RoutePlan F O)
    (hWF : RoutePlan.IsWellFormedOrders vs.carried θx) :
    RoutePlan.IsWellFormedOrders
      (transitionVehicle vs τ_next θx).carried (transitionVehicle vs τ_next θx).plan := by
  rcases transitionVehicle_cases vs τ_next θx with ⟨_, hc, hp⟩ | ⟨_, _, _, rfl, _, _, heq⟩
  · rwa [hc, hp]
  · rw [heq]; exact arrivedAtDest_isWellFormedOrders hWF

/-- **Transition LIFO stack invariant**: if `(vs.carried, θx)` has well-formed orders and
`runLifoStack vs.carried.reverse (RoutePlan.eventsOf θx) = some []`, then after transitioning to
`τ_next`, the updated `(carried', plan')` still empties the LIFO stack machine. -/
theorem transitionVehicle_stack_invariant [DecidableEq O]
    (vs : VehicleStatus F O) (τ_next : ℝ) (θx : RoutePlan F O)
    (hWF : RoutePlan.IsWellFormedOrders vs.carried θx)
    (hStack : runLifoStack vs.carried.reverse (RoutePlan.eventsOf θx) = some []) :
    runLifoStack (transitionVehicle vs τ_next θx).carried.reverse
      (RoutePlan.eventsOf (transitionVehicle vs τ_next θx).plan) = some [] := by
  rcases transitionVehicle_cases vs τ_next θx with ⟨_, hc, hp⟩ | ⟨vis₁, _, _, rfl, _, _, heq⟩
  · rwa [hc, hp]
  · rw [heq]; dsimp only
    rw [RoutePlan.eventsOf_cons, FactoryVisit.eventsOf_def, runLifoStack_append,
      runLifoStack_append] at hStack
    cases hd : runLifoStack vs.carried.reverse (vis₁.deliveries.map SignedOrder.delivery) with
    | none => rw [hd, Option.bind_none, Option.bind_none] at hStack; cases hStack
    | some stk₁ =>
        rw [hd, Option.bind_some, runLifoStack_map_pickup, Option.bind_some] at hStack
        have hfilt := filter_notMem_reverse_eq hWF.carried_nodup
          (runLifoStack_map_delivery_eq vis₁.deliveries hd)
        rwa [List.reverse_append, hfilt]

/-- Position-based LIFO feasibility is preserved across every Appendix C vehicle transition. -/
theorem transitionVehicle_isLifoPosition [DecidableEq O]
    (vs : VehicleStatus F O) (τ_next : ℝ) (θx : RoutePlan F O)
    (hWF : RoutePlan.IsWellFormedOrders vs.carried θx)
    (hlifo : IsLifoPosition (RoutePlan.unsignedSeq vs.carried θx)
      (RoutePlan.unsignedSeq vs.carried θx).toFinset) :
    IsLifoPosition (RoutePlan.unsignedSeq (transitionVehicle vs τ_next θx).carried
        (transitionVehicle vs τ_next θx).plan)
      (RoutePlan.unsignedSeq (transitionVehicle vs τ_next θx).carried
        (transitionVehicle vs τ_next θx).plan).toFinset := by
  rw [RoutePlan.isLifoPosition_iff_runLifoStack
    (transitionVehicle_isWellFormedOrders vs τ_next θx hWF)]
  exact transitionVehicle_stack_invariant vs τ_next θx hWF
    ((RoutePlan.isLifoPosition_iff_runLifoStack hWF).mp hlifo)

/-- Capacity feasibility is preserved across every Appendix C vehicle transition when the LIFO stack
accepts `θx`. -/
theorem transitionVehicle_satisfiesCapacity [DecidableEq O]
    (inst : RoutingInstance F O V) (vs : VehicleStatus F O) (τ_next : ℝ) (θx : RoutePlan F O)
    (hWF : RoutePlan.IsWellFormedOrders vs.carried θx)
    (hStack : runLifoStack vs.carried.reverse (RoutePlan.eventsOf θx) = some [])
    (hcap : RoutePlan.SatisfiesCapacity inst vs.carried θx) :
    RoutePlan.SatisfiesCapacity inst
      (transitionVehicle vs τ_next θx).carried (transitionVehicle vs τ_next θx).plan := by
  rcases transitionVehicle_cases vs τ_next θx with ⟨_, hc, hp⟩ | ⟨vis₁, rest, _, rfl, _, _, heq⟩
  · rwa [hc, hp]
  · rw [heq]; dsimp only
    rw [RoutePlan.eventsOf_cons, FactoryVisit.eventsOf_def, runLifoStack_append,
      runLifoStack_append] at hStack
    cases hd : runLifoStack vs.carried.reverse (vis₁.deliveries.map SignedOrder.delivery) with
    | none => rw [hd, Option.bind_none, Option.bind_none] at hStack; cases hStack
    | some stk₁ =>
        have hrev := runLifoStack_map_delivery_eq vis₁.deliveries hd
        have hfilt := filter_notMem_reverse_eq hWF.carried_nodup hrev
        have hq_filt : orderListQuantity inst (vs.carried.filter (· ∉ vis₁.deliveries)) =
            orderListQuantity inst vs.carried - orderListQuantity inst vis₁.deliveries := by
          have h1 := orderListQuantity_perm inst
            (List.reverse_perm (vs.carried.filter (· ∉ vis₁.deliveries)))
          have h2 := orderListQuantity_perm inst (List.reverse_perm vs.carried)
          rw [hfilt] at h1; rw [hrev, orderListQuantity_append] at h2; linarith
        have hq_carried :
            orderListQuantity inst ((vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups) =
              RoutePlan.prefixLoad inst vs.carried (vis₁ :: rest) 1 := by
          rw [orderListQuantity_append, hq_filt, RoutePlan.prefixLoad_def,
            List.take_succ_cons, List.take_zero, List.map_singleton, List.sum_singleton,
            RoutePlan.visitLoadDelta_def]
          ring
        have hprefix : ∀ ℓ, RoutePlan.prefixLoad inst
            ((vs.carried.filter (· ∉ vis₁.deliveries)) ++ vis₁.pickups) rest ℓ =
              RoutePlan.prefixLoad inst vs.carried (vis₁ :: rest) (ℓ + 1) := by
          intro ℓ
          rw [RoutePlan.prefixLoad_def, hq_carried, RoutePlan.prefixLoad_def,
            RoutePlan.prefixLoad_def]
          simp only [List.take_succ_cons, List.take_zero, List.map_nil, List.sum_nil,
            List.map_cons, List.sum_cons]
          ring
        rw [RoutePlan.satisfiesCapacity_iff] at hcap ⊢
        refine ⟨hq_carried ▸ hcap.2 1 (by simp), fun ℓ hℓ ↦ ?_⟩
        rw [hprefix ℓ]; exact hcap.2 (ℓ + 1) (by simpa using Nat.succ_le_succ hℓ)

/-- Mutual compatibility across the fleet is preserved by `transitionState`. -/
theorem transitionState_mutuallyCompatible [DecidableEq O] [Fintype O] [Fintype V]
    (inst : RoutingInstance F O V) (Δ : ℝ) (s : SDPState F O V) {x : Action F O V}
    (hcomp : IsMutuallyCompatiblePlans (fun v ↦ (s.vehicles v).carried) x) :
    IsMutuallyCompatiblePlans
      (fun v ↦ ((transitionState inst Δ s x).vehicles v).carried)
      (fun v ↦ ((transitionState inst Δ s x).vehicles v).plan) := by
  rw [isMutuallyCompatiblePlans_iff] at hcomp ⊢
  intro v w hne o hov how
  have hsub : ∀ u, o ∈ RoutePlan.servedOrderList
      (transitionVehicle (s.vehicles u) (s.time + Δ) (x u)).carried
      (transitionVehicle (s.vehicles u) (s.time + Δ) (x u)).plan →
      o ∈ RoutePlan.servedOrderList (s.vehicles u).carried (x u) := by
    intro u hu
    rcases transitionVehicle_cases (s.vehicles u) (s.time + Δ) (x u) with
      ⟨_, hc, hp⟩ | ⟨vis₁, rest, _, hxu, _, _, heq⟩
    · rw [hc, hp] at hu; exact hu
    · rw [heq] at hu
      rw [hxu, RoutePlan.mem_servedOrderList_iff, RoutePlan.pickupOrderList_cons, List.mem_append]
      rw [RoutePlan.mem_servedOrderList_iff, List.mem_append] at hu
      rcases hu with (hu_f | hu_p1) | hu_pr
      · exact Or.inl (List.mem_of_mem_filter hu_f)
      · exact Or.inr (Or.inl hu_p1)
      · exact Or.inr (Or.inr hu_pr)
  exact hcomp v w hne (hsub v hov) (hsub w how)

private lemma notMem_pickupOrderList_plan_of_mem_vehiclePickedUp [DecidableEq O]
    {vs : VehicleStatus F O} {τ_next : ℝ} {θx : RoutePlan F O}
    (hnod : (RoutePlan.pickupOrderList θx).Nodup) {o : O}
    (ho_pu : o ∈ vehiclePickedUpAtTransition vs τ_next θx) :
    o ∉ RoutePlan.pickupOrderList (transitionVehicle vs τ_next θx).plan := by
  rcases transitionVehicle_cases vs τ_next θx with
    ⟨hnot, _, _⟩ | ⟨vis₁, rest, hcurr, rfl, hle, _, heq⟩
  · rw [vehiclePickedUpAtTransition_def] at ho_pu
    cases hc : classifyTransition vs τ_next θx <;> rw [hc] at ho_pu
    · cases θx <;> simp at ho_pu
    · cases θx <;> simp at ho_pu
    · cases θx <;> simp at ho_pu
    · cases θx <;> simp at ho_pu
    · exact absurd hc hnot
  · rw [vehiclePickedUpAtTransition_arrivedAtDest hcurr vis₁ rest hle, List.mem_toFinset] at ho_pu
    rw [heq]; dsimp only; rw [RoutePlan.pickupOrderList_cons, List.nodup_append] at hnod
    intro ho_rest; exact hnod.2.2 o ho_pu o ho_rest rfl

/-- Every pickup remaining in a transitioned vehicle plan belongs to the transitioned
unprocessed order pool when `x` is a feasible action. -/
theorem transitionState_isAvailablePickups [DecidableEq O] [Fintype O] [Fintype V]
    {inst : RoutingInstance F O V} (Δ : ℝ) {s : SDPState F O V} {x : Action F O V}
    {waiting : V → List ℝ} (hfeas : IsFeasibleAction inst s x waiting) (v : V) :
    RoutePlan.IsAvailablePickups (transitionState inst Δ s x).unprocessed
      ((transitionState inst Δ s x).vehicles v).plan := by
  rw [RoutePlan.isAvailablePickups_iff, transitionState_vehicles, transitionState_unprocessed]
  intro o ho
  have hsub_pick : o ∈ RoutePlan.pickupOrderList (x v) := by
    rcases transitionVehicle_cases (s.vehicles v) (s.time + Δ) (x v) with
      ⟨_, _, hp⟩ | ⟨vis₁, rest, _, hxv, _, _, heq⟩
    · rwa [← hp]
    · rw [heq] at ho; rw [hxv, RoutePlan.pickupOrderList_cons]; exact List.mem_append_right _ ho
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hfeas.availablePickups v o hsub_pick, ?_⟩)
  rw [Finset.mem_biUnion]; rintro ⟨w, _, hw⟩
  by_cases hvw : v = w
  · subst hvw
    exact notMem_pickupOrderList_plan_of_mem_vehiclePickedUp
      (hfeas.wellFormedOrders v).pickupOrderList_nodup hw ho
  · exact hfeas.mutuallyCompatible v w hvw
      ((RoutePlan.mem_servedOrderList_iff _ _ _).mpr (Or.inr hsub_pick))
      ((RoutePlan.mem_servedOrderList_iff _ _ _).mpr
        (Or.inr (mem_pickupOrderList_of_mem_vehiclePickedUp hw)))

end StateTransitions

end Papers.arxiv_2405_01915
