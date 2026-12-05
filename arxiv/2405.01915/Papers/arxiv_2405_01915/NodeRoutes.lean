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

public import Papers.arxiv_2405_01915.LifoSplice
public import Papers.arxiv_2405_01915.RouteFeasibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Node-Sequence Routes, Order Insertion, and Construction Heuristic

Formalization of the node-sequence route representation, list slice and insertion operations,
LIFO-preserving order insertion, estimated order delay, urgent/non-urgent order partitioning,
epoch route reconstruction, and cheapest feasible candidate selection from Markó Horváth,
Tamás Kis, and Péter Györgyi, *A cost function approximation method for dynamic vehicle routing
with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Node-sequence routes**: `Papers.arxiv_2405_01915.RouteNode`,
  `Papers.arxiv_2405_01915.NodeRoute`, `Papers.arxiv_2405_01915.NodeRoute.events`,
  `Papers.arxiv_2405_01915.FactoryVisit.toRouteNodes`,
  `Papers.arxiv_2405_01915.RoutePlan.toNodeRoute`,
  `Papers.arxiv_2405_01915.RoutePlan.toNodeRoute_events`,
  `Papers.arxiv_2405_01915.NodeRoute.IsLifoFeasible`,
  `Papers.arxiv_2405_01915.figExRoute`,
  `Papers.arxiv_2405_01915.figExRoute_isLifoFeasible`.
- **Insertion & construction heuristic**: `Papers.arxiv_2405_01915.insertAt`,
  `Papers.arxiv_2405_01915.insertSegAt`, `Papers.arxiv_2405_01915.perm_insertSegAt`,
  `Papers.arxiv_2405_01915.removeSlice`,
  `Papers.arxiv_2405_01915.eq_take_append_slice_append_drop`,
  `Papers.arxiv_2405_01915.perm_insertSegAt_removeSlice`,
  `Papers.arxiv_2405_01915.insertOrderNodes`,
  `Papers.arxiv_2405_01915.insertOrderNodes_adj_isLifoFeasible`,
  `Papers.arxiv_2405_01915.estimatedDelay`,
  `Papers.arxiv_2405_01915.estimatedDelay_antitone_time`,
  `Papers.arxiv_2405_01915.urgentOrders`, `Papers.arxiv_2405_01915.nonUrgentOrders`,
  `Papers.arxiv_2405_01915.urgentOrders_union_nonUrgentOrders`,
  `Papers.arxiv_2405_01915.urgentOrders_disjoint_nonUrgentOrders`,
  `Papers.arxiv_2405_01915.reconstructNodes`,
  `Papers.arxiv_2405_01915.reconstructNodes_no_delivered`,
  `Papers.arxiv_2405_01915.bestCandidateBy`,
  `Papers.arxiv_2405_01915.bestCandidateBy_eq_none_iff`,
  `Papers.arxiv_2405_01915.bestCandidateBy_spec`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 4.2 (`\label{sec:method}`, lines 857–939): node-sequence route representation
  (`\label{fig:ex:route}`, `figExRoute`) and order insertion (`insertOrderNodes`).
- Section 4.2.1 (`\label{sec:initsol}`, lines 940–957): route reconstruction
  (`reconstructNodes`), estimated delay (`estimatedDelay`), urgent/non-urgent partition
  (`urgentOrders`, `nonUrgentOrders`), and cheapest feasible selection (`bestCandidateBy`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section NodeSequenceRoutes
variable {F O : Type*}
/-- A single node in the node-sequence route representation, pairing a signed order event with
the factory where it takes place. -/
@[ext] structure RouteNode (F O : Type*) where
  /-- Signed event (`pickup o` or `delivery o`) executed at this node. -/
  event : SignedOrder O
  /-- Factory where the event takes place. -/
  factory : F
  deriving DecidableEq, Repr
/-- Node-sequence representation of a single vehicle's route, recording the currently carried
orders (sorted in loading order) together with the sequence of future pickup/delivery nodes. -/
@[ext] structure NodeRoute (F O : Type*) where
  /-- Orders already carried on the vehicle in loading order. -/
  carried : List O
  /-- Planned sequence of pickup and delivery nodes. -/
  nodes : List (RouteNode F O)
  deriving DecidableEq, Repr
/-- Signed event sequence extracted from a `NodeRoute`. -/
def NodeRoute.events (r : NodeRoute F O) : List (SignedOrder O) := r.nodes.map RouteNode.event
/-- Definitional unfolding of `NodeRoute.events`. -/
theorem NodeRoute.events_def (r : NodeRoute F O) : r.events = r.nodes.map RouteNode.event := rfl
@[simp] theorem NodeRoute.carried_mk (carried : List O) (nodes : List (RouteNode F O)) :
    (NodeRoute.mk carried nodes).carried = carried := rfl
@[simp, grind =] theorem NodeRoute.events_mk (carried : List O) (nodes : List (RouteNode F O)) :
    (NodeRoute.mk carried nodes).events = nodes.map RouteNode.event := rfl
/-- Converts a `FactoryVisit` into its sequence of pickup/delivery `RouteNode`s at `vis.factory`. -/
def FactoryVisit.toRouteNodes (vis : FactoryVisit F O) : List (RouteNode F O) :=
  vis.eventsOf.map fun ev ↦ ⟨ev, vis.factory⟩
/-- Definitional unfolding of `FactoryVisit.toRouteNodes`. -/
theorem FactoryVisit.toRouteNodes_def (vis : FactoryVisit F O) :
    vis.toRouteNodes = vis.eventsOf.map fun ev ↦ ⟨ev, vis.factory⟩ := rfl
@[simp, grind =] theorem FactoryVisit.toRouteNodes_map_event (vis : FactoryVisit F O) :
    vis.toRouteNodes.map RouteNode.event = vis.eventsOf := by
  rw [FactoryVisit.toRouteNodes_def, List.map_map]
  have hc : RouteNode.event ∘ (fun ev : SignedOrder O ↦ RouteNode.mk ev vis.factory) = id :=
    funext fun _ ↦ rfl
  rw [hc, List.map_id]
/-- Converts a `RoutePlan` with carried order list `carried` into the equivalent `NodeRoute`
representation. -/
def RoutePlan.toNodeRoute (carried : List O) (θ : RoutePlan F O) : NodeRoute F O :=
  ⟨carried, θ.flatMap FactoryVisit.toRouteNodes⟩
/-- Definitional unfolding of `RoutePlan.toNodeRoute`. -/
theorem RoutePlan.toNodeRoute_def (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.toNodeRoute carried θ = ⟨carried, θ.flatMap FactoryVisit.toRouteNodes⟩ := rfl
@[simp, grind =] theorem RoutePlan.toNodeRoute_carried (carried : List O) (θ : RoutePlan F O) :
    (RoutePlan.toNodeRoute carried θ).carried = carried := rfl
/-- The signed event sequence of `RoutePlan.toNodeRoute carried θ` equals
`RoutePlan.eventsOf θ`. -/
@[simp, grind =] theorem RoutePlan.toNodeRoute_events (carried : List O) (θ : RoutePlan F O) :
    (RoutePlan.toNodeRoute carried θ).events = RoutePlan.eventsOf θ := by
  rw [RoutePlan.toNodeRoute_def, NodeRoute.events_mk, List.map_flatMap, RoutePlan.eventsOf_def]
  congr 1; funext vis; exact vis.toRouteNodes_map_event
/-- LIFO feasibility predicate on a `NodeRoute`: well-formedness of `(r.carried, r.events)`
together with position-based LIFO feasibility on `fullUnsignedTrace r.carried r.events`. -/
def NodeRoute.IsLifoFeasible [DecidableEq O] (r : NodeRoute F O) : Prop :=
  IsWellFormedSignedTrace r.carried r.events ∧
    IsLifoPosition (fullUnsignedTrace r.carried r.events)
      (fullUnsignedTrace r.carried r.events).toFinset
/-- Definitional unfolding of `NodeRoute.IsLifoFeasible`. -/
theorem NodeRoute.isLifoFeasible_def [DecidableEq O] (r : NodeRoute F O) :
    r.IsLifoFeasible = (IsWellFormedSignedTrace r.carried r.events ∧
      IsLifoPosition (fullUnsignedTrace r.carried r.events)
        (fullUnsignedTrace r.carried r.events).toFinset) := rfl
@[simp, grind =] theorem NodeRoute.isLifoFeasible_iff [DecidableEq O] (r : NodeRoute F O) :
    r.IsLifoFeasible ↔ (IsWellFormedSignedTrace r.carried r.events ∧
      IsLifoPosition (fullUnsignedTrace r.carried r.events)
        (fullUnsignedTrace r.carried r.events).toFinset) := Iff.rfl
/-- Stack-machine characterization of `NodeRoute.IsLifoFeasible`. -/
theorem NodeRoute.isLifoFeasible_iff_runLifoStack [DecidableEq O] (r : NodeRoute F O) :
    r.IsLifoFeasible ↔ IsWellFormedSignedTrace r.carried r.events ∧
      runLifoStack r.carried.reverse r.events = some [] := by
  rw [NodeRoute.isLifoFeasible_iff]
  exact and_congr_right fun hWF ↦ isLifoPosition_iff_runLifoStack r.carried r.events hWF
/-- Converting a well-formed, LIFO-feasible `RoutePlan` yields a LIFO-feasible `NodeRoute`. -/
theorem RoutePlan.toNodeRoute_isLifoFeasible [DecidableEq O] {carried : List O}
    {θ : RoutePlan F O} (hWF : RoutePlan.IsWellFormedOrders carried θ)
    (hlifo : IsLifoPosition (RoutePlan.unsignedSeq carried θ)
      (RoutePlan.unsignedSeq carried θ).toFinset) :
    (RoutePlan.toNodeRoute carried θ).IsLifoFeasible := by
  rw [NodeRoute.isLifoFeasible_iff, RoutePlan.toNodeRoute_carried, RoutePlan.toNodeRoute_events,
    fullUnsignedTrace_eventsOf]
  exact ⟨hWF.toWellFormedSignedTrace, hlifo⟩
/-- The vehicle route from Figure 3, carrying `o₂` and visiting
`(o₂⁻, f₃), (o₃⁺, f₆), (o₄⁺, f₄), (o₄⁻, f₅), (o₃⁻, f₅)`. -/
def figExRoute : NodeRoute (Fin 7) (Fin 5) :=
  ⟨[2], [⟨.delivery 2, 3⟩, ⟨.pickup 3, 6⟩, ⟨.pickup 4, 4⟩, ⟨.delivery 4, 5⟩, ⟨.delivery 3, 5⟩]⟩
/-- Definitional unfolding of `figExRoute`. -/
theorem figExRoute_def : figExRoute =
    ⟨[2], [⟨.delivery 2, 3⟩, ⟨.pickup 3, 6⟩, ⟨.pickup 4, 4⟩,
      ⟨.delivery 4, 5⟩, ⟨.delivery 3, 5⟩]⟩ := rfl
/-- The Figure 3 node-sequence route satisfies `NodeRoute.IsLifoFeasible`. -/
theorem figExRoute_isLifoFeasible : figExRoute.IsLifoFeasible := by
  rw [NodeRoute.isLifoFeasible_iff_runLifoStack, figExRoute_def, NodeRoute.events_mk]
  refine ⟨?_, by decide⟩
  rw [isWellFormedSignedTrace_iff]; refine ⟨by decide, by decide, fun o ho ↦ ?_⟩
  fin_cases o <;> simp_all [fullSignedTrace_def]
end NodeSequenceRoutes
section InsertionAndConstructionHeuristic
section ListSliceOperations
variable {α : Type*}
/-- Inserts `x` at index `idx` into `xs` (clamped at `xs.length` when `xs.length ≤ idx`). -/
def insertAt (idx : ℕ) (x : α) (xs : List α) : List α := xs.take idx ++ [x] ++ xs.drop idx
/-- Definitional unfolding of `insertAt`. -/
theorem insertAt_def (idx : ℕ) (x : α) (xs : List α) :
    insertAt idx x xs = xs.take idx ++ [x] ++ xs.drop idx := rfl
/-- Inserts a contiguous segment `seg` at index `idx` into `xs`. -/
def insertSegAt (idx : ℕ) (seg xs : List α) : List α := xs.take idx ++ seg ++ xs.drop idx
/-- Definitional unfolding of `insertSegAt`. -/
theorem insertSegAt_def (idx : ℕ) (seg xs : List α) :
    insertSegAt idx seg xs = xs.take idx ++ seg ++ xs.drop idx := rfl
/-- Singleton insertion coincides with inserting a length-`1` segment. -/
theorem insertAt_eq_insertSegAt (idx : ℕ) (x : α) (xs : List α) :
    insertAt idx x xs = insertSegAt idx [x] xs := rfl
@[simp, grind =] theorem map_insertSegAt {β : Type*} (f : α → β) (idx : ℕ) (seg xs : List α) :
    (insertSegAt idx seg xs).map f = insertSegAt idx (seg.map f) (xs.map f) := by
  simp [insertSegAt_def, List.map_take, List.map_drop]
@[simp, grind =] theorem map_insertAt {β : Type*} (f : α → β) (idx : ℕ) (x : α) (xs : List α) :
    (insertAt idx x xs).map f = insertAt idx (f x) (xs.map f) := map_insertSegAt f idx [x] xs
@[simp, grind =] theorem length_insertSegAt (idx : ℕ) (seg xs : List α) :
    (insertSegAt idx seg xs).length = xs.length + seg.length := by
  rw [insertSegAt_def, List.length_append, List.length_append, List.length_take, List.length_drop]
  omega
@[simp, grind =] theorem length_insertAt (idx : ℕ) (x : α) (xs : List α) :
    (insertAt idx x xs).length = xs.length + 1 := length_insertSegAt idx [x] xs
/-- Inserting `seg` at `idx` yields a permutation of `seg ++ xs`. -/
theorem perm_insertSegAt (idx : ℕ) (seg xs : List α) :
    (insertSegAt idx seg xs).Perm (seg ++ xs) := by
  rw [insertSegAt_def]
  have h1 : (xs.take idx ++ seg ++ xs.drop idx).Perm (seg ++ (xs.take idx ++ xs.drop idx)) := by
    rw [List.append_assoc]; exact List.perm_append_comm_assoc (xs.take idx) seg (xs.drop idx)
  simpa [List.take_append_drop] using h1
/-- Removes a contiguous slice of length `k` starting at index `i` from `xs`. -/
def removeSlice (i k : ℕ) (xs : List α) : List α := xs.take i ++ xs.drop (i + k)
/-- Definitional unfolding of `removeSlice`. -/
theorem removeSlice_def (i k : ℕ) (xs : List α) :
    removeSlice i k xs = xs.take i ++ xs.drop (i + k) := rfl
@[simp, grind =] theorem map_removeSlice {β : Type*} (f : α → β) (i k : ℕ) (xs : List α) :
    (removeSlice i k xs).map f = removeSlice i k (xs.map f) := by
  simp [removeSlice_def, List.map_take, List.map_drop]
/-- Decomposition of `xs` around the slice `(xs.drop i).take k`. -/
theorem eq_take_append_slice_append_drop (i k : ℕ) (xs : List α) :
    xs = xs.take i ++ (xs.drop i).take k ++ xs.drop (i + k) := by
  have h1 : (xs.drop i).take k ++ xs.drop (i + k) = xs.drop i := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [List.append_assoc, h1, List.take_append_drop]
/-- Removing the slice `(i, k)` and inserting it at `p` yields a permutation of `xs`. -/
theorem perm_insertSegAt_removeSlice (i k p : ℕ) (xs : List α) :
    (insertSegAt p ((xs.drop i).take k) (removeSlice i k xs)).Perm xs := by
  have h2 : (((xs.drop i).take k) ++ removeSlice i k xs).Perm xs := by
    rw [removeSlice_def]; conv_rhs => rw [eq_take_append_slice_append_drop i k xs]
    rw [List.append_assoc]
    exact (List.perm_append_comm_assoc (xs.take i) ((xs.drop i).take k) (xs.drop (i + k))).symm
  exact (perm_insertSegAt p ((xs.drop i).take k) (removeSlice i k xs)).trans h2
end ListSliceOperations

/-- Inserts pickup node `(o⁺, fp)` at index `i` and delivery node `(o⁻, fd)` at index `j`
into route `r`. -/
def insertOrderNodes {F O : Type*} (o : O) (fp fd : F) (i j : ℕ)
    (r : NodeRoute F O) : NodeRoute F O :=
  ⟨r.carried, insertAt j ⟨.delivery o, fd⟩ (insertAt i ⟨.pickup o, fp⟩ r.nodes)⟩

/-- Definitional unfolding of `insertOrderNodes`. -/
theorem insertOrderNodes_def {F O : Type*} (o : O) (fp fd : F) (i j : ℕ) (r : NodeRoute F O) :
    insertOrderNodes o fp fd i j r =
      ⟨r.carried, insertAt j ⟨.delivery o, fd⟩ (insertAt i ⟨.pickup o, fp⟩ r.nodes)⟩ := rfl
@[simp, grind =] theorem insertOrderNodes_carried {F O : Type*} (o : O) (fp fd : F) (i j : ℕ)
    (r : NodeRoute F O) : (insertOrderNodes o fp fd i j r).carried = r.carried := rfl
@[simp, grind =] theorem insertOrderNodes_events {F O : Type*} (o : O) (fp fd : F) (i j : ℕ)
    (r : NodeRoute F O) : (insertOrderNodes o fp fd i j r).events =
      insertAt j (.delivery o) (insertAt i (.pickup o) r.events) := by
  simp [insertOrderNodes_def, NodeRoute.events_def]

/-- Inserting a fresh order adjacently (`j = i + 1` with `i ≤ r.nodes.length`) preserves
`NodeRoute.IsLifoFeasible`. -/
theorem insertOrderNodes_adj_isLifoFeasible {F O : Type*} [DecidableEq O] {o : O} (fp fd : F)
    {i : ℕ} {r : NodeRoute F O} (hr : r.IsLifoFeasible) (hi : i ≤ r.nodes.length)
    (ho : o ∉ fullUnsignedTrace r.carried r.events) :
    (insertOrderNodes o fp fd i (i + 1) r).IsLifoFeasible := by
  have hlen : i ≤ r.events.length := by simpa [NodeRoute.events_def] using hi
  have hlen_t : (r.events.take i).length = i := by simp [List.length_take, Nat.min_eq_left hlen]
  have htake : (insertAt i (.pickup o) r.events).take (i + 1) = r.events.take i ++ [.pickup o] := by
    rw [insertAt_def, List.take_append_of_le_length] <;> simp [hlen_t]
  have hdrop : (insertAt i (.pickup o) r.events).drop (i + 1) = r.events.drop i := by
    rw [insertAt_def, List.drop_append_of_le_length] <;> simp [hlen_t]
  have hev : (insertOrderNodes o fp fd i (i + 1) r).events =
      r.events.take i ++ [.pickup o, .delivery o] ++ r.events.drop i := by
    rw [insertOrderNodes_events, insertAt_def, htake, hdrop]; simp [List.append_assoc]
  rw [NodeRoute.isLifoFeasible_iff] at hr
  have htd : r.events.take i ++ r.events.drop i = r.events := List.take_append_drop i r.events
  have hWF : IsWellFormedSignedTrace r.carried (r.events.take i ++ r.events.drop i) :=
    htd.symm ▸ hr.1
  have hlifo : IsLifoPosition (fullUnsignedTrace r.carried (r.events.take i ++ r.events.drop i))
      (fullUnsignedTrace r.carried (r.events.take i ++ r.events.drop i)).toFinset :=
    htd.symm ▸ hr.2
  have hdisj : List.Disjoint ([.pickup o, .delivery o].map SignedOrder.orderOf)
      (fullUnsignedTrace r.carried (r.events.take i ++ r.events.drop i)) := by
    intro x hx hmem; simp only [List.map_cons, List.map_nil, SignedOrder.orderOf_pickup,
      SignedOrder.orderOf_delivery, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ho (htd ▸ hmem)
  rw [NodeRoute.isLifoFeasible_iff, insertOrderNodes_carried, hev]
  exact ⟨insert_balanced_isWellFormedSignedTrace r.carried (r.events.take i)
      [.pickup o, .delivery o] (r.events.drop i) hWF (isBalancedSignedSeq_single_pair o) hdisj,
    insert_balanced_isLifoPosition r.carried (r.events.take i) [.pickup o, .delivery o]
      (r.events.drop i) hWF hlifo (isBalancedSignedSeq_single_pair o) hdisj⟩

/-- Estimated delay `ed_{k,i} = (t^d_i - τ) - (h^{docking} + h^p_i + travel(f^p_i, f^d_i))`
of order `o` at decision time `τ` (Section 4.2.1). -/
noncomputable def estimatedDelay {F O V : Type*} (inst : RoutingInstance F O V) (τ : ℝ) (o : O) :
    ℝ :=
  ((inst.order o).dueDate - τ) - (inst.dockingTime + (inst.order o).loadTime +
    inst.travel (inst.order o).pickupFactory (inst.order o).deliveryFactory)

/-- Definitional unfolding of `estimatedDelay`. -/
theorem estimatedDelay_def {F O V : Type*} (inst : RoutingInstance F O V) (τ : ℝ) (o : O) :
    estimatedDelay inst τ o = ((inst.order o).dueDate - τ) - (inst.dockingTime +
      (inst.order o).loadTime +
      inst.travel (inst.order o).pickupFactory (inst.order o).deliveryFactory) := rfl

/-- Estimated delay is antitone in the decision time `τ`. -/
theorem estimatedDelay_antitone_time {F O V : Type*} (inst : RoutingInstance F O V)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (o : O) : estimatedDelay inst τ₂ o ≤ estimatedDelay inst τ₁ o := by
  rw [estimatedDelay_def, estimatedDelay_def]; linarith

/-- Urgent orders `\mathcal{U}_k = { o ∈ orders : ed_{k,o} ≤ U }`. -/
noncomputable def urgentOrders {F O V : Type*} (inst : RoutingInstance F O V)
    (τ U : ℝ) (orders : Finset O) : Finset O :=
  @Finset.filter O (fun o ↦ estimatedDelay inst τ o ≤ U) (Classical.decPred _) orders
/-- Definitional unfolding of `urgentOrders`. -/
theorem urgentOrders_def {F O V : Type*} (inst : RoutingInstance F O V)
    (τ U : ℝ) (orders : Finset O) : urgentOrders inst τ U orders =
      @Finset.filter O (fun o ↦ estimatedDelay inst τ o ≤ U) (Classical.decPred _) orders := rfl
@[simp, grind =] theorem mem_urgentOrders_iff {F O V : Type*} (inst : RoutingInstance F O V)
    (τ U : ℝ) (orders : Finset O) (o : O) :
    o ∈ urgentOrders inst τ U orders ↔ o ∈ orders ∧ estimatedDelay inst τ o ≤ U := by
  rw [urgentOrders_def, Finset.mem_filter]

/-- Non-urgent orders `\overline{\mathcal{U}}_k = orders \setminus \mathcal{U}_k`. -/
noncomputable def nonUrgentOrders {F O V : Type*} [DecidableEq O]
    (inst : RoutingInstance F O V) (τ U : ℝ) (orders : Finset O) : Finset O :=
  orders \ urgentOrders inst τ U orders
/-- Definitional unfolding of `nonUrgentOrders`. -/
theorem nonUrgentOrders_def {F O V : Type*} [DecidableEq O] (inst : RoutingInstance F O V)
    (τ U : ℝ) (orders : Finset O) :
    nonUrgentOrders inst τ U orders = orders \ urgentOrders inst τ U orders := rfl
@[simp, grind =] theorem mem_nonUrgentOrders_iff {F O V : Type*} [DecidableEq O]
    (inst : RoutingInstance F O V) (τ U : ℝ) (orders : Finset O) (o : O) :
    o ∈ nonUrgentOrders inst τ U orders ↔ o ∈ orders ∧ U < estimatedDelay inst τ o := by
  rw [nonUrgentOrders_def, Finset.mem_sdiff, mem_urgentOrders_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, lt_of_not_ge fun hle ↦ hn ⟨h, hle⟩⟩,
    fun ⟨h, hlt⟩ ↦ ⟨h, fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hlt⟩⟩
/-- Urgent and non-urgent orders partition the order pool `orders`. -/
theorem urgentOrders_union_nonUrgentOrders {F O V : Type*} [DecidableEq O]
    (inst : RoutingInstance F O V) (τ U : ℝ) (orders : Finset O) :
    urgentOrders inst τ U orders ∪ nonUrgentOrders inst τ U orders = orders := by
  rw [nonUrgentOrders_def]
  exact Finset.union_sdiff_of_subset (@Finset.filter_subset _ _ (Classical.decPred _) orders)
/-- Urgent and non-urgent orders are disjoint. -/
theorem urgentOrders_disjoint_nonUrgentOrders {F O V : Type*} [DecidableEq O]
    (inst : RoutingInstance F O V) (τ U : ℝ) (orders : Finset O) :
    Disjoint (urgentOrders inst τ U orders) (nonUrgentOrders inst τ U orders) := by
  rw [nonUrgentOrders_def]; exact Finset.disjoint_sdiff
/-- Reconstructs a `NodeRoute` for the next epoch by removing deliveries of already-fulfilled
orders (`delivered`), moving pickups of already-collected orders (`pickedUp \ delivered`) into
`carried`, and removing those collected pickups from `nodes`. -/
def reconstructNodes {F O : Type*} [DecidableEq O] (delivered pickedUp : Finset O)
    (r : NodeRoute F O) : NodeRoute F O :=
  ⟨r.carried.filter (fun o ↦ decide (o ∉ delivered)) ++ (r.nodes.filter fun n ↦ decide
      (n.event.isPickup = true ∧ n.event.orderOf ∈ pickedUp ∧ n.event.orderOf ∉ delivered)).map
      (fun n ↦ n.event.orderOf),
    r.nodes.filter fun n ↦ match n.event with
      | .pickup o => decide (o ∉ pickedUp ∧ o ∉ delivered)
      | .delivery o => decide (o ∉ delivered)⟩
/-- Definitional unfolding of `reconstructNodes`. -/
theorem reconstructNodes_def {F O : Type*} [DecidableEq O] (delivered pickedUp : Finset O)
    (r : NodeRoute F O) : reconstructNodes delivered pickedUp r =
      ⟨r.carried.filter (fun o ↦ decide (o ∉ delivered)) ++ (r.nodes.filter fun n ↦ decide
          (n.event.isPickup = true ∧ n.event.orderOf ∈ pickedUp ∧ n.event.orderOf ∉ delivered)).map
          (fun n ↦ n.event.orderOf),
        r.nodes.filter fun n ↦ match n.event with
          | .pickup o => decide (o ∉ pickedUp ∧ o ∉ delivered)
          | .delivery o => decide (o ∉ delivered)⟩ := rfl
/-- No fulfilled order appears in the reconstructed carried list or reconstructed nodes. -/
theorem reconstructNodes_no_delivered {F O : Type*} [DecidableEq O] (delivered pickedUp : Finset O)
    (r : NodeRoute F O) {o : O} (ho : o ∈ delivered) :
    o ∉ (reconstructNodes delivered pickedUp r).carried ∧
      ∀ n ∈ (reconstructNodes delivered pickedUp r).nodes, n.event.orderOf ≠ o := by
  rw [reconstructNodes_def]; dsimp only
  refine ⟨?_, fun n hn heq ↦ ?_⟩
  · rw [List.mem_append, List.mem_filter, List.mem_map]
    rintro (⟨_, hnd⟩ | ⟨n, hn, hno⟩)
    · exact absurd ho (by simpa using hnd)
    · exact absurd (hno ▸ ho) (decide_eq_true_iff.mp ((List.mem_filter.mp hn).2)).2.2
  · have hnd := (List.mem_filter.mp hn).2
    cases hev : n.event with
    | pickup x =>
      have hx : x = o := by simpa [hev] using heq
      rw [hev] at hnd; exact (decide_eq_true_iff.mp hnd).2 (hx ▸ ho)
    | delivery x =>
      have hx : x = o := by simpa [hev] using heq
      rw [hev] at hnd; exact (decide_eq_true_iff.mp hnd) (hx ▸ ho)
/-- Selects a feasible candidate minimizing `cost` from a finite candidate list `cands`,
returning `none` when no candidate satisfies `feas`. -/
noncomputable def bestCandidateBy {α : Type*} (feas : α → Prop) (cost : α → ℝ) :
    List α → Option α
  | [] => none
  | x :: xs => match bestCandidateBy feas cost xs with
      | none => @ite (Option α) (feas x) (Classical.propDecidable _) (some x) none
      | some y => @ite (Option α) (feas x ∧ cost x ≤ cost y) (Classical.propDecidable _)
          (some x) (some y)
/-- Definitional unfolding of `bestCandidateBy`. -/
theorem bestCandidateBy_def {α : Type*} (feas : α → Prop) (cost : α → ℝ) (cands : List α) :
    bestCandidateBy feas cost cands = match cands with
      | [] => none
      | x :: xs => match bestCandidateBy feas cost xs with
          | none => @ite (Option α) (feas x) (Classical.propDecidable _) (some x) none
          | some y => @ite (Option α) (feas x ∧ cost x ≤ cost y) (Classical.propDecidable _)
              (some x) (some y) := by cases cands <;> rfl
@[simp, grind =] theorem bestCandidateBy_nil {α : Type*} (feas : α → Prop) (cost : α → ℝ) :
    bestCandidateBy feas cost [] = none := rfl
@[simp, grind =] theorem bestCandidateBy_cons {α : Type*} (feas : α → Prop) (cost : α → ℝ)
    (x : α) (xs : List α) : bestCandidateBy feas cost (x :: xs) =
      match bestCandidateBy feas cost xs with
      | none => @ite (Option α) (feas x) (Classical.propDecidable _) (some x) none
      | some y => @ite (Option α) (feas x ∧ cost x ≤ cost y) (Classical.propDecidable _)
          (some x) (some y) := rfl
/-- `bestCandidateBy` returns `none` iff no element in `cands` satisfies `feas`. -/
theorem bestCandidateBy_eq_none_iff {α : Type*} (feas : α → Prop) (cost : α → ℝ)
    (cands : List α) : bestCandidateBy feas cost cands = none ↔ ∀ x ∈ cands, ¬ feas x := by
  induction cands with
  | nil => simp
  | cons a xs ih =>
    rw [bestCandidateBy_cons]; cases hrec : bestCandidateBy feas cost xs with
    | none =>
      dsimp only; split_ifs with ha
      · simp [ha]
      · simp only [true_iff]; exact fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) ((ih.mp hrec) x)
    | some y =>
      dsimp only; split_ifs with hcond <;> rw [false_iff] <;> push Not
      · exact ⟨a, List.mem_cons_self, hcond.1⟩
      · have hn : ¬ ∀ x ∈ xs, ¬ feas x := fun hall ↦ by rw [ih.mpr hall] at hrec; cases hrec
        push Not at hn; rcases hn with ⟨x, hx, hfx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
/-- Any candidate returned by `bestCandidateBy` belongs to `cands`, satisfies `feas`, and has
cost at most every feasible candidate in `cands`. -/
theorem bestCandidateBy_spec {α : Type*} (feas : α → Prop) (cost : α → ℝ)
    {cands : List α} {x : α} (h : bestCandidateBy feas cost cands = some x) :
    x ∈ cands ∧ feas x ∧ ∀ y ∈ cands, feas y → cost x ≤ cost y := by
  induction cands generalizing x with
  | nil => simp at h
  | cons a xs ih =>
    rw [bestCandidateBy_cons] at h; cases hrec : bestCandidateBy feas cost xs with
    | none =>
      rw [hrec] at h; dsimp only at h; split_ifs at h with ha; cases h
      refine ⟨List.mem_cons_self, ha, fun y hy hfy ↦ (List.mem_cons.mp hy).elim (· ▸ le_rfl)
        (fun h ↦ False.elim (((bestCandidateBy_eq_none_iff feas cost xs).mp hrec y h) hfy))⟩
    | some z =>
      rw [hrec] at h; dsimp only at h; obtain ⟨hz_mem, hfz, hz_min⟩ := ih hrec
      split_ifs at h with hcond <;> cases h
      · refine ⟨List.mem_cons_self, hcond.1, fun y hy hfy ↦ (List.mem_cons.mp hy).elim
          (· ▸ le_rfl) (fun h ↦ le_trans hcond.2 (hz_min y h hfy))⟩
      · refine ⟨List.mem_cons_of_mem a hz_mem, hfz, fun y hy hfy ↦ (List.mem_cons.mp hy).elim
          (fun h ↦ by subst h; exact le_of_not_ge fun hle ↦ hcond ⟨hfy, hle⟩)
          (fun h ↦ hz_min y h hfy)⟩
end InsertionAndConstructionHeuristic
end Papers.arxiv_2405_01915
