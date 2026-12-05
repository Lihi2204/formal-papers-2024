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

public import Papers.arxiv_2405_01915.LifoCombinatorics
public import Papers.arxiv_2405_01915.ProblemInstance
public import Papers.arxiv_2405_01915.SignedTrace
public import Mathlib.Data.Finset.Basic

/-!
# Route Plan Projections, Order Constraints, and LIFO Stack Equivalence

Formalization of vehicle route-plan event and order-list projections, Appendix B/D order constraints
(`IsWellFormedOrders`), the equivalence between position-based LIFO and deterministic stack
execution on route plans (`RoutePlan.isLifoPosition_iff_runLifoStack`), pickup availability, and
factory matching from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation
method for dynamic vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Event & order-list projections**: `Papers.arxiv_2405_01915.FactoryVisit.eventsOf`,
  `Papers.arxiv_2405_01915.RoutePlan.eventsOf`,
  `Papers.arxiv_2405_01915.RoutePlan.unsignedSeq`,
  `Papers.arxiv_2405_01915.fullUnsignedTrace_eventsOf`,
  `Papers.arxiv_2405_01915.RoutePlan.pickupOrderList`,
  `Papers.arxiv_2405_01915.RoutePlan.deliveryOrderList`,
  `Papers.arxiv_2405_01915.RoutePlan.servedOrderList`.
- **Order constraints & LIFO equivalence**:
  `Papers.arxiv_2405_01915.RoutePlan.IsWellFormedOrders`,
  `Papers.arxiv_2405_01915.RoutePlan.IsAvailablePickups`,
  `Papers.arxiv_2405_01915.RoutePlan.MatchesOrderFactories`,
  `Papers.arxiv_2405_01915.RoutePlan.IsWellFormedOrders.toWellFormedSignedTrace`,
  `Papers.arxiv_2405_01915.RoutePlan.isLifoPosition_iff_runLifoStack`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.3 (lines 585–590): route plan order projections.
- Appendix B (`\label{sec:apx:feasibility}`, lines 1881–1904) and Appendix D
  (`\label{sec:apx:feas_solution}`, lines 1972–2000): order partitioning, pickup-before-delivery,
  pickup pool availability, and position-based LIFO constraint.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section RoutePlanProjections

variable {F O : Type*}

/-- Signed event sequence of a single factory visit: all deliveries first, followed by all
pickups. -/
def FactoryVisit.eventsOf (vis : FactoryVisit F O) : List (SignedOrder O) :=
  vis.deliveries.map .delivery ++ vis.pickups.map .pickup

/-- Definitional unfolding of `FactoryVisit.eventsOf`. -/
theorem FactoryVisit.eventsOf_def (vis : FactoryVisit F O) :
    vis.eventsOf = vis.deliveries.map .delivery ++ vis.pickups.map .pickup := rfl

@[simp, grind =]
theorem FactoryVisit.eventsOf_mk (f : F) (ta td : ℝ) (ds ps : List O) :
    FactoryVisit.eventsOf ⟨f, ta, td, ds, ps⟩ = ds.map .delivery ++ ps.map .pickup := rfl

@[simp, grind =]
theorem FactoryVisit.eventsOf_map_orderOf (vis : FactoryVisit F O) :
    vis.eventsOf.map SignedOrder.orderOf = vis.deliveries ++ vis.pickups := by
  rw [FactoryVisit.eventsOf_def, List.map_append, List.map_map, List.map_map]
  have hd : SignedOrder.orderOf ∘ (@SignedOrder.delivery O) = id := funext fun _ ↦ rfl
  have hp : SignedOrder.orderOf ∘ (@SignedOrder.pickup O) = id := funext fun _ ↦ rfl
  rw [hd, hp, List.map_id, List.map_id]

@[simp, grind =]
theorem FactoryVisit.pickup_mem_eventsOf_iff (vis : FactoryVisit F O) (o : O) :
    SignedOrder.pickup o ∈ vis.eventsOf ↔ o ∈ vis.pickups := by
  rw [FactoryVisit.eventsOf_def, List.mem_append]
  constructor
  · rintro (h | h)
    · rcases List.mem_map.mp h with ⟨_, _, hx⟩
      exact absurd hx.symm (SignedOrder.pickup_ne_delivery _ _)
    · rcases List.mem_map.mp h with ⟨x, hx, hxo⟩
      exact SignedOrder.pickup_injective hxo ▸ hx
  · intro ho
    exact Or.inr (List.mem_map_of_mem ho)

@[simp, grind =]
theorem FactoryVisit.delivery_mem_eventsOf_iff (vis : FactoryVisit F O) (o : O) :
    SignedOrder.delivery o ∈ vis.eventsOf ↔ o ∈ vis.deliveries := by
  rw [FactoryVisit.eventsOf_def, List.mem_append]
  constructor
  · rintro (h | h)
    · rcases List.mem_map.mp h with ⟨x, hx, hxo⟩
      exact SignedOrder.delivery_injective hxo ▸ hx
    · rcases List.mem_map.mp h with ⟨_, _, hx⟩
      exact absurd hx (SignedOrder.pickup_ne_delivery _ _)
  · intro ho
    exact Or.inl (List.mem_map_of_mem ho)

/-- Signed event sequence of a route plan: concatenation of visit events along `θ`. -/
def RoutePlan.eventsOf (θ : RoutePlan F O) : List (SignedOrder O) :=
  θ.flatMap FactoryVisit.eventsOf

/-- Definitional unfolding of `RoutePlan.eventsOf`. -/
theorem RoutePlan.eventsOf_def (θ : RoutePlan F O) :
    RoutePlan.eventsOf θ = θ.flatMap FactoryVisit.eventsOf := rfl

@[simp, grind =]
theorem RoutePlan.eventsOf_nil :
    RoutePlan.eventsOf ([] : RoutePlan F O) = [] := rfl

@[simp, grind =]
theorem RoutePlan.eventsOf_cons (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    RoutePlan.eventsOf (vis :: θ) = vis.eventsOf ++ RoutePlan.eventsOf θ := rfl

@[simp, grind =]
theorem RoutePlan.eventsOf_append (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.eventsOf (θ₁ ++ θ₂) = RoutePlan.eventsOf θ₁ ++ RoutePlan.eventsOf θ₂ := by
  simp [RoutePlan.eventsOf_def]

/-- Unsigned order sequence `\mathcal{L}` formed by `carried` followed by deliveries and pickups
along `θ`. -/
def RoutePlan.unsignedSeq (carried : List O) (θ : RoutePlan F O) : List O :=
  carried ++ θ.flatMap fun vis ↦ vis.deliveries ++ vis.pickups

/-- Definitional unfolding of `RoutePlan.unsignedSeq`. -/
theorem RoutePlan.unsignedSeq_def (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.unsignedSeq carried θ =
      carried ++ θ.flatMap fun vis ↦ vis.deliveries ++ vis.pickups := rfl

@[simp, grind =]
theorem RoutePlan.unsignedSeq_nil (carried : List O) :
    RoutePlan.unsignedSeq carried ([] : RoutePlan F O) = carried := by
  simp [RoutePlan.unsignedSeq_def]

@[simp, grind =]
theorem RoutePlan.unsignedSeq_cons (carried : List O) (vis : FactoryVisit F O)
    (θ : RoutePlan F O) :
    RoutePlan.unsignedSeq carried (vis :: θ) =
      carried ++ (vis.deliveries ++ (vis.pickups ++ RoutePlan.unsignedSeq [] θ)) := by
  simp [RoutePlan.unsignedSeq_def, List.append_assoc]

@[simp, grind =]
theorem RoutePlan.unsignedSeq_append (carried : List O) (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.unsignedSeq carried (θ₁ ++ θ₂) =
      RoutePlan.unsignedSeq carried θ₁ ++ RoutePlan.unsignedSeq [] θ₂ := by
  simp [RoutePlan.unsignedSeq_def, List.append_assoc]

/-- Decomposition of `RoutePlan.unsignedSeq` into `carried` and the tail sequence on `[]`. -/
theorem RoutePlan.unsignedSeq_eq_append (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.unsignedSeq carried θ = carried ++ RoutePlan.unsignedSeq [] θ := by
  simp [RoutePlan.unsignedSeq_def]

@[simp, grind =]
theorem RoutePlan.eventsOf_map_orderOf (θ : RoutePlan F O) :
    (RoutePlan.eventsOf θ).map SignedOrder.orderOf = RoutePlan.unsignedSeq [] θ := by
  rw [RoutePlan.eventsOf_def, RoutePlan.unsignedSeq_def, List.nil_append, List.map_flatMap]
  congr 1
  funext vis
  exact FactoryVisit.eventsOf_map_orderOf vis

/-- The full unsigned trace of `RoutePlan.eventsOf θ` starting from `carried` coincides with
`RoutePlan.unsignedSeq carried θ`. -/
theorem fullUnsignedTrace_eventsOf (carried : List O) (θ : RoutePlan F O) :
    fullUnsignedTrace carried (RoutePlan.eventsOf θ) = RoutePlan.unsignedSeq carried θ := by
  rw [fullUnsignedTrace_eq_append, RoutePlan.eventsOf_map_orderOf,
    ← RoutePlan.unsignedSeq_eq_append]

/-- List of all orders picked up along a route plan `θ`. -/
def RoutePlan.pickupOrderList (θ : RoutePlan F O) : List O :=
  θ.flatMap FactoryVisit.pickups

/-- Definitional unfolding of `RoutePlan.pickupOrderList`. -/
theorem RoutePlan.pickupOrderList_def (θ : RoutePlan F O) :
    RoutePlan.pickupOrderList θ = θ.flatMap FactoryVisit.pickups := rfl

@[simp, grind =]
theorem RoutePlan.pickupOrderList_nil :
    RoutePlan.pickupOrderList ([] : RoutePlan F O) = [] := rfl

@[simp, grind =]
theorem RoutePlan.pickupOrderList_cons (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    RoutePlan.pickupOrderList (vis :: θ) = vis.pickups ++ RoutePlan.pickupOrderList θ := rfl

@[simp, grind =]
theorem RoutePlan.pickupOrderList_append (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.pickupOrderList (θ₁ ++ θ₂) =
      RoutePlan.pickupOrderList θ₁ ++ RoutePlan.pickupOrderList θ₂ := by
  simp [RoutePlan.pickupOrderList_def]

/-- Membership characterization for `RoutePlan.pickupOrderList`. -/
theorem RoutePlan.mem_pickupOrderList_iff (θ : RoutePlan F O) (o : O) :
    o ∈ RoutePlan.pickupOrderList θ ↔ ∃ vis ∈ θ, o ∈ vis.pickups := by
  rw [RoutePlan.pickupOrderList_def, List.mem_flatMap]

@[simp, grind =]
theorem RoutePlan.pickup_mem_eventsOf_iff (θ : RoutePlan F O) (o : O) :
    SignedOrder.pickup o ∈ RoutePlan.eventsOf θ ↔ o ∈ RoutePlan.pickupOrderList θ := by
  rw [RoutePlan.eventsOf_def, List.mem_flatMap, RoutePlan.mem_pickupOrderList_iff]
  simp only [FactoryVisit.pickup_mem_eventsOf_iff]

/-- List of all orders delivered along a route plan `θ`. -/
def RoutePlan.deliveryOrderList (θ : RoutePlan F O) : List O :=
  θ.flatMap FactoryVisit.deliveries

/-- Definitional unfolding of `RoutePlan.deliveryOrderList`. -/
theorem RoutePlan.deliveryOrderList_def (θ : RoutePlan F O) :
    RoutePlan.deliveryOrderList θ = θ.flatMap FactoryVisit.deliveries := rfl

@[simp, grind =]
theorem RoutePlan.deliveryOrderList_nil :
    RoutePlan.deliveryOrderList ([] : RoutePlan F O) = [] := rfl

@[simp, grind =]
theorem RoutePlan.deliveryOrderList_cons (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    RoutePlan.deliveryOrderList (vis :: θ) =
      vis.deliveries ++ RoutePlan.deliveryOrderList θ := rfl

@[simp, grind =]
theorem RoutePlan.deliveryOrderList_append (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.deliveryOrderList (θ₁ ++ θ₂) =
      RoutePlan.deliveryOrderList θ₁ ++ RoutePlan.deliveryOrderList θ₂ := by
  simp [RoutePlan.deliveryOrderList_def]

/-- Membership characterization for `RoutePlan.deliveryOrderList`. -/
theorem RoutePlan.mem_deliveryOrderList_iff (θ : RoutePlan F O) (o : O) :
    o ∈ RoutePlan.deliveryOrderList θ ↔ ∃ vis ∈ θ, o ∈ vis.deliveries := by
  rw [RoutePlan.deliveryOrderList_def, List.mem_flatMap]

@[simp, grind =]
theorem RoutePlan.delivery_mem_eventsOf_iff (θ : RoutePlan F O) (o : O) :
    SignedOrder.delivery o ∈ RoutePlan.eventsOf θ ↔ o ∈ RoutePlan.deliveryOrderList θ := by
  rw [RoutePlan.eventsOf_def, List.mem_flatMap, RoutePlan.mem_deliveryOrderList_iff]
  simp only [FactoryVisit.delivery_mem_eventsOf_iff]

/-- List of all orders served by a vehicle (`carried` followed by all pickups in `θ`),
representing `\mathcal{O}_{k,v}`. -/
def RoutePlan.servedOrderList (carried : List O) (θ : RoutePlan F O) : List O :=
  carried ++ RoutePlan.pickupOrderList θ

/-- Definitional unfolding of `RoutePlan.servedOrderList`. -/
theorem RoutePlan.servedOrderList_def (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.servedOrderList carried θ = carried ++ RoutePlan.pickupOrderList θ := rfl

@[simp, grind =]
theorem RoutePlan.servedOrderList_nil (carried : List O) :
    RoutePlan.servedOrderList carried ([] : RoutePlan F O) = carried := by
  simp [RoutePlan.servedOrderList_def]

@[simp, grind =]
theorem RoutePlan.servedOrderList_cons (carried : List O) (vis : FactoryVisit F O)
    (θ : RoutePlan F O) :
    RoutePlan.servedOrderList carried (vis :: θ) =
      carried ++ (vis.pickups ++ RoutePlan.pickupOrderList θ) := by
  simp [RoutePlan.servedOrderList_def]

@[simp, grind =]
theorem RoutePlan.servedOrderList_append (carried : List O) (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.servedOrderList carried (θ₁ ++ θ₂) =
      RoutePlan.servedOrderList carried θ₁ ++ RoutePlan.pickupOrderList θ₂ := by
  simp [RoutePlan.servedOrderList_def, List.append_assoc]

/-- Membership characterization for `RoutePlan.servedOrderList`. -/
theorem RoutePlan.mem_servedOrderList_iff (carried : List O) (θ : RoutePlan F O) (o : O) :
    o ∈ RoutePlan.servedOrderList carried θ ↔
      o ∈ carried ∨ o ∈ RoutePlan.pickupOrderList θ := by
  rw [RoutePlan.servedOrderList_def, List.mem_append]

/-- A pickup belongs to the full signed trace of `θ` iff the order belongs to
`RoutePlan.servedOrderList carried θ`. -/
theorem RoutePlan.pickup_mem_fullSignedTrace_eventsOf_iff (carried : List O) (θ : RoutePlan F O)
    (o : O) :
    SignedOrder.pickup o ∈ fullSignedTrace carried (RoutePlan.eventsOf θ) ↔
      o ∈ RoutePlan.servedOrderList carried θ := by
  rw [fullSignedTrace_def, List.mem_append, RoutePlan.mem_servedOrderList_iff,
    RoutePlan.pickup_mem_eventsOf_iff]
  constructor
  · rintro (h | h)
    · rcases List.mem_map.mp h with ⟨x, hx, hxo⟩
      exact Or.inl (SignedOrder.pickup_injective hxo ▸ hx)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (List.mem_map_of_mem h)
    · exact Or.inr h

end RoutePlanProjections

section OrderConstraintsAndLifo

variable {F O V : Type*}

/-- Appendix B/D order constraints on `(carried, θ)`: no duplicate carried orders, no duplicate
pickups or deliveries across visits, `carried` disjoint from pickups, delivered orders equal
served orders, and every planned pickup strictly precedes its delivery visit. -/
def RoutePlan.IsWellFormedOrders (carried : List O) (θ : RoutePlan F O) : Prop :=
  carried.Nodup ∧
    (RoutePlan.pickupOrderList θ).Nodup ∧
    (RoutePlan.deliveryOrderList θ).Nodup ∧
    List.Disjoint carried (RoutePlan.pickupOrderList θ) ∧
    (∀ o, o ∈ RoutePlan.deliveryOrderList θ ↔ o ∈ RoutePlan.servedOrderList carried θ) ∧
    (∀ j₁ (hj₁ : j₁ < θ.length) o, o ∈ θ[j₁].pickups →
      ∃ j₂, ∃ (_ : j₂ < θ.length), j₁ < j₂ ∧ o ∈ θ[j₂].deliveries)

/-- Definitional unfolding of `RoutePlan.IsWellFormedOrders`. -/
theorem RoutePlan.isWellFormedOrders_def (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.IsWellFormedOrders carried θ =
      (carried.Nodup ∧
        (RoutePlan.pickupOrderList θ).Nodup ∧
        (RoutePlan.deliveryOrderList θ).Nodup ∧
        List.Disjoint carried (RoutePlan.pickupOrderList θ) ∧
        (∀ o, o ∈ RoutePlan.deliveryOrderList θ ↔ o ∈ RoutePlan.servedOrderList carried θ) ∧
        (∀ j₁ (hj₁ : j₁ < θ.length) o, o ∈ θ[j₁].pickups →
          ∃ j₂, ∃ (_ : j₂ < θ.length), j₁ < j₂ ∧ o ∈ θ[j₂].deliveries)) := rfl

@[simp, grind =]
theorem RoutePlan.isWellFormedOrders_iff (carried : List O) (θ : RoutePlan F O) :
    RoutePlan.IsWellFormedOrders carried θ ↔
      (carried.Nodup ∧
        (RoutePlan.pickupOrderList θ).Nodup ∧
        (RoutePlan.deliveryOrderList θ).Nodup ∧
        List.Disjoint carried (RoutePlan.pickupOrderList θ) ∧
        (∀ o, o ∈ RoutePlan.deliveryOrderList θ ↔ o ∈ RoutePlan.servedOrderList carried θ) ∧
        (∀ j₁ (hj₁ : j₁ < θ.length) o, o ∈ θ[j₁].pickups →
          ∃ j₂, ∃ (_ : j₂ < θ.length), j₁ < j₂ ∧ o ∈ θ[j₂].deliveries)) := Iff.rfl

/-- An empty route plan with no carried orders has well-formed orders. -/
theorem RoutePlan.isWellFormedOrders_nil_nil :
    RoutePlan.IsWellFormedOrders ([] : List O) ([] : RoutePlan F O) := by
  simp

namespace RoutePlan.IsWellFormedOrders

variable {carried : List O} {θ : RoutePlan F O}

/-- Carried orders have no duplicates in a well-formed route plan. -/
theorem carried_nodup (h : RoutePlan.IsWellFormedOrders carried θ) : carried.Nodup := h.1

/-- Planned pickups have no duplicates in a well-formed route plan. -/
theorem pickupOrderList_nodup (h : RoutePlan.IsWellFormedOrders carried θ) :
    (RoutePlan.pickupOrderList θ).Nodup := h.2.1

/-- Planned deliveries have no duplicates in a well-formed route plan. -/
theorem deliveryOrderList_nodup (h : RoutePlan.IsWellFormedOrders carried θ) :
    (RoutePlan.deliveryOrderList θ).Nodup := h.2.2.1

/-- Carried orders are disjoint from planned pickups in a well-formed route plan. -/
theorem disjoint_carried_pickupOrderList (h : RoutePlan.IsWellFormedOrders carried θ) :
    List.Disjoint carried (RoutePlan.pickupOrderList θ) := h.2.2.2.1

/-- An order is delivered along `θ` iff it is served (`carried` or picked up along `θ`). -/
theorem delivery_mem_iff_served (h : RoutePlan.IsWellFormedOrders carried θ) (o : O) :
    o ∈ RoutePlan.deliveryOrderList θ ↔ o ∈ RoutePlan.servedOrderList carried θ :=
  h.2.2.2.2.1 o

/-- Every pickup at visit `j₁` has a matching delivery at a strictly later visit `j₂`. -/
theorem pickup_lt_delivery (h : RoutePlan.IsWellFormedOrders carried θ)
    {j₁ : ℕ} (hj₁ : j₁ < θ.length) {o : O} (ho : o ∈ θ[j₁].pickups) :
    ∃ j₂, ∃ (_ : j₂ < θ.length), j₁ < j₂ ∧ o ∈ θ[j₂].deliveries :=
  h.2.2.2.2.2 j₁ hj₁ o ho

/-- If both pickup and delivery order lists are duplicate-free, the signed event trace
`RoutePlan.eventsOf θ` is duplicate-free. -/
theorem eventsOf_nodup_of_nodups {θ : RoutePlan F O}
    (hp : (RoutePlan.pickupOrderList θ).Nodup) (hd : (RoutePlan.deliveryOrderList θ).Nodup) :
    (RoutePlan.eventsOf θ).Nodup := by
  induction θ with
  | nil => simp
  | cons vis rest ih =>
    rw [RoutePlan.pickupOrderList_cons, List.nodup_append] at hp
    rw [RoutePlan.deliveryOrderList_cons, List.nodup_append] at hd
    rw [RoutePlan.eventsOf_cons]
    refine List.nodup_append.mpr ⟨?_, ih hp.2.1 hd.2.1, ?_⟩
    · rw [FactoryVisit.eventsOf_def]
      refine List.nodup_append.mpr ⟨hd.1.map SignedOrder.delivery_injective,
        hp.1.map SignedOrder.pickup_injective, ?_⟩
      intro ev₁ hev₁ ev₂ hev₂ heq
      rcases List.mem_map.mp hev₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hev₂ with ⟨_, _, rfl⟩
      exact absurd heq (SignedOrder.pickup_ne_delivery _ _).symm
    · intro ev hev₁ ev₂ hev₂ heq
      subst heq
      cases ev with
      | pickup o =>
        rw [FactoryVisit.pickup_mem_eventsOf_iff] at hev₁
        rw [RoutePlan.pickup_mem_eventsOf_iff] at hev₂
        exact hp.2.2 _ hev₁ _ hev₂ rfl
      | delivery o =>
        rw [FactoryVisit.delivery_mem_eventsOf_iff] at hev₁
        rw [RoutePlan.delivery_mem_eventsOf_iff] at hev₂
        exact hd.2.2 _ hev₁ _ hev₂ rfl

/-- In a well-formed route plan, `RoutePlan.eventsOf θ` is duplicate-free. -/
theorem eventsOf_nodup (h : RoutePlan.IsWellFormedOrders carried θ) :
    (RoutePlan.eventsOf θ).Nodup :=
  eventsOf_nodup_of_nodups h.pickupOrderList_nodup h.deliveryOrderList_nodup

private lemma idxOf_pickup_lt_delivery_eventsOf [DecidableEq O] {θ : RoutePlan F O}
    (hnodup : (RoutePlan.eventsOf θ).Nodup) {j₁ j₂ : ℕ} (hj₁ : j₁ < θ.length)
    (hj₂ : j₂ < θ.length) (hjk : j₁ < j₂) {o : O} (hp : o ∈ θ[j₁].pickups)
    (hd : o ∈ θ[j₂].deliveries) :
    (RoutePlan.eventsOf θ).idxOf (.pickup o) < (RoutePlan.eventsOf θ).idxOf (.delivery o) := by
  induction θ generalizing j₁ j₂ with
  | nil => simp at hj₁
  | cons vis rest ih =>
    rw [RoutePlan.eventsOf_cons] at hnodup ⊢
    have hnod := List.nodup_append.mp hnodup
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [List.getElem_cons_zero] at hp
        simp only [List.getElem_cons_succ] at hd
        have hp_vis : SignedOrder.pickup o ∈ vis.eventsOf :=
          (FactoryVisit.pickup_mem_eventsOf_iff vis o).mpr hp
        have hd_rest : SignedOrder.delivery o ∈ RoutePlan.eventsOf rest :=
          (RoutePlan.delivery_mem_eventsOf_iff rest o).mpr
            ((RoutePlan.mem_deliveryOrderList_iff rest o).mpr
              ⟨rest[j₂']'(Nat.succ_lt_succ_iff.mp hj₂), List.getElem_mem _, hd⟩)
        have hd_not_vis : SignedOrder.delivery o ∉ vis.eventsOf :=
          fun hmem ↦ hnod.2.2 _ hmem _ hd_rest rfl
        rw [List.idxOf_append_of_mem hp_vis, List.idxOf_append_of_notMem hd_not_vis]
        have hlt := List.idxOf_lt_length_of_mem hp_vis
        omega
    | succ j₁' =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [List.getElem_cons_succ] at hp hd
        have hp_rest : SignedOrder.pickup o ∈ RoutePlan.eventsOf rest :=
          (RoutePlan.pickup_mem_eventsOf_iff rest o).mpr
            ((RoutePlan.mem_pickupOrderList_iff rest o).mpr
              ⟨rest[j₁']'(Nat.succ_lt_succ_iff.mp hj₁), List.getElem_mem _, hp⟩)
        have hd_rest : SignedOrder.delivery o ∈ RoutePlan.eventsOf rest :=
          (RoutePlan.delivery_mem_eventsOf_iff rest o).mpr
            ((RoutePlan.mem_deliveryOrderList_iff rest o).mpr
              ⟨rest[j₂']'(Nat.succ_lt_succ_iff.mp hj₂), List.getElem_mem _, hd⟩)
        have hp_not_vis : SignedOrder.pickup o ∉ vis.eventsOf :=
          fun hmem ↦ hnod.2.2 _ hmem _ hp_rest rfl
        have hd_not_vis : SignedOrder.delivery o ∉ vis.eventsOf :=
          fun hmem ↦ hnod.2.2 _ hmem _ hd_rest rfl
        rw [List.idxOf_append_of_notMem hp_not_vis, List.idxOf_append_of_notMem hd_not_vis]
        have hlt := ih hnod.2.1 (Nat.succ_lt_succ_iff.mp hj₁) (Nat.succ_lt_succ_iff.mp hj₂)
          (Nat.succ_lt_succ_iff.mp hjk) hp hd
        omega

/-- Every well-formed `(carried, θ)` order assignment produces a well-formed signed trace
`(carried, RoutePlan.eventsOf θ)`. -/
theorem toWellFormedSignedTrace [DecidableEq O] (h : RoutePlan.IsWellFormedOrders carried θ) :
    IsWellFormedSignedTrace carried (RoutePlan.eventsOf θ) := by
  rw [isWellFormedSignedTrace_iff]
  have hnodup_full : (fullSignedTrace carried (RoutePlan.eventsOf θ)).Nodup := by
    rw [fullSignedTrace_def]
    refine List.nodup_append.mpr ⟨h.carried_nodup.map SignedOrder.pickup_injective,
      h.eventsOf_nodup, ?_⟩
    intro ev hev₁ ev₂ hev₂ heq
    subst heq
    rcases List.mem_map.mp hev₁ with ⟨o, ho, rfl⟩
    rw [RoutePlan.pickup_mem_eventsOf_iff] at hev₂
    exact h.disjoint_carried_pickupOrderList ho hev₂
  refine ⟨hnodup_full, ?_, ?_⟩
  · intro ev hev
    have hserved : ev.orderOf ∈ RoutePlan.servedOrderList carried θ := by
      rw [fullSignedTrace_def, List.mem_append] at hev
      rcases hev with hc | he
      · rcases List.mem_map.mp hc with ⟨o, ho, rfl⟩
        exact (RoutePlan.mem_servedOrderList_iff carried θ o).mpr (Or.inl ho)
      · cases ev with
        | pickup o =>
          rw [RoutePlan.pickup_mem_eventsOf_iff] at he
          exact (RoutePlan.mem_servedOrderList_iff carried θ o).mpr (Or.inr he)
        | delivery o =>
          rw [RoutePlan.delivery_mem_eventsOf_iff] at he
          exact (h.delivery_mem_iff_served o).mp he
    refine ⟨(RoutePlan.pickup_mem_fullSignedTrace_eventsOf_iff carried θ ev.orderOf).mpr hserved,
      ?_⟩
    rw [RoutePlan.delivery_mem_eventsOf_iff]
    exact (h.delivery_mem_iff_served ev.orderOf).mpr hserved
  · intro o ho
    rw [RoutePlan.pickup_mem_fullSignedTrace_eventsOf_iff,
      RoutePlan.mem_servedOrderList_iff] at ho
    rcases ho with ho_c | ho_p
    · have hp_c : SignedOrder.pickup o ∈ carried.map SignedOrder.pickup :=
        List.mem_map_of_mem ho_c
      have hd_not_c : SignedOrder.delivery o ∉ carried.map SignedOrder.pickup := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨_, _, hx⟩
        exact absurd hx (SignedOrder.pickup_ne_delivery _ _)
      rw [fullSignedTrace_def, List.idxOf_append_of_mem hp_c,
        List.idxOf_append_of_notMem hd_not_c]
      have hlt := List.idxOf_lt_length_of_mem hp_c
      omega
    · have ho_not_c : o ∉ carried := fun hc ↦ h.disjoint_carried_pickupOrderList hc ho_p
      have hp_not_c : SignedOrder.pickup o ∉ carried.map SignedOrder.pickup := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, hx, hxo⟩
        exact ho_not_c (SignedOrder.pickup_injective hxo ▸ hx)
      have hd_not_c : SignedOrder.delivery o ∉ carried.map SignedOrder.pickup := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨_, _, hx⟩
        exact absurd hx (SignedOrder.pickup_ne_delivery _ _)
      rw [fullSignedTrace_def, List.idxOf_append_of_notMem hp_not_c,
        List.idxOf_append_of_notMem hd_not_c]
      rcases (RoutePlan.mem_pickupOrderList_iff θ o).mp ho_p with ⟨vis, hvis_mem, hvis_p⟩
      rcases List.mem_iff_getElem.mp hvis_mem with ⟨j₁, hj₁, hj₁_eq⟩
      obtain ⟨j₂, hj₂, hjk, hd⟩ := h.pickup_lt_delivery hj₁ (hj₁_eq ▸ hvis_p)
      have hlt := idxOf_pickup_lt_delivery_eventsOf h.eventsOf_nodup hj₁ hj₂ hjk
        (hj₁_eq ▸ hvis_p) hd
      omega

end RoutePlan.IsWellFormedOrders

/-- On a well-formed route plan `(carried, θ)`, position-based LIFO feasibility on
`RoutePlan.unsignedSeq carried θ` holds if and only if the deterministic LIFO stack machine
started from `carried.reverse` accepts `RoutePlan.eventsOf θ` with an empty final stack. -/
theorem RoutePlan.isLifoPosition_iff_runLifoStack [DecidableEq O] {carried : List O}
    {θ : RoutePlan F O} (hWF : RoutePlan.IsWellFormedOrders carried θ) :
    IsLifoPosition (RoutePlan.unsignedSeq carried θ)
        (RoutePlan.unsignedSeq carried θ).toFinset ↔
      runLifoStack carried.reverse (RoutePlan.eventsOf θ) = some [] := by
  rw [← fullUnsignedTrace_eventsOf]
  exact _root_.Papers.arxiv_2405_01915.isLifoPosition_iff_runLifoStack
    carried (RoutePlan.eventsOf θ) hWF.toWellFormedSignedTrace

/-- Predicate asserting that all pickups in `θ` belong to the available order pool `available`. -/
def RoutePlan.IsAvailablePickups (available : Finset O) (θ : RoutePlan F O) : Prop :=
  ∀ o ∈ RoutePlan.pickupOrderList θ, o ∈ available

/-- Definitional unfolding of `RoutePlan.IsAvailablePickups`. -/
theorem RoutePlan.isAvailablePickups_def (available : Finset O) (θ : RoutePlan F O) :
    RoutePlan.IsAvailablePickups available θ =
      ∀ o ∈ RoutePlan.pickupOrderList θ, o ∈ available := rfl

@[simp, grind =]
theorem RoutePlan.isAvailablePickups_iff (available : Finset O) (θ : RoutePlan F O) :
    RoutePlan.IsAvailablePickups available θ ↔
      ∀ o ∈ RoutePlan.pickupOrderList θ, o ∈ available := Iff.rfl

/-- An empty route plan trivially satisfies `IsAvailablePickups`. -/
theorem RoutePlan.isAvailablePickups_nil (available : Finset O) :
    RoutePlan.IsAvailablePickups available ([] : RoutePlan F O) := by
  simp

/-- Cons characterization of `RoutePlan.IsAvailablePickups`. -/
theorem RoutePlan.isAvailablePickups_cons (available : Finset O) (vis : FactoryVisit F O)
    (θ : RoutePlan F O) :
    RoutePlan.IsAvailablePickups available (vis :: θ) ↔
      (∀ o ∈ vis.pickups, o ∈ available) ∧ RoutePlan.IsAvailablePickups available θ := by
  simp only [RoutePlan.isAvailablePickups_iff, RoutePlan.pickupOrderList_cons, List.mem_append]
  exact ⟨fun h ↦ ⟨fun o ho ↦ h o (Or.inl ho), fun o ho ↦ h o (Or.inr ho)⟩,
    fun ⟨h₁, h₂⟩ o ho ↦ ho.elim (h₁ o) (h₂ o)⟩

/-- Append characterization of `RoutePlan.IsAvailablePickups`. -/
theorem RoutePlan.isAvailablePickups_append (available : Finset O) (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.IsAvailablePickups available (θ₁ ++ θ₂) ↔
      RoutePlan.IsAvailablePickups available θ₁ ∧ RoutePlan.IsAvailablePickups available θ₂ := by
  simp only [RoutePlan.isAvailablePickups_iff, RoutePlan.pickupOrderList_append, List.mem_append]
  exact ⟨fun h ↦ ⟨fun o ho ↦ h o (Or.inl ho), fun o ho ↦ h o (Or.inr ho)⟩,
    fun ⟨h₁, h₂⟩ o ho ↦ ho.elim (h₁ o) (h₂ o)⟩

/-- Enlarging the available order pool preserves `RoutePlan.IsAvailablePickups`. -/
theorem RoutePlan.IsAvailablePickups.mono {a₁ a₂ : Finset O} {θ : RoutePlan F O}
    (hsub : a₁ ⊆ a₂) (h : RoutePlan.IsAvailablePickups a₁ θ) :
    RoutePlan.IsAvailablePickups a₂ θ :=
  fun o ho ↦ hsub (h o ho)

/-- Predicate asserting that every delivery and pickup in `θ` occurs at the order's specified
delivery and pickup factory in `inst`. -/
def RoutePlan.MatchesOrderFactories (inst : RoutingInstance F O V) (θ : RoutePlan F O) : Prop :=
  ∀ vis ∈ θ,
    (∀ o ∈ vis.deliveries, (inst.order o).deliveryFactory = vis.factory) ∧
      (∀ o ∈ vis.pickups, (inst.order o).pickupFactory = vis.factory)

/-- Definitional unfolding of `RoutePlan.MatchesOrderFactories`. -/
theorem RoutePlan.matchesOrderFactories_def (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    RoutePlan.MatchesOrderFactories inst θ =
      ∀ vis ∈ θ,
        (∀ o ∈ vis.deliveries, (inst.order o).deliveryFactory = vis.factory) ∧
          (∀ o ∈ vis.pickups, (inst.order o).pickupFactory = vis.factory) := rfl

@[simp, grind =]
theorem RoutePlan.matchesOrderFactories_iff (inst : RoutingInstance F O V) (θ : RoutePlan F O) :
    RoutePlan.MatchesOrderFactories inst θ ↔
      ∀ vis ∈ θ,
        (∀ o ∈ vis.deliveries, (inst.order o).deliveryFactory = vis.factory) ∧
          (∀ o ∈ vis.pickups, (inst.order o).pickupFactory = vis.factory) := Iff.rfl

/-- An empty route plan trivially matches all order factories. -/
theorem RoutePlan.matchesOrderFactories_nil (inst : RoutingInstance F O V) :
    RoutePlan.MatchesOrderFactories inst ([] : RoutePlan F O) := by
  simp

/-- Cons characterization of `RoutePlan.MatchesOrderFactories`. -/
theorem RoutePlan.matchesOrderFactories_cons (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    RoutePlan.MatchesOrderFactories inst (vis :: θ) ↔
      ((∀ o ∈ vis.deliveries, (inst.order o).deliveryFactory = vis.factory) ∧
        (∀ o ∈ vis.pickups, (inst.order o).pickupFactory = vis.factory)) ∧
      RoutePlan.MatchesOrderFactories inst θ := by
  simp [RoutePlan.matchesOrderFactories_iff]

/-- Append characterization of `RoutePlan.MatchesOrderFactories`. -/
theorem RoutePlan.matchesOrderFactories_append (inst : RoutingInstance F O V)
    (θ₁ θ₂ : RoutePlan F O) :
    RoutePlan.MatchesOrderFactories inst (θ₁ ++ θ₂) ↔
      RoutePlan.MatchesOrderFactories inst θ₁ ∧ RoutePlan.MatchesOrderFactories inst θ₂ := by
  simp only [RoutePlan.matchesOrderFactories_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun vis hvis ↦ h vis (Or.inl hvis), fun vis hvis ↦ h vis (Or.inr hvis)⟩,
    fun ⟨h₁, h₂⟩ vis hvis ↦ hvis.elim (h₁ vis) (h₂ vis)⟩

end OrderConstraintsAndLifo

end Papers.arxiv_2405_01915
