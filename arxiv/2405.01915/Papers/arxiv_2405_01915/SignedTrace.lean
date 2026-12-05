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

public import Mathlib.Data.List.Nodup

/-!
# Signed Order Traces and Well-Formedness

Formalization of signed pickup/delivery order events (`SignedOrder`), carried-plus-planned
signed and unsigned traces (`fullSignedTrace`, `fullUnsignedTrace`), and trace well-formedness
(`IsWellFormedSignedTrace`) from Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function
approximation method for dynamic vehicle routing with docking and LIFO constraints*
(`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2405_01915.SignedOrder`, `Papers.arxiv_2405_01915.SignedOrder.orderOf`,
  `Papers.arxiv_2405_01915.SignedOrder.isPickup`,
  `Papers.arxiv_2405_01915.SignedOrder.isDelivery`,
  `Papers.arxiv_2405_01915.SignedOrder.flip`.
- `Papers.arxiv_2405_01915.fullSignedTrace`,
  `Papers.arxiv_2405_01915.fullUnsignedTrace`,
  `Papers.arxiv_2405_01915.IsWellFormedSignedTrace`,
  `Papers.arxiv_2405_01915.isWellFormedSignedTrace_nil_fullSignedTrace_iff`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1.3 (carried-order list sorted in loading order): `fullSignedTrace`.
- Appendix B and Appendix D:
  `IsWellFormedSignedTrace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section SignedOrder

variable {O : Type*}

/-- A signed routing event recording either the pickup or the delivery of an order `o : O`. -/
inductive SignedOrder (O : Type*)
  | pickup (o : O)
  | delivery (o : O)
  deriving DecidableEq, Repr

/-- The underlying order of a signed routing event. -/
def SignedOrder.orderOf (ev : SignedOrder O) : O :=
  match ev with | .pickup o => o | .delivery o => o

theorem SignedOrder.orderOf_def (ev : SignedOrder O) :
    ev.orderOf = match ev with | .pickup o => o | .delivery o => o := rfl

@[simp, grind =] theorem SignedOrder.orderOf_pickup (o : O) :
    (SignedOrder.pickup o).orderOf = o := rfl

@[simp, grind =] theorem SignedOrder.orderOf_delivery (o : O) :
    (SignedOrder.delivery o).orderOf = o := rfl

/-- Returns `true` iff the signed event is a pickup. -/
def SignedOrder.isPickup (ev : SignedOrder O) : Bool :=
  match ev with | .pickup _ => true | .delivery _ => false

theorem SignedOrder.isPickup_def (ev : SignedOrder O) :
    ev.isPickup = match ev with | .pickup _ => true | .delivery _ => false := rfl

@[simp, grind =] theorem SignedOrder.isPickup_pickup (o : O) :
    (SignedOrder.pickup o).isPickup = true := rfl

@[simp, grind =] theorem SignedOrder.isPickup_delivery (o : O) :
    (SignedOrder.delivery o).isPickup = false := rfl

/-- Returns `true` iff the signed event is a delivery. -/
def SignedOrder.isDelivery (ev : SignedOrder O) : Bool :=
  match ev with | .pickup _ => false | .delivery _ => true

theorem SignedOrder.isDelivery_def (ev : SignedOrder O) :
    ev.isDelivery = match ev with | .pickup _ => false | .delivery _ => true := rfl

@[simp, grind =] theorem SignedOrder.isDelivery_pickup (o : O) :
    (SignedOrder.pickup o).isDelivery = false := rfl

@[simp, grind =] theorem SignedOrder.isDelivery_delivery (o : O) :
    (SignedOrder.delivery o).isDelivery = true := rfl

/-- Swaps pickup and delivery on the same order. -/
def SignedOrder.flip (ev : SignedOrder O) : SignedOrder O :=
  match ev with | .pickup o => .delivery o | .delivery o => .pickup o

theorem SignedOrder.flip_def (ev : SignedOrder O) :
    ev.flip = match ev with | .pickup o => .delivery o | .delivery o => .pickup o := rfl

@[simp, grind =] theorem SignedOrder.flip_pickup (o : O) :
    (SignedOrder.pickup o).flip = .delivery o := rfl

@[simp, grind =] theorem SignedOrder.flip_delivery (o : O) :
    (SignedOrder.delivery o).flip = .pickup o := rfl

@[simp, grind =] theorem SignedOrder.flip_flip (ev : SignedOrder O) :
    ev.flip.flip = ev := by cases ev <;> rfl

@[simp, grind =] theorem SignedOrder.orderOf_flip (ev : SignedOrder O) :
    ev.flip.orderOf = ev.orderOf := by cases ev <;> rfl

/-- Every signed event differs from its flip. -/
theorem SignedOrder.flip_ne_self (ev : SignedOrder O) : ev.flip ≠ ev := by cases ev <;> simp

/-- `SignedOrder.pickup` is injective. -/
theorem SignedOrder.pickup_injective : Function.Injective (@SignedOrder.pickup O) :=
  fun _ _ h ↦ SignedOrder.pickup.inj h

/-- `SignedOrder.delivery` is injective. -/
theorem SignedOrder.delivery_injective : Function.Injective (@SignedOrder.delivery O) :=
  fun _ _ h ↦ SignedOrder.delivery.inj h

@[simp] theorem SignedOrder.pickup_ne_delivery (o₁ o₂ : O) :
    SignedOrder.pickup o₁ ≠ SignedOrder.delivery o₂ := by simp

/-- If `ev` and `ev'` share the same order and are distinct, then `ev' = ev.flip`. -/
theorem SignedOrder.eq_flip_of_ne_of_orderOf_eq {ev ev' : SignedOrder O}
    (hne : ev' ≠ ev) (heq : ev'.orderOf = ev.orderOf) : ev' = ev.flip := by
  cases ev <;> cases ev' <;> simp only [orderOf_pickup, orderOf_delivery] at heq <;> subst heq
  · exact absurd rfl hne
  · rfl
  · rfl
  · exact absurd rfl hne

/-- The full signed trace obtained by prepending carried orders (in loading order) as pickup
events to the planned route `events`. -/
def fullSignedTrace (carried : List O) (events : List (SignedOrder O)) : List (SignedOrder O) :=
  carried.map SignedOrder.pickup ++ events

theorem fullSignedTrace_def (carried : List O) (events : List (SignedOrder O)) :
    fullSignedTrace carried events = carried.map SignedOrder.pickup ++ events := rfl

@[simp] theorem fullSignedTrace_nil (events : List (SignedOrder O)) :
    fullSignedTrace [] events = events := rfl

/-- Appending events extends the full signed trace on the right. -/
theorem fullSignedTrace_append (carried : List O) (e₁ e₂ : List (SignedOrder O)) :
    fullSignedTrace carried (e₁ ++ e₂) = fullSignedTrace carried e₁ ++ e₂ := by
  simp [fullSignedTrace]

/-- A delivery belongs to the full signed trace iff it belongs to `events`. -/
theorem delivery_mem_fullSignedTrace_iff (carried : List O) (events : List (SignedOrder O))
    (o : O) :
    SignedOrder.delivery o ∈ fullSignedTrace carried events ↔ SignedOrder.delivery o ∈ events := by
  rw [fullSignedTrace_def, List.mem_append]
  refine ⟨fun h ↦ h.elim (fun hc ↦ ?_) id, Or.inr⟩
  rcases List.mem_map.mp hc with ⟨x, _, hx⟩
  exact absurd hx (SignedOrder.pickup_ne_delivery _ _)

/-- The full unsigned trace obtained by projecting each signed event in `fullSignedTrace` to its
underlying order. -/
def fullUnsignedTrace (carried : List O) (events : List (SignedOrder O)) : List O :=
  (fullSignedTrace carried events).map SignedOrder.orderOf

/-- Definitional unfolding of `fullUnsignedTrace`. -/
theorem fullUnsignedTrace_def (carried : List O) (events : List (SignedOrder O)) :
    fullUnsignedTrace carried events = (fullSignedTrace carried events).map SignedOrder.orderOf :=
  rfl

/-- `fullUnsignedTrace` expands to `carried` followed by the underlying orders of `events`. -/
@[simp, grind =] theorem fullUnsignedTrace_eq_append (carried : List O)
    (events : List (SignedOrder O)) :
    fullUnsignedTrace carried events = carried ++ events.map SignedOrder.orderOf := by
  rw [fullUnsignedTrace, fullSignedTrace, List.map_append, List.map_map]
  have hcomp : SignedOrder.orderOf ∘ (@SignedOrder.pickup O) = id := funext fun _ ↦ rfl
  rw [hcomp, List.map_id]

/-- With no initially carried orders, `fullUnsignedTrace` projects `events` directly. -/
theorem fullUnsignedTrace_nil (events : List (SignedOrder O)) :
    fullUnsignedTrace [] events = events.map SignedOrder.orderOf := by simp

end SignedOrder

private lemma count_map_orderOf {O : Type*} [DecidableEq O] (L : List (SignedOrder O)) (o : O) :
    (L.map SignedOrder.orderOf).count o =
      L.count (SignedOrder.pickup o) + L.count (SignedOrder.delivery o) := by
  induction L with
  | nil => simp
  | cons ev rest ih =>
    cases ev with
    | pickup x =>
      simp only [List.map_cons, SignedOrder.orderOf_pickup, List.count_cons, ih]
      by_cases h : x = o <;> simp [h]; omega
    | delivery x =>
      simp only [List.map_cons, SignedOrder.orderOf_delivery, List.count_cons, ih]
      by_cases h : x = o <;> simp [h]; omega

section WellFormedTrace

variable {O : Type*} [DecidableEq O]

/-- A `(carried, events)` pair forms a well-formed signed trace when the full trace has no
duplicate events, every occurring order has its pickup in the full trace and its delivery in
`events`, and every pickup precedes its matching delivery. -/
def IsWellFormedSignedTrace (carried : List O) (events : List (SignedOrder O)) : Prop :=
  (fullSignedTrace carried events).Nodup ∧
  (∀ ev ∈ fullSignedTrace carried events,
    SignedOrder.pickup ev.orderOf ∈ fullSignedTrace carried events ∧
    SignedOrder.delivery ev.orderOf ∈ events) ∧
  (∀ o, SignedOrder.pickup o ∈ fullSignedTrace carried events →
    (fullSignedTrace carried events).idxOf (SignedOrder.pickup o) <
      (fullSignedTrace carried events).idxOf (SignedOrder.delivery o))

theorem isWellFormedSignedTrace_def (carried : List O) (events : List (SignedOrder O)) :
    IsWellFormedSignedTrace carried events = ((fullSignedTrace carried events).Nodup ∧
      (∀ ev ∈ fullSignedTrace carried events, SignedOrder.pickup ev.orderOf ∈
        fullSignedTrace carried events ∧ SignedOrder.delivery ev.orderOf ∈ events) ∧
      (∀ o, SignedOrder.pickup o ∈ fullSignedTrace carried events →
        (fullSignedTrace carried events).idxOf (SignedOrder.pickup o) <
          (fullSignedTrace carried events).idxOf (SignedOrder.delivery o))) := rfl

@[simp, grind =]
theorem isWellFormedSignedTrace_iff (carried : List O) (events : List (SignedOrder O)) :
    IsWellFormedSignedTrace carried events ↔ (fullSignedTrace carried events).Nodup ∧
      (∀ ev ∈ fullSignedTrace carried events, SignedOrder.pickup ev.orderOf ∈
        fullSignedTrace carried events ∧ SignedOrder.delivery ev.orderOf ∈ events) ∧
      (∀ o, SignedOrder.pickup o ∈ fullSignedTrace carried events →
        (fullSignedTrace carried events).idxOf (SignedOrder.pickup o) <
          (fullSignedTrace carried events).idxOf (SignedOrder.delivery o)) := Iff.rfl

/-- The empty trace with no carried orders is well-formed. -/
theorem isWellFormedSignedTrace_nil : IsWellFormedSignedTrace ([] : List O) [] := by simp

namespace IsWellFormedSignedTrace

variable {carried : List O} {events : List (SignedOrder O)}

/-- A well-formed full signed trace has no duplicate events. -/
theorem nodup (h : IsWellFormedSignedTrace carried events) :
    (fullSignedTrace carried events).Nodup := h.1

/-- The carried order list of a well-formed trace has no duplicates. -/
theorem carried_nodup (h : IsWellFormedSignedTrace carried events) : carried.Nodup :=
  List.Nodup.of_map SignedOrder.pickup (List.nodup_append.mp h.1).1

/-- The planned event list of a well-formed trace has no duplicates. -/
theorem events_nodup (h : IsWellFormedSignedTrace carried events) : events.Nodup :=
  (List.nodup_append.mp h.1).2.1

/-- Carried pickups are disjoint from `events`. -/
theorem disjoint_carried_events (h : IsWellFormedSignedTrace carried events) :
    List.Disjoint (carried.map SignedOrder.pickup) events :=
  fun _ hx hy ↦ (List.nodup_append.mp h.1).2.2 _ hx _ hy rfl

/-- A carried order cannot appear as a pickup event inside `events`. -/
theorem pickup_notMem_events (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : o ∈ carried) : SignedOrder.pickup o ∉ events :=
  h.disjoint_carried_events (List.mem_map_of_mem ho)

/-- An order picked up inside `events` cannot belong to `carried`. -/
theorem notMem_carried_of_pickup_mem_events (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : SignedOrder.pickup o ∈ events) : o ∉ carried :=
  fun hc ↦ h.pickup_notMem_events hc ho

/-- In a well-formed trace, an order has a pickup in the full trace iff it has a delivery in
`events`. -/
theorem pickup_mem_iff_delivery_mem (h : IsWellFormedSignedTrace carried events) (o : O) :
    SignedOrder.pickup o ∈ fullSignedTrace carried events ↔ SignedOrder.delivery o ∈ events :=
  ⟨fun hp ↦ by simpa using (h.2.1 (.pickup o) hp).2, fun hd ↦ by
    simpa using (h.2.1 (.delivery o)
      ((delivery_mem_fullSignedTrace_iff carried events o).mpr hd)).1⟩

/-- In a well-formed trace, an order occurs in `fullUnsignedTrace` iff its pickup occurs in
`fullSignedTrace`. -/
theorem mem_fullUnsignedTrace_iff (h : IsWellFormedSignedTrace carried events) (o : O) :
    o ∈ fullUnsignedTrace carried events ↔
      SignedOrder.pickup o ∈ fullSignedTrace carried events := by
  rw [fullUnsignedTrace_def, List.mem_map]
  exact ⟨fun ⟨ev, hev, heq⟩ ↦ heq ▸ (h.2.1 ev hev).1, fun hp ↦ ⟨.pickup o, hp, rfl⟩⟩

/-- In a well-formed trace, an order occurs in `fullUnsignedTrace` iff its delivery occurs in
`events`. -/
theorem mem_fullUnsignedTrace_iff_delivery_mem (h : IsWellFormedSignedTrace carried events)
    (o : O) : o ∈ fullUnsignedTrace carried events ↔ SignedOrder.delivery o ∈ events :=
  (h.mem_fullUnsignedTrace_iff o).trans (h.pickup_mem_iff_delivery_mem o)

/-- In a well-formed trace, every event's flip also belongs to the full signed trace. -/
theorem flip_mem_fullSignedTrace (h : IsWellFormedSignedTrace carried events)
    {ev : SignedOrder O} (hev : ev ∈ fullSignedTrace carried events) :
    ev.flip ∈ fullSignedTrace carried events := by
  cases ev with
  | pickup o =>
    exact (delivery_mem_fullSignedTrace_iff carried events o).mpr
      ((h.pickup_mem_iff_delivery_mem o).mp hev)
  | delivery o =>
    exact (h.pickup_mem_iff_delivery_mem o).mpr
      ((delivery_mem_fullSignedTrace_iff carried events o).mp hev)

/-- In a well-formed trace, the pickup of every active order strictly precedes its delivery. -/
theorem pickup_lt_delivery (h : IsWellFormedSignedTrace carried events) {o : O}
    (ho : SignedOrder.pickup o ∈ fullSignedTrace carried events) :
    (fullSignedTrace carried events).idxOf (SignedOrder.pickup o) <
      (fullSignedTrace carried events).idxOf (SignedOrder.delivery o) := h.2.2 o ho

/-- In a well-formed trace, every order occurring in `fullUnsignedTrace` occurs exactly twice,
and every other order occurs zero times. -/
theorem count_fullUnsignedTrace (h : IsWellFormedSignedTrace carried events) (o : O) :
    (fullUnsignedTrace carried events).count o =
      if o ∈ fullUnsignedTrace carried events then 2 else 0 := by
  rw [fullUnsignedTrace_def, count_map_orderOf]; split_ifs with ho
  · have hp := (h.mem_fullUnsignedTrace_iff o).mp ho
    have hd := (delivery_mem_fullSignedTrace_iff carried events o).mpr
      ((h.pickup_mem_iff_delivery_mem o).mp hp)
    rw [List.count_eq_one_of_mem h.nodup hp, List.count_eq_one_of_mem h.nodup hd]
  · rw [List.count_eq_zero.mpr (fun hp ↦ ho ((h.mem_fullUnsignedTrace_iff o).mpr hp)),
      List.count_eq_zero.mpr (fun hd ↦ ho ((h.mem_fullUnsignedTrace_iff_delivery_mem o).mpr
        ((delivery_mem_fullSignedTrace_iff carried events o).mp hd)))]

end IsWellFormedSignedTrace

/-- Well-formedness of `(carried, events)` is equivalent to well-formedness of `([],
fullSignedTrace carried events)`. -/
theorem isWellFormedSignedTrace_nil_fullSignedTrace_iff (carried : List O)
    (events : List (SignedOrder O)) :
    IsWellFormedSignedTrace [] (fullSignedTrace carried events) ↔
      IsWellFormedSignedTrace carried events := by
  simp only [isWellFormedSignedTrace_iff, fullSignedTrace_nil]
  exact ⟨fun ⟨hn, hp, ho⟩ ↦ ⟨hn, fun ev hev ↦ ⟨(hp ev hev).1,
      (delivery_mem_fullSignedTrace_iff carried events ev.orderOf).mp (hp ev hev).2⟩, ho⟩,
    fun ⟨hn, hp, ho⟩ ↦ ⟨hn, fun ev hev ↦ ⟨(hp ev hev).1,
      (delivery_mem_fullSignedTrace_iff carried events ev.orderOf).mpr (hp ev hev).2⟩, ho⟩⟩

end WellFormedTrace

end Papers.arxiv_2405_01915
