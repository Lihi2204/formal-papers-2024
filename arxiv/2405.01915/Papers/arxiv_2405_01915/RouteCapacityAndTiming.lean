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
public import Papers.arxiv_2405_01915.RoutePlanConstraints
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2405_01915.SignedTrace
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Route Capacity Conservation and Fundamental Routing Time Constraints

Formalization of prefix load conservation, vehicle capacity constraints, stack-load correspondence
(`RoutePlan.prefixLoad_eq_stackLoad`), and the fundamental travel-time and service-time routing
constraints (`RoutePlan.SatisfiesTravelTimes`, `RoutePlan.SatisfiesServiceBounds`,
`RoutePlan.SatisfiesRoutingConstraints`) from Markó Horváth, Tamás Kis, and Péter Györgyi,
*A cost function approximation method for dynamic vehicle routing with docking and LIFO
constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Capacity & load conservation**: `Papers.arxiv_2405_01915.RoutePlan.visitLoadDelta`,
  `Papers.arxiv_2405_01915.RoutePlan.prefixLoad`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesCapacity`,
  `Papers.arxiv_2405_01915.RoutePlan.satisfiesCapacity_iff_one_le`,
  `Papers.arxiv_2405_01915.RoutePlan.prefixLoad_eq_stackLoad`,
  `Papers.arxiv_2405_01915.RoutePlan.prefixLoad_nonneg_of_runLifoStack`,
  `Papers.arxiv_2405_01915.RoutePlan.prefixLoad_length_eq_zero_of_runLifoStack`.
- **Fundamental routing constraints**:
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesTravelTimes`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesServiceBounds`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.arrival_le_departure`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.departure_le_next_arrival`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.arrival_mono`,
  `Papers.arxiv_2405_01915.RoutePlan.SatisfiesRoutingConstraints.departure_mono`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Appendix B (`\label{sec:apx:feasibility}`, lines 1905–1922) and Appendix D
  (`\label{sec:apx:feas_solution}`, lines 2001–2018): capacity and fundamental routing constraints.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section CapacityAndLoadConservation

variable {F O V : Type*}

/-- Net load change at a single factory visit: total quantity picked up minus total quantity
delivered. -/
noncomputable def RoutePlan.visitLoadDelta (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) : ℝ :=
  orderListQuantity inst vis.pickups - orderListQuantity inst vis.deliveries

/-- Definitional unfolding of `RoutePlan.visitLoadDelta`. -/
theorem RoutePlan.visitLoadDelta_def (inst : RoutingInstance F O V) (vis : FactoryVisit F O) :
    RoutePlan.visitLoadDelta inst vis =
      orderListQuantity inst vis.pickups - orderListQuantity inst vis.deliveries := rfl

@[simp, grind =]
theorem RoutePlan.visitLoadDelta_mk (inst : RoutingInstance F O V) (f : F) (ta td : ℝ)
    (ds ps : List O) :
    RoutePlan.visitLoadDelta inst ⟨f, ta, td, ds, ps⟩ =
      orderListQuantity inst ps - orderListQuantity inst ds := rfl

/-- Vehicle load after the first `ℓ` visits of `θ` starting with `carried`. -/
noncomputable def RoutePlan.prefixLoad (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) (ℓ : ℕ) : ℝ :=
  orderListQuantity inst carried + ((θ.take ℓ).map (RoutePlan.visitLoadDelta inst)).sum

/-- Definitional unfolding of `RoutePlan.prefixLoad`. -/
theorem RoutePlan.prefixLoad_def (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) (ℓ : ℕ) :
    RoutePlan.prefixLoad inst carried θ ℓ =
      orderListQuantity inst carried +
        ((θ.take ℓ).map (RoutePlan.visitLoadDelta inst)).sum := rfl

@[simp, grind =]
theorem RoutePlan.prefixLoad_zero (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) :
    RoutePlan.prefixLoad inst carried θ 0 = orderListQuantity inst carried := by
  simp [RoutePlan.prefixLoad_def]

@[simp, grind =]
theorem RoutePlan.prefixLoad_nil (inst : RoutingInstance F O V) (carried : List O) (ℓ : ℕ) :
    RoutePlan.prefixLoad inst carried ([] : RoutePlan F O) ℓ = orderListQuantity inst carried := by
  simp [RoutePlan.prefixLoad_def]

/-- Advancing a prefix by one visit `ℓ < θ.length` adds `visitLoadDelta inst θ[ℓ]`. -/
theorem RoutePlan.prefixLoad_succ (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) {ℓ : ℕ} (hℓ : ℓ < θ.length) :
    RoutePlan.prefixLoad inst carried θ (ℓ + 1) =
      RoutePlan.prefixLoad inst carried θ ℓ + RoutePlan.visitLoadDelta inst θ[ℓ] := by
  rw [RoutePlan.prefixLoad_def, RoutePlan.prefixLoad_def, List.take_add_one,
    List.getElem?_eq_getElem hℓ, Option.toList_some, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  ring

/-- For `θ.length ≤ ℓ`, `prefixLoad` stabilizes at `θ.length`. -/
theorem RoutePlan.prefixLoad_of_length_le (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) {ℓ : ℕ} (hℓ : θ.length ≤ ℓ) :
    RoutePlan.prefixLoad inst carried θ ℓ =
      RoutePlan.prefixLoad inst carried θ θ.length := by
  rw [RoutePlan.prefixLoad_def, RoutePlan.prefixLoad_def, List.take_of_length_le hℓ,
    List.take_length]

/-- Capacity constraint along `θ`: initial carried load and every prefix load up to `θ.length`
are at most `inst.capacity`. -/
def RoutePlan.SatisfiesCapacity (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) : Prop :=
  orderListQuantity inst carried ≤ inst.capacity ∧
    ∀ ℓ, ℓ ≤ θ.length → RoutePlan.prefixLoad inst carried θ ℓ ≤ inst.capacity

/-- Definitional unfolding of `RoutePlan.SatisfiesCapacity`. -/
theorem RoutePlan.satisfiesCapacity_def (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) :
    RoutePlan.SatisfiesCapacity inst carried θ =
      (orderListQuantity inst carried ≤ inst.capacity ∧
        ∀ ℓ, ℓ ≤ θ.length → RoutePlan.prefixLoad inst carried θ ℓ ≤ inst.capacity) := rfl

@[simp, grind =]
theorem RoutePlan.satisfiesCapacity_iff (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) :
    RoutePlan.SatisfiesCapacity inst carried θ ↔
      (orderListQuantity inst carried ≤ inst.capacity ∧
        ∀ ℓ, ℓ ≤ θ.length → RoutePlan.prefixLoad inst carried θ ℓ ≤ inst.capacity) := Iff.rfl

/-- Equivalence separating the `ℓ = 0` carried-load bound from the `1 ≤ ℓ ≤ θ.length` visit
bounds of Appendix B and Appendix D. -/
theorem RoutePlan.satisfiesCapacity_iff_one_le (inst : RoutingInstance F O V) (carried : List O)
    (θ : RoutePlan F O) :
    RoutePlan.SatisfiesCapacity inst carried θ ↔
      orderListQuantity inst carried ≤ inst.capacity ∧
        ∀ ℓ, 1 ≤ ℓ → ℓ ≤ θ.length → RoutePlan.prefixLoad inst carried θ ℓ ≤ inst.capacity := by
  rw [RoutePlan.satisfiesCapacity_iff]
  constructor
  · rintro ⟨hc, hℓ⟩
    exact ⟨hc, fun ℓ _ hle ↦ hℓ ℓ hle⟩
  · rintro ⟨hc, hℓ⟩
    refine ⟨hc, fun ℓ hle ↦ ?_⟩
    rcases ℓ with _ | ℓ'
    · simpa [RoutePlan.prefixLoad_zero] using hc
    · exact hℓ (ℓ' + 1) (Nat.succ_pos ℓ') hle

/-- With empty initial cargo on a well-posed instance, capacity reduces to the `1 ≤ ℓ ≤ θ.length`
prefix bounds. -/
theorem RoutePlan.satisfiesCapacity_nil_carried_iff {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) (θ : RoutePlan F O) :
    RoutePlan.SatisfiesCapacity inst [] θ ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ θ.length → RoutePlan.prefixLoad inst [] θ ℓ ≤ inst.capacity := by
  rw [RoutePlan.satisfiesCapacity_iff_one_le, orderListQuantity_nil]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hwp.capacity_nonneg, h⟩⟩

private lemma runLifoStack_map_delivery_quantity [DecidableEq O]
    (inst : RoutingInstance F O V) {s s₁ : List O} {ds : List O}
    (h : runLifoStack s (ds.map SignedOrder.delivery) = some s₁) :
    orderListQuantity inst s₁ = orderListQuantity inst s - orderListQuantity inst ds := by
  induction ds generalizing s with
  | nil =>
    simp only [List.map_nil, runLifoStack_nil, Option.some.injEq] at h
    subst h
    simp
  | cons d ds ih =>
    rw [List.map_cons] at h
    cases s with
    | nil =>
      rw [runLifoStack_cons_delivery_nil] at h
      cases h
    | cons x xs =>
      by_cases hxd : x = d
      · subst hxd
        rw [runLifoStack_cons_delivery_eq] at h
        have ih' := ih h
        rw [orderListQuantity_cons, orderListQuantity_cons, ih']
        ring
      · rw [runLifoStack_cons_delivery_ne hxd] at h
        cases h

private lemma runLifoStack_visit_quantity [DecidableEq O] (inst : RoutingInstance F O V)
    {s s' : List O} {vis : FactoryVisit F O}
    (h : runLifoStack s vis.eventsOf = some s') :
    orderListQuantity inst s' =
      orderListQuantity inst s + RoutePlan.visitLoadDelta inst vis := by
  rw [FactoryVisit.eventsOf_def, runLifoStack_append] at h
  cases hd : runLifoStack s (vis.deliveries.map SignedOrder.delivery) with
  | none =>
    rw [hd, Option.bind_none] at h
    cases h
  | some s₁ =>
    rw [hd, Option.bind_some, runLifoStack_map_pickup, Option.some.injEq] at h
    subst h
    rw [orderListQuantity_append, orderListQuantity_perm inst (List.reverse_perm _),
      runLifoStack_map_delivery_quantity inst hd, RoutePlan.visitLoadDelta_def]
    ring

private lemma runLifoStack_eventsOf_quantity [DecidableEq O] (inst : RoutingInstance F O V)
    {s stk : List O} {θ : RoutePlan F O}
    (h : runLifoStack s (RoutePlan.eventsOf θ) = some stk) :
    orderListQuantity inst stk =
      orderListQuantity inst s + (θ.map (RoutePlan.visitLoadDelta inst)).sum := by
  induction θ generalizing s with
  | nil =>
    simp only [RoutePlan.eventsOf_nil, runLifoStack_nil, Option.some.injEq] at h
    subst h
    simp
  | cons vis rest ih =>
    rw [RoutePlan.eventsOf_cons, runLifoStack_append] at h
    cases hvis : runLifoStack s vis.eventsOf with
    | none =>
      rw [hvis, Option.bind_none] at h
      cases h
    | some s₁ =>
      rw [hvis, Option.bind_some] at h
      rw [ih h, runLifoStack_visit_quantity inst hvis, List.map_cons, List.sum_cons]
      ring

/-- **Stack-load conservation**: whenever the LIFO stack machine reaches `stk` after `ℓ` visits of
`θ` from `carried.reverse`, the prefix load equals the total quantity on `stk`. -/
theorem RoutePlan.prefixLoad_eq_stackLoad [DecidableEq O] (inst : RoutingInstance F O V)
    {carried stk : List O} {θ : RoutePlan F O} {ℓ : ℕ}
    (h : runLifoStack carried.reverse (RoutePlan.eventsOf (θ.take ℓ)) = some stk) :
    RoutePlan.prefixLoad inst carried θ ℓ = orderListQuantity inst stk := by
  rw [runLifoStack_eventsOf_quantity inst h,
    orderListQuantity_perm inst (List.reverse_perm carried), RoutePlan.prefixLoad_def]

/-- Under a well-posed instance, every prefix accepted by the LIFO stack machine has nonnegative
prefix load. -/
theorem RoutePlan.prefixLoad_nonneg_of_runLifoStack [DecidableEq O] {inst : RoutingInstance F O V}
    (hwp : inst.WellPosed) {carried stk : List O} {θ : RoutePlan F O} {ℓ : ℕ}
    (h : runLifoStack carried.reverse (RoutePlan.eventsOf (θ.take ℓ)) = some stk) :
    0 ≤ RoutePlan.prefixLoad inst carried θ ℓ := by
  rw [RoutePlan.prefixLoad_eq_stackLoad inst h]
  exact orderListQuantity_nonneg hwp stk

/-- If the LIFO stack machine terminates with an empty stack on `θ`, the net load after all
`θ.length` visits is zero. -/
theorem RoutePlan.prefixLoad_length_eq_zero_of_runLifoStack [DecidableEq O]
    (inst : RoutingInstance F O V) {carried : List O} {θ : RoutePlan F O}
    (h : runLifoStack carried.reverse (RoutePlan.eventsOf θ) = some []) :
    RoutePlan.prefixLoad inst carried θ θ.length = 0 := by
  have htake : runLifoStack carried.reverse (RoutePlan.eventsOf (θ.take θ.length)) = some [] := by
    rwa [List.take_length]
  rw [RoutePlan.prefixLoad_eq_stackLoad inst htake, orderListQuantity_nil]

/-- Under a well-posed instance, if the full route plan `θ` empties the LIFO stack, every prefix
load of `θ` is nonnegative. -/
theorem RoutePlan.prefixLoad_nonneg_of_runLifoStack_nil [DecidableEq O]
    {inst : RoutingInstance F O V} (hwp : inst.WellPosed) {carried : List O}
    {θ : RoutePlan F O} (h : runLifoStack carried.reverse (RoutePlan.eventsOf θ) = some [])
    (ℓ : ℕ) :
    0 ≤ RoutePlan.prefixLoad inst carried θ ℓ := by
  have hsplit : RoutePlan.eventsOf θ =
      RoutePlan.eventsOf (θ.take ℓ) ++ RoutePlan.eventsOf (θ.drop ℓ) := by
    rw [← RoutePlan.eventsOf_append, List.take_append_drop]
  rw [hsplit, runLifoStack_append] at h
  cases hpref : runLifoStack carried.reverse (RoutePlan.eventsOf (θ.take ℓ)) with
  | none =>
    rw [hpref, Option.bind_none] at h
    cases h
  | some stk =>
    exact RoutePlan.prefixLoad_nonneg_of_runLifoStack hwp hpref

end CapacityAndLoadConservation

section FundamentalRoutingConstraints

variable {F O V : Type*}

/-- Travel-time consistency for `θ` from optional current vehicle status `curr`: if `curr` is
`some (f₀, td₀)` and `θ` begins with `vis₁`, `vis₁.arrivalTime - td₀ = inst.travel f₀ vis₁.factory`;
and for every consecutive pair `(j, j + 1)`, `θ[j + 1].arrivalTime - θ[j].departureTime =
inst.travel θ[j].factory θ[j + 1].factory`. -/
def RoutePlan.SatisfiesTravelTimes (inst : RoutingInstance F O V) (curr : Option (F × ℝ))
    (θ : RoutePlan F O) : Prop :=
  (match curr, θ with
    | some (f₀, td₀), vis₁ :: _ => vis₁.arrivalTime - td₀ = inst.travel f₀ vis₁.factory
    | _, _ => True) ∧
  (∀ j (hj : j + 1 < θ.length),
    θ[j + 1].arrivalTime - θ[j].departureTime = inst.travel θ[j].factory θ[j + 1].factory)

/-- Definitional unfolding of `RoutePlan.SatisfiesTravelTimes`. -/
theorem RoutePlan.satisfiesTravelTimes_def (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (θ : RoutePlan F O) :
    RoutePlan.SatisfiesTravelTimes inst curr θ =
      ((match curr, θ with
        | some (f₀, td₀), vis₁ :: _ => vis₁.arrivalTime - td₀ = inst.travel f₀ vis₁.factory
        | _, _ => True) ∧
      (∀ j (hj : j + 1 < θ.length),
        θ[j + 1].arrivalTime - θ[j].departureTime =
          inst.travel θ[j].factory θ[j + 1].factory)) := rfl

@[simp, grind =]
theorem RoutePlan.satisfiesTravelTimes_iff (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (θ : RoutePlan F O) :
    RoutePlan.SatisfiesTravelTimes inst curr θ ↔
      ((match curr, θ with
        | some (f₀, td₀), vis₁ :: _ => vis₁.arrivalTime - td₀ = inst.travel f₀ vis₁.factory
        | _, _ => True) ∧
      (∀ j (hj : j + 1 < θ.length),
        θ[j + 1].arrivalTime - θ[j].departureTime =
          inst.travel θ[j].factory θ[j + 1].factory)) := Iff.rfl

/-- An empty route plan trivially satisfies travel-time constraints. -/
theorem RoutePlan.satisfiesTravelTimes_nil (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) :
    RoutePlan.SatisfiesTravelTimes inst curr [] := by
  simp

/-- Cons characterization of `RoutePlan.SatisfiesTravelTimes`. -/
theorem RoutePlan.satisfiesTravelTimes_cons (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (vis : FactoryVisit F O) (θ : RoutePlan F O) :
    RoutePlan.SatisfiesTravelTimes inst curr (vis :: θ) ↔
      (match curr with
        | some (f₀, td₀) => vis.arrivalTime - td₀ = inst.travel f₀ vis.factory
        | none => True) ∧
      RoutePlan.SatisfiesTravelTimes inst (some (vis.factory, vis.departureTime)) θ := by
  rw [RoutePlan.satisfiesTravelTimes_iff, RoutePlan.satisfiesTravelTimes_iff]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨?_, ?_, ?_⟩
    · cases curr <;> exact hc
    · cases θ with
      | nil => trivial
      | cons vis₂ rest => exact hall 0 (by simp)
    · intro j hj
      exact hall (j + 1) (by simpa using Nat.succ_lt_succ hj)
  · rintro ⟨hc, hnext, hrest⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · cases curr <;> exact hc
    · cases j with
      | zero =>
        cases θ with
        | nil => simp at hj
        | cons vis₂ rest => exact hnext
      | succ j' => exact hrest j' (by simpa using Nat.lt_of_succ_lt_succ hj)

/-- Service and waiting-time bounds along `θ` for waiting times `waiting`: `waiting` matches `θ`
in length, every waiting time is nonnegative, and `ta^j + η^j + visitServiceTime inst θ[j] ≤ td^j`.
-/
def RoutePlan.SatisfiesServiceBounds (inst : RoutingInstance F O V) (θ : RoutePlan F O)
    (waiting : List ℝ) : Prop :=
  waiting.length = θ.length ∧
    ∀ j (hj : j < θ.length) (hw : j < waiting.length),
      0 ≤ waiting[j] ∧ θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] ≤
        θ[j].departureTime

/-- Definitional unfolding of `RoutePlan.SatisfiesServiceBounds`. -/
theorem RoutePlan.satisfiesServiceBounds_def (inst : RoutingInstance F O V) (θ : RoutePlan F O)
    (waiting : List ℝ) :
    RoutePlan.SatisfiesServiceBounds inst θ waiting =
      (waiting.length = θ.length ∧
        ∀ j (hj : j < θ.length) (hw : j < waiting.length),
          0 ≤ waiting[j] ∧ θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] ≤
            θ[j].departureTime) := rfl

@[simp, grind =]
theorem RoutePlan.satisfiesServiceBounds_iff (inst : RoutingInstance F O V) (θ : RoutePlan F O)
    (waiting : List ℝ) :
    RoutePlan.SatisfiesServiceBounds inst θ waiting ↔
      (waiting.length = θ.length ∧
        ∀ j (hj : j < θ.length) (hw : j < waiting.length),
          0 ≤ waiting[j] ∧ θ[j].arrivalTime + waiting[j] + visitServiceTime inst θ[j] ≤
            θ[j].departureTime) := Iff.rfl

/-- An empty route plan with empty waiting list satisfies service bounds. -/
theorem RoutePlan.satisfiesServiceBounds_nil (inst : RoutingInstance F O V) :
    RoutePlan.SatisfiesServiceBounds inst [] [] := by
  simp

/-- Cons characterization of `RoutePlan.SatisfiesServiceBounds`. -/
theorem RoutePlan.satisfiesServiceBounds_cons (inst : RoutingInstance F O V)
    (vis : FactoryVisit F O) (θ : RoutePlan F O) (w : ℝ) (ws : List ℝ) :
    RoutePlan.SatisfiesServiceBounds inst (vis :: θ) (w :: ws) ↔
      0 ≤ w ∧ vis.arrivalTime + w + visitServiceTime inst vis ≤ vis.departureTime ∧
        RoutePlan.SatisfiesServiceBounds inst θ ws := by
  rw [RoutePlan.satisfiesServiceBounds_iff, RoutePlan.satisfiesServiceBounds_iff]
  constructor
  · rintro ⟨hlen, hall⟩
    have h0 := hall 0 (by simp) (by simp)
    refine ⟨h0.1, h0.2, by simpa using hlen, fun j hj hw ↦ ?_⟩
    exact hall (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hw)
  · rintro ⟨hw0, hbd, hlen, hrest⟩
    refine ⟨by simp [hlen], fun j hj hw ↦ ?_⟩
    cases j with
    | zero => exact ⟨hw0, hbd⟩
    | succ j' => exact hrest j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hw)

/-- Length equality projection from `RoutePlan.SatisfiesServiceBounds`. -/
theorem RoutePlan.SatisfiesServiceBounds.length_eq {inst : RoutingInstance F O V}
    {θ : RoutePlan F O} {waiting : List ℝ} (h : RoutePlan.SatisfiesServiceBounds inst θ waiting) :
    waiting.length = θ.length := h.1

/-- Elementwise bound projection from `RoutePlan.SatisfiesServiceBounds` using only `j < θ.length`.
-/
theorem RoutePlan.SatisfiesServiceBounds.getElem {inst : RoutingInstance F O V}
    {θ : RoutePlan F O} {waiting : List ℝ} (h : RoutePlan.SatisfiesServiceBounds inst θ waiting)
    {j : ℕ} (hj : j < θ.length) :
    0 ≤ waiting[j]'(h.1 ▸ hj) ∧
      θ[j].arrivalTime + waiting[j]'(h.1 ▸ hj) + visitServiceTime inst θ[j] ≤
        θ[j].departureTime :=
  h.2 j hj (h.1 ▸ hj)

/-- Fundamental routing constraints: travel-time consistency together with service and waiting
time bounds. -/
def RoutePlan.SatisfiesRoutingConstraints (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (θ : RoutePlan F O) (waiting : List ℝ) : Prop :=
  RoutePlan.SatisfiesTravelTimes inst curr θ ∧ RoutePlan.SatisfiesServiceBounds inst θ waiting

/-- Definitional unfolding of `RoutePlan.SatisfiesRoutingConstraints`. -/
theorem RoutePlan.satisfiesRoutingConstraints_def (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (θ : RoutePlan F O) (waiting : List ℝ) :
    RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting =
      (RoutePlan.SatisfiesTravelTimes inst curr θ ∧
        RoutePlan.SatisfiesServiceBounds inst θ waiting) := rfl

@[simp, grind =]
theorem RoutePlan.satisfiesRoutingConstraints_iff (inst : RoutingInstance F O V)
    (curr : Option (F × ℝ)) (θ : RoutePlan F O) (waiting : List ℝ) :
    RoutePlan.SatisfiesRoutingConstraints inst curr θ waiting ↔
      (RoutePlan.SatisfiesTravelTimes inst curr θ ∧
        RoutePlan.SatisfiesServiceBounds inst θ waiting) := Iff.rfl

end FundamentalRoutingConstraints

end Papers.arxiv_2405_01915
