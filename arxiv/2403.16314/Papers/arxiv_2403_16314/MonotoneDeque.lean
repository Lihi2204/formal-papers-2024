module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith

/-!
# Balanced Functional Deques and Monotonic Sliding-Window Minimum Deques

This module provides the `O(1)`-amortized functional double-ended queue (`BalDeque`) and monotonic
sliding-window minimum deque (`MonoDequeInv`, `pushBackMono`, `popFrontLe`, `minValMono`) in the
`Cslib.Algorithms.Lean.TimeM ℕ` cost monad, used to implement Section 5.1 (*Monotonic
rebordering*) of Kleitos Papadopoulos, *"A Novel exact algorithm for economic lot-sizing with
piecewise linear production costs"* (`arXiv:2403.16314`).

## Cost model

Every deque operation and rebalance traversal is explicitly ticked in `TimeM ℕ`:
- Elementary head/cons/comparison step: `1` tick.
- Rebalancing a two-list deque of size `k ≥ 2`: `2 * k` ticks (charging for `take`/`drop`/
  `reverse`).
- Banker/physicist potential `4 * q.pot` (where `q.pot = |q.front.length - q.back.length|`) proves
  `≤ 5` amortized ticks per `BalDeque` operation (`pushBack`, `popFront`, `popBack`, `peekFront`,
  `peekBack`).
- Monotone-deque potential `monoPot q = 4 * q.pot + 10 * q.size` proves `≤ 20` amortized ticks
  for `pushBackMono` and `≤ 5` amortized ticks for `popFrontLe` and `minValMono`.

## Main definitions

* `Papers.arxiv_2403_16314.BalDeque`: balanced two-list functional deque with `O(1)` amortized
  operations in `TimeM ℕ`.
* `Papers.arxiv_2403_16314.listInf`: `WithTop ℝ` infimum over a list.
* `Papers.arxiv_2403_16314.MonoDequeInv`, `monoPot`, `minValMono`, `pushBackMono`, `popFrontLe`:
  sliding-window minimum deque operations and 3-part dominance invariant.

## Main results

* `Papers.arxiv_2403_16314.BalDeque.pushBack_amortized`, `popFront_amortized`,
  `popBack_amortized`, `peekFront_amortized`, `peekBack_amortized`, `popFrontIf_spec`,
  `popBackIf_spec`: exact correctness and `O(1)` amortized bounds for `BalDeque`.
* `Papers.arxiv_2403_16314.minValMono_spec`, `pushBackMono_spec`, `popFrontLe_spec`: exact
  window-minimum correctness and `O(1)` amortized bounds for the monotone deque.
-/

public section

namespace Papers.arxiv_2403_16314

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Balanced Two-List Functional Deque (`O(1)` Amortized in `TimeM ℕ`) -/

/-- A balanced functional deque represented by two lists `front` and `back`, representing the
logical sequence `front ++ back.reverse`. -/
@[ext]
structure BalDeque (α : Type*) where
  /-- Elements accessible from the front (in order). -/
  front : List α
  /-- Elements accessible from the back (in reverse order). -/
  back : List α

namespace BalDeque

/-- The empty deque. -/
def empty {α : Type*} : BalDeque α := ⟨[], []⟩

/-- Logical list of elements in front-to-back order. -/
def toList {α : Type*} (q : BalDeque α) : List α :=
  q.front ++ q.back.reverse

/-- Number of elements in the deque. -/
def size {α : Type*} (q : BalDeque α) : ℕ :=
  q.front.length + q.back.length

/-- Imbalance potential `|front.length - back.length|`. -/
def pot {α : Type*} (q : BalDeque α) : ℕ :=
  Int.natAbs ((q.front.length : ℤ) - (q.back.length : ℤ))

/-- Formula lemma for `toList`. -/
theorem toList_eq {α : Type*} (q : BalDeque α) : q.toList = q.front ++ q.back.reverse := by
  rfl

/-- Logical length equals `size`. -/
@[simp]
theorem length_toList {α : Type*} (q : BalDeque α) : q.toList.length = q.size := by
  simp [toList, size]

/-- Empty deque has empty logical list. -/
@[simp]
theorem toList_empty {α : Type*} : (empty : BalDeque α).toList = [] := by
  rfl

/-- Empty deque has size `0`. -/
@[simp]
theorem size_empty {α : Type*} : (empty : BalDeque α).size = 0 := by
  rfl

/-- Empty deque has potential `0`. -/
@[simp]
theorem pot_empty {α : Type*} : (empty : BalDeque α).pot = 0 := by
  rfl

/-- Push `x` onto the back of the deque in `1` tick. -/
def pushBack {α : Type*} (q : BalDeque α) (x : α) : TimeM ℕ (BalDeque α) := do
  TimeM.tick 1
  return ⟨q.front, x :: q.back⟩

/-- Logical specification of `pushBack`. -/
@[simp]
theorem toList_pushBack {α : Type*} (q : BalDeque α) (x : α) :
    ⟪q.pushBack x⟫.toList = q.toList ++ [x] := by
  simp [pushBack, toList]

/-- Size specification of `pushBack`. -/
@[simp]
theorem size_pushBack {α : Type*} (q : BalDeque α) (x : α) :
    ⟪q.pushBack x⟫.size = q.size + 1 := by
  simp [pushBack, size]
  omega

/-- Amortized time bound for `pushBack`: `time + 4 * pot' ≤ 4 * pot + 5`. -/
theorem pushBack_amortized {α : Type*} (q : BalDeque α) (x : α) :
    (q.pushBack x).time + 4 * ⟪q.pushBack x⟫.pot ≤ 4 * q.pot + 5 := by
  simp only [pushBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
    List.length_cons]
  omega

/-- Helper: splitting a list of length `k` at `k / 2` and reversing the drop part preserves
`l.reverse`. -/
private lemma rebalance_front_toList {α : Type*} (l : List α) (h : ℕ) :
    (l.drop h).reverse ++ (l.take h).reverse = l.reverse := by
  rw [← List.reverse_append, List.take_append_drop]

/-- Helper: dropping `k / 2` elements from a list of length `k ≥ 2` yields a nonempty list. -/
private lemma drop_half_reverse_ne_nil {α : Type*} (a b : α) (xs : List α) :
    ((a :: b :: xs).drop ((xs.length + 2) / 2)).reverse ≠ [] := by
  intro h
  have hlen := congr_arg List.length h
  simp only [List.length_reverse, List.length_drop, List.length_cons, List.length_nil] at hlen
  omega

/-- Peek at the front element, rebalancing `back` if `front` is empty (charging `2 * back.length`
ticks for splitting and reversing). Returns `(head?, rebalancedDeque)`. -/
def peekFront {α : Type*} (q : BalDeque α) : TimeM ℕ (Option α × BalDeque α) :=
  match q.front with
  | x :: _ => do
      TimeM.tick 1
      return (some x, q)
  | [] =>
      match q.back with
      | [] => do
          TimeM.tick 1
          return (none, q)
      | [x] => do
          TimeM.tick 1
          return (some x, ⟨[x], []⟩)
      | b₁ :: b₂ :: bs => do
          let k := bs.length + 2
          TimeM.tick (2 * k + 1)
          let h := k / 2
          let newBack := (b₁ :: b₂ :: bs).take h
          let newFront := ((b₁ :: b₂ :: bs).drop h).reverse
          return (newFront.head?, ⟨newFront, newBack⟩)

/-- Logical specification of `peekFront`: preserves `toList` and returns `q.toList.head?`. -/
theorem peekFront_spec {α : Type*} (q : BalDeque α) :
    ⟪q.peekFront⟫.2.toList = q.toList ∧ ⟪q.peekFront⟫.1 = q.toList.head? := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons x fs =>
    simp [peekFront, toList]
  | nil =>
    cases back with
    | nil => simp [peekFront, toList]
    | cons b₁ bs' =>
      cases bs' with
      | nil => simp [peekFront, toList]
      | cons b₂ bs =>
        simp only [peekFront, ret_bind, ret_pure, toList, List.nil_append]
        have heq := rebalance_front_toList (b₁ :: b₂ :: bs) ((bs.length + 2) / 2)
        refine ⟨heq, ?_⟩
        rw [← heq]
        cases hnf : ((b₁ :: b₂ :: bs).drop ((bs.length + 2) / 2)).reverse with
        | nil => exact absurd hnf (drop_half_reverse_ne_nil b₁ b₂ bs)
        | cons y ys => simp

/-- Size preservation of `peekFront`. -/
@[simp]
theorem size_peekFront {α : Type*} (q : BalDeque α) :
    ⟪q.peekFront⟫.2.size = q.size := by
  rw [← length_toList, (peekFront_spec q).1, length_toList]

/-- Amortized time bound for `peekFront`: `time + 4 * pot' ≤ 4 * pot + 5`. -/
theorem peekFront_amortized {α : Type*} (q : BalDeque α) :
    (q.peekFront).time + 4 * ⟪q.peekFront⟫.2.pot ≤ 4 * q.pot + 5 := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons x fs =>
    simp only [peekFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure]
    omega
  | nil =>
    cases back with
    | nil =>
      simp only [peekFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure]
      omega
    | cons b₁ bs' =>
      cases bs' with
      | nil =>
        simp only [peekFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_nil, List.length_singleton]
        omega
      | cons b₂ bs =>
        simp only [peekFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_reverse, List.length_drop, List.length_take, List.length_cons,
          List.length_nil]
        omega

/-- Pop the front element of the deque, rebalancing `back` if `front` is empty. -/
def popFront {α : Type*} (q : BalDeque α) : TimeM ℕ (Option α × BalDeque α) :=
  match q.front with
  | x :: fs => do
      TimeM.tick 1
      return (some x, ⟨fs, q.back⟩)
  | [] =>
      match q.back with
      | [] => do
          TimeM.tick 1
          return (none, ⟨[], []⟩)
      | [x] => do
          TimeM.tick 1
          return (some x, ⟨[], []⟩)
      | b₁ :: b₂ :: bs => do
          let k := bs.length + 2
          TimeM.tick (2 * k + 1)
          let h := k / 2
          let newBack := (b₁ :: b₂ :: bs).take h
          let newFront := ((b₁ :: b₂ :: bs).drop h).reverse
          match newFront with
          | [] => return (none, ⟨[], newBack⟩)
          | x :: fs => return (some x, ⟨fs, newBack⟩)

/-- Logical specification of `popFront`. -/
theorem popFront_spec {α : Type*} (q : BalDeque α) :
    (q.toList = [] → ⟪q.popFront⟫.1 = none ∧ ⟪q.popFront⟫.2.toList = []) ∧
    (∀ x xs, q.toList = x :: xs → ⟪q.popFront⟫.1 = some x ∧ ⟪q.popFront⟫.2.toList = xs) := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons y fs =>
    refine ⟨fun h ↦ by simp [toList] at h, fun x xs h ↦ ?_⟩
    simp only [toList, List.cons_append] at h
    injection h with hxy hxs
    subst hxy; subst hxs
    simp [popFront, toList]
  | nil =>
    cases back with
    | nil =>
      refine ⟨fun _ ↦ by simp [popFront, toList], fun x xs h ↦ by simp [toList] at h⟩
    | cons b₁ bs' =>
      cases bs' with
      | nil =>
        refine ⟨fun h ↦ by simp [toList] at h, fun x xs h ↦ ?_⟩
        simp only [toList, List.nil_append, List.reverse_cons, List.reverse_nil] at h
        injection h with hxy hxs
        subst hxy; subst hxs
        simp [popFront, toList]
      | cons b₂ bs =>
        have heq := rebalance_front_toList (b₁ :: b₂ :: bs) ((bs.length + 2) / 2)
        cases hnf : ((b₁ :: b₂ :: bs).drop ((bs.length + 2) / 2)).reverse with
        | nil => exact absurd hnf (drop_half_reverse_ne_nil b₁ b₂ bs)
        | cons y ys =>
          have htot : (b₁ :: b₂ :: bs).reverse =
              y :: (ys ++ ((b₁ :: b₂ :: bs).take ((bs.length + 2) / 2)).reverse) := by
            rw [← heq, hnf]; rfl
          refine ⟨fun h ↦ by simp [toList, htot] at h, fun x xs h ↦ ?_⟩
          simp only [toList, List.nil_append, htot] at h
          injection h with hxy hxs
          subst hxy; subst hxs
          simp only [popFront, hnf, ret_bind, ret_pure, toList, true_and]

/-- Amortized time bound for `popFront`: `time + 4 * pot' ≤ 4 * pot + 5`. -/
theorem popFront_amortized {α : Type*} (q : BalDeque α) :
    (q.popFront).time + 4 * ⟪q.popFront⟫.2.pot ≤ 4 * q.pot + 5 := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons x fs =>
    simp only [popFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
      List.length_cons]
    omega
  | nil =>
    cases back with
    | nil =>
      simp only [popFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot]
      omega
    | cons b₁ bs' =>
      cases bs' with
      | nil =>
        simp only [popFront, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_nil, List.length_singleton]
        omega
      | cons b₂ bs =>
        have hlen : (((b₁ :: b₂ :: bs).drop ((bs.length + 2) / 2)).reverse).length =
            bs.length + 2 - (bs.length + 2) / 2 := by
          simp
        cases hnf : ((b₁ :: b₂ :: bs).drop ((bs.length + 2) / 2)).reverse with
        | nil => exact absurd hnf (drop_half_reverse_ne_nil b₁ b₂ bs)
        | cons y ys =>
          rw [hnf, List.length_cons] at hlen
          simp only [popFront, hnf, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure,
            pot, List.length_take, List.length_cons, List.length_nil]
          omega

/-- Peek at the back element, rebalancing `front` if `back` is empty. -/
def peekBack {α : Type*} (q : BalDeque α) : TimeM ℕ (Option α × BalDeque α) :=
  match q.back with
  | x :: _ => do
      TimeM.tick 1
      return (some x, q)
  | [] =>
      match q.front with
      | [] => do
          TimeM.tick 1
          return (none, q)
      | [x] => do
          TimeM.tick 1
          return (some x, ⟨[], [x]⟩)
      | f₁ :: f₂ :: fs => do
          let k := fs.length + 2
          TimeM.tick (2 * k + 1)
          let h := k / 2
          let newFront := (f₁ :: f₂ :: fs).take h
          let newBack := ((f₁ :: f₂ :: fs).drop h).reverse
          return (newBack.head?, ⟨newFront, newBack⟩)

/-- Logical specification of `peekBack`: preserves `toList` and returns `q.toList.getLast?`. -/
theorem peekBack_spec {α : Type*} (q : BalDeque α) :
    ⟪q.peekBack⟫.2.toList = q.toList ∧ ⟪q.peekBack⟫.1 = q.toList.getLast? := by
  rcases q with ⟨front, back⟩
  cases back with
  | cons x bs =>
    simp [peekBack, toList]
  | nil =>
    cases front with
    | nil => simp [peekBack, toList]
    | cons f₁ fs' =>
      cases fs' with
      | nil => simp [peekBack, toList]
      | cons f₂ fs =>
        simp only [peekBack, ret_bind, ret_pure, toList, List.reverse_nil, List.append_nil,
          List.reverse_reverse, List.take_append_drop, true_and]
        cases hnb : ((f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2)).reverse with
        | nil => exact absurd hnb (drop_half_reverse_ne_nil f₁ f₂ fs)
        | cons y ys =>
          have hdrop : (f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2) = ys.reverse ++ [y] := by
            have := congr_arg List.reverse hnb
            simpa using this
          have heq : f₁ :: f₂ :: fs =
              ((f₁ :: f₂ :: fs).take ((fs.length + 2) / 2) ++ ys.reverse) ++ [y] := by
            rw [List.append_assoc, ← hdrop, List.take_append_drop]
          rw [heq, List.getLast?_concat]
          rfl

/-- Size preservation of `peekBack`. -/
@[simp]
theorem size_peekBack {α : Type*} (q : BalDeque α) :
    ⟪q.peekBack⟫.2.size = q.size := by
  rw [← length_toList, (peekBack_spec q).1, length_toList]

/-- Amortized time bound for `peekBack`: `time + 4 * pot' ≤ 4 * pot + 5`. -/
theorem peekBack_amortized {α : Type*} (q : BalDeque α) :
    (q.peekBack).time + 4 * ⟪q.peekBack⟫.2.pot ≤ 4 * q.pot + 5 := by
  rcases q with ⟨front, back⟩
  cases back with
  | cons x bs =>
    simp only [peekBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure]
    omega
  | nil =>
    cases front with
    | nil =>
      simp only [peekBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure]
      omega
    | cons f₁ fs' =>
      cases fs' with
      | nil =>
        simp only [peekBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_nil, List.length_singleton]
        omega
      | cons f₂ fs =>
        simp only [peekBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_reverse, List.length_drop, List.length_take, List.length_cons,
          List.length_nil]
        omega

/-- Pop the back element of the deque, rebalancing `front` if `back` is empty. -/
def popBack {α : Type*} (q : BalDeque α) : TimeM ℕ (Option α × BalDeque α) :=
  match q.back with
  | x :: bs => do
      TimeM.tick 1
      return (some x, ⟨q.front, bs⟩)
  | [] =>
      match q.front with
      | [] => do
          TimeM.tick 1
          return (none, ⟨[], []⟩)
      | [x] => do
          TimeM.tick 1
          return (some x, ⟨[], []⟩)
      | f₁ :: f₂ :: fs => do
          let k := fs.length + 2
          TimeM.tick (2 * k + 1)
          let h := k / 2
          let newFront := (f₁ :: f₂ :: fs).take h
          let newBack := ((f₁ :: f₂ :: fs).drop h).reverse
          match newBack with
          | [] => return (none, ⟨newFront, []⟩)
          | x :: bs => return (some x, ⟨newFront, bs⟩)

/-- Helper: `as ++ [a] = bs ++ [b]` implies `as = bs ∧ a = b`. -/
private lemma append_singleton_inj {α : Type*} {as bs : List α} {a b : α}
    (h : as ++ [a] = bs ++ [b]) : as = bs ∧ a = b := by
  have h1 := List.append_inj_right' h rfl
  have h2 := List.append_inj_left' h rfl
  exact ⟨h2, List.singleton_injective h1⟩

/-- Logical specification of `popBack`. -/
theorem popBack_spec {α : Type*} (q : BalDeque α) :
    (q.toList = [] → ⟪q.popBack⟫.1 = none ∧ ⟪q.popBack⟫.2.toList = []) ∧
    (∀ xs x, q.toList = xs ++ [x] → ⟪q.popBack⟫.1 = some x ∧ ⟪q.popBack⟫.2.toList = xs) := by
  rcases q with ⟨front, back⟩
  cases back with
  | cons y bs =>
    refine ⟨fun h ↦ by simp [toList] at h, fun xs x h ↦ ?_⟩
    simp only [toList, List.reverse_cons, ← List.append_assoc] at h
    obtain ⟨hxs, hxy⟩ := append_singleton_inj h
    subst hxy; subst hxs
    simp [popBack, toList]
  | nil =>
    cases front with
    | nil =>
      refine ⟨fun _ ↦ by simp [popBack, toList], fun xs x h ↦ by simp [toList] at h⟩
    | cons f₁ fs' =>
      cases fs' with
      | nil =>
        refine ⟨fun h ↦ by simp [toList] at h, fun xs x h ↦ ?_⟩
        simp only [toList, List.reverse_nil, List.append_nil] at h
        obtain ⟨hxs, hxy⟩ := append_singleton_inj (as := []) h
        subst hxy; subst hxs
        simp [popBack, toList]
      | cons f₂ fs =>
        cases hnb : ((f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2)).reverse with
        | nil => exact absurd hnb (drop_half_reverse_ne_nil f₁ f₂ fs)
        | cons y bs =>
          have hdrop : (f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2) = bs.reverse ++ [y] := by
            have := congr_arg List.reverse hnb
            simpa using this
          have htot : f₁ :: f₂ :: fs =
              ((f₁ :: f₂ :: fs).take ((fs.length + 2) / 2) ++ bs.reverse) ++ [y] := by
            rw [List.append_assoc, ← hdrop, List.take_append_drop]
          refine ⟨fun h ↦ by simp [toList] at h, fun xs x h ↦ ?_⟩
          have h' : ((f₁ :: f₂ :: fs).take ((fs.length + 2) / 2) ++ bs.reverse) ++ [y] =
              xs ++ [x] := by
            rw [toList, List.reverse_nil, List.append_nil] at h
            rw [← htot]
            exact h
          obtain ⟨hxs, hxy⟩ := append_singleton_inj h'
          subst hxy; subst hxs
          simp only [popBack, hnb, ret_bind, ret_pure, toList, true_and]

/-- Amortized time bound for `popBack`: `time + 4 * pot' ≤ 4 * pot + 5`. -/
theorem popBack_amortized {α : Type*} (q : BalDeque α) :
    (q.popBack).time + 4 * ⟪q.popBack⟫.2.pot ≤ 4 * q.pot + 5 := by
  rcases q with ⟨front, back⟩
  cases back with
  | cons x bs =>
    simp only [popBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
      List.length_cons]
    omega
  | nil =>
    cases front with
    | nil =>
      simp only [popBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot]
      omega
    | cons f₁ fs' =>
      cases fs' with
      | nil =>
        simp only [popBack, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure, pot,
          List.length_nil, List.length_singleton]
        omega
      | cons f₂ fs =>
        have hlen : (((f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2)).reverse).length =
            fs.length + 2 - (fs.length + 2) / 2 := by
          simp
        cases hnb : ((f₁ :: f₂ :: fs).drop ((fs.length + 2) / 2)).reverse with
        | nil => exact absurd hnb (drop_half_reverse_ne_nil f₁ f₂ fs)
        | cons y bs =>
          rw [hnb, List.length_cons] at hlen
          simp only [popBack, hnb, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure,
            pot, List.length_take, List.length_cons, List.length_nil]
          omega

/-- Conditional front pop: if the front element satisfies `p`, pops and returns `some x`; otherwise
leaves the logical sequence unchanged and returns `none`. -/
def popFrontIf {α : Type*} (p : α → Bool) (q : BalDeque α) :
    TimeM ℕ (Option α × BalDeque α) := do
  let (opt, q1) ← q.peekFront
  match opt with
  | some x =>
      if p x then
        let (_, q2) ← q1.popFront
        return (some x, q2)
      else
        return (none, q1)
  | none => return (none, q1)

/-- Specification and amortized bound for `popFrontIf`. -/
theorem popFrontIf_spec {α : Type*} (p : α → Bool) (q : BalDeque α) :
    (∀ x, ⟪q.popFrontIf p⟫.1 = some x →
      p x = true ∧
      q.toList = x :: ⟪q.popFrontIf p⟫.2.toList ∧
      ⟪q.popFrontIf p⟫.2.size + 1 = q.size ∧
      (q.popFrontIf p).time + 4 * ⟪q.popFrontIf p⟫.2.pot ≤ 4 * q.pot + 10) ∧
    (⟪q.popFrontIf p⟫.1 = none →
      ⟪q.popFrontIf p⟫.2.toList = q.toList ∧
      (∀ x xs, q.toList = x :: xs → p x = false) ∧
      (q.popFrontIf p).time + 4 * ⟪q.popFrontIf p⟫.2.pot ≤ 4 * q.pot + 5) := by
  have hpk := peekFront_spec q
  have hpk_am := peekFront_amortized q
  cases hopt : ⟪q.peekFront⟫.1 with
  | none =>
    have hnil : q.toList = [] := by
      have h := hpk.2; rw [hopt] at h
      cases hq : q.toList with
      | nil => rfl
      | cons y ys => simp [hq] at h
    refine ⟨fun x hx ↦ by simp [popFrontIf, hopt] at hx, fun _ ↦ ?_⟩
    simp only [popFrontIf, hopt, ret_bind, ret_pure, time_bind, time_pure, add_zero]
    exact ⟨hpk.1, fun x xs h ↦ by simp [hnil] at h, hpk_am⟩
  | some y =>
    have hcons : ∃ ys, q.toList = y :: ys := by
      have h := hpk.2; rw [hopt] at h
      cases hq : q.toList with
      | nil => simp [hq] at h
      | cons a as =>
        simp only [hq, List.head?_cons, Option.some.injEq] at h
        subst h; exact ⟨as, rfl⟩
    rcases hcons with ⟨ys, hqeq⟩
    by_cases hp : p y = true
    · have hpop := (popFront_spec ⟪q.peekFront⟫.2).2 y ys (by rw [hpk.1, hqeq])
      have hpop_am := popFront_amortized ⟪q.peekFront⟫.2
      refine ⟨fun x hx ↦ ?_, fun h ↦ by simp [popFrontIf, hopt, hp] at h⟩
      simp only [popFrontIf, hopt, hp, ↓reduceIte, ret_bind, ret_pure, Option.some.injEq] at hx
      subst hx
      simp only [popFrontIf, hopt, hp, ↓reduceIte, ret_bind, ret_pure, time_bind, time_pure,
        add_zero]
      refine ⟨trivial, by rw [hqeq, hpop.2], ?_, by omega⟩
      have hsz : ⟪⟪q.peekFront⟫.2.popFront⟫.2.size = ys.length := by
        rw [← length_toList, hpop.2]
      have hszq : q.size = ys.length + 1 := by
        rw [← length_toList, hqeq, List.length_cons]
      omega
    · have hpf : p y = false := Bool.eq_false_iff.mpr hp
      refine ⟨fun x hx ↦ by simp [popFrontIf, hopt, hpf] at hx, fun _ ↦ ?_⟩
      simp only [popFrontIf, hopt, hpf, Bool.false_eq_true, ↓reduceIte, ret_bind, ret_pure,
        time_bind, time_pure, add_zero]
      refine ⟨hpk.1, fun x xs h ↦ ?_, hpk_am⟩
      rw [hqeq] at h
      injection h with hxy _
      subst hxy; exact hpf

/-- Conditional back pop: if the back element satisfies `p`, pops and returns `some x`; otherwise
leaves the logical sequence unchanged and returns `none`. -/
def popBackIf {α : Type*} (p : α → Bool) (q : BalDeque α) :
    TimeM ℕ (Option α × BalDeque α) := do
  let (opt, q1) ← q.peekBack
  match opt with
  | some x =>
      if p x then
        let (_, q2) ← q1.popBack
        return (some x, q2)
      else
        return (none, q1)
  | none => return (none, q1)

/-- Specification and amortized bound for `popBackIf`. -/
theorem popBackIf_spec {α : Type*} (p : α → Bool) (q : BalDeque α) :
    (∀ x, ⟪q.popBackIf p⟫.1 = some x →
      p x = true ∧
      q.toList = ⟪q.popBackIf p⟫.2.toList ++ [x] ∧
      ⟪q.popBackIf p⟫.2.size + 1 = q.size ∧
      (q.popBackIf p).time + 4 * ⟪q.popBackIf p⟫.2.pot ≤ 4 * q.pot + 10) ∧
    (⟪q.popBackIf p⟫.1 = none →
      ⟪q.popBackIf p⟫.2.toList = q.toList ∧
      (∀ xs x, q.toList = xs ++ [x] → p x = false) ∧
      (q.popBackIf p).time + 4 * ⟪q.popBackIf p⟫.2.pot ≤ 4 * q.pot + 5) := by
  have hpk := peekBack_spec q
  have hpk_am := peekBack_amortized q
  cases hopt : ⟪q.peekBack⟫.1 with
  | none =>
    have hnil : q.toList = [] := by
      have h := hpk.2; rw [hopt] at h
      cases hq : q.toList using List.reverseRecOn with
      | nil => rfl
      | append_singleton ys y => simp [hq] at h
    refine ⟨fun x hx ↦ by simp [popBackIf, hopt] at hx, fun _ ↦ ?_⟩
    simp only [popBackIf, hopt, ret_bind, ret_pure, time_bind, time_pure, add_zero]
    exact ⟨hpk.1, fun xs x h ↦ by simp [hnil] at h, hpk_am⟩
  | some y =>
    have hsnoc : ∃ ys, q.toList = ys ++ [y] := by
      have h := hpk.2; rw [hopt] at h
      cases hq : q.toList using List.reverseRecOn with
      | nil => simp [hq] at h
      | append_singleton as a =>
        simp only [hq, List.getLast?_concat, Option.some.injEq] at h
        subst h; exact ⟨as, rfl⟩
    rcases hsnoc with ⟨ys, hqeq⟩
    by_cases hp : p y = true
    · have hpop := (popBack_spec ⟪q.peekBack⟫.2).2 ys y (by rw [hpk.1, hqeq])
      have hpop_am := popBack_amortized ⟪q.peekBack⟫.2
      refine ⟨fun x hx ↦ ?_, fun h ↦ by simp [popBackIf, hopt, hp] at h⟩
      simp only [popBackIf, hopt, hp, ↓reduceIte, ret_bind, ret_pure, Option.some.injEq] at hx
      subst hx
      simp only [popBackIf, hopt, hp, ↓reduceIte, ret_bind, ret_pure, time_bind, time_pure,
        add_zero]
      refine ⟨trivial, by rw [hqeq, hpop.2], ?_, by omega⟩
      have hsz : ⟪⟪q.peekBack⟫.2.popBack⟫.2.size = ys.length := by
        rw [← length_toList, hpop.2]
      have hszq : q.size = ys.length + 1 := by
        rw [← length_toList, hqeq, List.length_append, List.length_singleton]
      omega
    · have hpf : p y = false := Bool.eq_false_iff.mpr hp
      refine ⟨fun x hx ↦ by simp [popBackIf, hopt, hpf] at hx, fun _ ↦ ?_⟩
      simp only [popBackIf, hopt, hpf, Bool.false_eq_true, ↓reduceIte, ret_bind, ret_pure,
        time_bind, time_pure, add_zero]
      refine ⟨hpk.1, fun xs x h ↦ ?_, hpk_am⟩
      rw [hqeq] at h
      obtain ⟨_, hxy⟩ := append_singleton_inj h
      subst hxy; exact hpf

end BalDeque

/-! ### Monotonic Sliding-Window Minimum Deque -/

/-- Infimum of a `WithTop ℝ`-valued function over a list. -/
def listInf {α : Type*} (f : α → WithTop ℝ) : List α → WithTop ℝ
  | [] => ⊤
  | x :: xs => min (f x) (listInf f xs)

/-- `listInf` of the empty list is `⊤`. -/
@[simp]
theorem listInf_nil {α : Type*} (f : α → WithTop ℝ) : listInf f [] = ⊤ := by
  rfl

/-- `listInf` of a cons list is `min (f x) (listInf f xs)`. -/
@[simp]
theorem listInf_cons {α : Type*} (f : α → WithTop ℝ) (x : α) (xs : List α) :
    listInf f (x :: xs) = min (f x) (listInf f xs) := by
  rfl

/-- `listInf` is bounded above by `f x` for every `x ∈ l`. -/
theorem listInf_le {α : Type*} {f : α → WithTop ℝ} {l : List α} {x : α} (hx : x ∈ l) :
    listInf f l ≤ f x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

/-- `c ≤ listInf f l` iff `∀ x ∈ l, c ≤ f x`. -/
theorem le_listInf_iff {α : Type*} {f : α → WithTop ℝ} {l : List α} {c : WithTop ℝ} :
    c ≤ listInf f l ↔ ∀ x ∈ l, c ≤ f x := by
  induction l with
  | nil => simp [listInf]
  | cons a as ih =>
    simp only [listInf, le_min_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- `listInf f l` equals `(l.toFinset).inf f`. -/
theorem listInf_eq_finset_inf {α : Type*} [DecidableEq α] (f : α → WithTop ℝ) (l : List α) :
    listInf f l = l.toFinset.inf f := by
  apply le_antisymm
  · refine Finset.le_inf fun x hx ↦ listInf_le (List.mem_toFinset.mp hx)
  · rw [le_listInf_iff]
    intro x hx
    exact Finset.inf_le (List.mem_toFinset.mpr hx)

/-- Helper: if `List.Sublist l (a ++ b)` and no element of `l` lies in `a`, then
`List.Sublist l b`. -/
private lemma sublist_of_append_left_disjoint {α : Type*} {l a b : List α}
    (hsub : List.Sublist l (a ++ b)) (hdisj : ∀ x ∈ l, x ∉ a) : List.Sublist l b := by
  induction a generalizing l with
  | nil => simpa using hsub
  | cons hd tl ih =>
    cases hsub with
    | cons _ h =>
      exact ih h fun x hx hmem ↦ hdisj x hx (List.mem_cons_of_mem hd hmem)
    | cons_cons _ h =>
      exfalso
      exact hdisj hd (List.mem_cons_self ..) (List.mem_cons_self ..)

/-- Potential for a monotonic sliding-window deque: `4 * q.pot + 10 * q.size`. -/
def monoPot (q : BalDeque (ℝ × WithTop ℝ)) : ℕ :=
  4 * q.pot + 10 * q.size

/-- Potential of the empty monotone deque is `0`. -/
@[simp]
theorem monoPot_empty : monoPot BalDeque.empty = 0 := by
  simp [monoPot]

/-- 3-part sliding-window minimum deque invariant relating the monotone deque `q` to the full
window `W` of `(key, val)` pairs (sorted in non-decreasing `.1`). -/
structure MonoDequeInv (W : List (ℝ × WithTop ℝ)) (q : BalDeque (ℝ × WithTop ℝ)) : Prop where
  /-- `q.toList` is a subsequence of `W`. -/
  sublist : List.Sublist q.toList W
  /-- Values `.2` in `q.toList` are non-decreasing. -/
  val_mono : q.toList.Pairwise (fun a b ↦ a.2 ≤ b.2)
  /-- Every window element `w ∈ W` is dominated by some `e ∈ q.toList` with `w.1 ≤ e.1` and
  `e.2 ≤ w.2`. -/
  dom : ∀ w ∈ W, ∃ e ∈ q.toList, w.1 ≤ e.1 ∧ e.2 ≤ w.2

/-- Empty window invariant. -/
theorem monoDequeInv_empty : MonoDequeInv [] BalDeque.empty :=
  ⟨by simp, by simp, fun _ h ↦ by simp at h⟩

/-- Query the current window minimum from a `MonoDeque` in `O(1)` amortized time. -/
def minValMono (q : BalDeque (ℝ × WithTop ℝ)) :
    TimeM ℕ (WithTop ℝ × BalDeque (ℝ × WithTop ℝ)) := do
  let (opt, q1) ← q.peekFront
  return (match opt with | some e => e.2 | none => ⊤, q1)

/-- Correctness and amortized time bound of `minValMono`. -/
theorem minValMono_spec {W : List (ℝ × WithTop ℝ)} {q : BalDeque (ℝ × WithTop ℝ)}
    (hinv : MonoDequeInv W q) :
    ⟪minValMono q⟫.1 = listInf Prod.snd W ∧
    MonoDequeInv W ⟪minValMono q⟫.2 ∧
    (minValMono q).time + monoPot ⟪minValMono q⟫.2 ≤ monoPot q + 5 := by
  have hpk := BalDeque.peekFront_spec q
  have hpk_am := BalDeque.peekFront_amortized q
  have hinv' : MonoDequeInv W ⟪minValMono q⟫.2 := by
    simp only [minValMono, ret_bind, ret_pure]
    exact ⟨hpk.1.symm ▸ hinv.sublist, hpk.1.symm ▸ hinv.val_mono,
      fun w hw ↦ by simpa [hpk.1] using hinv.dom w hw⟩
  have ham : (minValMono q).time + monoPot ⟪minValMono q⟫.2 ≤ monoPot q + 5 := by
    simp only [minValMono, time_bind, time_pure, add_zero, ret_bind, ret_pure, monoPot,
      BalDeque.size_peekFront]
    omega
  refine ⟨?_, hinv', ham⟩
  simp only [minValMono, ret_bind, ret_pure]
  cases hlist : q.toList with
  | nil =>
    have hopt : ⟪q.peekFront⟫.1 = none := by rw [hpk.2, hlist]; rfl
    rw [hopt]
    cases hW : W with
    | nil => rfl
    | cons w ws =>
      obtain ⟨e, he, _, _⟩ := hinv.dom w (by simp [hW])
      simp [hlist] at he
  | cons hd tl =>
    have hopt : ⟪q.peekFront⟫.1 = some hd := by rw [hpk.2, hlist]; rfl
    rw [hopt]
    apply le_antisymm
    · rw [le_listInf_iff]
      intro w hw
      obtain ⟨e, he, _, hew⟩ := hinv.dom w hw
      rw [hlist] at he
      rcases List.mem_cons.mp he with rfl | hetl
      · exact hew
      · have hvm := hinv.val_mono
        rw [hlist, List.pairwise_cons] at hvm
        exact (hvm.1 e hetl).trans hew
    · exact listInf_le (hinv.sublist.subset (by simp [hlist]))

/-- Pop all elements from the back of `q` whose value is `≥ v`, keeping `q` monotonic before
pushing `(k, v)`. -/
noncomputable def popBackGe (v : WithTop ℝ) (q : BalDeque (ℝ × WithTop ℝ)) :
    TimeM ℕ (BalDeque (ℝ × WithTop ℝ)) :=
  let step := q.popBackIf (fun e ↦ decide (v ≤ e.2))
  match _h : step.ret with
  | (some _y, q1) =>
      let rest := popBackGe v q1
      ⟨rest.ret, step.time + rest.time⟩
  | (none, q1) => ⟨q1, step.time⟩
termination_by q.size
decreasing_by
  have h1 : step.ret.1 = some _y := by rw [_h]
  have h2 : step.ret.2 = q1 := by rw [_h]
  have hsz := (BalDeque.popBackIf_spec (fun e : ℝ × WithTop ℝ ↦ decide (v ≤ e.2)) q).1 _y h1
  rw [h2] at hsz
  omega

/-- Specification and amortized bound (`≤ 5`) for `popBackGe`. -/
private theorem popBackGe_spec (v : WithTop ℝ) (q : BalDeque (ℝ × WithTop ℝ)) :
    ∃ dropped : List (ℝ × WithTop ℝ),
      q.toList = ⟪popBackGe v q⟫.toList ++ dropped ∧
      (∀ e ∈ dropped, v ≤ e.2) ∧
      (∀ xs x, ⟪popBackGe v q⟫.toList = xs ++ [x] → x.2 < v) ∧
      (popBackGe v q).time + monoPot ⟪popBackGe v q⟫ ≤ monoPot q + 5 := by
  induction hn : q.size using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    let step := q.popBackIf (fun e ↦ decide (v ≤ e.2))
    have hspec := BalDeque.popBackIf_spec (fun e : ℝ × WithTop ℝ ↦ decide (v ≤ e.2)) q
    cases hret : step.ret with
    | mk opt q1 =>
      have h1 : step.ret.1 = opt := by rw [hret]
      have h2 : step.ret.2 = q1 := by rw [hret]
      cases opt with
      | none =>
        have hpop : popBackGe v q = TimeM.mk q1 step.time := by
          conv_lhs => rw [popBackGe]
          change (match _h : step.ret with
            | (some _, q1) => TimeM.mk (popBackGe v q1).ret (step.time + (popBackGe v q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hpop]
        obtain ⟨hto, hlast, ham⟩ := hspec.2 h1
        rw [h2] at hto ham
        refine ⟨[], ?_, by simp, ?_, ?_⟩
        · simp [hto]
        · intro xs x h
          have hfalse := hlast xs x (hto.symm.trans h)
          simp only [decide_eq_false_iff_not, not_le] at hfalse
          exact hfalse
        · simp only [monoPot]
          have hsz : q1.size = q.size := by
            rw [← BalDeque.length_toList, hto, BalDeque.length_toList]
          have hst : step.time = (q.popBackIf (fun e ↦ decide (v ≤ e.2))).time := rfl
          change step.time + (4 * q1.pot + 10 * q1.size) ≤ 4 * q.pot + 10 * q.size + 5
          omega
      | some y =>
        have hpop : popBackGe v q =
            TimeM.mk (popBackGe v q1).ret (step.time + (popBackGe v q1).time) := by
          conv_lhs => rw [popBackGe]
          change (match _h : step.ret with
            | (some _, q1) => TimeM.mk (popBackGe v q1).ret (step.time + (popBackGe v q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hpop]
        obtain ⟨hpy, hto, hsz, ham⟩ := hspec.1 y h1
        rw [h2] at hto hsz ham
        have hvy : v ≤ y.2 := by simpa using hpy
        obtain ⟨dropped1, hto1, hdrop1, hlast1, ham1⟩ := ih q1.size (by omega) q1 rfl
        refine ⟨dropped1 ++ [y], ?_, ?_, ?_, ?_⟩
        · rw [hto, hto1, List.append_assoc]
        · intro e he
          rcases List.mem_append.mp he with h1' | h2'
          · exact hdrop1 e h1'
          · simp only [List.mem_singleton] at h2'
            subst h2'; exact hvy
        · exact hlast1
        · simp only [monoPot] at ham1 ⊢
          have hst : step.time = (q.popBackIf (fun e ↦ decide (v ≤ e.2))).time := rfl
          change step.time + (popBackGe v q1).time +
            (4 * (popBackGe v q1).ret.pot + 10 * (popBackGe v q1).ret.size) ≤
            4 * q.pot + 10 * q.size + 5
          omega

/-- Push a new `(key, val)` pair onto the back of a `MonoDeque` in `O(1)` amortized time. -/
noncomputable def pushBackMono (q : BalDeque (ℝ × WithTop ℝ)) (x : ℝ × WithTop ℝ) :
    TimeM ℕ (BalDeque (ℝ × WithTop ℝ)) := do
  let q1 ← popBackGe x.2 q
  q1.pushBack x

/-- Correctness and amortized time bound (`≤ 20`) of `pushBackMono`. -/
theorem pushBackMono_spec {W : List (ℝ × WithTop ℝ)} {q : BalDeque (ℝ × WithTop ℝ)}
    (hinv : MonoDequeInv W q) {x : ℝ × WithTop ℝ} (hkey : ∀ w ∈ W, w.1 ≤ x.1) :
    MonoDequeInv (W ++ [x]) ⟪pushBackMono q x⟫ ∧
    (pushBackMono q x).time + monoPot ⟪pushBackMono q x⟫ ≤ monoPot q + 20 := by
  obtain ⟨dropped, hto, hdrop, hlast, ham1⟩ := popBackGe_spec x.2 q
  let q1 := ⟪popBackGe x.2 q⟫
  have ham2 := BalDeque.pushBack_amortized q1 x
  have hret : ⟪pushBackMono q x⟫.toList = q1.toList ++ [x] := by
    simp [pushBackMono, q1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hret]
    have hsub1 : List.Sublist q1.toList q.toList := by
      rw [hto]; exact List.sublist_append_left _ _
    exact (hsub1.trans hinv.sublist).append (List.Sublist.refl [x])
  · rw [hret, List.pairwise_append]
    have hvm1 : q1.toList.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
      have hsub1 : List.Sublist q1.toList q.toList := by
        rw [hto]; exact List.sublist_append_left _ _
      exact hinv.val_mono.sublist hsub1
    refine ⟨hvm1, by simp, fun a ha b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst b
    cases hq1 : q1.toList using List.reverseRecOn with
    | nil => simp [hq1] at ha
    | append_singleton pref lst =>
      have hlt : lst.2 < x.2 := hlast pref lst hq1
      rw [hq1] at ha hvm1
      rcases List.mem_append.mp ha with hap | hal
      · rw [List.pairwise_append] at hvm1
        exact (hvm1.2.2 a hap lst (List.mem_singleton_self lst)).trans hlt.le
      · simp only [List.mem_singleton] at hal
        subst hal; exact hlt.le
  · intro w hw
    rw [hret]
    rcases List.mem_append.mp hw with hwW | hwx
    · obtain ⟨e, he, hwe1, hwe2⟩ := hinv.dom w hwW
      rw [hto] at he
      rcases List.mem_append.mp he with he1 | hedrop
      · exact ⟨e, List.mem_append_left _ he1, hwe1, hwe2⟩
      · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x),
          hkey w hwW, (hdrop e hedrop).trans hwe2⟩
    · simp only [List.mem_singleton] at hwx
      subst w
      exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x), le_rfl, le_rfl⟩
  · simp only [pushBackMono, time_bind, ret_bind, monoPot, BalDeque.size_pushBack] at ham1 ⊢
    simp only [q1] at ham2
    omega

/-- Pop all elements from the front of a `MonoDeque` whose key is `≤ border`. -/
noncomputable def popFrontLe (border : ℝ) (q : BalDeque (ℝ × WithTop ℝ)) :
    TimeM ℕ (BalDeque (ℝ × WithTop ℝ)) :=
  let step := q.popFrontIf (fun e ↦ decide (e.1 ≤ border))
  match _h : step.ret with
  | (some _y, q1) =>
      let rest := popFrontLe border q1
      ⟨rest.ret, step.time + rest.time⟩
  | (none, q1) => ⟨q1, step.time⟩
termination_by q.size
decreasing_by
  have h1 : step.ret.1 = some _y := by rw [_h]
  have h2 : step.ret.2 = q1 := by rw [_h]
  have hsz := (BalDeque.popFrontIf_spec (fun e : ℝ × WithTop ℝ ↦ decide (e.1 ≤ border)) q).1 _y h1
  rw [h2] at hsz
  omega

/-- Specification and amortized bound (`≤ 5`) for `popFrontLe`. -/
private theorem popFrontLe_raw_spec (border : ℝ) (q : BalDeque (ℝ × WithTop ℝ)) :
    ∃ dropped : List (ℝ × WithTop ℝ),
      q.toList = dropped ++ ⟪popFrontLe border q⟫.toList ∧
      (∀ e ∈ dropped, e.1 ≤ border) ∧
      (∀ x xs, ⟪popFrontLe border q⟫.toList = x :: xs → border < x.1) ∧
      (popFrontLe border q).time + monoPot ⟪popFrontLe border q⟫ ≤ monoPot q + 5 := by
  induction hn : q.size using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    let step := q.popFrontIf (fun e ↦ decide (e.1 ≤ border))
    have hspec := BalDeque.popFrontIf_spec (fun e : ℝ × WithTop ℝ ↦ decide (e.1 ≤ border)) q
    cases hret : step.ret with
    | mk opt q1 =>
      have h1 : step.ret.1 = opt := by rw [hret]
      have h2 : step.ret.2 = q1 := by rw [hret]
      cases opt with
      | none =>
        have hpop : popFrontLe border q = TimeM.mk q1 step.time := by
          conv_lhs => rw [popFrontLe]
          change (match _h : step.ret with
            | (some _, q1) =>
                TimeM.mk (popFrontLe border q1).ret (step.time + (popFrontLe border q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hpop]
        obtain ⟨hto, hhead, ham⟩ := hspec.2 h1
        rw [h2] at hto ham
        refine ⟨[], ?_, by simp, ?_, ?_⟩
        · simp [hto]
        · intro x xs h
          have hfalse := hhead x xs (hto.symm.trans h)
          simp only [decide_eq_false_iff_not, not_le] at hfalse
          exact hfalse
        · simp only [monoPot]
          have hsz : q1.size = q.size := by
            rw [← BalDeque.length_toList, hto, BalDeque.length_toList]
          have hst : step.time = (q.popFrontIf (fun e ↦ decide (e.1 ≤ border))).time := rfl
          change step.time + (4 * q1.pot + 10 * q1.size) ≤ 4 * q.pot + 10 * q.size + 5
          omega
      | some y =>
        have hpop : popFrontLe border q =
            TimeM.mk (popFrontLe border q1).ret (step.time + (popFrontLe border q1).time) := by
          conv_lhs => rw [popFrontLe]
          change (match _h : step.ret with
            | (some _, q1) =>
                TimeM.mk (popFrontLe border q1).ret (step.time + (popFrontLe border q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hpop]
        obtain ⟨hpy, hto, hsz, ham⟩ := hspec.1 y h1
        rw [h2] at hto hsz ham
        have hyb : y.1 ≤ border := by simpa using hpy
        obtain ⟨dropped1, hto1, hdrop1, hhead1, ham1⟩ := ih q1.size (by omega) q1 rfl
        refine ⟨y :: dropped1, ?_, ?_, ?_, ?_⟩
        · rw [hto, hto1]; rfl
        · intro e he
          rcases List.mem_cons.mp he with rfl | h1'
          · exact hyb
          · exact hdrop1 e h1'
        · exact hhead1
        · simp only [monoPot] at ham1 ⊢
          have hst : step.time = (q.popFrontIf (fun e ↦ decide (e.1 ≤ border))).time := rfl
          change step.time + (popFrontLe border q1).time +
            (4 * (popFrontLe border q1).ret.pot + 10 * (popFrontLe border q1).ret.size) ≤
            4 * q.pot + 10 * q.size + 5
          omega

/-- Correctness and amortized time bound (`≤ 5`) of `popFrontLe` under a prefix split of a sorted
window `W = W_lo ++ W_hi`. -/
theorem popFrontLe_spec {W_lo W_hi : List (ℝ × WithTop ℝ)} {q : BalDeque (ℝ × WithTop ℝ)}
    {border : ℝ} (hsorted : (W_lo ++ W_hi).Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hlo : ∀ w ∈ W_lo, w.1 ≤ border) (hhi : ∀ w ∈ W_hi, border < w.1)
    (hinv : MonoDequeInv (W_lo ++ W_hi) q) :
    MonoDequeInv W_hi ⟪popFrontLe border q⟫ ∧
    (popFrontLe border q).time + monoPot ⟪popFrontLe border q⟫ ≤ monoPot q + 5 := by
  obtain ⟨dropped, hto, hdrop, hhead, ham⟩ := popFrontLe_raw_spec border q
  have hsub_q : List.Sublist ⟪popFrontLe border q⟫.toList q.toList := by
    rw [hto]; exact List.sublist_append_right _ _
  have hgt_all : ∀ e ∈ ⟪popFrontLe border q⟫.toList, border < e.1 := by
    have hkey_mono : ⟪popFrontLe border q⟫.toList.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
      (hsorted.sublist hinv.sublist).sublist hsub_q
    intro e he
    cases hq : ⟪popFrontLe border q⟫.toList with
    | nil => simp [hq] at he
    | cons hd tl =>
      have hhd : border < hd.1 := hhead hd tl hq
      rw [hq] at he hkey_mono
      rcases List.mem_cons.mp he with rfl | hetl
      · exact hhd
      · rw [List.pairwise_cons] at hkey_mono
        exact lt_of_lt_of_le hhd (hkey_mono.1 e hetl)
  refine ⟨⟨?_, hinv.val_mono.sublist hsub_q, ?_⟩, ham⟩
  · exact sublist_of_append_left_disjoint (hsub_q.trans hinv.sublist) fun e he hmem ↦ by
      linarith [hgt_all e he, hlo e hmem]
  · intro w hw
    obtain ⟨e, he, hwe1, hwe2⟩ := hinv.dom w (List.mem_append_right _ hw)
    rw [hto] at he
    rcases List.mem_append.mp he with hedrop | herem
    · exfalso; linarith [hhi w hw, hdrop e hedrop]
    · exact ⟨e, herem, hwe1, hwe2⟩

end Papers.arxiv_2403_16314
