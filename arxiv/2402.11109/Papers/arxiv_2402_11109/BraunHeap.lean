module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Verified Logarithmic-Time Min-Heap (Braun Tree) in `TimeM`

This module implements a purely functional balanced binary min-heap (Braun tree) tracked in
`Cslib.Algorithms.Lean.TimeM ℕ`, used to implement the `O(log n)`-per-operation min-heap on
waiting jobs `W` in Algorithms 1 and 2 of `arXiv:2402.11109`.

## Main definitions

- `BraunHeap`: balanced binary tree structure with `size`, `toMultiset`, `IsBraun`, and `IsHeap`.
- `BraunHeap.peekMin`: `O(1)` minimum lookup.
- `BraunHeap.insert`: `O(log n)` insertion preserving `IsBraun`, `IsHeap`, and exact multiset.
- `BraunHeap.extractMin`: `O(log n)` minimum extraction preserving `IsBraun`, `IsHeap`, and
  exact multiset.
- `BraunHeap.toList`: `O(n)` linear traversal emitting all heap elements.

## Main results

- `BraunHeap.insert_time_le`: `(insert x t).time ≤ Nat.clog 2 (t.size + 1) + 1`.
- `BraunHeap.extractMin_time_le`: `(extractMin t).time ≤ 2 * Nat.clog 2 t.size + 3`.
- `BraunHeap.toList_time_le`: `(toList t).time ≤ 2 * t.size + 1`.
-/

public section

namespace Papers.arxiv_2402_11109

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- A binary tree used as a Braun-balanced min-heap. -/
inductive BraunHeap (α : Type*) where
  | leaf : BraunHeap α
  | node (val : α) (left right : BraunHeap α) : BraunHeap α
  deriving DecidableEq

namespace BraunHeap

/-- Number of elements stored in a `BraunHeap`. -/
def size {α : Type*} : BraunHeap α → ℕ
  | .leaf => 0
  | .node _ l r => 1 + l.size + r.size

@[simp] theorem size_leaf {α : Type*} : (leaf : BraunHeap α).size = 0 := by rfl

@[simp] theorem size_node {α : Type*} (x : α) (l r : BraunHeap α) :
    (node x l r).size = 1 + l.size + r.size := by rfl

/-- Multiset of elements stored in a `BraunHeap`. -/
def toMultiset {α : Type*} : BraunHeap α → Multiset α
  | .leaf => 0
  | .node x l r => x ::ₘ (l.toMultiset + r.toMultiset)

@[simp] theorem toMultiset_leaf {α : Type*} : (leaf : BraunHeap α).toMultiset = 0 := by rfl

@[simp] theorem toMultiset_node {α : Type*} (x : α) (l r : BraunHeap α) :
    (node x l r).toMultiset = x ::ₘ (l.toMultiset + r.toMultiset) := by rfl

/-- The cardinality of `toMultiset` equals `size`. -/
@[simp] theorem card_toMultiset {α : Type*} : ∀ t : BraunHeap α, t.toMultiset.card = t.size
  | .leaf => rfl
  | .node _ l r => by
    simp [card_toMultiset l, card_toMultiset r]
    omega

/-- A `BraunHeap` has size `0` iff it is `leaf`. -/
theorem eq_leaf_of_size_eq_zero {α : Type*} : ∀ {t : BraunHeap α}, t.size = 0 → t = .leaf
  | .leaf, _ => rfl
  | .node _ _ _, h => by simp at h

/-- Braun balance invariant: at every node, `r.size ≤ l.size ≤ r.size + 1`. -/
def IsBraun {α : Type*} : BraunHeap α → Prop
  | .leaf => True
  | .node _ l r => r.size ≤ l.size ∧ l.size ≤ r.size + 1 ∧ l.IsBraun ∧ r.IsBraun

@[simp] theorem isBraun_leaf {α : Type*} : (leaf : BraunHeap α).IsBraun := trivial

/-- Min-heap ordering invariant: every node key is `≤` all elements in both subtrees. -/
def IsHeap {α : Type*} [LE α] : BraunHeap α → Prop
  | .leaf => True
  | .node x l r =>
    (∀ y ∈ l.toMultiset, x ≤ y) ∧ (∀ y ∈ r.toMultiset, x ≤ y) ∧ l.IsHeap ∧ r.IsHeap

@[simp] theorem isHeap_leaf {α : Type*} [LE α] : (leaf : BraunHeap α).IsHeap := trivial

private lemma clog2_add_one_le_of_two_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    Nat.clog 2 a + 1 ≤ Nat.clog 2 b := by
  have hb : 1 < b := by omega
  rw [Nat.clog_of_one_lt (by omega) hb]
  have hle : a ≤ (b + 1) / 2 := by omega
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 hle) 1

/-- Peek the minimum element of a `BraunHeap` in `1` tick. -/
def peekMin {α : Type*} : BraunHeap α → TimeM ℕ (Option α)
  | .leaf => do ✓ return none
  | .node x _ _ => do ✓ return some x

@[simp] theorem peekMin_time {α : Type*} (t : BraunHeap α) : (peekMin t).time = 1 := by
  cases t <;> rfl

/-- `peekMin` on `leaf` returns `none`. -/
@[simp] theorem peekMin_ret_leaf {α : Type*} : (peekMin (leaf : BraunHeap α)).ret = none := by rfl

/-- `peekMin` on `node x l r` returns `some x`. -/
@[simp] theorem peekMin_ret_node {α : Type*} (x : α) (l r : BraunHeap α) :
    (peekMin (node x l r)).ret = some x := by rfl

/-- `peekMin` returns `none` iff the heap is `leaf`. -/
theorem peekMin_ret_eq_none_iff {α : Type*} (t : BraunHeap α) :
    (peekMin t).ret = none ↔ t = .leaf := by
  cases t <;> simp [peekMin]

/-- When `t` satisfies `IsHeap` and `peekMin` returns `some x`, `x` is a minimum element of
`t.toMultiset`. -/
theorem peekMin_ret_isMin {α : Type*} [LinearOrder α] {t : BraunHeap α} {x : α}
    (hH : t.IsHeap) (hpeek : (peekMin t).ret = some x) :
    x ∈ t.toMultiset ∧ ∀ y ∈ t.toMultiset, x ≤ y := by
  cases t with
  | leaf => simp [peekMin] at hpeek
  | node v l r =>
    simp only [peekMin, ret_bind, ret_pure, Option.some.injEq] at hpeek
    subst hpeek
    refine ⟨by simp, ?_⟩
    intro y hy
    simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hy
    rcases hy with rfl | hyl | hyr
    · exact le_rfl
    · exact hH.1 y hyl
    · exact hH.2.1 y hyr

/-- Insert an element into a `BraunHeap` in `O(log n)` time. -/
def insert {α : Type*} [LinearOrder α] (x : α) : BraunHeap α → TimeM ℕ (BraunHeap α)
  | .leaf => do ✓ return .node x .leaf .leaf
  | .node y l r => do
    ✓
    if x ≤ y then
      let l' ← insert y r
      return .node x l' l
    else
      let l' ← insert x r
      return .node y l' l

/-- `insert` adds exactly `x` to `toMultiset`. -/
theorem toMultiset_insert {α : Type*} [LinearOrder α] (x : α) :
    ∀ t : BraunHeap α, (insert x t).ret.toMultiset = x ::ₘ t.toMultiset
  | .leaf => by simp [insert]
  | .node y l r => by
    simp only [insert]
    split_ifs with h
    · simp only [ret_bind, ret_pure, toMultiset_node, toMultiset_insert y r]
      rw [Multiset.cons_add, Multiset.add_comm r.toMultiset l.toMultiset, Multiset.cons_swap]
    · simp only [ret_bind, ret_pure, toMultiset_node, toMultiset_insert x r]
      rw [Multiset.cons_add, Multiset.add_comm r.toMultiset l.toMultiset, Multiset.cons_swap]

/-- `insert` increments `size` by `1`. -/
theorem size_insert {α : Type*} [LinearOrder α] (x : α) (t : BraunHeap α) :
    (insert x t).ret.size = t.size + 1 := by
  rw [← card_toMultiset, toMultiset_insert, Multiset.card_cons, card_toMultiset]

/-- `insert` preserves the Braun balance invariant. -/
theorem isBraun_insert {α : Type*} [LinearOrder α] (x : α) :
    ∀ {t : BraunHeap α}, t.IsBraun → (insert x t).ret.IsBraun
  | .leaf, _ => by simp [insert, IsBraun]
  | .node y l r, ⟨hrl, hlr, hlB, hrB⟩ => by
    simp only [insert]
    split_ifs
    · refine ⟨?_, ?_, isBraun_insert y hrB, hlB⟩
      · simp only [size_insert]; omega
      · simp only [size_insert]; omega
    · refine ⟨?_, ?_, isBraun_insert x hrB, hlB⟩
      · simp only [size_insert]; omega
      · simp only [size_insert]; omega

/-- `insert` preserves the min-heap invariant. -/
theorem isHeap_insert {α : Type*} [LinearOrder α] (x : α) :
    ∀ {t : BraunHeap α}, t.IsHeap → (insert x t).ret.IsHeap
  | .leaf, _ => by simp [insert, IsHeap]
  | .node y l r, ⟨hyl, hyr, hlH, hrH⟩ => by
    simp only [insert]
    split_ifs with hxy
    · refine ⟨?_, ?_, isHeap_insert y hrH, hlH⟩
      · intro z hz
        rw [toMultiset_insert, Multiset.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact hxy
        · exact le_trans hxy (hyr z hzr)
      · intro z hz
        exact le_trans hxy (hyl z hz)
    · have hyx : y ≤ x := le_of_not_ge hxy
      refine ⟨?_, ?_, isHeap_insert x hrH, hlH⟩
      · intro z hz
        rw [toMultiset_insert, Multiset.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact hyx
        · exact hyr z hzr
      · exact hyl

/-- Logarithmic runtime bound for `insert`. -/
theorem insert_time_le {α : Type*} [LinearOrder α] (x : α) :
    ∀ {t : BraunHeap α}, t.IsBraun → (insert x t).time ≤ Nat.clog 2 (t.size + 1) + 1
  | .leaf, _ => by simp [insert]
  | .node y l r, ⟨hrl, _, _, hrB⟩ => by
    have ih := insert_time_le (x := if x ≤ y then y else x) hrB
    have hstep : 2 * (r.size + 1) ≤ (node y l r).size + 1 := by simp; omega
    have hclog := clog2_add_one_le_of_two_mul_le (by omega) hstep
    simp only [insert]
    split_ifs with h
    · simp only [time_bind, time_tick, time_pure, add_zero]
      have ihr := insert_time_le y hrB
      omega
    · simp only [time_bind, time_tick, time_pure, add_zero]
      have ihr := insert_time_le x hrB
      omega

/-- Auxiliary operation removing a leaf element from a non-empty `BraunHeap` in `O(log n)` time
while preserving `IsBraun` and `IsHeap`. -/
private def popLeaf {α : Type*} : BraunHeap α → TimeM ℕ (Option (α × BraunHeap α))
  | .leaf => pure none
  | .node x .leaf _ => do ✓ return some (x, .leaf)
  | .node x l@(.node _ _ _) r => do
    ✓
    match ← popLeaf l with
    | none => return some (x, .leaf)
    | some (y, l') => return some (y, .node x r l')

private theorem popLeaf_spec {α : Type*} [LE α] :
    ∀ {t : BraunHeap α}, t ≠ .leaf → t.IsBraun → t.IsHeap →
      ∃ y t', (popLeaf t).ret = some (y, t') ∧
        t.toMultiset = y ::ₘ t'.toMultiset ∧
        t'.IsBraun ∧ t'.IsHeap ∧
        (popLeaf t).time ≤ Nat.clog 2 t.size + 1
  | .leaf, hne, _, _ => absurd rfl hne
  | .node x .leaf r, _, ⟨hrl, _, _, _⟩, _ => by
    have hr : r = .leaf := eq_leaf_of_size_eq_zero (by simpa using hrl)
    subst hr
    refine ⟨x, .leaf, by simp [popLeaf], by simp, trivial, trivial, by simp [popLeaf]⟩
  | .node x (.node lv ll lr) r, _, ⟨hrl, hlr, hlB, hrB⟩, ⟨hxl, hxr, hlH, hrH⟩ => by
    obtain ⟨y, l', hret, hms, hl'B, hl'H, htime⟩ :=
      popLeaf_spec (t := .node lv ll lr) (by simp) hlB hlH
    have hl'_size : l'.size + 1 = (node lv ll lr).size := by
      rw [← card_toMultiset l', ← card_toMultiset (node lv ll lr), hms, Multiset.card_cons]
    refine ⟨y, .node x r l', ?_, ?_, ?_, ?_, ?_⟩
    · simp [popLeaf, hret]
    · rw [toMultiset_node x (node lv ll lr) r, hms, Multiset.cons_add,
        Multiset.add_comm l'.toMultiset r.toMultiset, Multiset.cons_swap, toMultiset_node]
    · refine ⟨?_, ?_, hrB, hl'B⟩ <;> omega
    · refine ⟨hxr, ?_, hrH, hl'H⟩
      intro z hz
      exact hxl z (by rw [hms]; exact Multiset.mem_cons_of_mem hz)
    · have hlpos : 1 ≤ (node lv ll lr).size := by simp only [size_node]; omega
      have h2l : 2 * (node lv ll lr).size ≤ (node x (node lv ll lr) r).size := by
        simp only [size_node] at hlr ⊢; omega
      have hclog := clog2_add_one_le_of_two_mul_le hlpos h2l
      simp only [popLeaf, time_bind, time_tick, hret, time_pure, add_zero]
      omega

/-- Sift an element `x` down into two Braun-balanced heaps `l` and `r` (satisfying
`r.size ≤ l.size ≤ r.size + 1`) in `O(log n)` time. -/
private def siftDown {α : Type*} [LinearOrder α] (x : α) :
    BraunHeap α → BraunHeap α → TimeM ℕ (BraunHeap α)
  | .leaf, _ => do ✓ return .node x .leaf .leaf
  | .node y ll lr, .leaf => do
    ✓
    if x ≤ y then return .node x (.node y ll lr) .leaf
    else return .node y (.node x ll lr) .leaf
  | .node y ll lr, .node z rl rr => do
    ✓
    if x ≤ y ∧ x ≤ z then
      return .node x (.node y ll lr) (.node z rl rr)
    else if y ≤ z then do
      let l' ← siftDown x ll lr
      return .node y l' (.node z rl rr)
    else do
      let r' ← siftDown x rl rr
      return .node z (.node y ll lr) r'
termination_by l r => l.size + r.size
decreasing_by all_goals (simp only [size_node]; omega)

private theorem siftDown_spec {α : Type*} [LinearOrder α] (x : α) :
    ∀ {l r : BraunHeap α}, r.size ≤ l.size → l.size ≤ r.size + 1 →
      l.IsBraun → r.IsBraun → l.IsHeap → r.IsHeap →
      (siftDown x l r).ret.toMultiset = x ::ₘ (l.toMultiset + r.toMultiset) ∧
      (siftDown x l r).ret.IsBraun ∧
      (siftDown x l r).ret.IsHeap ∧
      (siftDown x l r).time ≤ Nat.clog 2 (1 + l.size + r.size) + 1
  | .leaf, r, hrl, _, _, _, _, _ => by
    have hr : r = .leaf := eq_leaf_of_size_eq_zero (by simpa using hrl)
    subst hr
    exact ⟨by simp [siftDown], by simp [siftDown, IsBraun], by simp [siftDown, IsHeap],
      by simp [siftDown]⟩
  | .node y ll lr, .leaf, _, hlr, _, _, _, _ => by
    have hll : ll = .leaf := eq_leaf_of_size_eq_zero (by simp at hlr; omega)
    have hlr' : lr = .leaf := eq_leaf_of_size_eq_zero (by simp at hlr; omega)
    subst hll; subst hlr'
    simp only [siftDown]
    split_ifs with hxy
    · refine ⟨by simp, by simp [IsBraun], ?_, by simp⟩
      simp [IsHeap, hxy]
    · have hyx : y ≤ x := le_of_not_ge hxy
      refine ⟨by simpa using Multiset.cons_swap y x 0, by simp [IsBraun], ?_, by simp⟩
      simp [IsHeap, hyx]
  | .node y ll lr, .node z rl rr, hrl, hlr, hlB, hrB, hlH, hrH => by
    simp only [siftDown]
    split_ifs with hxyz hyz
    · refine ⟨by simp, ⟨hrl, hlr, hlB, hrB⟩, ?_, by simp⟩
      refine ⟨?_, ?_, hlH, hrH⟩
      · intro w hw
        simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hw
        rcases hw with rfl | h1 | h2
        · exact hxyz.1
        · exact le_trans hxyz.1 (hlH.1 w h1)
        · exact le_trans hxyz.1 (hlH.2.1 w h2)
      · intro w hw
        simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hw
        rcases hw with rfl | h1 | h2
        · exact hxyz.2
        · exact le_trans hxyz.2 (hrH.1 w h1)
        · exact le_trans hxyz.2 (hrH.2.1 w h2)
    · have hyl : y ≤ x := by
        by_contra hyx
        push Not at hyx
        exact hxyz ⟨le_of_lt hyx, le_trans (le_of_lt hyx) hyz⟩
      obtain ⟨hms, hB', hH', htime⟩ :=
        siftDown_spec x (l := ll) (r := lr) hlB.1 hlB.2.1 hlB.2.2.1 hlB.2.2.2
          hlH.2.2.1 hlH.2.2.2
      have hsize' : (siftDown x ll lr).ret.size = (node y ll lr).size := by
        rw [← card_toMultiset, hms, Multiset.card_cons, Multiset.card_add, card_toMultiset,
          card_toMultiset, size_node]
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ret_bind, ret_pure, toMultiset_node, hms]
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.cons_swap]
      · refine ⟨by simpa [hsize'] using hrl, by simpa [hsize'] using hlr, hB', hrB⟩
      · refine ⟨?_, ?_, hH', hrH⟩
        · intro w hw
          rw [hms, Multiset.mem_cons, Multiset.mem_add] at hw
          rcases hw with rfl | h1 | h2
          · exact hyl
          · exact hlH.1 w h1
          · exact hlH.2.1 w h2
        · intro w hw
          simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hw
          rcases hw with rfl | h1 | h2
          · exact hyz
          · exact le_trans hyz (hrH.1 w h1)
          · exact le_trans hyz (hrH.2.1 w h2)
      · have hpos : 1 ≤ 1 + ll.size + lr.size := by omega
        have h2 : 2 * (1 + ll.size + lr.size) ≤ 1 + (node y ll lr).size + (node z rl rr).size := by
          simp at hlr ⊢; omega
        have hclog := clog2_add_one_le_of_two_mul_le hpos h2
        simp only [time_bind, time_tick, time_pure, add_zero]
        omega
    · have hzy : z ≤ y := le_of_not_ge hyz
      have hzx : z ≤ x := by
        by_contra hxz
        push Not at hxz
        exact hxyz ⟨le_trans (le_of_lt hxz) hzy, le_of_lt hxz⟩
      obtain ⟨hms, hB', hH', htime⟩ :=
        siftDown_spec x (l := rl) (r := rr) hrB.1 hrB.2.1 hrB.2.2.1 hrB.2.2.2
          hrH.2.2.1 hrH.2.2.2
      have hsize' : (siftDown x rl rr).ret.size = (node z rl rr).size := by
        rw [← card_toMultiset, hms, Multiset.card_cons, Multiset.card_add, card_toMultiset,
          card_toMultiset, size_node]
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ret_bind, ret_pure, toMultiset_node, hms]
        rw [Multiset.add_cons, Multiset.add_cons, Multiset.cons_swap]
      · refine ⟨by simpa [hsize'] using hrl, by simpa [hsize'] using hlr, hlB, hB'⟩
      · refine ⟨?_, ?_, hlH, hH'⟩
        · intro w hw
          simp only [toMultiset_node, Multiset.mem_cons, Multiset.mem_add] at hw
          rcases hw with rfl | h1 | h2
          · exact hzy
          · exact le_trans hzy (hlH.1 w h1)
          · exact le_trans hzy (hlH.2.1 w h2)
        · intro w hw
          rw [hms, Multiset.mem_cons, Multiset.mem_add] at hw
          rcases hw with rfl | h1 | h2
          · exact hzx
          · exact hrH.1 w h1
          · exact hrH.2.1 w h2
      · have hpos : 1 ≤ 1 + rl.size + rr.size := by omega
        have h2 : 2 * (1 + rl.size + rr.size) ≤ 1 + (node y ll lr).size + (node z rl rr).size := by
          simp at hrl ⊢; omega
        have hclog := clog2_add_one_le_of_two_mul_le hpos h2
        simp only [time_bind, time_tick, time_pure, add_zero]
        omega
termination_by l r => l.size + r.size
decreasing_by all_goals (simp only [size_node]; omega)

/-- Extract the minimum element from a `BraunHeap` in `O(log n)` time. -/
def extractMin {α : Type*} [LinearOrder α] :
    BraunHeap α → TimeM ℕ (Option (α × BraunHeap α))
  | .leaf => do ✓ return none
  | .node x .leaf _ => do ✓ return some (x, .leaf)
  | .node x l@(.node _ _ _) r => do
    ✓
    match ← popLeaf l with
    | none => return some (x, .leaf)
    | some (y, l') =>
      let h' ← siftDown y r l'
      return some (x, h')

/-- `extractMin` returns `none` iff the heap is `leaf`. -/
theorem extractMin_ret_eq_none_iff {α : Type*} [LinearOrder α] {t : BraunHeap α}
    (hB : t.IsBraun) (hH : t.IsHeap) :
    (extractMin t).ret = none ↔ t = .leaf := by
  cases t with
  | leaf => simp [extractMin]
  | node x l r =>
    cases l with
    | leaf => simp [extractMin]
    | node lv ll lr =>
      obtain ⟨y, l', hret, _, _, _, _⟩ := popLeaf_spec (by simp) hB.2.2.1 hH.2.2.1
      simp [extractMin, hret]

/-- Complete correctness and `O(log n)` runtime specification of `extractMin`. -/
theorem extractMin_spec {α : Type*} [LinearOrder α] {t : BraunHeap α}
    (hne : t ≠ .leaf) (hB : t.IsBraun) (hH : t.IsHeap) :
    ∃ x t', (extractMin t).ret = some (x, t') ∧
      t.toMultiset = x ::ₘ t'.toMultiset ∧
      (∀ y ∈ t'.toMultiset, x ≤ y) ∧
      t'.IsBraun ∧ t'.IsHeap ∧
      (extractMin t).time ≤ 2 * Nat.clog 2 t.size + 3 := by
  cases t with
  | leaf => exact absurd rfl hne
  | node x l r =>
    cases l with
    | leaf =>
      have hr : r = .leaf := eq_leaf_of_size_eq_zero (by simpa using hB.1)
      subst hr
      refine ⟨x, .leaf, by simp [extractMin], by simp, by simp, trivial, trivial, ?_⟩
      simp [extractMin]
    | node lv ll lr =>
      obtain ⟨hrl, hlr, hlB, hrB⟩ := hB
      obtain ⟨hxl, hxr, hlH, hrH⟩ := hH
      obtain ⟨y, l', hret, hms, hl'B, hl'H, htime_pop⟩ :=
        popLeaf_spec (t := node lv ll lr) (by simp) hlB hlH
      have hl'_size : l'.size + 1 = (node lv ll lr).size := by
        rw [← card_toMultiset l', ← card_toMultiset (node lv ll lr), hms, Multiset.card_cons]
      have hlr' : l'.size ≤ r.size := by omega
      have hrl' : r.size ≤ l'.size + 1 := by omega
      obtain ⟨hms_sift, hB_sift, hH_sift, htime_sift⟩ :=
        siftDown_spec y hlr' hrl' hrB hl'B hrH hl'H
      refine ⟨x, (siftDown y r l').ret, ?_, ?_, ?_, hB_sift, hH_sift, ?_⟩
      · simp [extractMin, hret]
      · rw [toMultiset_node x (node lv ll lr) r, hms_sift, hms, Multiset.cons_add,
          Multiset.add_comm l'.toMultiset r.toMultiset]
      · intro z hz
        rw [hms_sift, Multiset.mem_cons, Multiset.mem_add] at hz
        rcases hz with rfl | hzr | hzl'
        · exact hxl z (by rw [hms]; exact Multiset.mem_cons_self _ _)
        · exact hxr z hzr
        · exact hxl z (by rw [hms]; exact Multiset.mem_cons_of_mem hzl')
      · have hl_le : (node lv ll lr).size ≤ (node x (node lv ll lr) r).size := by
          simp only [size_node]; omega
        have hsub_le : 1 + r.size + l'.size ≤ (node x (node lv ll lr) r).size := by
          simp only [size_node] at hl'_size ⊢; omega
        have hc1 : Nat.clog 2 (node lv ll lr).size ≤ Nat.clog 2 (node x (node lv ll lr) r).size :=
          Nat.clog_mono_right 2 hl_le
        have hc2 : Nat.clog 2 (1 + r.size + l'.size) ≤
            Nat.clog 2 (node x (node lv ll lr) r).size :=
          Nat.clog_mono_right 2 hsub_le
        simp only [extractMin, time_bind, time_tick, hret, time_pure, add_zero]
        omega

/-- Linear-time accumulator traversal of a `BraunHeap`. -/
def toListAux {α : Type*} : BraunHeap α → List α → TimeM ℕ (List α)
  | .leaf, acc => do ✓ return acc
  | .node x l r, acc => do
    ✓
    let acc₁ ← toListAux r acc
    let acc₂ ← toListAux l (x :: acc₁)
    return acc₂

/-- Linear-time dump of all elements of a `BraunHeap` into a `List`. -/
def toList {α : Type*} (t : BraunHeap α) : TimeM ℕ (List α) :=
  toListAux t []

theorem toListAux_multiset {α : Type*} :
    ∀ (t : BraunHeap α) (acc : List α),
      ((toListAux t acc).ret : Multiset α) = t.toMultiset + (acc : Multiset α)
  | .leaf, acc => by simp [toListAux]
  | .node x l r, acc => by
    simp only [toListAux, ret_bind, toListAux_multiset l]
    change l.toMultiset + (x ::ₘ ((r.toListAux acc).ret : Multiset α)) = _
    rw [toListAux_multiset r, toMultiset_node, Multiset.add_cons, Multiset.cons_add,
      Multiset.add_assoc]

/-- `toList` preserves the exact multiset of elements. -/
theorem toList_multiset {α : Type*} (t : BraunHeap α) :
    ((toList t).ret : Multiset α) = t.toMultiset := by
  simpa [toList] using toListAux_multiset t []

theorem toListAux_time {α : Type*} :
    ∀ (t : BraunHeap α) (acc : List α), (toListAux t acc).time = 2 * t.size + 1
  | .leaf, _ => by simp [toListAux]
  | .node _ l r, acc => by
    simp only [toListAux, time_bind, time_tick, toListAux_time l, toListAux_time r, size_node]
    omega

/-- `toList` runs in exact linear time `2 * t.size + 1`. -/
theorem toList_time {α : Type*} (t : BraunHeap α) : (toList t).time = 2 * t.size + 1 :=
  toListAux_time t []

end BraunHeap

end Papers.arxiv_2402_11109
