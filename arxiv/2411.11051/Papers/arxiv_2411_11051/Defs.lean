module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berry Schoenmakers, "Amortized Analysis of
   Leftist Heaps", arXiv:2411.11051, https://arxiv.org/abs/2411.11051, DOI:
   https://doi.org/10.1007/978-3-031-75783-9_3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leftist Heaps: Core Definitions, Worst-Case Bounds, and Simple Amortized Analysis

This module formalizes Sections 2 and 3 of Berry Schoenmakers, *Amortized Analysis of Leftist
Heaps* (`arXiv:2411.11051`):

- Purely functional binary heaps on `BinaryTree α` with the three balancing strategies of
  Figure 1: skew heaps, weight-biased leftist heaps, and rank-biased leftist
  heaps.
- Tree rank (`†x`), minor rank (`‡x`), heap and leftist invariants, and comparison cost measure
  `T` (`meldCost`, `delminCost`).
- The rank bound `†x ≤ log_2 |x|` (Eq. (1)) and worst-case bounds for
  `meld` and `delmin`.
- Modular amortized cost composition rules and the simple amortized analysis of Section 3 using
  `Φ(x) = †x` and any potential satisfying
  `†x ≤ Φ(x) ≤ log_2 |x|`.
-/

public section

namespace Papers.arxiv_2411_11051

universe u

/-! ## Balancing strategies, rank, and tree operations (Figure 1) -/

/-- The three balancing strategies for purely functional binary heaps (Figure 1). -/
inductive Strategy : Type
  /-- Skew heaps: always swap left and right subtrees. -/
  | skew
  /-- Weight-biased leftist heaps: keep left subtree only when strictly heavier, swapping ties. -/
  | weightBiased
  /-- Rank-biased leftist heaps: keep left subtree only when strictly higher rank, swapping ties. -/
  | rankBiased
  deriving DecidableEq, Repr

/-- The rank `†x` of a binary tree: the length of the rightmost path from the root. -/
@[expose] def rank {α : Type u} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ _ u => rank u + 1

@[simp] theorem rank_nil {α : Type u} : rank (.nil : BinaryTree α) = 0 := rfl

@[simp] theorem rank_node {α : Type u} (a : α) (t u : BinaryTree α) :
    rank (.node a t u) = rank u + 1 := rfl

/-- A binary tree has rank `0` if and only if it is empty. -/
@[simp] theorem rank_eq_zero_iff {α : Type u} {x : BinaryTree α} : rank x = 0 ↔ x = .nil := by
  cases x <;> simp

/-- Mapping values across a binary tree preserves its rank. -/
@[simp] theorem rank_map {α β : Type*} (f : α → β) (x : BinaryTree α) :
    rank (x.map f) = rank x := by
  induction x with
  | nil => rfl
  | node _ _ _ _ ihu => simp [BinaryTree.map, ihu]

/-- Mapping values across a binary tree preserves `numNodes`. -/
@[simp] theorem numNodes_map {α β : Type*} (f : α → β) (x : BinaryTree α) :
    (x.map f).numNodes = x.numNodes := by
  induction x with
  | nil => rfl
  | node _ _ _ iht ihu => simp [BinaryTree.map, iht, ihu]

/-- Mapping values across a binary tree preserves `numLeaves`. -/
@[simp] theorem numLeaves_map {α β : Type*} (f : α → β) (x : BinaryTree α) :
    (x.map f).numLeaves = x.numLeaves := by
  simp [BinaryTree.numLeaves_eq_numNodes_succ]

/-- The minor rank `‡x` of a binary tree (Section 5): `‡⟨⟩ = 0`, `‡⟨t, a, u⟩ = †t + 1`. -/
@[expose] def minorRank {α : Type u} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ t _ => rank t + 1

@[simp] theorem minorRank_nil {α : Type u} : minorRank (.nil : BinaryTree α) = 0 := rfl

@[simp] theorem minorRank_node {α : Type u} (a : α) (t u : BinaryTree α) :
    minorRank (.node a t u) = rank t + 1 := rfl

/-- Mapping values across a binary tree preserves its minor rank. -/
@[simp] theorem minorRank_map {α β : Type*} (f : α → β) (x : BinaryTree α) :
    minorRank (x.map f) = minorRank x := by
  cases x <;> simp [BinaryTree.map]

/-- The empty binary heap `empty = ⟨⟩` (Figure 1). -/
@[expose] def empty {α : Type u} : BinaryTree α := .nil

theorem empty_eq_nil {α : Type u} : (empty : BinaryTree α) = .nil := rfl

@[simp] theorem numNodes_empty {α : Type u} : (empty : BinaryTree α).numNodes = 0 := rfl

@[simp] theorem numLeaves_empty {α : Type u} : (empty : BinaryTree α).numLeaves = 1 := rfl

@[simp] theorem rank_empty {α : Type u} : rank (empty : BinaryTree α) = 0 := rfl

@[simp] theorem minorRank_empty {α : Type u} : minorRank (empty : BinaryTree α) = 0 := rfl

/-- The emptiness test `isempty x` (Figure 1). -/
@[expose] def isEmpty {α : Type u} : BinaryTree α → Bool
  | .nil => true
  | .node _ _ _ => false

@[simp] theorem isEmpty_nil {α : Type u} : isEmpty (.nil : BinaryTree α) = true := rfl

@[simp] theorem isEmpty_node {α : Type u} (a : α) (t u : BinaryTree α) :
    isEmpty (.node a t u) = false := rfl

/-- `isEmpty x = true` if and only if `x` is `.nil`. -/
@[simp] theorem isEmpty_eq_true_iff {α : Type u} {x : BinaryTree α} :
    isEmpty x = true ↔ x = .nil := by
  cases x <;> simp

/-- The singleton heap `single a = ⟨a⟩` (Figure 1). -/
@[expose] def single {α : Type u} (a : α) : BinaryTree α := .node a .nil .nil

theorem single_eq_node {α : Type u} (a : α) : single a = .node a .nil .nil := rfl

@[simp] theorem numNodes_single {α : Type u} (a : α) : (single a).numNodes = 1 := rfl

@[simp] theorem numLeaves_single {α : Type u} (a : α) : (single a).numLeaves = 2 := rfl

@[simp] theorem rank_single {α : Type u} (a : α) : rank (single a) = 1 := rfl

@[simp] theorem minorRank_single {α : Type u} (a : α) : minorRank (single a) = 1 := rfl

/-- The minimum value `min x` in `WithTop α`, sending `⟨⟩` to `∞` (`⊤`) (Figure 1). -/
@[expose] def heapMin {α : Type u} : BinaryTree α → WithTop α
  | .nil => ⊤
  | .node a _ _ => a

@[simp] theorem heapMin_nil {α : Type u} : heapMin (.nil : BinaryTree α) = ⊤ := rfl

@[simp] theorem heapMin_node {α : Type u} (a : α) (t u : BinaryTree α) :
    heapMin (.node a t u) = (a : WithTop α) := rfl

@[simp] theorem heapMin_single {α : Type u} (a : α) :
    heapMin (single a) = (a : WithTop α) := rfl

/-- The balancing operation `bal ⟨t, a, u⟩` for strategy `s` (Figure 1). -/
@[expose] def bal {α : Type u} (s : Strategy) (a : α) (t u : BinaryTree α) : BinaryTree α :=
  match s with
  | .skew => .node a u t
  | .weightBiased => if t.numNodes > u.numNodes then .node a t u else .node a u t
  | .rankBiased => if rank t > rank u then .node a t u else .node a u t

@[simp] theorem bal_skew {α : Type u} (a : α) (t u : BinaryTree α) :
    bal .skew a t u = .node a u t := rfl

/-- Weight-biased balancing keeps `(t, u)` when `#t > #u`. -/
theorem bal_weightBiased_of_gt {α : Type u} (a : α) {t u : BinaryTree α}
    (h : u.numNodes < t.numNodes) : bal .weightBiased a t u = .node a t u := by
  simp only [bal, gt_iff_lt, h, ↓reduceIte]

/-- Weight-biased balancing swaps to `(u, t)` when `#t ≤ #u`. -/
theorem bal_weightBiased_of_le {α : Type u} (a : α) {t u : BinaryTree α}
    (h : t.numNodes ≤ u.numNodes) : bal .weightBiased a t u = .node a u t := by
  have hnot : ¬ t.numNodes > u.numNodes := by omega
  simp only [bal, hnot, ↓reduceIte]

/-- Rank-biased balancing keeps `(t, u)` when `†t > †u`. -/
theorem bal_rankBiased_of_gt {α : Type u} (a : α) {t u : BinaryTree α}
    (h : rank u < rank t) : bal .rankBiased a t u = .node a t u := by
  simp only [bal, gt_iff_lt, h, ↓reduceIte]

/-- Rank-biased balancing swaps to `(u, t)` when `†t ≤ †u`. -/
theorem bal_rankBiased_of_le {α : Type u} (a : α) {t u : BinaryTree α}
    (h : rank t ≤ rank u) : bal .rankBiased a t u = .node a u t := by
  have hnot : ¬ rank t > rank u := by omega
  simp only [bal, hnot, ↓reduceIte]

/-- Under every strategy, balancing with an empty left subtree puts `u` on the left. -/
@[simp] theorem bal_nil_left {α : Type u} (s : Strategy) (a : α) (u : BinaryTree α) :
    bal s a .nil u = .node a u .nil := by
  cases s with
  | skew => rfl
  | weightBiased => exact bal_weightBiased_of_le a (Nat.zero_le _)
  | rankBiased => exact bal_rankBiased_of_le a (Nat.zero_le _)

/-- Balancing commutes with `BinaryTree.map`. -/
theorem bal_map {α β : Type*} (s : Strategy) (f : α → β) (a : α) (t u : BinaryTree α) :
    bal s (f a) (t.map f) (u.map f) = (bal s a t u).map f := by
  cases s <;> simp only [bal, numNodes_map, rank_map]
  · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- `bal` preserves the root value. -/
@[simp] theorem heapMin_bal {α : Type u} (s : Strategy) (a : α) (t u : BinaryTree α) :
    heapMin (bal s a t u) = (a : WithTop α) := by
  cases s <;> simp only [bal]
  · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- `bal` preserves the total number of internal nodes. -/
@[simp] theorem numNodes_bal {α : Type u} (s : Strategy) (a : α) (t u : BinaryTree α) :
    (bal s a t u).numNodes = t.numNodes + u.numNodes + 1 := by
  cases s <;> simp only [bal]
  · simp [Nat.add_comm]
  · split_ifs <;> simp [Nat.add_comm]
  · split_ifs <;> simp [Nat.add_comm]

/-- `bal` preserves the total number of leaves `|x| = #x + 1`. -/
@[simp] theorem numLeaves_bal {α : Type u} (s : Strategy) (a : α) (t u : BinaryTree α) :
    (bal s a t u).numLeaves = t.numLeaves + u.numLeaves := by
  cases s <;> simp only [bal]
  · simp [Nat.add_comm]
  · split_ifs <;> simp [Nat.add_comm]
  · split_ifs <;> simp [Nat.add_comm]

/-- For rank-biased balancing, the rank of `bal .rankBiased a t u` is `min (†t) (†u) + 1`. -/
theorem rank_bal_rankBiased {α : Type u} (a : α) (t u : BinaryTree α) :
    rank (bal .rankBiased a t u) = min (rank t) (rank u) + 1 := by
  simp only [bal]
  split_ifs with h
  · simp [Nat.min_eq_right (le_of_lt h)]
  · simp [Nat.min_eq_left (not_lt.mp h)]

/-- For rank-biased balancing, the minor rank of `bal .rankBiased a t u` is `max (†t) (†u) + 1`. -/
theorem minorRank_bal_rankBiased {α : Type u} (a : α) (t u : BinaryTree α) :
    minorRank (bal .rankBiased a t u) = max (rank t) (rank u) + 1 := by
  simp only [bal]
  split_ifs with h
  · simp [Nat.max_eq_left (le_of_lt h)]
  · simp [Nat.max_eq_right (not_lt.mp h)]

/-- The melding operation `x ⋈ y` (`meld x y`) of Figure 1, unfolding down the
rightmost paths without short-circuiting comparisons against `min ⟨⟩ = ∞`. -/
@[expose] def meld {α : Type u} [LinearOrder α] (s : Strategy) :
    BinaryTree α → BinaryTree α → BinaryTree α
  | .nil, .nil => .nil
  | .node a t u, .nil => bal s a t (meld s u .nil)
  | .nil, .node b t' u' => bal s b t' (meld s .nil u')
  | .node a t u, .node b t' u' =>
      if a ≤ b then
        bal s a t (meld s u (.node b t' u'))
      else
        bal s b t' (meld s (.node a t u) u')
termination_by x y => x.numNodes + y.numNodes

@[simp] theorem meld_nil_nil {α : Type u} [LinearOrder α] (s : Strategy) :
    meld s (.nil : BinaryTree α) .nil = .nil := by
  rw [meld]

/-- Equation for `meld` when the left operand is a node with `a ≤ min y` (Figure 1). -/
theorem meld_node_left {α : Type u} [LinearOrder α] (s : Strategy)
    (a : α) (t u y : BinaryTree α) (h : (a : WithTop α) ≤ heapMin y) :
    meld s (.node a t u) y = bal s a t (meld s u y) := by
  cases y with
  | nil => rw [meld]
  | node b t' u' =>
    have hab : a ≤ b := WithTop.coe_le_coe.mp h
    simp [meld, hab]

/-- Equation for `meld` when the right operand is a node and `¬ (min x ≤ b)` (Figure 1). -/
theorem meld_node_right {α : Type u} [LinearOrder α] (s : Strategy)
    (x : BinaryTree α) (b : α) (t' u' : BinaryTree α) (h : ¬ heapMin x ≤ (b : WithTop α)) :
    meld s x (.node b t' u') = bal s b t' (meld s x u') := by
  cases x with
  | nil => rw [meld]
  | node a t u =>
    have hab : ¬ a ≤ b := fun hle => h (WithTop.coe_le_coe.mpr hle)
    simp [meld, hab]

/-- Melding a singleton with an empty tree returns the singleton under every strategy. -/
@[simp] theorem meld_single_nil {α : Type u} [LinearOrder α] (s : Strategy) (a : α) :
    meld s (single a) .nil = single a := by
  rw [single_eq_node, meld_node_left s a .nil .nil .nil le_top, meld_nil_nil, bal_nil_left]

/-- Melding an empty tree with a singleton returns the singleton under every strategy. -/
@[simp] theorem meld_nil_single {α : Type u} [LinearOrder α] (s : Strategy) (a : α) :
    meld s .nil (single a) = single a := by
  rw [single_eq_node, meld_node_right s .nil a .nil .nil (by simp), meld_nil_nil, bal_nil_left]

/-- Deleting the minimum element `delmin ⟨t, a, u⟩ = t ⋈ u` (Figure 1). -/
@[expose] def delmin {α : Type u} [LinearOrder α] (s : Strategy) :
    BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node _ t u => meld s t u

@[simp] theorem delmin_nil {α : Type u} [LinearOrder α] (s : Strategy) :
    delmin s (.nil : BinaryTree α) = .nil := rfl

@[simp] theorem delmin_node {α : Type u} [LinearOrder α] (s : Strategy)
    (a : α) (t u : BinaryTree α) :
    delmin s (.node a t u) = meld s t u := rfl

/-- Inserting an element `insert a x = meld (single a) x` (Section 2). -/
@[expose] def insert {α : Type u} [LinearOrder α] (s : Strategy)
    (a : α) (x : BinaryTree α) : BinaryTree α :=
  meld s (single a) x

/-- Melding preserves the total number of internal nodes: `#(x ⋈ y) = #x + #y`. -/
@[simp] theorem numNodes_meld {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : (meld s x y).numNodes = x.numNodes + y.numNodes := by
  fun_induction meld s x y with
  | case1 => simp
  | case2 a t u ih => simp [ih]
  | case3 b t' u' ih => simp [ih]
  | case4 a t u b t' u' hab ih => simp [ih]; omega
  | case5 a t u b t' u' hab ih => simp [ih]; omega

/-- For `|x| = #x + 1` (`numLeaves`), `|x ⋈ y| + 1 = |x| + |y|`. -/
theorem numLeaves_meld_add_one {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : (meld s x y).numLeaves + 1 = x.numLeaves + y.numLeaves := by
  simp only [BinaryTree.numLeaves_eq_numNodes_succ, numNodes_meld]
  omega

/-- Each operand's leaf count is bounded by the melded tree's leaf count: `|x| ≤ |x ⋈ y|`. -/
theorem numLeaves_le_numLeaves_meld_left {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : x.numLeaves ≤ (meld s x y).numLeaves := by
  have h := numLeaves_meld_add_one s x y
  have hy := y.numLeaves_pos
  omega

/-- Each operand's leaf count is bounded by the melded tree's leaf count: `|y| ≤ |x ⋈ y|`. -/
theorem numLeaves_le_numLeaves_meld_right {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : y.numLeaves ≤ (meld s x y).numLeaves := by
  have h := numLeaves_meld_add_one s x y
  have hx := x.numLeaves_pos
  omega

/-- The leaf count of `x ⋈ y` is strictly less than `|x| + |y|`. -/
theorem numLeaves_meld_lt_add {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : (meld s x y).numLeaves < x.numLeaves + y.numLeaves := by
  have h := numLeaves_meld_add_one s x y
  omega

/-- The minimum value of `x ⋈ y` is the minimum of `heapMin x` and `heapMin y`. -/
theorem heapMin_meld {α : Type u} [LinearOrder α] (s : Strategy)
    (x y : BinaryTree α) : heapMin (meld s x y) = min (heapMin x) (heapMin y) := by
  cases x with
  | nil =>
    cases y with
    | nil => simp
    | node b t' u' => simp [meld]
  | node a t u =>
    cases y with
    | nil => simp [meld]
    | node b t' u' =>
      rw [meld]
      split_ifs with hab
      · simp [min_eq_left (WithTop.coe_le_coe.mpr hab)]
      · simp [min_eq_right (WithTop.coe_le_coe.mpr (le_of_not_ge hab))]

/-! ## Heap and leftist invariants -/

/-- Element membership in a binary tree. -/
def TreeMem {α : Type u} (v : α) : BinaryTree α → Prop
  | .nil => False
  | .node a t u => v = a ∨ TreeMem v t ∨ TreeMem v u

/-- The min-heap ordering invariant: every node value is `≤` the root values of its children
(hence `≤` every element in its subtree). -/
def IsHeap {α : Type u} [LE α] : BinaryTree α → Prop
  | .nil => True
  | .node a t u =>
      (a : WithTop α) ≤ heapMin t ∧ (a : WithTop α) ≤ heapMin u ∧ IsHeap t ∧ IsHeap u

@[simp] theorem isHeap_nil {α : Type u} [LE α] : IsHeap (.nil : BinaryTree α) := trivial

theorem isHeap_node_iff {α : Type u} [LE α] {a : α} {t u : BinaryTree α} :
    IsHeap (.node a t u) ↔
      (a : WithTop α) ≤ heapMin t ∧ (a : WithTop α) ≤ heapMin u ∧ IsHeap t ∧ IsHeap u :=
  Iff.rfl

theorem isHeap_single {α : Type u} [LE α] (a : α) : IsHeap (single a) := by
  simp [single, IsHeap]

/-- In a min-heap, `heapMin x` is `≤` every element stored in `x`. -/
theorem IsHeap.heapMin_le_of_mem {α : Type u} [Preorder α] {x : BinaryTree α}
    (hx : IsHeap x) {v : α} (hv : TreeMem v x) : heapMin x ≤ (v : WithTop α) := by
  induction x with
  | nil => exact False.elim hv
  | node a t u iht ihu =>
    rcases hx with ⟨hat, hau, ht, hu⟩
    rcases hv with rfl | hvt | hvu
    · exact le_rfl
    · exact le_trans hat (iht ht hvt)
    · exact le_trans hau (ihu hu hvu)

/-- Balancing preserves the heap invariant. -/
theorem isHeap_bal {α : Type u} [LE α] (s : Strategy) {a : α} {t u : BinaryTree α}
    (hat : (a : WithTop α) ≤ heapMin t) (hau : (a : WithTop α) ≤ heapMin u)
    (ht : IsHeap t) (hu : IsHeap u) : IsHeap (bal s a t u) := by
  cases s <;> simp only [bal]
  · exact ⟨hau, hat, hu, ht⟩
  · split_ifs
    · exact ⟨hat, hau, ht, hu⟩
    · exact ⟨hau, hat, hu, ht⟩
  · split_ifs
    · exact ⟨hat, hau, ht, hu⟩
    · exact ⟨hau, hat, hu, ht⟩

/-- Melding preserves the heap invariant under any balancing strategy. -/
theorem isHeap_meld {α : Type u} [LinearOrder α] (s : Strategy)
    {x y : BinaryTree α} (hx : IsHeap x) (hy : IsHeap y) : IsHeap (meld s x y) := by
  fun_induction meld s x y with
  | case1 => trivial
  | case2 a t u ih =>
    rcases hx with ⟨hat, hau, ht, hu⟩
    refine isHeap_bal s hat ?_ ht (ih hu hy)
    rw [heapMin_meld, heapMin_nil, min_top_right]
    exact hau
  | case3 b t' u' ih =>
    rcases hy with ⟨hbt', hbu', ht', hu'⟩
    refine isHeap_bal s hbt' ?_ ht' (ih hx hu')
    rw [heapMin_meld, heapMin_nil, min_top_left]
    exact hbu'
  | case4 a t u b t' u' hab ih =>
    rcases hx with ⟨hat, hau, ht, hu⟩
    refine isHeap_bal s hat ?_ ht (ih hu hy)
    rw [heapMin_meld]
    exact le_min hau (WithTop.coe_le_coe.mpr hab)
  | case5 a t u b t' u' hab ih =>
    rcases hy with ⟨hbt', hbu', ht', hu'⟩
    refine isHeap_bal s hbt' ?_ ht' (ih hx hu')
    rw [heapMin_meld]
    exact le_min (WithTop.coe_le_coe.mpr (le_of_not_ge hab)) hbu'

/-- `delmin` preserves the heap invariant under any balancing strategy. -/
theorem isHeap_delmin {α : Type u} [LinearOrder α] (s : Strategy)
    {x : BinaryTree α} (hx : IsHeap x) : IsHeap (delmin s x) := by
  cases x with
  | nil => trivial
  | node a t u => exact isHeap_meld s hx.2.2.1 hx.2.2.2

/-- The weight-biased leftist property: at every node, `#left ≥ #right`. -/
def IsWeightBiased {α : Type u} : BinaryTree α → Prop
  | .nil => True
  | .node _ t u => u.numNodes ≤ t.numNodes ∧ IsWeightBiased t ∧ IsWeightBiased u

@[simp] theorem isWeightBiased_nil {α : Type u} : IsWeightBiased (.nil : BinaryTree α) := trivial

theorem isWeightBiased_node_iff {α : Type u} {a : α} {t u : BinaryTree α} :
    IsWeightBiased (.node a t u) ↔
      u.numNodes ≤ t.numNodes ∧ IsWeightBiased t ∧ IsWeightBiased u :=
  Iff.rfl

theorem isWeightBiased_single {α : Type u} (a : α) : IsWeightBiased (single a) := by
  simp [single, IsWeightBiased]

/-- Mapping values across a tree preserves weight-biasedness. -/
theorem isWeightBiased_map_iff {α β : Type*} (f : α → β) (x : BinaryTree α) :
    IsWeightBiased (x.map f) ↔ IsWeightBiased x := by
  induction x with
  | nil => simp [BinaryTree.map]
  | node a t u iht ihu => simp [BinaryTree.map, IsWeightBiased, iht, ihu]

/-- Weight-biased balancing produces a weight-biased tree from weight-biased subtrees. -/
theorem isWeightBiased_bal_weightBiased {α : Type u} (a : α) {t u : BinaryTree α}
    (ht : IsWeightBiased t) (hu : IsWeightBiased u) :
    IsWeightBiased (bal .weightBiased a t u) := by
  simp only [bal]
  split_ifs with h
  · exact ⟨le_of_lt h, ht, hu⟩
  · exact ⟨not_lt.mp h, hu, ht⟩

/-- Weight-biased melding preserves weight-biasedness. -/
theorem isWeightBiased_meld {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsWeightBiased x) (hy : IsWeightBiased y) :
    IsWeightBiased (meld .weightBiased x y) := by
  fun_induction meld .weightBiased x y with
  | case1 => trivial
  | case2 a t u ih => exact isWeightBiased_bal_weightBiased a hx.2.1 (ih hx.2.2 hy)
  | case3 b t' u' ih => exact isWeightBiased_bal_weightBiased b hy.2.1 (ih hx hy.2.2)
  | case4 a t u b t' u' _ ih => exact isWeightBiased_bal_weightBiased a hx.2.1 (ih hx.2.2 hy)
  | case5 a t u b t' u' _ ih => exact isWeightBiased_bal_weightBiased b hy.2.1 (ih hx hy.2.2)

/-- Weight-biased `delmin` preserves weight-biasedness. -/
theorem isWeightBiased_delmin {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsWeightBiased x) : IsWeightBiased (delmin .weightBiased x) := by
  cases x with
  | nil => trivial
  | node _ _ _ => exact isWeightBiased_meld hx.2.1 hx.2.2

/-- The rank-biased leftist property: at every node, `†left ≥ †right`. -/
def IsRankBiased {α : Type u} : BinaryTree α → Prop
  | .nil => True
  | .node _ t u => rank u ≤ rank t ∧ IsRankBiased t ∧ IsRankBiased u

@[simp] theorem isRankBiased_nil {α : Type u} : IsRankBiased (.nil : BinaryTree α) := trivial

theorem isRankBiased_node_iff {α : Type u} {a : α} {t u : BinaryTree α} :
    IsRankBiased (.node a t u) ↔ rank u ≤ rank t ∧ IsRankBiased t ∧ IsRankBiased u :=
  Iff.rfl

theorem isRankBiased_single {α : Type u} (a : α) : IsRankBiased (single a) := by
  simp [single, IsRankBiased]

/-- Mapping values across a tree preserves rank-biasedness. -/
theorem isRankBiased_map_iff {α β : Type*} (f : α → β) (x : BinaryTree α) :
    IsRankBiased (x.map f) ↔ IsRankBiased x := by
  induction x with
  | nil => simp [BinaryTree.map]
  | node a t u iht ihu => simp [BinaryTree.map, IsRankBiased, iht, ihu]

/-- Rank-biased balancing produces a rank-biased tree from rank-biased subtrees. -/
theorem isRankBiased_bal_rankBiased {α : Type u} (a : α) {t u : BinaryTree α}
    (ht : IsRankBiased t) (hu : IsRankBiased u) :
    IsRankBiased (bal .rankBiased a t u) := by
  simp only [bal]
  split_ifs with h
  · exact ⟨le_of_lt h, ht, hu⟩
  · exact ⟨not_lt.mp h, hu, ht⟩

/-- Rank-biased melding preserves rank-biasedness. -/
theorem isRankBiased_meld {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsRankBiased x) (hy : IsRankBiased y) :
    IsRankBiased (meld .rankBiased x y) := by
  fun_induction meld .rankBiased x y with
  | case1 => trivial
  | case2 a t u ih => exact isRankBiased_bal_rankBiased a hx.2.1 (ih hx.2.2 hy)
  | case3 b t' u' ih => exact isRankBiased_bal_rankBiased b hy.2.1 (ih hx hy.2.2)
  | case4 a t u b t' u' _ ih => exact isRankBiased_bal_rankBiased a hx.2.1 (ih hx.2.2 hy)
  | case5 a t u b t' u' _ ih => exact isRankBiased_bal_rankBiased b hy.2.1 (ih hx hy.2.2)

/-- Rank-biased `delmin` preserves rank-biasedness. -/
theorem isRankBiased_delmin {α : Type u} [LinearOrder α] {x : BinaryTree α}
    (hx : IsRankBiased x) : IsRankBiased (delmin .rankBiased x) := by
  cases x with
  | nil => trivial
  | node _ _ _ => exact isRankBiased_meld hx.2.1 hx.2.2

/-- A weight-biased leftist heap satisfies both the heap property and weight-biasedness. -/
@[expose] def IsWeightBiasedHeap {α : Type u} [LE α] (x : BinaryTree α) : Prop :=
  IsHeap x ∧ IsWeightBiased x

/-- A rank-biased leftist heap satisfies both the heap property and rank-biasedness. -/
@[expose] def IsRankBiasedHeap {α : Type u} [LE α] (x : BinaryTree α) : Prop :=
  IsHeap x ∧ IsRankBiased x

/-- Weight-biased melding preserves `IsWeightBiasedHeap`. -/
theorem isWeightBiasedHeap_meld {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsWeightBiasedHeap x) (hy : IsWeightBiasedHeap y) :
    IsWeightBiasedHeap (meld .weightBiased x y) :=
  ⟨isHeap_meld .weightBiased hx.1 hy.1, isWeightBiased_meld hx.2 hy.2⟩

/-- Rank-biased melding preserves `IsRankBiasedHeap`. -/
theorem isRankBiasedHeap_meld {α : Type u} [LinearOrder α] {x y : BinaryTree α}
    (hx : IsRankBiasedHeap x) (hy : IsRankBiasedHeap y) :
    IsRankBiasedHeap (meld .rankBiased x y) :=
  ⟨isHeap_meld .rankBiased hx.1 hy.1, isRankBiased_meld hx.2 hy.2⟩

/-! ## Comparison cost measure `T` and worst-case bounds (Section 2) -/

/-- Comparison cost of `empty` (`T[empty] = 0`). -/
@[expose] def emptyCost : ℕ := 0

/-- Comparison cost of `isempty` (`T[isempty](x) = 0`). -/
@[expose] def isEmptyCost : ℕ := 0

/-- Comparison cost of `single` (`T[single](a) = 0`). -/
@[expose] def singleCost : ℕ := 0

/-- Comparison cost of `min` (`T[min](x) = 0`). -/
@[expose] def minCost : ℕ := 0

/-- Number of comparisons `a ≤ min y` (including comparisons with `∞`) performed while unfolding
`meld x y` (Section 2). -/
@[expose] def meldCost {α : Type u} [LinearOrder α] : BinaryTree α → BinaryTree α → ℕ
  | .nil, .nil => 0
  | .node _ _ u, .nil => 1 + meldCost u .nil
  | .nil, .node _ _ u' => 1 + meldCost .nil u'
  | .node a t u, .node b t' u' =>
      if a ≤ b then
        1 + meldCost u (.node b t' u')
      else
        1 + meldCost (.node a t u) u'
termination_by x y => x.numNodes + y.numNodes

/-- Comparison cost of `delmin`: `T[delmin](⟨t, a, u⟩) = T[meld](t, u)`. -/
@[expose] def delminCost {α : Type u} [LinearOrder α] : BinaryTree α → ℕ
  | .nil => 0
  | .node _ t u => meldCost t u

/-- Section 2 identity: `T[meld](x, y) = †x + †y`. -/
@[simp] theorem meldCost_eq_rank_add_rank {α : Type u} [LinearOrder α]
    (x y : BinaryTree α) : meldCost x y = rank x + rank y := by
  fun_induction meldCost x y with
  | case1 => simp
  | case2 a t u ih => simp [ih]; omega
  | case3 b t' u' ih => simp [ih]; omega
  | case4 a t u b t' u' hab ih => simp [ih]; omega
  | case5 a t u b t' u' hab ih => simp [ih]; omega

/-- Section 2 identity: `T[delmin](⟨⟩) = 0`. -/
@[simp] theorem delminCost_nil {α : Type u} [LinearOrder α] :
    delminCost (.nil : BinaryTree α) = 0 := rfl

/-- Section 2 identity: `T[delmin](⟨t, a, u⟩) = †t + †u`. -/
@[simp] theorem delminCost_node {α : Type u} [LinearOrder α]
    (a : α) (t u : BinaryTree α) : delminCost (.node a t u) = rank t + rank u := by
  simp [delminCost]

/-- Exponential lower bound on leaf count for rank-biased trees: `2 ^ †x ≤ |x|`. -/
theorem two_pow_rank_le_numLeaves_of_isRankBiased {α : Type u} {x : BinaryTree α}
    (hx : IsRankBiased x) : 2 ^ rank x ≤ x.numLeaves := by
  induction x with
  | nil => simp
  | node a t u iht ihu =>
    rcases hx with ⟨hru, ht, hu⟩
    have h1 : 2 ^ rank u ≤ t.numLeaves :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hru) (iht ht)
    have h2 : 2 ^ rank u ≤ u.numLeaves := ihu hu
    simp only [rank_node, BinaryTree.numLeaves, pow_succ]
    omega

/-- Exponential lower bound on leaf count for weight-biased trees: `2 ^ †x ≤ |x|`. -/
theorem two_pow_rank_le_numLeaves_of_isWeightBiased {α : Type u} {x : BinaryTree α}
    (hx : IsWeightBiased x) : 2 ^ rank x ≤ x.numLeaves := by
  induction x with
  | nil => simp
  | node a t u _ ihu =>
    rcases hx with ⟨hw, _, hu⟩
    have hle : u.numLeaves ≤ t.numLeaves := by
      simp only [BinaryTree.numLeaves_eq_numNodes_succ]
      omega
    have h2 : 2 ^ rank u ≤ u.numLeaves := ihu hu
    simp only [rank_node, BinaryTree.numLeaves, pow_succ]
    omega

private theorem nat_le_logb_two_of_two_pow_le {r n : ℕ} (h : 2 ^ r ≤ n) :
    (r : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ r ≤ (n : ℝ) := by exact_mod_cast h
  have hr : (r : ℝ) = Real.logb 2 ((2 : ℝ) ^ r) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hr]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1

/-- Equation (1) for rank-biased leftist trees: `†x ≤ log_2 |x|`. -/
theorem rank_le_logb_two_of_isRankBiased {α : Type u} {x : BinaryTree α}
    (hx : IsRankBiased x) : (rank x : ℝ) ≤ Real.logb 2 (x.numLeaves : ℝ) :=
  nat_le_logb_two_of_two_pow_le (two_pow_rank_le_numLeaves_of_isRankBiased hx)

/-- Equation (1) for weight-biased leftist trees: `†x ≤ log_2 |x|`. -/
theorem rank_le_logb_two_of_isWeightBiased {α : Type u} {x : BinaryTree α}
    (hx : IsWeightBiased x) : (rank x : ℝ) ≤ Real.logb 2 (x.numLeaves : ℝ) :=
  nat_le_logb_two_of_two_pow_le (two_pow_rank_le_numLeaves_of_isWeightBiased hx)

/-- Worst-case `meld` bound (Section 2) for rank-biased trees: `T[meld](x, y) ≤ 2 log_2 |x ⋈ y|`. -/
theorem meldCost_le_two_mul_logb_two_of_isRankBiased {α : Type u} [LinearOrder α] (s : Strategy)
    {x y : BinaryTree α} (hx : IsRankBiased x) (hy : IsRankBiased y) :
    (meldCost x y : ℝ) ≤ 2 * Real.logb 2 ((meld s x y).numLeaves : ℝ) := by
  rw [meldCost_eq_rank_add_rank, Nat.cast_add]
  have h1 := rank_le_logb_two_of_isRankBiased hx
  have h2 := rank_le_logb_two_of_isRankBiased hy
  have hm1 : Real.logb 2 (x.numLeaves : ℝ) ≤ Real.logb 2 ((meld s x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast x.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_left s x y)
  have hm2 : Real.logb 2 (y.numLeaves : ℝ) ≤ Real.logb 2 ((meld s x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast y.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_right s x y)
  linarith

/-- Worst-case `meld` bound (Section 2) for weight-biased trees:
`T[meld](x, y) ≤ 2 log_2 |x ⋈ y|`. -/
theorem meldCost_le_two_mul_logb_two_of_isWeightBiased {α : Type u} [LinearOrder α] (s : Strategy)
    {x y : BinaryTree α} (hx : IsWeightBiased x) (hy : IsWeightBiased y) :
    (meldCost x y : ℝ) ≤ 2 * Real.logb 2 ((meld s x y).numLeaves : ℝ) := by
  rw [meldCost_eq_rank_add_rank, Nat.cast_add]
  have h1 := rank_le_logb_two_of_isWeightBiased hx
  have h2 := rank_le_logb_two_of_isWeightBiased hy
  have hm1 : Real.logb 2 (x.numLeaves : ℝ) ≤ Real.logb 2 ((meld s x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast x.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_left s x y)
  have hm2 : Real.logb 2 (y.numLeaves : ℝ) ≤ Real.logb 2 ((meld s x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast y.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_right s x y)
  linarith

/-- Worst-case `delmin` bound (Section 2) for rank-biased trees: `T[delmin](x) ≤ 2 log_2 |x|`. -/
theorem delminCost_le_two_mul_logb_two_of_isRankBiased {α : Type u} [LinearOrder α]
    {x : BinaryTree α} (hx : IsRankBiased x) :
    (delminCost x : ℝ) ≤ 2 * Real.logb 2 (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp [delminCost]
  | node a t u =>
    rw [delminCost_node, Nat.cast_add]
    have h1 := rank_le_logb_two_of_isRankBiased hx.2.1
    have h2 := rank_le_logb_two_of_isRankBiased hx.2.2
    have hm1 : Real.logb 2 (t.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast t.numLeaves_pos) (by simp)
    have hm2 : Real.logb 2 (u.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast u.numLeaves_pos) (by simp)
    linarith

/-- Worst-case `delmin` bound (Section 2) for weight-biased trees: `T[delmin](x) ≤ 2 log_2 |x|`. -/
theorem delminCost_le_two_mul_logb_two_of_isWeightBiased {α : Type u} [LinearOrder α]
    {x : BinaryTree α} (hx : IsWeightBiased x) :
    (delminCost x : ℝ) ≤ 2 * Real.logb 2 (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp [delminCost]
  | node a t u =>
    rw [delminCost_node, Nat.cast_add]
    have h1 := rank_le_logb_two_of_isWeightBiased hx.2.1
    have h2 := rank_le_logb_two_of_isWeightBiased hx.2.2
    have hm1 : Real.logb 2 (t.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast t.numLeaves_pos) (by simp)
    have hm2 : Real.logb 2 (u.numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast u.numLeaves_pos) (by simp)
    linarith

/-! ## Modular amortized analysis and Section 3 simple bounds -/

/-- Amortized cost `A[f](E) = T[f](E) + Φ(f(E)) - Φ(E)` of a unary operation (Section 2). -/
@[expose] def amortizedUnary {σ : Type*} (Φ : σ → ℝ) (T : σ → ℝ) (f : σ → σ) (x : σ) : ℝ :=
  T x + Φ (f x) - Φ x

/-- Modular composition rule for amortized costs: `A[g ∘ f](E) = A[f](E) + A[g](f(E))`
(Section 2). -/
theorem amortizedUnary_comp {σ : Type*} (Φ : σ → ℝ) (Tf Tg : σ → ℝ) (f g : σ → σ) (x : σ) :
    amortizedUnary Φ (fun y => Tf y + Tg (f y)) (g ∘ f) x =
      amortizedUnary Φ Tf f x + amortizedUnary Φ Tg g (f x) := by
  simp only [amortizedUnary, Function.comp_apply]
  ring

/-- Amortized cost of `empty` under potential `Φ`: `A[empty] = 0 + Φ(⟨⟩)`. -/
@[expose] def amortizedEmpty {α : Type u} (Φ : BinaryTree α → ℝ) : ℝ :=
  (emptyCost : ℝ) + Φ empty

/-- Amortized cost of `isempty` under potential `Φ`: `A[isempty](x) = 0 + Φ(x) - Φ(x)`. -/
@[expose] def amortizedIsEmpty {α : Type u} (Φ : BinaryTree α → ℝ) (x : BinaryTree α) : ℝ :=
  (isEmptyCost : ℝ) + Φ x - Φ x

/-- Amortized cost of `single` under potential `Φ`: `A[single](a) = 0 + Φ(⟨a⟩)`. -/
@[expose] def amortizedSingle {α : Type u} (Φ : BinaryTree α → ℝ) (a : α) : ℝ :=
  (singleCost : ℝ) + Φ (single a)

/-- Amortized cost of `min` under potential `Φ`: `A[min](x) = 0 + Φ(x) - Φ(x)`. -/
@[expose] def amortizedMin {α : Type u} (Φ : BinaryTree α → ℝ) (x : BinaryTree α) : ℝ :=
  (minCost : ℝ) + Φ x - Φ x

/-- Amortized cost of `meld` under potential `Φ` (Section 3):
`A[meld](x, y) = T[⋈](x, y) + Φ(x ⋈ y) - Φ(x) - Φ(y)`. -/
@[expose] def amortizedMeld {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ) (s : Strategy)
    (x y : BinaryTree α) : ℝ :=
  (meldCost x y : ℝ) + Φ (meld s x y) - Φ x - Φ y

/-- Amortized cost of `delmin` under potential `Φ` (Section 3):
`A[delmin](x) = T[delmin](x) + Φ(delmin x) - Φ(x)`. -/
@[expose] def amortizedDelmin {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ) (s : Strategy)
    (x : BinaryTree α) : ℝ :=
  (delminCost x : ℝ) + Φ (delmin s x) - Φ x

@[simp] theorem amortizedIsEmpty_eq_zero {α : Type u} (Φ : BinaryTree α → ℝ) (x : BinaryTree α) :
    amortizedIsEmpty Φ x = 0 := by
  simp [amortizedIsEmpty, isEmptyCost]

@[simp] theorem amortizedMin_eq_zero {α : Type u} (Φ : BinaryTree α → ℝ) (x : BinaryTree α) :
    amortizedMin Φ x = 0 := by
  simp [amortizedMin, minCost]

/-- Amortized cost of `empty` equals the potential of `.nil`. -/
theorem amortizedEmpty_eq {α : Type u} (Φ : BinaryTree α → ℝ) :
    amortizedEmpty Φ = Φ .nil := by
  simp [amortizedEmpty, emptyCost, empty]

/-- Amortized cost of `single a` equals the potential of `single a`. -/
theorem amortizedSingle_eq {α : Type u} (Φ : BinaryTree α → ℝ) (a : α) :
    amortizedSingle Φ a = Φ (single a) := by
  simp [amortizedSingle, singleCost]

/-- Section 2–3 rank formula for the amortized cost of `meld`:
`A[meld](x, y) = †x + †y + Φ(x ⋈ y) - Φ(x) - Φ(y)`. -/
theorem amortizedMeld_eq {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ) (s : Strategy)
    (x y : BinaryTree α) :
    amortizedMeld Φ s x y = (rank x : ℝ) + (rank y : ℝ) + Φ (meld s x y) - Φ x - Φ y := by
  simp only [amortizedMeld, meldCost_eq_rank_add_rank, Nat.cast_add]

/-- Amortized cost of melding two empty trees is `-Φ(⟨⟩)`. -/
@[simp] theorem amortizedMeld_nil_nil {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ)
    (s : Strategy) : amortizedMeld Φ s .nil .nil = -Φ .nil := by
  rw [amortizedMeld_eq, meld_nil_nil, rank_nil, Nat.cast_zero]
  ring

/-- Amortized cost of `delmin` on an empty tree is `0`. -/
@[simp] theorem amortizedDelmin_nil {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ)
    (s : Strategy) : amortizedDelmin Φ s .nil = 0 := by
  simp [amortizedDelmin]

/-- Section 2–3 rank formula for the amortized cost of `delmin` on a nonempty tree:
`A[delmin](⟨t, a, u⟩) = †t + †u + Φ(t ⋈ u) - Φ(⟨t, a, u⟩)`. -/
theorem amortizedDelmin_node {α : Type u} [LinearOrder α] (Φ : BinaryTree α → ℝ) (s : Strategy)
    (a : α) (t u : BinaryTree α) :
    amortizedDelmin Φ s (.node a t u) =
      (rank t : ℝ) + (rank u : ℝ) + Φ (meld s t u) - Φ (.node a t u) := by
  simp only [amortizedDelmin, delminCost_node, delmin_node, Nat.cast_add]

/-- Affine combination rule for `amortizedMeld`. -/
theorem amortizedMeld_affine_comb {α : Type u} [LinearOrder α] (lam : ℝ)
    (Φ₁ Φ₂ : BinaryTree α → ℝ) (s : Strategy) (x y : BinaryTree α) :
    amortizedMeld (fun t => lam * Φ₁ t + (1 - lam) * Φ₂ t) s x y =
      lam * amortizedMeld Φ₁ s x y + (1 - lam) * amortizedMeld Φ₂ s x y := by
  simp only [amortizedMeld]
  ring

/-- Affine combination rule for `amortizedDelmin`. -/
theorem amortizedDelmin_affine_comb {α : Type u} [LinearOrder α] (lam : ℝ)
    (Φ₁ Φ₂ : BinaryTree α → ℝ) (s : Strategy) (x : BinaryTree α) :
    amortizedDelmin (fun t => lam * Φ₁ t + (1 - lam) * Φ₂ t) s x =
      lam * amortizedDelmin Φ₁ s x + (1 - lam) * amortizedDelmin Φ₂ s x := by
  simp only [amortizedDelmin]
  ring

/-- Section 3 general `meld` bound: for any potential `Φ` satisfying `†t ≤ Φ(t) ≤ log_2 |t|` on
rank-biased trees, `A[meld](x, y) ≤ log_2 |x ⋈ y|`. -/
theorem amortizedMeld_le_logb_two_of_rank_le_le_logb_rankBiased {α : Type u} [LinearOrder α]
    {Φ : BinaryTree α → ℝ}
    (hlo : ∀ t, IsRankBiased t → (rank t : ℝ) ≤ Φ t)
    (hhi : ∀ t, IsRankBiased t → Φ t ≤ Real.logb 2 (t.numLeaves : ℝ))
    {x y : BinaryTree α} (hx : IsRankBiased x) (hy : IsRankBiased y) :
    amortizedMeld Φ .rankBiased x y ≤ Real.logb 2 ((meld .rankBiased x y).numLeaves : ℝ) := by
  unfold amortizedMeld
  rw [meldCost_eq_rank_add_rank, Nat.cast_add]
  have h1 := hlo x hx
  have h2 := hlo y hy
  have h3 := hhi (meld .rankBiased x y) (isRankBiased_meld hx hy)
  linarith

/-- Section 3 general `delmin` bound for rank-biased trees: for any potential `Φ` satisfying
`†t ≤ Φ(t) ≤ log_2 |t|`, `A[delmin](x) ≤ 2 log_2 |x|`. -/
theorem amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_rankBiased {α : Type u}
    [LinearOrder α] {Φ : BinaryTree α → ℝ}
    (hlo : ∀ t, IsRankBiased t → (rank t : ℝ) ≤ Φ t)
    (hhi : ∀ t, IsRankBiased t → Φ t ≤ Real.logb 2 (t.numLeaves : ℝ))
    {x : BinaryTree α} (hx : IsRankBiased x) :
    amortizedDelmin Φ .rankBiased x ≤ 2 * Real.logb 2 (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp [amortizedDelmin, delminCost]
  | node a t u =>
    unfold amortizedDelmin
    rw [delminCost_node, delmin_node, Nat.cast_add]
    have htu : IsRankBiased (meld .rankBiased t u) := isRankBiased_meld hx.2.1 hx.2.2
    have h1 : (rank t : ℝ) ≤ Real.logb 2 (t.numLeaves : ℝ) :=
      rank_le_logb_two_of_isRankBiased hx.2.1
    have h2 : Real.logb 2 (t.numLeaves : ℝ) ≤ Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast t.numLeaves_pos) (by simp)
    have h3 : Φ (meld .rankBiased t u) ≤ Real.logb 2 ((meld .rankBiased t u).numLeaves : ℝ) :=
      hhi _ htu
    have h4 : Real.logb 2 ((meld .rankBiased t u).numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast (meld .rankBiased t u).numLeaves_pos) ?_
      have hlv := numLeaves_meld_add_one .rankBiased t u
      simp only [BinaryTree.numLeaves]
      exact_mod_cast (by omega : (meld .rankBiased t u).numLeaves ≤ t.numLeaves + u.numLeaves)
    have h5 : (rank u : ℝ) + 1 ≤ Φ (.node a t u) := by
      simpa [rank_node, Nat.cast_add] using hlo (.node a t u) hx
    linarith

/-- Section 3 general `meld` bound for weight-biased trees: `A[meld](x, y) ≤ log_2 |x ⋈ y|`. -/
theorem amortizedMeld_le_logb_two_of_rank_le_le_logb_weightBiased {α : Type u} [LinearOrder α]
    {Φ : BinaryTree α → ℝ}
    (hlo : ∀ t, IsWeightBiased t → (rank t : ℝ) ≤ Φ t)
    (hhi : ∀ t, IsWeightBiased t → Φ t ≤ Real.logb 2 (t.numLeaves : ℝ))
    {x y : BinaryTree α} (hx : IsWeightBiased x) (hy : IsWeightBiased y) :
    amortizedMeld Φ .weightBiased x y ≤ Real.logb 2 ((meld .weightBiased x y).numLeaves : ℝ) := by
  unfold amortizedMeld
  rw [meldCost_eq_rank_add_rank, Nat.cast_add]
  have h1 := hlo x hx
  have h2 := hlo y hy
  have h3 := hhi (meld .weightBiased x y) (isWeightBiased_meld hx hy)
  linarith

/-- Section 3 general `delmin` bound for weight-biased trees: `A[delmin](x) ≤ 2 log_2 |x|`. -/
theorem amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_weightBiased {α : Type u}
    [LinearOrder α] {Φ : BinaryTree α → ℝ}
    (hlo : ∀ t, IsWeightBiased t → (rank t : ℝ) ≤ Φ t)
    (hhi : ∀ t, IsWeightBiased t → Φ t ≤ Real.logb 2 (t.numLeaves : ℝ))
    {x : BinaryTree α} (hx : IsWeightBiased x) :
    amortizedDelmin Φ .weightBiased x ≤ 2 * Real.logb 2 (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp [amortizedDelmin, delminCost]
  | node a t u =>
    unfold amortizedDelmin
    rw [delminCost_node, delmin_node, Nat.cast_add]
    have htu : IsWeightBiased (meld .weightBiased t u) := isWeightBiased_meld hx.2.1 hx.2.2
    have h1 : (rank t : ℝ) ≤ Real.logb 2 (t.numLeaves : ℝ) :=
      rank_le_logb_two_of_isWeightBiased hx.2.1
    have h2 : Real.logb 2 (t.numLeaves : ℝ) ≤ Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast t.numLeaves_pos) (by simp)
    have h3 : Φ (meld .weightBiased t u) ≤ Real.logb 2 ((meld .weightBiased t u).numLeaves : ℝ) :=
      hhi _ htu
    have h4 : Real.logb 2 ((meld .weightBiased t u).numLeaves : ℝ) ≤
        Real.logb 2 ((BinaryTree.node a t u).numLeaves : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast (meld .weightBiased t u).numLeaves_pos) ?_
      have hlv := numLeaves_meld_add_one .weightBiased t u
      simp only [BinaryTree.numLeaves]
      exact_mod_cast (by omega : (meld .weightBiased t u).numLeaves ≤ t.numLeaves + u.numLeaves)
    have h5 : (rank u : ℝ) + 1 ≤ Φ (.node a t u) := by
      simpa [rank_node, Nat.cast_add] using hlo (.node a t u) hx
    linarith

/-- Section 3 specialization with `Φ(x) = †x` for rank-biased trees:
`A[meld](x, y) ≤ log_2 |x ⋈ y|`. -/
theorem amortizedMeld_rank_le_logb_two_rankBiased {α : Type u} [LinearOrder α]
    {x y : BinaryTree α} (hx : IsRankBiased x) (hy : IsRankBiased y) :
    amortizedMeld (fun t => (rank t : ℝ)) .rankBiased x y ≤
      Real.logb 2 ((meld .rankBiased x y).numLeaves : ℝ) :=
  amortizedMeld_le_logb_two_of_rank_le_le_logb_rankBiased
    (fun _ _ => le_rfl) (fun _ ht => rank_le_logb_two_of_isRankBiased ht) hx hy

/-- Section 3 specialization with `Φ(x) = †x` for rank-biased trees:
`A[delmin](x) ≤ 2 log_2 |x|`. -/
theorem amortizedDelmin_rank_le_two_mul_logb_two_rankBiased {α : Type u} [LinearOrder α]
    {x : BinaryTree α} (hx : IsRankBiased x) :
    amortizedDelmin (fun t => (rank t : ℝ)) .rankBiased x ≤
      2 * Real.logb 2 (x.numLeaves : ℝ) :=
  amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_rankBiased
    (fun _ _ => le_rfl) (fun _ ht => rank_le_logb_two_of_isRankBiased ht) hx

/-- Section 3 specialization with `Φ(x) = †x` for weight-biased trees:
`A[meld](x, y) ≤ log_2 |x ⋈ y|`. -/
theorem amortizedMeld_rank_le_logb_two_weightBiased {α : Type u} [LinearOrder α]
    {x y : BinaryTree α} (hx : IsWeightBiased x) (hy : IsWeightBiased y) :
    amortizedMeld (fun t => (rank t : ℝ)) .weightBiased x y ≤
      Real.logb 2 ((meld .weightBiased x y).numLeaves : ℝ) :=
  amortizedMeld_le_logb_two_of_rank_le_le_logb_weightBiased
    (fun _ _ => le_rfl) (fun _ ht => rank_le_logb_two_of_isWeightBiased ht) hx hy

/-- Section 3 specialization with `Φ(x) = †x` for weight-biased trees:
`A[delmin](x) ≤ 2 log_2 |x|`. -/
theorem amortizedDelmin_rank_le_two_mul_logb_two_weightBiased {α : Type u} [LinearOrder α]
    {x : BinaryTree α} (hx : IsWeightBiased x) :
    amortizedDelmin (fun t => (rank t : ℝ)) .weightBiased x ≤
      2 * Real.logb 2 (x.numLeaves : ℝ) :=
  amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_weightBiased
    (fun _ _ => le_rfl) (fun _ ht => rank_le_logb_two_of_isWeightBiased ht) hx

end Papers.arxiv_2411_11051
