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
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2411_11051.Defs
public import Papers.arxiv_2411_11051.GoldenTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tight Amortized Lower Bound for Leftist Heaps (Section 6, Theorem 2)

This module completes Section 6 of Berry Schoenmakers,
*Amortized Analysis of Leftist Heaps* (`arXiv:2411.11051`):

- Strict min-heaps (`IsStrictHeap`), inverse melding `unmeld`, and the strategy-agreement theorem
  `meld_unmeld_eq` showing that skew heaps, weight-biased leftist heaps, and rank-biased leftist
  heaps all perform identical melds on golden heaps.
- Labeled golden heaps `goldenHeap n` (`H_n`) with `delmin s (H_{n+1}) = shift (H_n) 1` across
  all three balancing strategies.
- Operational semantics `HeapOp` / `execStep` / `TraceValid` / `ReachesWeight` and **Theorem 2**
  (`theorem_lowerBound_leftist_heaps`, `main.tex:612–616`) with explicit constant `c = 3 / 2 < 2`,
  together with concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2411_11051

universe u

/-! ## Strict heaps, inverse melding `unmeld`, and labeled golden heaps `goldenHeap n` -/

/-- Strict min-heap property: every root is strictly smaller than both children's roots. -/
def IsStrictHeap {α : Type u} [LT α] : BinaryTree α → Prop
  | .nil => True
  | .node a t u =>
      (a : WithTop α) < heapMin t ∧ (a : WithTop α) < heapMin u ∧
        IsStrictHeap t ∧ IsStrictHeap u

@[simp] theorem isStrictHeap_nil {α : Type u} [LT α] : IsStrictHeap (.nil : BinaryTree α) :=
  trivial

theorem isStrictHeap_node_iff {α : Type u} [LT α] {a : α} {t u : BinaryTree α} :
    IsStrictHeap (.node a t u) ↔
      (a : WithTop α) < heapMin t ∧ (a : WithTop α) < heapMin u ∧
        IsStrictHeap t ∧ IsStrictHeap u :=
  Iff.rfl

/-- Every strict min-heap is a min-heap. -/
theorem IsStrictHeap.toIsHeap {α : Type u} [Preorder α] {x : BinaryTree α}
    (hx : IsStrictHeap x) : IsHeap x := by
  induction x with
  | nil => exact isHeap_nil
  | node a t u iht ihu =>
    rcases isStrictHeap_node_iff.mp hx with ⟨hat, hau, ht, hu⟩
    exact isHeap_node_iff.mpr ⟨le_of_lt hat, le_of_lt hau, iht ht, ihu hu⟩

/-- Mapping a strictly monotone function over a strict min-heap preserves `IsStrictHeap`. -/
theorem IsStrictHeap.map {α β : Type*} [Preorder α] [Preorder β] {f : α → β} (hf : StrictMono f)
    {x : BinaryTree α} (hx : IsStrictHeap x) : IsStrictHeap (x.map f) := by
  have hmin : ∀ t : BinaryTree α, ∀ a : α, (a : WithTop α) < heapMin t →
      (f a : WithTop β) < heapMin (t.map f) := by
    intro t a h
    cases t with
    | nil => simp [BinaryTree.map]
    | node b _ _ =>
      simp only [BinaryTree.map, heapMin_node] at h ⊢
      exact WithTop.coe_lt_coe.mpr (hf (WithTop.coe_lt_coe.mp h))
  induction x with
  | nil => exact isStrictHeap_nil
  | node a t u iht ihu =>
    rcases isStrictHeap_node_iff.mp hx with ⟨hat, hau, ht, hu⟩
    exact isStrictHeap_node_iff.mpr ⟨hmin t a hat, hmin u a hau, iht ht, ihu hu⟩

/-- Inverse melding `unmeld`: splits a labeled tree `t` into `(x, y)` such that `x ⋈ y = t` under
all three balancing strategies whenever `t` is a strict weight- and rank-biased heap. -/
def unmeld {α : Type u} : BinaryTree α → BinaryTree α × BinaryTree α
  | .nil => (.nil, .nil)
  | .node a l r =>
    let p := unmeld l
    (.node a r p.2, p.1)

@[simp] theorem unmeld_nil {α : Type u} : unmeld (.nil : BinaryTree α) = (.nil, .nil) := by
  rw [unmeld]

theorem unmeld_node {α : Type u} (a : α) (l r : BinaryTree α) :
    unmeld (.node a l r) = (.node a r (unmeld l).2, (unmeld l).1) := by
  rw [unmeld]

/-- `unmeld` commutes with `BinaryTree.map`. -/
theorem unmeld_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    unmeld (t.map f) = ((unmeld t).1.map f, (unmeld t).2.map f) := by
  induction t with
  | nil => simp [BinaryTree.map]
  | node a l r ihl _ =>
    simp only [BinaryTree.map, unmeld_node, ihl]

/-- `unmeld` preserves strict min-heaps and strictly separates `heapMin x < heapMin y`. -/
theorem unmeld_strictHeap_spec {α : Type u} [LinearOrder α] {t : BinaryTree α}
    (ht : IsStrictHeap t) :
    IsStrictHeap (unmeld t).1 ∧ IsStrictHeap (unmeld t).2 ∧
      heapMin t ≤ heapMin (unmeld t).1 ∧ heapMin t ≤ heapMin (unmeld t).2 ∧
      (t ≠ .nil → heapMin (unmeld t).1 < heapMin (unmeld t).2) ∧
      ((unmeld t).1 = .nil ↔ t = .nil) := by
  induction t with
  | nil => simp
  | node a l r ihl _ =>
    rcases isStrictHeap_node_iff.mp ht with ⟨hal, har, hl, hr⟩
    rcases ihl hl with ⟨hyH, hu0H, hly, hlu0, _, _⟩
    refine ⟨?_, hyH, le_rfl, le_of_lt (lt_of_lt_of_le hal hly), ?_, by simp [unmeld_node]⟩
    · exact isStrictHeap_node_iff.mpr ⟨har, lt_of_lt_of_le hal hlu0, hr, hu0H⟩
    · intro _
      simpa [unmeld_node] using lt_of_lt_of_le hal hly

/-- Key strategy-agreement theorem (Section 6, `main.tex:580–594`): for any strict heap `t`
satisfying the leftist invariant of strategy `s`, both `meld s (unmeld t).1 (unmeld t).2 = t`
and `meld s (unmeld t).2 (unmeld t).1 = t`. -/
theorem meld_unmeld_eq {α : Type u} [LinearOrder α] (s : Strategy) {t : BinaryTree α}
    (ht : IsStrictHeap t)
    (hwb : s = .weightBiased → IsWeightBiased t)
    (hrb : s = .rankBiased → IsRankBiased t) :
    meld s (unmeld t).1 (unmeld t).2 = t ∧ meld s (unmeld t).2 (unmeld t).1 = t := by
  induction t with
  | nil => simp
  | node a l r ihl _ =>
    rcases isStrictHeap_node_iff.mp ht with ⟨_, _, hl, _⟩
    have hspec := unmeld_strictHeap_spec ht
    have hlt : heapMin (unmeld (.node a l r)).1 < heapMin (unmeld (.node a l r)).2 :=
      hspec.2.2.2.2.1 (by simp)
    have hwb_l : s = .weightBiased → IsWeightBiased l := fun hs =>
      (isWeightBiased_node_iff.mp (hwb hs)).2.1
    have hrb_l : s = .rankBiased → IsRankBiased l := fun hs =>
      (isRankBiased_node_iff.mp (hrb hs)).2.1
    rcases ihl hl hwb_l hrb_l with ⟨hl1, hl2⟩
    have hbal : bal s a r l = .node a l r := by
      cases s with
      | skew => rfl
      | weightBiased =>
        exact bal_weightBiased_of_le a (isWeightBiased_node_iff.mp (hwb rfl)).1
      | rankBiased =>
        exact bal_rankBiased_of_le a (isRankBiased_node_iff.mp (hrb rfl)).1
    have h1 : meld s (unmeld (.node a l r)).1 (unmeld (.node a l r)).2 = .node a l r := by
      rw [unmeld_node]
      dsimp only
      rw [meld_node_left s a r (unmeld l).2 (unmeld l).1 (le_of_lt hlt), hl2, hbal]
    have h2 : meld s (unmeld (.node a l r)).2 (unmeld (.node a l r)).1 = .node a l r := by
      rw [unmeld_node]
      dsimp only
      rw [meld_node_right s (unmeld l).1 a r (unmeld l).2 (not_le_of_gt hlt), hl1, hbal]
    exact ⟨h1, h2⟩

/-- Shape preservation under `unmeld`: if `t` has shape `G_n`, then `(unmeld t).1` has shape
`G_{L(n)}` and `(unmeld t).2` has shape `G_{R(n)}`. -/
theorem map_unmeld_goldenTree {α : Type u} {t : BinaryTree α} {n : ℕ}
    (hshape : t.map (fun _ => ()) = goldenTree n) :
    (unmeld t).1.map (fun _ => ()) = goldenTree (hofstadterL n) ∧
    (unmeld t).2.map (fun _ => ()) = goldenTree (hofstadterR n) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      cases t with
      | nil => simp [BinaryTree.map]
      | node _ _ _ => simp [BinaryTree.map] at hshape
    | succ m =>
      cases t with
      | nil => rw [BinaryTree.map, goldenTree_succ] at hshape; cases hshape
      | node a l r =>
        rw [BinaryTree.map, goldenTree_succ] at hshape
        injection hshape with _ hl hr
        rcases ih (hofstadterL m) (Nat.lt_succ_of_le (hofstadterL_le m)) hl with ⟨hy, hu0⟩
        have hpos : 1 ≤ hofstadterL (m + 1) := one_le_hofstadterL (Nat.succ_pos m)
        constructor
        · rw [unmeld_node]
          dsimp only
          have hL1 := hofstadterL_hofstadterL_sub_one (n := m + 1) (Nat.succ_pos m)
          have hR1 := hofstadterR_hofstadterL_sub_one (n := m + 1) (Nat.succ_pos m)
          simp only [Nat.add_sub_cancel] at hL1 hR1
          rw [BinaryTree.map, hr, hu0,
            show hofstadterL (m + 1) = (hofstadterL (m + 1) - 1) + 1 by omega,
            goldenTree_succ, hL1, hR1]
        · rw [unmeld_node]
          dsimp only
          have hP := hofstadterL_hofstadterL_pred (n := m + 1) (Nat.succ_pos m)
          simp only [Nat.add_sub_cancel] at hP
          rw [hy, hP]

/-- Labeled golden heap `H_n : BinaryTree ℕ` of order `n`: `H_0 = ⟨⟩`,
`H_{n+1} = ⟨(unmeld (shift H_n 1)).1, 0, (unmeld (shift H_n 1)).2⟩`. -/
def goldenHeap : ℕ → BinaryTree ℕ
  | 0 => .nil
  | n + 1 =>
    let p := unmeld ((goldenHeap n).map (· + 1))
    .node 0 p.1 p.2

@[simp] theorem goldenHeap_zero : goldenHeap 0 = .nil := by
  rw [goldenHeap]

/-- `H_n` has shape `G_n` for every `n`. -/
theorem map_goldenHeap_eq_goldenTree (n : ℕ) :
    (goldenHeap n).map (fun _ => ()) = goldenTree n := by
  induction n with
  | zero => simp [BinaryTree.map]
  | succ m ih =>
    rw [goldenHeap, BinaryTree.map, goldenTree_succ]
    have hshift : ((goldenHeap m).map (· + 1)).map (fun _ => ()) = goldenTree m := by
      rw [← BinaryTree.comp_map]
      exact ih
    rcases map_unmeld_goldenTree hshift with ⟨h1, h2⟩
    rw [h1, h2]

/-- `H_n` is a strict min-heap for every `n`. -/
theorem isStrictHeap_goldenHeap (n : ℕ) : IsStrictHeap (goldenHeap n) := by
  induction n with
  | zero => exact isStrictHeap_nil
  | succ m ih =>
    have hsh : IsStrictHeap ((goldenHeap m).map (· + 1)) :=
      ih.map (fun _ _ h => Nat.add_lt_add_right h 1)
    rcases unmeld_strictHeap_spec hsh with ⟨h1, h2, hmin1, hmin2, _, _⟩
    have hpos : (0 : WithTop ℕ) < heapMin ((goldenHeap m).map (· + 1)) := by
      cases h : goldenHeap m with
      | nil => simp [BinaryTree.map]
      | node b _ _ => simp [BinaryTree.map]
    rw [goldenHeap]
    exact isStrictHeap_node_iff.mpr ⟨lt_of_lt_of_le hpos hmin1, lt_of_lt_of_le hpos hmin2, h1, h2⟩

/-- `H_n` is weight-biased for every `n`. -/
theorem isWeightBiased_goldenHeap (n : ℕ) : IsWeightBiased (goldenHeap n) :=
  (isWeightBiased_map_iff (fun _ => ()) (goldenHeap n)).mp
    (map_goldenHeap_eq_goldenTree n ▸ isWeightBiased_goldenTree n)

/-- `H_n` is rank-biased for every `n`. -/
theorem isRankBiased_goldenHeap (n : ℕ) : IsRankBiased (goldenHeap n) :=
  (isRankBiased_map_iff (fun _ => ()) (goldenHeap n)).mp
    (map_goldenHeap_eq_goldenTree n ▸ isRankBiased_goldenTree n)

/-- `#H_n = n` for every `n`. -/
@[simp] theorem numNodes_goldenHeap (n : ℕ) : (goldenHeap n).numNodes = n := by
  rw [← numNodes_map (fun _ => ()), map_goldenHeap_eq_goldenTree, numNodes_goldenTree]

/-- `|H_n| = n + 1` for every `n`. -/
@[simp] theorem numLeaves_goldenHeap (n : ℕ) : (goldenHeap n).numLeaves = n + 1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, numNodes_goldenHeap]

/-- `delmin` on `H_{n+1}` yields `H_n` shifted by `+ 1` under **all three** balancing strategies. -/
theorem delmin_goldenHeap (s : Strategy) (n : ℕ) :
    delmin s (goldenHeap (n + 1)) = (goldenHeap n).map (· + 1) := by
  rw [goldenHeap, delmin_node]
  have hsh : IsStrictHeap ((goldenHeap n).map (· + 1)) :=
    (isStrictHeap_goldenHeap n).map (fun _ _ h => Nat.add_lt_add_right h 1)
  have hwb : IsWeightBiased ((goldenHeap n).map (· + 1)) :=
    (isWeightBiased_map_iff (· + 1) (goldenHeap n)).mpr (isWeightBiased_goldenHeap n)
  have hrb : IsRankBiased ((goldenHeap n).map (· + 1)) :=
    (isRankBiased_map_iff (· + 1) (goldenHeap n)).mpr (isRankBiased_goldenHeap n)
  exact (meld_unmeld_eq s hsh (fun _ => hwb) (fun _ => hrb)).1

/-- Mapping `(· + d)` commutes with `meld` for any `d : ℕ`. -/
theorem meld_map_add (s : Strategy) (d : ℕ) (x y : BinaryTree ℕ) :
    meld s (x.map (· + d)) (y.map (· + d)) = (meld s x y).map (· + d) := by
  have hbal : ∀ a t u, bal s (a + d) (t.map (· + d)) (u.map (· + d)) =
      (bal s a t u).map (· + d) := fun a t u => bal_map s (· + d) a t u
  fun_induction meld s x y with
  | case1 => simp [BinaryTree.map]
  | case2 a t u ih =>
    have ih' : meld s (u.map (· + d)) .nil = (meld s u .nil).map (· + d) := by
      simpa [BinaryTree.map] using ih
    rw [BinaryTree.map, BinaryTree.map,
      meld_node_left s (a + d) (t.map (· + d)) (u.map (· + d)) .nil le_top, ih', hbal]
  | case3 b t' u' ih =>
    have ih' : meld s .nil (u'.map (· + d)) = (meld s .nil u').map (· + d) := by
      simpa [BinaryTree.map] using ih
    rw [BinaryTree.map, BinaryTree.map,
      meld_node_right s .nil (b + d) (t'.map (· + d)) (u'.map (· + d)) (by simp), ih', hbal]
  | case4 a t u b t' u' hab ih =>
    have hab' : ((a + d : ℕ) : WithTop ℕ) ≤ heapMin ((BinaryTree.node b t' u').map (· + d)) := by
      simp [BinaryTree.map, hab]
    rw [BinaryTree.map,
      meld_node_left s (a + d) (t.map (· + d)) (u.map (· + d))
        ((BinaryTree.node b t' u').map (· + d)) hab', ih, hbal]
  | case5 a t u b t' u' hab ih =>
    have hab' : ¬ heapMin ((BinaryTree.node a t u).map (· + d)) ≤ ((b + d : ℕ) : WithTop ℕ) := by
      simp [BinaryTree.map, hab]
    have hmap2 : (BinaryTree.node b t' u').map (· + d) =
        .node (b + d) (t'.map (· + d)) (u'.map (· + d)) := rfl
    rw [hmap2,
      meld_node_right s ((BinaryTree.node a t u).map (· + d)) (b + d)
        (t'.map (· + d)) (u'.map (· + d)) hab', ih, hbal]

/-- `delmin` on a shifted golden heap `H_{n+1} + d` yields `H_n + (d + 1)` under all strategies. -/
theorem delmin_goldenHeap_map_add (s : Strategy) (n d : ℕ) :
    delmin s ((goldenHeap (n + 1)).map (· + d)) = (goldenHeap n).map (· + (d + 1)) := by
  rw [goldenHeap, BinaryTree.map, delmin_node, meld_map_add]
  have h1 := delmin_goldenHeap s n
  rw [goldenHeap, delmin_node] at h1
  rw [h1, ← BinaryTree.comp_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  omega

/-! ## Operational semantics for sequences of heap operations and Theorem 2 -/

/-- Priority-queue operations from Figure 1 acting on a stack of heaps. -/
inductive HeapOp (α : Type u) : Type u
  /-- Create and push an empty heap `empty`. -/
  | empty
  /-- Test whether the top heap is empty (`isempty`), leaving the stack unchanged. -/
  | isEmpty
  /-- Query the minimum of the top heap (`min`), leaving the stack unchanged. -/
  | min
  /-- Create and push a singleton heap `single a`. -/
  | single (a : α)
  /-- Pop the top two heaps `y`, `x` and push `meld s x y`. -/
  | meld
  /-- Pop a nonempty top heap `x` and push `delmin s x`. -/
  | delmin
  deriving DecidableEq, Repr

/-- Single-step operational semantics returning `(nextState, actualComparisonCost)`. -/
@[expose] def execStep {α : Type u} [LinearOrder α] (s : Strategy) :
    HeapOp α → List (BinaryTree α) → Option (List (BinaryTree α) × ℕ)
  | .empty, st => some (empty :: st, emptyCost)
  | .isEmpty, x :: st => some (x :: st, isEmptyCost)
  | .min, x :: st => some (x :: st, minCost)
  | .single a, st => some (single a :: st, singleCost)
  | .meld, y :: x :: st => some (meld s x y :: st, meldCost x y)
  | .delmin, .node a t u :: st => some (delmin s (.node a t u) :: st, delminCost (.node a t u))
  | _, _ => none

/-- Predicate asserting that the actual cost of executing `op` on state `st` satisfies the
Theorem 2 lower bound with constant `c`. -/
@[expose] def StepSatisfiesLowerBound {α : Type u} (c : ℝ) :
    HeapOp α → List (BinaryTree α) → ℕ → Prop
  | .empty, _, cost => cost = 0
  | .isEmpty, _, cost => cost = 0
  | .min, _, cost => cost = 0
  | .single _, _, cost => cost = 0
  | .delmin, x :: _, cost => Real.logb Real.goldenRatio (x.numLeaves : ℝ) - c ≤ (cost : ℝ)
  | .delmin, [], _ => False
  | .meld, y :: x :: _, cost =>
      Real.logb Real.goldenRatio ((x.numLeaves : ℝ) + (y.numLeaves : ℝ)) - c ≤ (cost : ℝ)
  | .meld, _, _ => False

/-- Inductive validity of executing a sequence `ops` from state `st₀` to `st₁`: every step
succeeds, every heap in every state is a valid weight- and rank-biased leftist heap, and every
operation's actual comparison cost satisfies `StepSatisfiesLowerBound c`. -/
inductive TraceValid {α : Type u} [LinearOrder α] (c : ℝ) (s : Strategy) :
    List (HeapOp α) → List (BinaryTree α) → List (BinaryTree α) → Prop
  /-- Empty sequence of operations. -/
  | nil {st : List (BinaryTree α)}
      (hinv : ∀ h ∈ st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h) :
      TraceValid c s [] st st
  /-- Executing one valid operation followed by the remaining trace. -/
  | cons {op : HeapOp α} {ops : List (HeapOp α)} {st st' st'' : List (BinaryTree α)} {cost : ℕ}
      (hinv : ∀ h ∈ st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h)
      (hstep : execStep s op st = some (st', cost))
      (hcost : StepSatisfiesLowerBound c op st cost)
      (hrest : TraceValid c s ops st' st'') :
      TraceValid c s (op :: ops) st st''

/-- Concatenation of valid traces. -/
theorem TraceValid.append {α : Type u} [LinearOrder α] {c : ℝ} {s : Strategy}
    {ops₁ ops₂ : List (HeapOp α)} {st₀ st₁ st₂ : List (BinaryTree α)}
    (h₁ : TraceValid c s ops₁ st₀ st₁) (h₂ : TraceValid c s ops₂ st₁ st₂) :
    TraceValid c s (ops₁ ++ ops₂) st₀ st₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hinv hstep hcost _ ih => exact TraceValid.cons hinv hstep hcost (ih h₂)

/-- Predicate asserting that executing `ops` from `st₀` reaches some state containing a heap of
weight at least `N`. -/
inductive ReachesWeight {α : Type u} [LinearOrder α] (N : ℕ) (s : Strategy) :
    List (HeapOp α) → List (BinaryTree α) → Prop
  /-- Current state already contains a heap of weight `≥ N`. -/
  | here {ops : List (HeapOp α)} {st : List (BinaryTree α)} {h : BinaryTree α}
      (hmem : h ∈ st) (hwt : N ≤ h.numNodes) :
      ReachesWeight N s ops st
  /-- A later state after one step contains a heap of weight `≥ N`. -/
  | step {op : HeapOp α} {ops : List (HeapOp α)} {st st' : List (BinaryTree α)} {cost : ℕ}
      (hstep : execStep s op st = some (st', cost))
      (hrest : ReachesWeight N s ops st') :
      ReachesWeight N s (op :: ops) st

private theorem ReachesWeight.append_left {α : Type u} [LinearOrder α] {N : ℕ} {s : Strategy}
    {ops₁ ops₂ : List (HeapOp α)} {st₀ st₁ : List (BinaryTree α)} {c : ℝ}
    (h₁ : TraceValid c s ops₁ st₀ st₁) (h₂ : ReachesWeight N s ops₂ st₁) :
    ReachesWeight N s (ops₁ ++ ops₂) st₀ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons _ hstep _ _ ih => exact ReachesWeight.step hstep (ih h₂)

/-- Bottom-up operation sequence constructing a golden-shaped heap `t` of order `n` onto the top of
the stack using `empty`, `single`, and `meld`. -/
def buildGoldenOps : ℕ → BinaryTree ℕ → List (HeapOp ℕ)
  | 0, _ => [.empty]
  | 1, .node a _ _ => [.single a, .empty, .meld]
  | 1, .nil => [.empty]
  | n + 2, t =>
    let p := unmeld t
    buildGoldenOps (hofstadterL (n + 2)) p.1 ++
      buildGoldenOps (hofstadterR (n + 2)) p.2 ++ [.meld]
termination_by n _ => n
decreasing_by
  all_goals first
    | exact hofstadterL_lt (by omega)
    | exact hofstadterR_lt (by omega)

/-- The `buildGoldenOps` sequence validly pushes `t` onto `st` under every strategy `s`, with
every `meld` costing at least `log_φ(|x| + |y|) - 3 / 2`. -/
theorem buildGoldenOps_valid (s : Strategy) (n : ℕ) (t : BinaryTree ℕ) (st : List (BinaryTree ℕ))
    (hsh : IsStrictHeap t)
    (hshape : t.map (fun _ => ()) = goldenTree n)
    (hst : ∀ h ∈ st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h) :
    TraceValid (3 / 2) s (buildGoldenOps n t) st (t :: st) := by
  induction n using Nat.strong_induction_on generalizing t st with
  | ind n ih =>
    have hwb : IsWeightBiased t :=
      (isWeightBiased_map_iff (fun _ => ()) t).mp (hshape ▸ isWeightBiased_goldenTree n)
    have hrb : IsRankBiased t :=
      (isRankBiased_map_iff (fun _ => ()) t).mp (hshape ▸ isRankBiased_goldenTree n)
    have ht_inv : IsHeap t ∧ IsWeightBiased t ∧ IsRankBiased t := ⟨hsh.toIsHeap, hwb, hrb⟩
    match n with
    | 0 =>
      have ht0 : t = .nil := by
        cases t with
        | nil => rfl
        | node _ _ _ => simp [BinaryTree.map] at hshape
      subst ht0
      rw [buildGoldenOps]
      refine TraceValid.cons hst rfl rfl (TraceValid.nil ?_)
      intro h hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨isHeap_nil, isWeightBiased_nil, isRankBiased_nil⟩
      · exact hst h hm'
    | 1 =>
      cases t with
      | nil =>
        rw [BinaryTree.map, goldenTree_succ] at hshape
        cases hshape
      | node a l r =>
        rw [BinaryTree.map, goldenTree_succ, hofstadterL_zero, hofstadterR_zero,
          goldenTree_zero] at hshape
        injection hshape with _ hl hr
        have hl0 : l = .nil := by
          cases l with
          | nil => rfl
          | node _ _ _ => simp [BinaryTree.map] at hl
        have hr0 : r = .nil := by
          cases r with
          | nil => rfl
          | node _ _ _ => simp [BinaryTree.map] at hr
        subst hl0; subst hr0
        rw [buildGoldenOps]
        have hst1 : ∀ h ∈ single a :: st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
          intro h hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨isHeap_single a, isWeightBiased_single a, isRankBiased_single a⟩
          · exact hst h hm'
        have hst2 :
            ∀ h ∈ (empty : BinaryTree ℕ) :: single a :: st,
              IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
          intro h hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨isHeap_nil, isWeightBiased_nil, isRankBiased_nil⟩
          · exact hst1 h hm'
        have hmeld_eq : meld s (single a) empty = single a := by
          rw [empty_eq_nil, meld_single_nil]
        have hbound :
            Real.logb Real.goldenRatio
                (((single a).numLeaves : ℝ) + ((empty : BinaryTree ℕ).numLeaves : ℝ)) - 3 / 2 ≤
              (meldCost (single a) empty : ℝ) := by
          have hm := rank_goldenTree_meld_lower 1
          have hL1 : hofstadterL 1 = 1 := by
            rw [hofstadterL_succ, hofstadterL_zero, hofstadterL_zero]
          have hR1 : hofstadterR 1 = 0 := by
            have := hofstadterL_add_hofstadterR 1; omega
          rw [hL1, hR1] at hm
          have hlv1 : (goldenTree 1).numLeaves = 2 := numLeaves_goldenTree 1
          have hlv0 : (goldenTree 0).numLeaves = 1 := numLeaves_goldenTree 0
          have hrk1 : rank (goldenTree 1) = 1 := by
            rw [goldenTree_succ, hofstadterR_zero, goldenTree_zero]; rfl
          rw [hlv1, hlv0, hrk1, goldenTree_zero, rank_nil] at hm
          simpa [numLeaves_empty, rank_empty, meldCost_eq_rank_add_rank] using hm
        refine TraceValid.cons hst rfl rfl ?_
        refine TraceValid.cons hst1 rfl rfl ?_
        refine TraceValid.cons hst2 (by simp only [execStep, hmeld_eq]; rfl) hbound
          (TraceValid.nil ?_)
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ht_inv
        · exact hst h hm'
    | n + 2 =>
      rw [buildGoldenOps]
      set p := unmeld t
      have hspec := unmeld_strictHeap_spec hsh
      rcases map_unmeld_goldenTree hshape with ⟨hp1_shape, hp2_shape⟩
      have hL_lt : hofstadterL (n + 2) < n + 2 := hofstadterL_lt (by omega)
      have hR_lt : hofstadterR (n + 2) < n + 2 := hofstadterR_lt (by omega)
      have htr1 := ih (hofstadterL (n + 2)) hL_lt p.1 st hspec.1 hp1_shape hst
      have hp1_inv : IsHeap p.1 ∧ IsWeightBiased p.1 ∧ IsRankBiased p.1 :=
        ⟨hspec.1.toIsHeap,
         (isWeightBiased_map_iff (fun _ => ()) p.1).mp
           (hp1_shape ▸ isWeightBiased_goldenTree _),
         (isRankBiased_map_iff (fun _ => ()) p.1).mp
           (hp1_shape ▸ isRankBiased_goldenTree _)⟩
      have hp2_inv : IsHeap p.2 ∧ IsWeightBiased p.2 ∧ IsRankBiased p.2 :=
        ⟨hspec.2.1.toIsHeap,
         (isWeightBiased_map_iff (fun _ => ()) p.2).mp
           (hp2_shape ▸ isWeightBiased_goldenTree _),
         (isRankBiased_map_iff (fun _ => ()) p.2).mp
           (hp2_shape ▸ isRankBiased_goldenTree _)⟩
      have hst1 : ∀ h ∈ p.1 :: st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hp1_inv
        · exact hst h hm'
      have hst2 : ∀ h ∈ p.2 :: p.1 :: st, IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hp2_inv
        · exact hst1 h hm'
      have htr2 := ih (hofstadterR (n + 2)) hR_lt p.2 (p.1 :: st) hspec.2.1 hp2_shape hst1
      have hmeld_eq : meld s p.1 p.2 = t :=
        (meld_unmeld_eq s hsh (fun _ => hwb) (fun _ => hrb)).1
      have hbound :
          Real.logb Real.goldenRatio ((p.1.numLeaves : ℝ) + (p.2.numLeaves : ℝ)) - 3 / 2 ≤
            (meldCost p.1 p.2 : ℝ) := by
        have hm := rank_goldenTree_meld_lower (n + 2)
        have hlv1 : p.1.numLeaves = (goldenTree (hofstadterL (n + 2))).numLeaves := by
          rw [← hp1_shape, numLeaves_map]
        have hlv2 : p.2.numLeaves = (goldenTree (hofstadterR (n + 2))).numLeaves := by
          rw [← hp2_shape, numLeaves_map]
        have hrk1 : rank p.1 = rank (goldenTree (hofstadterL (n + 2))) := by
          rw [← hp1_shape, rank_map]
        have hrk2 : rank p.2 = rank (goldenTree (hofstadterR (n + 2))) := by
          rw [← hp2_shape, rank_map]
        rw [meldCost_eq_rank_add_rank, hrk1, hrk2, hlv1, hlv2, Nat.cast_add]
        exact hm
      have htr3 : TraceValid (3 / 2) s [.meld] (p.2 :: p.1 :: st) (t :: st) := by
        refine TraceValid.cons hst2 (by simp [execStep, hmeld_eq]) hbound (TraceValid.nil ?_)
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ht_inv
        · exact hst h hm'
      exact (htr1.append htr2).append htr3

/-- Repeated `delmin` tears down a shifted golden heap `(goldenHeap n).map (· + d)` all the way to
`empty`, with every `delmin` costing at least `log_φ |x| - 3 / 2`. -/
theorem teardownGoldenOps_valid (s : Strategy) (n d : ℕ) :
    TraceValid (3 / 2) s (List.replicate n .delmin) [(goldenHeap n).map (· + d)] [empty] := by
  induction n generalizing d with
  | zero =>
    refine TraceValid.nil ?_
    intro h hm
    rcases List.mem_singleton.mp hm with rfl
    exact ⟨isHeap_nil, isWeightBiased_nil, isRankBiased_nil⟩
  | succ m ih =>
    set cur := (goldenHeap (m + 1)).map (· + d)
    have hcur_shape : cur.map (fun _ => ()) = goldenTree (m + 1) := by
      simp only [cur, ← BinaryTree.comp_map]
      exact map_goldenHeap_eq_goldenTree (m + 1)
    have hcur_inv : ∀ h ∈ [cur], IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
      intro h hm
      rcases List.mem_singleton.mp hm with rfl
      exact ⟨((isStrictHeap_goldenHeap (m + 1)).map
          (fun _ _ h => Nat.add_lt_add_right h d)).toIsHeap,
        (isWeightBiased_map_iff (· + d) _).mpr (isWeightBiased_goldenHeap (m + 1)),
        (isRankBiased_map_iff (· + d) _).mpr (isRankBiased_goldenHeap (m + 1))⟩
    set p := unmeld ((goldenHeap m).map (· + 1))
    have hcur_eq : cur = .node (0 + d) (p.1.map (· + d)) (p.2.map (· + d)) := by
      simp only [cur, goldenHeap, BinaryTree.map, p]
    have hstep : execStep s .delmin [cur] =
        some ([(goldenHeap m).map (· + (d + 1))], delminCost cur) := by
      have hdel : delmin s cur = (goldenHeap m).map (· + (d + 1)) :=
        delmin_goldenHeap_map_add s m d
      rw [hcur_eq] at hdel ⊢
      simp only [execStep, hdel]
    have hbound : Real.logb Real.goldenRatio (cur.numLeaves : ℝ) - 3 / 2 ≤
        (delminCost cur : ℝ) := by
      have hdl := rank_goldenTree_delmin_lower (n := m + 1) (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hdl
      have hcur_lv : cur.numLeaves = (goldenTree (m + 1)).numLeaves := by
        rw [← numLeaves_map (fun _ => ()) cur, hcur_shape]
      have hp_shape : ((goldenHeap m).map (· + 1)).map (fun _ => ()) = goldenTree m := by
        rw [← BinaryTree.comp_map]
        exact map_goldenHeap_eq_goldenTree m
      rcases map_unmeld_goldenTree hp_shape with ⟨hp1, hp2⟩
      have hrk1 : rank (p.1.map (· + d)) = rank (goldenTree (hofstadterL m)) := by
        rw [rank_map, ← hp1, rank_map]
      have hrk2 : rank (p.2.map (· + d)) = rank (goldenTree (hofstadterR m)) := by
        rw [rank_map, ← hp2, rank_map]
      rw [hcur_lv, hcur_eq, delminCost_node, hrk1, hrk2, Nat.cast_add]
      exact hdl
    rw [List.replicate_succ]
    exact TraceValid.cons hcur_inv hstep hbound (ih (d + 1))

/-- Explicit worst-case sequence of heap operations reaching weight `N` and returning to `[empty]`.
-/
def lowerBoundSeq (N : ℕ) : List (HeapOp ℕ) :=
  buildGoldenOps N (goldenHeap N) ++ [.isEmpty, .min] ++ List.replicate N .delmin

/-- **Theorem 2** (Section 6, `main.tex:612–616`): There exists a constant `c < 2` (namely
`c = 3 / 2`) such that for every `N : ℕ`, there is a sequence of priority-queue operations
reaching heaps of weight at least `N` and executing identically on weight-biased leftist heaps,
rank-biased leftist heaps, and skew heaps, where `empty`, `isempty`, `min`, and `single` cost `0`,
every `delmin x` costs at least `log_φ |x| - c`, and every `meld x y` costs at least
`log_φ(|x| + |y|) - c`. -/
theorem theorem_lowerBound_leftist_heaps :
    ∃ c : ℝ, c < 2 ∧ ∀ N : ℕ, ∃ ops : List (HeapOp ℕ),
      (∀ s : Strategy,
        TraceValid c s ops [] [empty] ∧
        ReachesWeight N s ops []) ∧
      (1 ≤ N →
        .empty ∈ ops ∧ .isEmpty ∈ ops ∧ .min ∈ ops ∧
        (∃ a, .single a ∈ ops) ∧ .meld ∈ ops ∧ .delmin ∈ ops) := by
  refine ⟨3 / 2, by norm_num, fun N => ⟨lowerBoundSeq N, ?_, ?_⟩⟩
  · intro s
    have hbuild : TraceValid (3 / 2) s (buildGoldenOps N (goldenHeap N)) [] [goldenHeap N] :=
      buildGoldenOps_valid s N (goldenHeap N) []
        (isStrictHeap_goldenHeap N) (map_goldenHeap_eq_goldenTree N) (by simp)
    have hinvN : ∀ h ∈ [goldenHeap N], IsHeap h ∧ IsWeightBiased h ∧ IsRankBiased h := by
      intro h hm
      rcases List.mem_singleton.mp hm with rfl
      exact ⟨(isStrictHeap_goldenHeap N).toIsHeap,
        isWeightBiased_goldenHeap N, isRankBiased_goldenHeap N⟩
    have hmid : TraceValid (3 / 2) s [.isEmpty, .min] [goldenHeap N] [goldenHeap N] :=
      TraceValid.cons hinvN rfl rfl (TraceValid.cons hinvN rfl rfl (TraceValid.nil hinvN))
    have htear : TraceValid (3 / 2) s (List.replicate N .delmin) [goldenHeap N] [empty] := by
      have h := teardownGoldenOps_valid s N 0
      have hid : (fun x : ℕ => x + 0) = id := by funext x; rfl
      rw [hid, BinaryTree.id_map] at h
      exact h
    refine ⟨(hbuild.append hmid).append htear, ?_⟩
    rw [lowerBoundSeq, List.append_assoc]
    refine ReachesWeight.append_left hbuild ?_
    exact ReachesWeight.here (List.mem_singleton.mpr rfl) (by simp)
  · intro hN
    have hbuild_mem : ∀ n : ℕ, 1 ≤ n → ∀ t : BinaryTree ℕ,
        t.map (fun _ => ()) = goldenTree n →
        .empty ∈ buildGoldenOps n t ∧ (∃ a, .single a ∈ buildGoldenOps n t) ∧
          .meld ∈ buildGoldenOps n t := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn t hshape
        match n with
        | 0 => omega
        | 1 =>
          cases t with
          | nil => rw [BinaryTree.map, goldenTree_succ] at hshape; cases hshape
          | node a l r =>
            rw [buildGoldenOps]
            exact ⟨by simp, ⟨a, by simp⟩, by simp⟩
        | m + 2 =>
          rw [buildGoldenOps]
          have hL_pos : 1 ≤ hofstadterL (m + 2) := one_le_hofstadterL (by omega)
          have hL_lt : hofstadterL (m + 2) < m + 2 := hofstadterL_lt (by omega)
          rcases map_unmeld_goldenTree hshape with ⟨hp1, _⟩
          rcases ih (hofstadterL (m + 2)) hL_lt hL_pos (unmeld t).1 hp1 with ⟨he, ⟨a, hs⟩, _⟩
          exact ⟨List.mem_append_left _ (List.mem_append_left _ he),
            ⟨a, List.mem_append_left _ (List.mem_append_left _ hs)⟩,
            by simp⟩
    rcases hbuild_mem N hN (goldenHeap N) (map_goldenHeap_eq_goldenTree N) with
      ⟨he, ⟨a, hs⟩, hm⟩
    refine ⟨?_, ?_, ?_, ⟨a, ?_⟩, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · exact List.mem_append_left _ (List.mem_append_left _ hs)
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)

/-! ## Non-degenerate concrete witnesses for main invariants and theorems -/

/-- Non-degenerate concrete witness showing `goldenHeap 5` simultaneously inhabits
`IsWeightBiasedHeap` and `IsRankBiasedHeap` with weight `5` and rank `2`. -/
theorem witness_goldenHeap_five :
    IsWeightBiasedHeap (goldenHeap 5) ∧ IsRankBiasedHeap (goldenHeap 5) ∧
      (goldenHeap 5).numNodes = 5 ∧ rank (goldenHeap 5) = 2 := by
  refine ⟨⟨(isStrictHeap_goldenHeap 5).toIsHeap, isWeightBiased_goldenHeap 5⟩,
    ⟨(isStrictHeap_goldenHeap 5).toIsHeap, isRankBiased_goldenHeap 5⟩,
    numNodes_goldenHeap 5, ?_⟩
  rw [← rank_map (fun _ => ()), map_goldenHeap_eq_goldenTree, rank_goldenTree_eq_iff]
  decide

end Papers.arxiv_2411_11051
