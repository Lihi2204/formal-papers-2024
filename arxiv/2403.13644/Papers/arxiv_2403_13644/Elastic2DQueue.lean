module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kåre von Geijer, Philippas Tsigas, "How to
   Relax Instantly: Elastic Relaxation of Concurrent Data Structures", arXiv:2403.13644,
   https://arxiv.org/abs/2403.13644. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2403_13644.Lateral
public import Papers.arxiv_2403_13644.RelaxationSpec

/-!
# Elastic 2D Queue with Lateral: Consistency, Per-Window Rank Error, and Static Specialization

This module formalizes the elastically relaxed 2D FIFO queue equipped with a `Lateral` side
structure (`main.tex`, Figure 1 / lines 189, 250, 253, 265, 268,
271–275, 289, 292) as a `Cslib.LTS`, together with its specialization to the static 2D queue
(`depth * (width - 1)` bound, `main.tex:289`) and `Cslib.Distributed.ConcurrentObjects`
linearizability.

## Main definitions

- `TaggedQueueItem`, `Elastic2DQueueState`, `Elastic2DQueueAction`, `Elastic2DQueueTr`,
  `elastic2DQueueLTS`: operational model of the elastic 2D queue over `maxWidth` FIFO sub-queues
  with a `Lateral` recording adjacent window ranges `[rowStart, rowEnd)` and width bounds.
- `Elastic2DQueueState.rowWidth`: active width (strictly greater than the index of any sub-queue
  holding an item at row `r`) used to state `Lateral.IsConsistent`.
- `Elastic2DQueueState.queueRankError`: exact FIFO rank error — the number of live items across
  all sub-queues enqueued strictly before a given timestamp (`main.tex:169`).
- `queueActionEvents`, `queueTraceHistory`: linearized client history extracted from an execution.

## Main results

- `elastic2DQueue_lateral_consistent` (`main.tex:275`): every reachable state maintains
  `s.lateral.IsConsistent s.rowWidth`.
- `elastic2DQueue_rankError_le` (`main.tex:265`): every valid `dequeue` of head item `e` in head
  window `hnd` has `e.row ∈ hnd.rowRange` (the unique `LateralNode` active when `e` was enqueued)
  and satisfies `s.queueRankError e.enqTime ≤ hnd.depth * (hnd.widthBound - 1)`.
- `elastic2DQueue_trace_legal_bounded` and `elastic2DQueue_trace_linearizable_bounded`
  (`main.tex:289`): when every window has `depth ≤ D` and `width ≤ W` (in particular for static
  `(D, W)` with no elastic changes), every execution trace produces a sequential history legal and
  `IsLinearizable` with respect to `kOutOfOrderQueueSpec` with bound `D * (W - 1)`.
- `elastic2DQueue_tailShifts_without_enqueue_le` (`main.tex:292`): when active widths are positive,
  at most `1` tail window shift can occur without an `enqueue` step.
- `exists_elastic2DQueue_reconfig_witness`: concrete non-degenerate elastic execution changing
  `(depth, width)` from `(2, 2)` to `(3, 3)` with consistent `Lateral` and nonzero rank error.
-/

public section

namespace Papers.arxiv_2403_13644

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Operational Model (`Cslib.LTS`) of the Elastic 2D Queue with `Lateral` -/

/-- A FIFO queue item storing payload `val`, unique enqueue linearization timestamp `enqTime`, and
the 0-indexed row `row` assigned to it inside its sub-queue. -/
@[ext]
structure TaggedQueueItem (α : Type u) where
  /-- Payload stored in the sub-queue. -/
  val : α
  /-- Strictly increasing timestamp assigned at enqueue time. -/
  enqTime : ℕ
  /-- Row index assigned to this item within its sub-queue. -/
  row : ℕ
  deriving DecidableEq

/-- Global linearized state of the elastic 2D queue (`main.tex:189, 253, 268, 275`) over
`maxWidth` FIFO sub-queues tracked by a `Lateral`. -/
@[ext]
structure Elastic2DQueueState (α : Type u) (maxWidth : ℕ) where
  /-- The `maxWidth` FIFO sub-queues (`head` = oldest item, `tail` = newest). -/
  subQueues : Fin maxWidth → List (TaggedQueueItem α)
  /-- Next row index available for enqueue on sub-queue `j`. -/
  enqCount : Fin maxWidth → ℕ
  /-- The `Lateral` tracking adjacent nonoverlapping row windows and their width bounds. -/
  lateral : Lateral
  /-- Index in `lateral.nodes` of the current head window `Win^{head}`. -/
  headIdx : ℕ
  /-- Monotone linearization counter assigning strictly increasing enqueue timestamps. -/
  clock : ℕ

namespace Elastic2DQueueState

variable {α : Type u} {maxWidth : ℕ}

/-- Active tail window `Win^{tail}` (the latest node in `s.lateral`, or a fallback node if empty).
-/
def tailNode (s : Elastic2DQueueState α maxWidth) : LateralNode :=
  s.lateral.nodes.getLast?.getD ⟨0, 1, 0, by omega⟩

/-- Active head window `Win^{head}` (the `s.headIdx`-th node in `s.lateral`, or fallback if
out of bounds). -/
def headNode (s : Elastic2DQueueState α maxWidth) : LateralNode :=
  s.lateral.nodes[s.headIdx]?.getD ⟨0, 1, 0, by omega⟩

/-- Initial empty elastic 2D queue state with initial window `[0, initDepth)` of width
`initWidth`. -/
def init (maxWidth initDepth initWidth : ℕ) (hd : 0 < initDepth) :
    Elastic2DQueueState α maxWidth where
  subQueues := fun _ ↦ []
  enqCount := fun _ ↦ 0
  lateral := Lateral.singleton 0 initDepth initWidth hd
  headIdx := 0
  clock := 0

/-- Active row width at row `r`: the maximum of `j.val + 1` over all sub-queues `j` currently
holding an item at row `r` (`0` if no live item occupies row `r`). -/
def rowWidth (s : Elastic2DQueueState α maxWidth) (r : ℕ) : ℕ :=
  ((List.finRange maxWidth).map fun j ↦
    if (s.subQueues j).any (fun e ↦ decide (e.row = r)) then j.val + 1 else 0).foldr max 0

/-- Number of live items on sub-queue `j` enqueued strictly before timestamp `t`. -/
def subQueueRankCount (s : Elastic2DQueueState α maxWidth) (j : Fin maxWidth) (t : ℕ) : ℕ :=
  ((s.subQueues j).filter (fun e ↦ decide (e.enqTime < t))).length

/-- Total FIFO rank error of dequeuing an item enqueued at timestamp `t` in state `s`: the number
of live items across all sub-queues enqueued strictly before `t` (`main.tex:169`). -/
def queueRankError (s : Elastic2DQueueState α maxWidth) (t : ℕ) : ℕ :=
  ((List.finRange maxWidth).map (fun j ↦ s.subQueueRankCount j t)).sum

theorem queueRankError_eq (s : Elastic2DQueueState α maxWidth) (t : ℕ) :
    s.queueRankError t =
      ((List.finRange maxWidth).map
        (fun j ↦ ((s.subQueues j).filter (fun e ↦ decide (e.enqTime < t))).length)).sum := by
  rfl

end Elastic2DQueueState

/-- Transition actions of the elastic 2D queue with `Lateral` (`main.tex:253, 268, 275, 289`). -/
inductive Elastic2DQueueAction (α : Type u) (maxWidth : ℕ) where
  /-- Enqueue `v` onto active sub-queue `j` inside `Win^{tail}`. -/
  | enqueue (j : Fin maxWidth) (v : α)
  /-- Dequeue `v` from active sub-queue `j` inside `Win^{head}`. -/
  | dequeue (j : Fin maxWidth) (v : α)
  /-- Linearizable empty dequeue when all sub-queues are empty (`main.tex:289`). -/
  | dequeueEmpty
  /-- Shift `Win^{tail}` upward, appending a new window of `(depth', width')` to the `Lateral`
  (`main.tex:253, 268, 275`). -/
  | shiftTail (depth' width' : ℕ) (hd : 0 < depth')
  /-- Shift `Win^{head}` forward to the next adjacent node in the `Lateral`. -/
  | shiftHead
  deriving DecidableEq

/-- Transition relation of the elastic 2D queue (`main.tex:189, 253, 268, 275, 289`). -/
inductive Elastic2DQueueTr {α : Type u} {maxWidth : ℕ} :
    Elastic2DQueueState α maxWidth → Elastic2DQueueAction α maxWidth →
      Elastic2DQueueState α maxWidth → Prop where
  /-- Enqueue `v` onto sub-queue `j` when `j < Win^{tail}.width` and `enqCount j < Win^{tail}.end`.
  -/
  | enqueue (s : Elastic2DQueueState α maxWidth) (j : Fin maxWidth) (v : α)
      (hw : j.val < s.tailNode.widthBound)
      (hr : s.enqCount j < s.tailNode.rowEnd) :
      Elastic2DQueueTr s (.enqueue j v)
        { s with
          subQueues := Function.update s.subQueues j
            (s.subQueues j ++ [⟨v, s.clock, s.enqCount j⟩])
          enqCount := Function.update s.enqCount j (s.enqCount j + 1)
          clock := s.clock + 1 }
  /-- Dequeue the head item `e` (`e.val = v`) of sub-queue `j` when `j < Win^{head}.width` and
  `e.row < Win^{head}.end`. -/
  | dequeue (s : Elastic2DQueueState α maxWidth) (j : Fin maxWidth) (e : TaggedQueueItem α)
      (rest : List (TaggedQueueItem α))
      (hw : j.val < s.headNode.widthBound)
      (htop : s.subQueues j = e :: rest)
      (hr : e.row < s.headNode.rowEnd) :
      Elastic2DQueueTr s (.dequeue j e.val)
        { s with subQueues := Function.update s.subQueues j rest }
  /-- Linearizable empty dequeue when every sub-queue is empty (`main.tex:289`). -/
  | dequeueEmpty (s : Elastic2DQueueState α maxWidth) (hempty : ∀ j, s.subQueues j = []) :
      Elastic2DQueueTr s .dequeueEmpty s
  /-- Shift `Win^{tail}` once every active sub-queue in the current tail window has reached
  `tailNode.rowEnd`; appends a new adjacent `LateralNode` and advances inactive sub-queues' row
  counters to `tailNode.rowEnd` so no later enqueue violates past width bounds (`main.tex:275`). -/
  | shiftTail (s : Elastic2DQueueState α maxWidth) (depth' width' : ℕ) (hd : 0 < depth')
      (hw_le : width' ≤ maxWidth)
      (hfull : ∀ j : Fin maxWidth, j.val < s.tailNode.widthBound →
        s.enqCount j = s.tailNode.rowEnd) :
      Elastic2DQueueTr s (.shiftTail depth' width' hd)
        { s with
          enqCount := fun _ ↦ s.tailNode.rowEnd
          lateral := s.lateral.appendWindow depth' width' hd }
  /-- Shift `Win^{head}` to the next `Lateral` node once every active sub-queue in the current
  head window has no remaining items in `headNode`. -/
  | shiftHead (s : Elastic2DQueueState α maxWidth)
      (hnext : s.headIdx + 1 < s.lateral.nodes.length)
      (hempty : ∀ j : Fin maxWidth, j.val < s.headNode.widthBound →
        ∀ e ∈ s.subQueues j, s.headNode.rowEnd ≤ e.row) :
      Elastic2DQueueTr s .shiftHead
        { s with headIdx := s.headIdx + 1 }

/-- The elastic 2D queue with `Lateral` as a canonical `Cslib.LTS`. -/
def elastic2DQueueLTS (α : Type u) (maxWidth : ℕ) :
    LTS (Elastic2DQueueState α maxWidth) (Elastic2DQueueAction α maxWidth) where
  Tr := Elastic2DQueueTr

@[simp]
theorem elastic2DQueueLTS_tr_iff {α : Type u} {maxWidth : ℕ}
    {s s' : Elastic2DQueueState α maxWidth} {a : Elastic2DQueueAction α maxWidth} :
    (elastic2DQueueLTS α maxWidth).Tr s a s' ↔ Elastic2DQueueTr s a s' := by
  rfl

/-- Reachability of state `s` from the initial empty elastic 2D queue state. -/
def Elastic2DQueueReachable {α : Type u} (maxWidth initDepth initWidth : ℕ) (hd : 0 < initDepth)
    (s : Elastic2DQueueState α maxWidth) : Prop :=
  (elastic2DQueueLTS α maxWidth).CanReach
    (Elastic2DQueueState.init maxWidth initDepth initWidth hd) s

/-! ### Core Invariants, Lateral Consistency (`main.tex:275`), and Per-Window Rank Error -/

/-- Full inductive invariant of `elastic2DQueueLTS`. -/
structure Elastic2DQueueInv {α : Type u} {maxWidth : ℕ}
    (s : Elastic2DQueueState α maxWidth) : Prop where
  /-- The `Lateral` is always nonempty (`tailNode` and `headNode` are valid nodes). -/
  lateral_nonempty : 0 < s.lateral.nodes.length
  /-- The head window never overtakes the tail window. -/
  headIdx_lt : s.headIdx < s.lateral.nodes.length
  /-- The first `Lateral` node starts at row `0`. -/
  first_rowStart : s.lateral.nodes[0].rowStart = 0
  /-- Every `Lateral` node has width bound `≤ maxWidth`. -/
  widthBound_le : ∀ nd ∈ s.lateral.nodes, nd.widthBound ≤ maxWidth
  /-- Every sub-queue's next enqueue row lies inside `[tailNode.rowStart, tailNode.rowEnd]`. -/
  enqCount_bounds : ∀ j, s.tailNode.rowStart ≤ s.enqCount j ∧ s.enqCount j ≤ s.tailNode.rowEnd
  /-- Every live item on sub-queue `j` has row in `[headNode.rowStart, enqCount j)`. -/
  item_row_bounds : ∀ j, ∀ e ∈ s.subQueues j,
    s.headNode.rowStart ≤ e.row ∧ e.row < s.enqCount j
  /-- Per-item `Lateral` consistency (`main.tex:275`): if a live item on sub-queue `j` lies in a
  `Lateral` node's row range, then `j < nd.widthBound`. -/
  item_lateral_consistent : ∀ j, ∀ e ∈ s.subQueues j, ∀ nd ∈ s.lateral.nodes,
    e.row ∈ nd.rowRange → j.val < nd.widthBound
  /-- Enqueue-order window coupling: if `y` was enqueued before `x` and `x.row ∈ nd.rowRange`,
  then `y.row < nd.rowEnd`. -/
  enqOrder_row_lt : ∀ jx jy, ∀ x ∈ s.subQueues jx, ∀ y ∈ s.subQueues jy,
    y.enqTime < x.enqTime → ∀ nd ∈ s.lateral.nodes, x.row ∈ nd.rowRange → y.row < nd.rowEnd
  /-- Each sub-queue is strictly increasing in both `enqTime` and `row` (FIFO order). -/
  sorted : ∀ j, (s.subQueues j).Pairwise (fun a b ↦ a.enqTime < b.enqTime ∧ a.row < b.row)
  /-- All live item timestamps precede `s.clock`. -/
  clock_lt : ∀ j, ∀ e ∈ s.subQueues j, e.enqTime < s.clock
  /-- Distinct sub-queues hold items with pairwise distinct enqueue timestamps. -/
  disjoint_times : ∀ j₁ j₂, j₁ ≠ j₂ →
    ∀ e₁ ∈ s.subQueues j₁, ∀ e₂ ∈ s.subQueues j₂, e₁.enqTime ≠ e₂.enqTime

private theorem tailNode_eq_last {α : Type u} {maxWidth : ℕ}
    {s : Elastic2DQueueState α maxWidth} (hne : 0 < s.lateral.nodes.length) :
    s.tailNode = s.lateral.nodes[s.lateral.nodes.length - 1] := by
  dsimp only [Elastic2DQueueState.tailNode]
  have hlt : s.lateral.nodes.length - 1 < s.lateral.nodes.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  rfl

private theorem headNode_eq_getElem {α : Type u} {maxWidth : ℕ}
    {s : Elastic2DQueueState α maxWidth} (hlt : s.headIdx < s.lateral.nodes.length) :
    s.headNode = s.lateral.nodes[s.headIdx] := by
  dsimp only [Elastic2DQueueState.headNode]
  rw [List.getElem?_eq_getElem hlt]
  rfl

private theorem headNode_rowStart_le_tailNode_rowStart {α : Type u} {maxWidth : ℕ}
    {s : Elastic2DQueueState α maxWidth} (hinv : Elastic2DQueueInv s) :
    s.headNode.rowStart ≤ s.tailNode.rowStart := by
  have h1 := hinv.headIdx_lt
  have h2 := hinv.lateral_nonempty
  rw [headNode_eq_getElem h1, tailNode_eq_last h2]
  by_cases heq : s.headIdx = s.lateral.nodes.length - 1
  · simp [heq]
  · exact Nat.le_of_lt (s.lateral.rowStart_lt_rowStart_of_lt (by omega) (by omega))

private theorem foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    simp only [List.foldr_cons, Nat.max_le]
    exact ⟨h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

private theorem unique_node_of_mem_rowRange {L : Lateral} {nd₁ nd₂ : LateralNode}
    (h₁ : nd₁ ∈ L.nodes) (h₂ : nd₂ ∈ L.nodes) {r : ℕ}
    (hr₁ : r ∈ nd₁.rowRange) (hr₂ : r ∈ nd₂.rowRange) : nd₁ = nd₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  by_cases hij : i = j
  · subst hij; rfl
  · exfalso
    exact Set.disjoint_left.mp (L.pairwise_disjoint hi hj hij) hr₁ hr₂

/-- Initial state satisfies `Elastic2DQueueInv` whenever `initWidth ≤ maxWidth`. -/
theorem elastic2DQueueInv_init {α : Type u} (maxWidth initDepth initWidth : ℕ)
    (hd : 0 < initDepth) (hw : initWidth ≤ maxWidth) :
    Elastic2DQueueInv (Elastic2DQueueState.init (α := α) maxWidth initDepth initWidth hd) where
  lateral_nonempty := by simp [Elastic2DQueueState.init]
  headIdx_lt := by simp [Elastic2DQueueState.init]
  first_rowStart := by simp [Elastic2DQueueState.init]
  widthBound_le := by
    intro nd hnd
    simp only [Elastic2DQueueState.init, Lateral.nodes_singleton, List.mem_singleton] at hnd
    subst hnd
    exact hw
  enqCount_bounds := by
    intro j
    dsimp only [Elastic2DQueueState.init, Elastic2DQueueState.tailNode]
    simp only [Lateral.nodes_singleton, List.getLast?_singleton, Option.getD_some]
    omega
  item_row_bounds := fun _ _ h ↦ by cases h
  item_lateral_consistent := fun _ _ h ↦ by cases h
  enqOrder_row_lt := fun _ _ _ h ↦ by cases h
  sorted := fun _ ↦ List.Pairwise.nil
  clock_lt := fun _ _ h ↦ by cases h
  disjoint_times := fun _ _ _ _ h ↦ by cases h

/-- Every transition of `elastic2DQueueLTS` preserves `Elastic2DQueueInv`. -/
theorem elastic2DQueueInv_step {α : Type u} {maxWidth : ℕ}
    {s s' : Elastic2DQueueState α maxWidth} {a : Elastic2DQueueAction α maxWidth}
    (htr : (elastic2DQueueLTS α maxWidth).Tr s a s') (hinv : Elastic2DQueueInv s) :
    Elastic2DQueueInv s' := by
  rw [elastic2DQueueLTS_tr_iff] at htr
  cases htr with
  | enqueue j v hw hr =>
    let eNew : TaggedQueueItem α := ⟨v, s.clock, s.enqCount j⟩
    have hlen_pos := hinv.lateral_nonempty
    have htnd_mem : s.tailNode ∈ s.lateral.nodes := by
      rw [tailNode_eq_last hlen_pos]
      exact List.getElem_mem (by omega)
    have hNew_in_tail : eNew.row ∈ s.tailNode.rowRange :=
      LateralNode.mem_rowRange_iff.mpr ⟨(hinv.enqCount_bounds j).1, hr⟩
    have hhs_le_ts := headNode_rowStart_le_tailNode_rowStart hinv
    refine ⟨hinv.lateral_nonempty, hinv.headIdx_lt, hinv.first_rowStart, hinv.widthBound_le,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [Elastic2DQueueState.tailNode]
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        have hb := hinv.enqCount_bounds i
        dsimp only [Elastic2DQueueState.tailNode] at hb hr
        omega
      · simp only [Function.update_of_ne hij]
        exact hinv.enqCount_bounds i
    · intro i e he
      dsimp only [Elastic2DQueueState.headNode] at hhs_le_ts ⊢
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at he
        simp only [Function.update_self]
        rcases he with he' | rfl
        · have hb := hinv.item_row_bounds i e he'
          dsimp only [Elastic2DQueueState.headNode] at hb
          omega
        · have hb := hinv.enqCount_bounds i
          dsimp only [Elastic2DQueueState.tailNode] at hhs_le_ts hb
          dsimp only [eNew]
          omega
      · simp only [Function.update_of_ne hij] at he ⊢
        exact hinv.item_row_bounds i e he
    · intro i e he nd hnd hmem
      dsimp only at he hnd
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at he
        rcases he with he' | rfl
        · exact hinv.item_lateral_consistent i e he' nd hnd hmem
        · have heq := unique_node_of_mem_rowRange hnd htnd_mem hmem hNew_in_tail
          subst heq
          exact hw
      · simp only [Function.update_of_ne hij] at he
        exact hinv.item_lateral_consistent i e he nd hnd hmem
    · intro jx jy x hx y hy hlt nd hnd hxmem
      dsimp only at hx hy hnd
      have hy_old : y ∈ s.subQueues jy := by
        by_cases hjy : jy = j
        · subst hjy
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy' | rfl
          · exact hy'
          · exfalso
            have hx_le : x.enqTime ≤ s.clock := by
              by_cases hjx : jx = jy
              · subst hjx
                simp only [Function.update_self, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx' | rfl
                · exact Nat.le_of_lt (hinv.clock_lt jx x hx')
                · exact le_rfl
              · simp only [Function.update_of_ne hjx] at hx
                exact Nat.le_of_lt (hinv.clock_lt jx x hx)
            dsimp only [eNew] at hlt
            omega
        · simpa [Function.update_of_ne hjy] using hy
      by_cases hjx : jx = j
      · subst hjx
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hinv.enqOrder_row_lt jx jy x hx' y hy_old hlt nd hnd hxmem
        · have heq := unique_node_of_mem_rowRange hnd htnd_mem hxmem hNew_in_tail
          subst heq
          have hyb := (hinv.item_row_bounds jy y hy_old).2
          have hec := (hinv.enqCount_bounds jy).2
          omega
      · simp only [Function.update_of_ne hjx] at hx
        exact hinv.enqOrder_row_lt jx jy x hx y hy_old hlt nd hnd hxmem
    · intro i
      dsimp only
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.pairwise_append, List.pairwise_singleton,
          List.mem_singleton, forall_eq, true_and]
        refine ⟨hinv.sorted i, fun a ha ↦ ?_⟩
        exact ⟨hinv.clock_lt i a ha, (hinv.item_row_bounds i a ha).2⟩
      · simp only [Function.update_of_ne hij]
        exact hinv.sorted i
    · intro i e he
      dsimp only at he ⊢
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at he
        rcases he with he' | rfl
        · exact Nat.lt_succ_of_lt (hinv.clock_lt i e he')
        · dsimp only [eNew]; omega
      · simp only [Function.update_of_ne hij] at he
        exact Nat.lt_succ_of_lt (hinv.clock_lt i e he)
    · intro j₁ j₂ hne e₁ he₁ e₂ he₂
      dsimp only at he₁ he₂
      by_cases h1 : j₁ = j
      · subst h1
        have h2 : j₂ ≠ j₁ := hne.symm
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at he₁
        simp only [Function.update_of_ne h2] at he₂
        rcases he₁ with he₁' | rfl
        · exact hinv.disjoint_times j₁ j₂ hne e₁ he₁' e₂ he₂
        · have hlt := hinv.clock_lt j₂ e₂ he₂
          dsimp only [eNew]; omega
      · by_cases h2 : j₂ = j
        · subst h2
          simp only [Function.update_of_ne h1] at he₁
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at he₂
          rcases he₂ with he₂' | rfl
          · exact hinv.disjoint_times j₁ j₂ hne e₁ he₁ e₂ he₂'
          · have hlt := hinv.clock_lt j₁ e₁ he₁
            dsimp only [eNew]; omega
        · simp only [Function.update_of_ne h1] at he₁
          simp only [Function.update_of_ne h2] at he₂
          exact hinv.disjoint_times j₁ j₂ hne e₁ he₁ e₂ he₂
  | dequeue j e rest _ htop _ =>
    have hmem : ∀ i x, x ∈ Function.update s.subQueues j rest i → x ∈ s.subQueues i := by
      intro i x hx
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self] at hx
        exact htop ▸ List.mem_cons_of_mem e hx
      · simpa [Function.update_of_ne hij] using hx
    refine ⟨hinv.lateral_nonempty, hinv.headIdx_lt, hinv.first_rowStart, hinv.widthBound_le,
      hinv.enqCount_bounds,
      fun i x hx ↦ hinv.item_row_bounds i x (hmem i x hx),
      fun i x hx nd hnd hmr ↦ hinv.item_lateral_consistent i x (hmem i x hx) nd hnd hmr,
      fun jx jy x hx y hy hlt nd hnd hmr ↦
        hinv.enqOrder_row_lt jx jy x (hmem jx x hx) y (hmem jy y hy) hlt nd hnd hmr,
      ?_,
      fun i x hx ↦ hinv.clock_lt i x (hmem i x hx),
      fun j₁ j₂ hne e₁ he₁ e₂ he₂ ↦
        hinv.disjoint_times j₁ j₂ hne e₁ (hmem j₁ e₁ he₁) e₂ (hmem j₂ e₂ he₂)⟩
    intro i
    dsimp only
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      have hs := hinv.sorted i
      rw [htop, List.pairwise_cons] at hs
      exact hs.2
    · simp only [Function.update_of_ne hij]
      exact hinv.sorted i
  | dequeueEmpty _ =>
    exact hinv
  | shiftTail depth' width' hd hw_le _ =>
    have hlen_pos := hinv.lateral_nonempty
    have hnextStart : s.lateral.nextRowStart = s.tailNode.rowEnd := by
      rw [s.lateral.nextRowStart_eq_getLast hlen_pos, tailNode_eq_last hlen_pos]
    have hnewTail :
        ({ s with
          enqCount := fun _ ↦ s.tailNode.rowEnd
          lateral := s.lateral.appendWindow depth' width' hd } :
          Elastic2DQueueState α maxWidth).tailNode =
          ⟨s.tailNode.rowEnd, s.tailNode.rowEnd + depth', width', by omega⟩ := by
      dsimp only [Elastic2DQueueState.tailNode]
      rw [Lateral.nodes_appendWindow, List.getLast?_concat]
      ext <;> simp [hnextStart, Elastic2DQueueState.tailNode]
    have hnewHead :
        ({ s with
          enqCount := fun _ ↦ s.tailNode.rowEnd
          lateral := s.lateral.appendWindow depth' width' hd } :
          Elastic2DQueueState α maxWidth).headNode = s.headNode := by
      dsimp only [Elastic2DQueueState.headNode]
      rw [Lateral.nodes_appendWindow, List.getElem?_append_left hinv.headIdx_lt]
    have hhead_lt' : s.headIdx < (s.lateral.appendWindow depth' width' hd).nodes.length := by
      simp only [Lateral.nodes_appendWindow, List.length_append, List.length_singleton]
      have := hinv.headIdx_lt
      omega
    refine ⟨by simp [Lateral.nodes_appendWindow], hhead_lt',
      ?_, ?_, ?_, ?_, ?_, ?_, hinv.sorted, hinv.clock_lt, hinv.disjoint_times⟩
    · simp only [Lateral.nodes_appendWindow, List.getElem_append_left hinv.lateral_nonempty]
      exact hinv.first_rowStart
    · intro nd hnd
      simp only [Lateral.nodes_appendWindow, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with hmem | rfl
      · exact hinv.widthBound_le nd hmem
      · exact hw_le
    · intro j
      rw [hnewTail]
      dsimp only
      omega
    · intro j e he
      rw [hnewHead]
      have hb := hinv.item_row_bounds j e he
      have hec := (hinv.enqCount_bounds j).2
      dsimp only
      omega
    · intro j e he nd hnd hmem
      simp only [Lateral.nodes_appendWindow, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with hold | rfl
      · exact hinv.item_lateral_consistent j e he nd hold hmem
      · exfalso
        have h1 := (hinv.item_row_bounds j e he).2
        have h2 := (hinv.enqCount_bounds j).2
        rw [LateralNode.mem_rowRange_iff] at hmem
        dsimp only at hmem
        omega
    · intro jx jy x hx y hy hlt nd hnd hxmem
      simp only [Lateral.nodes_appendWindow, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with hold | rfl
      · exact hinv.enqOrder_row_lt jx jy x hx y hy hlt nd hold hxmem
      · exfalso
        have h1 := (hinv.item_row_bounds jx x hx).2
        have h2 := (hinv.enqCount_bounds jx).2
        rw [LateralNode.mem_rowRange_iff] at hxmem
        dsimp only at hxmem
        omega
  | shiftHead hnext hempty =>
    have hhead_mem : s.headNode ∈ s.lateral.nodes := by
      rw [headNode_eq_getElem hinv.headIdx_lt]
      exact List.getElem_mem hinv.headIdx_lt
    have hchain := (List.isChain_iff_getElem.mp s.lateral.adjacent) s.headIdx hnext
    have hnextStart :
        ({ s with headIdx := s.headIdx + 1 } : Elastic2DQueueState α maxWidth).headNode.rowStart =
          s.headNode.rowEnd := by
      rw [headNode_eq_getElem (s := { s with headIdx := s.headIdx + 1 }) hnext,
        headNode_eq_getElem hinv.headIdx_lt]
      exact hchain.symm
    refine ⟨hinv.lateral_nonempty, hnext, hinv.first_rowStart, hinv.widthBound_le,
      hinv.enqCount_bounds, ?_, hinv.item_lateral_consistent, hinv.enqOrder_row_lt,
      hinv.sorted, hinv.clock_lt, hinv.disjoint_times⟩
    intro j e he
    refine ⟨?_, (hinv.item_row_bounds j e he).2⟩
    rw [hnextStart]
    by_cases hj : j.val < s.headNode.widthBound
    · exact hempty j hj e he
    · by_contra hlt
      have hge := (hinv.item_row_bounds j e he).1
      have hmem : e.row ∈ s.headNode.rowRange :=
        LateralNode.mem_rowRange_iff.mpr ⟨hge, by omega⟩
      exact hj (hinv.item_lateral_consistent j e he s.headNode hhead_mem hmem)

/-- Every reachable state of `elastic2DQueueLTS` satisfies `Elastic2DQueueInv`. -/
theorem elastic2DQueueInv_of_reachable {α : Type u} {maxWidth initDepth initWidth : ℕ}
    {hd : 0 < initDepth} (hw : initWidth ≤ maxWidth)
    {s : Elastic2DQueueState α maxWidth}
    (hs : Elastic2DQueueReachable maxWidth initDepth initWidth hd s) :
    Elastic2DQueueInv s := by
  obtain ⟨μs, hmtr⟩ := hs
  exact LTS.mtrInv_of_trInv (fun _ _ _ htr hinv ↦ elastic2DQueueInv_step htr hinv) _ μs s hmtr
    (elastic2DQueueInv_init maxWidth initDepth initWidth hd hw)

/-- **Lateral consistency theorem (`main.tex:275`)**: in every reachable state of the elastic 2D
queue, `s.lateral` is consistent with the main structure's row-width function `s.rowWidth`. -/
theorem elastic2DQueue_lateral_consistent {α : Type u} {maxWidth initDepth initWidth : ℕ}
    {hd : 0 < initDepth} (hw : initWidth ≤ maxWidth)
    {s : Elastic2DQueueState α maxWidth}
    (hs : Elastic2DQueueReachable maxWidth initDepth initWidth hd s) :
    s.lateral.IsConsistent s.rowWidth := by
  have hinv := elastic2DQueueInv_of_reachable hw hs
  rw [Lateral.isConsistent_iff]
  intro nd hnd r hr
  dsimp only [Elastic2DQueueState.rowWidth]
  apply foldr_max_le
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  split_ifs with hany
  · rw [List.any_eq_true] at hany
    obtain ⟨e, he, hrow⟩ := hany
    simp only [decide_eq_true_eq] at hrow
    have hj := hinv.item_lateral_consistent j e he nd hnd (hrow ▸ hr)
    omega
  · exact Nat.zero_le _

/-! ### Per-Window Elastic Rank Error Bound (`main.tex:265`) -/

private theorem queueFilter_eq_nil {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: rest, h => by
    have ha : p a = false := h a List.mem_cons_self
    have hrest := queueFilter_eq_nil p rest fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp [ha, hrest]

private theorem length_le_sub_of_pairwise_lt_row {α : Type u} (lo hi : ℕ) :
    ∀ (l : List (TaggedQueueItem α)),
      l.Pairwise (fun a b ↦ a.row < b.row) →
      (∀ e ∈ l, lo ≤ e.row ∧ e.row < hi) →
      l.length ≤ hi - lo
  | [], _, _ => Nat.zero_le _
  | a :: rest, hpw, hb => by
    rw [List.pairwise_cons] at hpw
    have ha := hb a List.mem_cons_self
    have hrest := length_le_sub_of_pairwise_lt_row (a.row + 1) hi rest hpw.2 fun e he ↦
      ⟨Nat.succ_le_of_lt (hpw.1 e he), (hb e (List.mem_cons_of_mem a he)).2⟩
    simp only [List.length_cons]
    omega

private theorem sum_finRange_active_le {maxWidth : ℕ} (w D : ℕ) (jx : Fin maxWidth)
    (hjx : jx.val < w) (f : Fin maxWidth → ℕ)
    (hzero : f jx = 0)
    (hinact : ∀ j : Fin maxWidth, ¬ j.val < w → f j = 0)
    (hact : ∀ j : Fin maxWidth, j.val < w → j ≠ jx → f j ≤ D) :
    ((List.finRange maxWidth).map f).sum ≤ D * (w - 1) := by
  have haux : ∀ (l : List (Fin maxWidth)),
      (l.map f).sum ≤ D * ((l.filter fun j ↦ decide (j.val < w ∧ j ≠ jx)).length) := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hcond : a.val < w ∧ a ≠ jx
      · have htrue : decide (a.val < w ∧ a ≠ jx) = true := decide_eq_true hcond
        rw [htrue]
        simp only [↓reduceIte, List.length_cons]
        have ha : f a ≤ D := hact a hcond.1 hcond.2
        have hmul : D * ((rest.filter fun j ↦ decide (j.val < w ∧ j ≠ jx)).length + 1) =
            D * (rest.filter fun j ↦ decide (j.val < w ∧ j ≠ jx)).length + D := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      · have hfalse : decide (a.val < w ∧ a ≠ jx) = false := decide_eq_false hcond
        rw [hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ha : f a = 0 := by
          by_cases haw : a.val < w
          · have heq : a = jx := by
              by_contra hne; exact hcond ⟨haw, hne⟩
            subst heq; exact hzero
          · exact hinact a haw
        omega
  have h1 := haux (List.finRange maxWidth)
  have hcard :
      ((List.finRange maxWidth).filter fun j ↦ decide (j.val < w ∧ j ≠ jx)).length ≤ w - 1 := by
    have hlt_len :
        ((List.finRange maxWidth).filter fun j ↦ decide (j.val < w)).length ≤ w := by
      let mapped := ((List.finRange maxWidth).filter fun j ↦ decide (j.val < w)).map Fin.val
      have hnd : mapped.Nodup :=
        ((List.nodup_finRange maxWidth).filter _).map Fin.val_injective
      have hsub : mapped ⊆ List.range w := by
        intro n hn
        rw [List.mem_map] at hn
        obtain ⟨j, hj, rfl⟩ := hn
        rw [List.mem_filter] at hj
        exact List.mem_range.mpr (decide_eq_true_eq.mp hj.2)
      have hle := List.Nodup.length_le_of_subset hnd hsub
      simpa [mapped] using hle
    -- `jx` is in the `< w` filter but not in the `j.val < w ∧ j ≠ jx` filter
    have hsub2 :
        jx :: ((List.finRange maxWidth).filter fun j ↦ decide (j.val < w ∧ j ≠ jx)) ⊆
          (List.finRange maxWidth).filter fun j ↦ decide (j.val < w) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · rw [List.mem_filter]
        exact ⟨List.mem_finRange _, decide_eq_true hjx⟩
      · rw [List.mem_filter] at hk' ⊢
        exact ⟨hk'.1, decide_eq_true (decide_eq_true_eq.mp hk'.2).1⟩
    have hnd2 :
        (jx :: ((List.finRange maxWidth).filter fun j ↦ decide (j.val < w ∧ j ≠ jx))).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, (List.nodup_finRange maxWidth).filter _⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact (decide_eq_true_eq.mp hmem.2).2 rfl
    have hle2 := List.Nodup.length_le_of_subset hnd2 hsub2
    simp only [List.length_cons] at hle2
    omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left D hcard)

/-- Core per-window FIFO rank error bound from `Elastic2DQueueInv` (`main.tex:265`). -/
theorem queueRankError_le_of_inv {α : Type u} {maxWidth : ℕ}
    {s : Elastic2DQueueState α maxWidth} (hinv : Elastic2DQueueInv s)
    {j : Fin maxWidth} {e : TaggedQueueItem α} {rest : List (TaggedQueueItem α)}
    (hw : j.val < s.headNode.widthBound) (htop : s.subQueues j = e :: rest)
    (hr : e.row < s.headNode.rowEnd) :
    e.row ∈ s.headNode.rowRange ∧
      s.queueRankError e.enqTime ≤ s.headNode.depth * (s.headNode.widthBound - 1) := by
  have hhead_mem : s.headNode ∈ s.lateral.nodes := by
    rw [headNode_eq_getElem hinv.headIdx_lt]
    exact List.getElem_mem hinv.headIdx_lt
  have he_mem : e ∈ s.subQueues j := htop ▸ List.mem_cons_self
  have he_in_head : e.row ∈ s.headNode.rowRange :=
    LateralNode.mem_rowRange_iff.mpr ⟨(hinv.item_row_bounds j e he_mem).1, hr⟩
  refine ⟨he_in_head, ?_⟩
  have hzero : s.subQueueRankCount j e.enqTime = 0 := by
    dsimp only [Elastic2DQueueState.subQueueRankCount]
    have hsort := hinv.sorted j
    rw [htop, List.pairwise_cons] at hsort
    have hnil :
        (e :: rest).filter (fun y ↦ decide (y.enqTime < e.enqTime)) = [] := by
      apply queueFilter_eq_nil
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · have hlt := (hsort.1 y hy').1
        simp only [decide_eq_false_iff_not]; omega
    rw [htop, hnil]; rfl
  have hinact : ∀ k : Fin maxWidth, ¬ k.val < s.headNode.widthBound →
      s.subQueueRankCount k e.enqTime = 0 := by
    intro k hk
    dsimp only [Elastic2DQueueState.subQueueRankCount]
    have hnil :
        (s.subQueues k).filter (fun y ↦ decide (y.enqTime < e.enqTime)) = [] := by
      apply queueFilter_eq_nil
      intro y hy
      simp only [decide_eq_false_iff_not]
      intro hlt
      have hy_lo := (hinv.item_row_bounds k y hy).1
      have hy_hi := hinv.enqOrder_row_lt j k e he_mem y hy hlt s.headNode hhead_mem he_in_head
      exact hk (hinv.item_lateral_consistent k y hy s.headNode hhead_mem
        (LateralNode.mem_rowRange_iff.mpr ⟨hy_lo, hy_hi⟩))
    rw [hnil]; rfl
  have hact : ∀ k : Fin maxWidth, k.val < s.headNode.widthBound → k ≠ j →
      s.subQueueRankCount k e.enqTime ≤ s.headNode.depth := by
    intro k _ _
    dsimp only [Elastic2DQueueState.subQueueRankCount]
    rw [LateralNode.depth_eq]
    apply length_le_sub_of_pairwise_lt_row s.headNode.rowStart s.headNode.rowEnd
    · exact ((hinv.sorted k).imp fun h ↦ h.2).filter _
    · intro y hy
      rw [List.mem_filter] at hy
      have hlt : y.enqTime < e.enqTime := decide_eq_true_eq.mp hy.2
      exact ⟨(hinv.item_row_bounds k y hy.1).1,
        hinv.enqOrder_row_lt j k e he_mem y hy.1 hlt s.headNode hhead_mem he_in_head⟩
  dsimp only [Elastic2DQueueState.queueRankError]
  exact sum_finRange_active_le s.headNode.widthBound s.headNode.depth j hw
    (fun k ↦ s.subQueueRankCount k e.enqTime) hzero hinact hact

/-- **Elastic 2D Queue rank error theorem (`main.tex:265`)**: in every reachable state, any valid
`dequeue` of item `e` occurs in the unique `LateralNode` `hnd = s.headNode` during which `e` was
enqueued, and its FIFO rank error is bounded by `hnd.depth * (hnd.widthBound - 1)`. -/
theorem elastic2DQueue_rankError_le {α : Type u} {maxWidth initDepth initWidth : ℕ}
    {hd : 0 < initDepth} (hw_init : initWidth ≤ maxWidth)
    {s : Elastic2DQueueState α maxWidth}
    (hs : Elastic2DQueueReachable maxWidth initDepth initWidth hd s)
    {j : Fin maxWidth} {e : TaggedQueueItem α} {rest : List (TaggedQueueItem α)}
    (hw : j.val < s.headNode.widthBound) (htop : s.subQueues j = e :: rest)
    (hr : e.row < s.headNode.rowEnd) :
    e.row ∈ s.headNode.rowRange ∧
      s.queueRankError e.enqTime ≤ s.headNode.depth * (s.headNode.widthBound - 1) :=
  queueRankError_le_of_inv (elastic2DQueueInv_of_reachable hw_init hs) hw htop hr

/-! ### Static 2D Queue Specialization (`depth * (width - 1)`) and Linearizability (`main.tex:289`)
-/

/-- Translate a process-annotated action of `elastic2DQueueLTS` into concurrent history events. -/
def queueActionEvents {P Obj : Type*} {α : Type u} {maxWidth : ℕ}
    (obj : Obj) (p : P) :
    Elastic2DQueueAction α maxWidth →
      History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α)
  | .enqueue _ v => [.inv p obj (.enqueue v), .resp p obj .ok]
  | .dequeue _ v => [.inv p obj .dequeue, .resp p obj (.val v)]
  | .dequeueEmpty => [.inv p obj .dequeue, .resp p obj .empty]
  | .shiftTail _ _ _ => []
  | .shiftHead => []

/-- Linearized sequential FIFO queue history extracted from a process-annotated execution trace. -/
def queueTraceHistory {P Obj : Type*} {α : Type u} {maxWidth : ℕ}
    (obj : Obj) (trace : List (P × Elastic2DQueueAction α maxWidth)) :
    History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α) :=
  trace.flatMap fun pa ↦ queueActionEvents obj pa.1 pa.2

/-- Relation linking a concrete `Elastic2DQueueState` to its global FIFO-ordered list `L` of live
tagged items (head = oldest enqueued). -/
private structure MatchesGlobalQueue {α : Type u} {maxWidth : ℕ}
    (s : Elastic2DQueueState α maxWidth) (L : List (TaggedQueueItem α)) : Prop where
  sorted : L.Pairwise (fun a b ↦ a.enqTime < b.enqTime)
  mem_iff : ∀ e, e ∈ L ↔ ∃ j, e ∈ s.subQueues j

private theorem count_queueFilter_eq_sum {α : Type u} {maxWidth : ℕ}
    {s : Elastic2DQueueState α maxWidth} {L : List (TaggedQueueItem α)}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ →
      ∀ e₁ ∈ s.subQueues j₁, ∀ e₂ ∈ s.subQueues j₂, e₁.enqTime ≠ e₂.enqTime)
    (hsubSort : ∀ j, (s.subQueues j).Pairwise (fun a b ↦ a.enqTime < b.enqTime ∧ a.row < b.row))
    (hm : MatchesGlobalQueue s L) (p : TaggedQueueItem α → Bool) :
    (L.filter p).length =
      ((List.finRange maxWidth).map (fun j ↦ ((s.subQueues j).filter p).length)).sum := by
  have hnodup_L : L.Nodup :=
    hm.sorted.imp fun hlt ↦ by intro heq; subst heq; exact Nat.lt_irrefl _ hlt
  have hnodup_sub : ∀ j, (s.subQueues j).Nodup := fun j ↦
    (hsubSort j).imp fun hlt ↦ by intro heq; subst heq; exact Nat.lt_irrefl _ hlt.1
  let F := (List.finRange maxWidth).flatMap (fun j ↦ s.subQueues j)
  have hnodup_F : F.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ hnodup_sub j, ?_⟩
    exact (List.nodup_finRange maxWidth).imp_of_mem fun {j₁ j₂} _ _ hne e he₁ he₂ ↦
      hdisj j₁ j₂ hne e he₁ e he₂ rfl
  have hmem_F : ∀ e, e ∈ F ↔ e ∈ L := by
    intro e
    simp only [F, List.mem_flatMap, List.mem_finRange, true_and]
    exact (hm.mem_iff e).symm
  have hlen_filter : (L.filter p).length = (F.filter p).length := by
    have hnd1 : (L.filter p).Nodup := hnodup_L.filter p
    have hnd2 : (F.filter p).Nodup := hnodup_F.filter p
    have hsub1 : L.filter p ⊆ F.filter p := fun e he ↦ by
      rw [List.mem_filter] at he ⊢
      exact ⟨(hmem_F e).mpr he.1, he.2⟩
    have hsub2 : F.filter p ⊆ L.filter p := fun e he ↦ by
      rw [List.mem_filter] at he ⊢
      exact ⟨(hmem_F e).mp he.1, he.2⟩
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset hnd1 hsub1)
      (List.Nodup.length_le_of_subset hnd2 hsub2)
  rw [hlen_filter]
  have hflat : ∀ (js : List (Fin maxWidth)),
      ((js.flatMap (fun j ↦ s.subQueues j)).filter p).length =
        (js.map (fun j ↦ ((s.subQueues j).filter p).length)).sum := by
    intro js
    induction js with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons, ih]
  exact hflat (List.finRange maxWidth)

private theorem idx_eq_queueFilter_length {α : Type u}
    (L : List (TaggedQueueItem α)) (hsort : L.Pairwise (fun a b ↦ a.enqTime < b.enqTime))
    (i : ℕ) (hi : i < L.length) :
    i = (L.filter (fun y ↦ decide (y.enqTime < L[i].enqTime))).length := by
  induction L generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    cases i with
    | zero =>
      have hnil :
          (a :: rest).filter (fun y ↦ decide (y.enqTime < a.enqTime)) = [] := by
        apply queueFilter_eq_nil
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · simp
        · have hlt := hsort.1 y hy'
          simp only [decide_eq_false_iff_not]; omega
      simp [hnil]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hlt : a.enqTime < rest[i'].enqTime := hsort.1 rest[i'] (List.getElem_mem hi')
      have hrec := ih hsort.2 i' hi'
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true hlt, ↓reduceIte,
        List.length_cons]
      omega

private theorem mem_eraseIdx_iff_nodup_q {β : Type*} {L : List β} (hnd : L.Nodup)
    {i : ℕ} (hi : i < L.length) (x : β) :
    x ∈ L.eraseIdx i ↔ x ∈ L ∧ x ≠ L[i] := by
  induction L generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons, List.mem_cons, List.getElem_cons_zero]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun h ↦ hnd.1 (h ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.eraseIdx_cons_succ, List.mem_cons, List.getElem_cons_succ, ih hnd.2 hi']
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, fun h ↦ hnd.1 (h ▸ List.getElem_mem hi')⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

private theorem map_eraseIdx_q {α β : Type*} (f : α → β) :
    ∀ (L : List α) (i : ℕ), (L.eraseIdx i).map f = (L.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, i + 1 => by simp [List.eraseIdx_cons_succ, map_eraseIdx_q f tl i]

/-- Predicate stating that every `shiftTail` action in a trace stays within depth `≤ D` and
width `≤ W` (specializing to static 2D queue executions when every window uses `(D, W)`). -/
def QueueTraceBounded {α : Type u} {maxWidth : ℕ} (D W : ℕ)
    (acts : List (Elastic2DQueueAction α maxWidth)) : Prop :=
  ∀ a ∈ acts, ∀ d w hd, a = .shiftTail d w hd → d ≤ D ∧ w ≤ W

private theorem evalRel_queueTrace_aux {P Obj : Type*} {α : Type u} {maxWidth : ℕ}
    (D W : ℕ) (obj : Obj) :
    ∀ (trace : List (P × Elastic2DQueueAction α maxWidth))
      {s s' : Elastic2DQueueState α maxWidth} {L : List (TaggedQueueItem α)},
      Elastic2DQueueInv s →
      (∀ nd ∈ s.lateral.nodes, nd.depth ≤ D ∧ nd.widthBound ≤ W) →
      QueueTraceBounded D W (trace.map Prod.snd) →
      MatchesGlobalQueue s L →
      (elastic2DQueueLTS α maxWidth).MTr s (trace.map Prod.snd) s' →
      evalRel obj (KOutOfOrderQueueStep (D * (W - 1)))
        (L.map TaggedQueueItem.val) (queueTraceHistory obj trace) := by
  intro trace
  induction trace with
  | nil =>
    intro _ _ _ _ _ _ _ _
    simp [queueTraceHistory]
  | cons pa rest ih =>
    intro s s' L hinv hlatB htrB hmatch hmtr
    rcases pa with ⟨p, act⟩
    simp only [List.map_cons] at hmtr htrB
    have hrestB : QueueTraceBounded D W (rest.map Prod.snd) :=
      fun a ha d w hd heq ↦ htrB a (List.mem_cons_of_mem act ha) d w hd heq
    cases hmtr with
    | stepL htr hmtr' =>
      have hinv' := elastic2DQueueInv_step htr hinv
      rw [elastic2DQueueLTS_tr_iff] at htr
      have hhist : queueTraceHistory obj ((p, act) :: rest) =
          queueActionEvents obj p act ++ queueTraceHistory obj rest := rfl
      rw [hhist]
      cases htr with
      | enqueue j v hw hr =>
        let e : TaggedQueueItem α := ⟨v, s.clock, s.enqCount j⟩
        let L' : List (TaggedQueueItem α) := L ++ [e]
        have hmatch' : MatchesGlobalQueue
            { s with
              subQueues := Function.update s.subQueues j (s.subQueues j ++ [e])
              enqCount := Function.update s.enqCount j (s.enqCount j + 1)
              clock := s.clock + 1 } L' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hmatch.sorted, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
            rw [List.mem_singleton.mp hb]
            obtain ⟨k, hk⟩ := (hmatch.mem_iff a).mp ha
            exact hinv.clock_lt k a hk
          · intro y
            simp only [L', List.mem_append, List.mem_singleton, hmatch.mem_iff]
            constructor
            · rintro (⟨k, hk⟩ | rfl)
              · by_cases hkj : k = j
                · subst hkj; exact ⟨k, by simp [hk]⟩
                · exact ⟨k, by simp [Function.update_of_ne hkj, hk]⟩
              · exact ⟨j, by simp⟩
            · rintro ⟨k, hk⟩
              by_cases hkj : k = j
              · subst hkj
                simp only [Function.update_self, List.mem_append, List.mem_singleton] at hk
                rcases hk with hk' | rfl
                · exact Or.inl ⟨k, hk'⟩
                · exact Or.inr rfl
              · simp only [Function.update_of_ne hkj] at hk
                exact Or.inl ⟨k, hk⟩
        have hrec := ih hinv' hlatB hrestB hmatch' hmtr'
        have hmap : L'.map TaggedQueueItem.val = L.map TaggedQueueItem.val ++ [v] := by
          simp [L', e]
        rw [hmap] at hrec
        exact evalRel_cons_cons (.enqueue (L.map TaggedQueueItem.val) v) hrec
      | dequeue j e restJ hw htop hr =>
        have he_mem : e ∈ L := (hmatch.mem_iff e).mpr ⟨j, htop ▸ List.mem_cons_self⟩
        obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem he_mem
        have hi_eq :
            i = (L.filter (fun y ↦ decide (y.enqTime < e.enqTime))).length := by
          rw [← hLi]
          exact idx_eq_queueFilter_length L hmatch.sorted i hi
        have hi_rank : i = s.queueRankError e.enqTime := by
          rw [hi_eq, Elastic2DQueueState.queueRankError_eq]
          exact count_queueFilter_eq_sum hinv.disjoint_times hinv.sorted hmatch
            (fun y ↦ decide (y.enqTime < e.enqTime))
        have hhead_mem : s.headNode ∈ s.lateral.nodes := by
          rw [headNode_eq_getElem hinv.headIdx_lt]
          exact List.getElem_mem hinv.headIdx_lt
        obtain ⟨hD_le, hW_le⟩ := hlatB s.headNode hhead_mem
        have hbound_win := (queueRankError_le_of_inv hinv hw htop hr).2
        have hi_bound : i ≤ D * (W - 1) := by
          rw [hi_rank]
          exact Nat.le_trans hbound_win
            (Nat.mul_le_mul hD_le (Nat.sub_le_sub_right hW_le 1))
        have hndL : L.Nodup :=
          hmatch.sorted.imp fun hlt ↦ by intro h; subst h; exact Nat.lt_irrefl _ hlt
        have hmatch' : MatchesGlobalQueue
            { s with subQueues := Function.update s.subQueues j restJ } (L.eraseIdx i) := by
          refine ⟨hmatch.sorted.sublist (List.eraseIdx_sublist L i), ?_⟩
          intro y
          rw [mem_eraseIdx_iff_nodup_q hndL hi, hLi, hmatch.mem_iff]
          constructor
          · rintro ⟨⟨k, hk⟩, hne⟩
            by_cases hkj : k = j
            · subst hkj
              rw [htop, List.mem_cons] at hk
              rcases hk with rfl | hk'
              · exact absurd rfl hne
              · exact ⟨k, by simp [hk']⟩
            · exact ⟨k, by simp [Function.update_of_ne hkj, hk]⟩
          · rintro ⟨k, hk⟩
            by_cases hkj : k = j
            · subst hkj
              simp only [Function.update_self] at hk
              have hsort_j := hinv.sorted k
              rw [htop, List.pairwise_cons] at hsort_j
              have hlt := (hsort_j.1 y hk).1
              exact ⟨⟨k, htop ▸ List.mem_cons_of_mem e hk⟩,
                fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt⟩
            · simp only [Function.update_of_ne hkj] at hk
              have hne_time := hinv.disjoint_times k j hkj y hk e (htop ▸ List.mem_cons_self)
              exact ⟨⟨k, hk⟩, fun h ↦ hne_time (congrArg TaggedQueueItem.enqTime h)⟩
        have hrec := ih hinv' hlatB hrestB hmatch' hmtr'
        have hmap_erase :
            (L.eraseIdx i).map TaggedQueueItem.val = (L.map TaggedQueueItem.val).eraseIdx i :=
          map_eraseIdx_q TaggedQueueItem.val L i
        have hi_map : i < (L.map TaggedQueueItem.val).length := by simpa using hi
        have hval : (L.map TaggedQueueItem.val)[i] = e.val := by simp [hLi]
        rw [hmap_erase] at hrec
        have hstep :
            KOutOfOrderQueueStep (D * (W - 1))
              (L.map TaggedQueueItem.val) .dequeue (.val e.val)
              ((L.map TaggedQueueItem.val).eraseIdx i) := by
          rw [← hval]
          exact .dequeueVal (L.map TaggedQueueItem.val) i hi_map hi_bound
        exact evalRel_cons_cons hstep hrec
      | dequeueEmpty hempty =>
        have hLnil : L = [] := by
          cases L with
          | nil => rfl
          | cons a _ =>
            obtain ⟨k, hk⟩ := (hmatch.mem_iff a).mp List.mem_cons_self
            rw [hempty k] at hk
            cases hk
        subst hLnil
        have hrec := ih hinv' hlatB hrestB hmatch hmtr'
        exact evalRel_cons_cons .dequeueEmpty hrec
      | shiftTail depth' width' hd _ _ =>
        obtain ⟨hd_le, hw_le⟩ := htrB _ List.mem_cons_self depth' width' hd rfl
        have hlatB' :
            ∀ nd ∈ (s.lateral.appendWindow depth' width' hd).nodes,
              nd.depth ≤ D ∧ nd.widthBound ≤ W := by
          intro nd hnd
          simp only [Lateral.nodes_appendWindow, List.mem_append, List.mem_singleton] at hnd
          rcases hnd with hmem | rfl
          · exact hlatB nd hmem
          · refine ⟨?_, hw_le⟩
            rw [LateralNode.depth_eq]
            dsimp only
            omega
        have hmatch' : MatchesGlobalQueue
            { s with
              enqCount := fun _ ↦ s.tailNode.rowEnd
              lateral := s.lateral.appendWindow depth' width' hd } L :=
          ⟨hmatch.sorted, hmatch.mem_iff⟩
        simpa [queueActionEvents] using ih hinv' hlatB' hrestB hmatch' hmtr'
      | shiftHead _ _ =>
        have hmatch' : MatchesGlobalQueue { s with headIdx := s.headIdx + 1 } L :=
          ⟨hmatch.sorted, hmatch.mem_iff⟩
        simpa [queueActionEvents] using ih hinv' hlatB hrestB hmatch' hmtr'

private theorem queueTraceHistory_isSequential_and_even {P Obj : Type*} {α : Type u}
    {maxWidth : ℕ} (obj : Obj) (trace : List (P × Elastic2DQueueAction α maxWidth)) :
    History.IsSequential (queueTraceHistory obj trace) ∧
      (queueTraceHistory obj trace).length % 2 = 0 ∧
      ∀ e ∈ queueTraceHistory obj trace, e.obj = obj := by
  induction trace with
  | nil => exact ⟨trivial, rfl, fun _ h ↦ by cases h⟩
  | cons pa rest ih =>
    rcases pa with ⟨p, act⟩
    obtain ⟨hseq, heven, hobj⟩ := ih
    have hcons : queueTraceHistory obj ((p, act) :: rest) =
        queueActionEvents obj p act ++ queueTraceHistory obj rest := rfl
    rw [hcons]
    cases act with
    | enqueue _ v | dequeue _ v | dequeueEmpty =>
      dsimp only [queueActionEvents]
      have heven' : (queueTraceHistory obj rest).length + 1 + 1 % 2 =
          (queueTraceHistory obj rest).length + 1 + 1 % 2 := rfl
      refine ⟨⟨rfl, rfl, hseq⟩,
        (by simp only [List.cons_append, List.nil_append, List.length_cons]; omega), ?_⟩
      intro e he
      simp only [List.cons_append, List.nil_append, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · rfl
      · rfl
      · exact hobj e he'
    | shiftTail _ _ _ | shiftHead =>
      dsimp only [queueActionEvents]
      rw [List.nil_append]
      exact ⟨hseq, heven, hobj⟩

/-- **Static / bounded-elastic 2D queue trace legality (`main.tex:289`)**: whenever every window
uses depth `≤ D` and width `≤ W` (specializing to static `(D, W)` with no elastic changes), every
execution trace yields a sequential history allowed by `kOutOfOrderQueueSpec` with
`k = D * (W - 1)`. -/
theorem elastic2DQueue_trace_legal_bounded {P Obj : Type*} {α : Type u}
    {maxWidth initDepth initWidth D W : ℕ}
    (hd : 0 < initDepth) (hw_max : initWidth ≤ maxWidth)
    (hD : initDepth ≤ D) (hW : initWidth ≤ W) (obj : Obj)
    (trace : List (P × Elastic2DQueueAction α maxWidth)) {s' : Elastic2DQueueState α maxWidth}
    (hb : QueueTraceBounded D W (trace.map Prod.snd))
    (hmtr : (elastic2DQueueLTS α maxWidth).MTr
      (Elastic2DQueueState.init maxWidth initDepth initWidth hd) (trace.map Prod.snd) s') :
    queueTraceHistory obj trace ∈ (kOutOfOrderQueueSpec P obj (D * (W - 1))).allowed := by
  rw [mem_kOutOfOrderQueueSpec_allowed]
  have hm0 :
      MatchesGlobalQueue
        (Elastic2DQueueState.init (α := α) maxWidth initDepth initWidth hd) [] :=
    ⟨List.Pairwise.nil, fun e ↦
      ⟨fun h ↦ False.elim (List.not_mem_nil h),
       fun ⟨_, hj⟩ ↦ False.elim (List.not_mem_nil hj)⟩⟩
  have hlatB0 :
      ∀ nd ∈ (Elastic2DQueueState.init (α := α) maxWidth initDepth initWidth hd).lateral.nodes,
        nd.depth ≤ D ∧ nd.widthBound ≤ W := by
    intro nd hnd
    simp only [Elastic2DQueueState.init, Lateral.nodes_singleton, List.mem_singleton] at hnd
    subst hnd
    refine ⟨?_, hW⟩
    rw [LateralNode.depth_eq]
    dsimp only
    omega
  exact evalRel_queueTrace_aux D W obj trace
    (elastic2DQueueInv_init maxWidth initDepth initWidth hd hw_max) hlatB0 hb hm0 hmtr

/-- **Linearizability of the bounded / static 2D queue (`main.tex:289`)** under
`Cslib.Distributed.ConcurrentObjects.IsLinearizable` with bound `k = D * (W - 1)`. -/
theorem elastic2DQueue_trace_linearizable_bounded {P Obj : Type*} {α : Type u}
    [DecidableEq P] [DecidableEq Obj] {maxWidth initDepth initWidth D W : ℕ}
    (hd : 0 < initDepth) (hw_max : initWidth ≤ maxWidth)
    (hD : initDepth ≤ D) (hW : initWidth ≤ W) (obj : Obj)
    (trace : List (P × Elastic2DQueueAction α maxWidth)) {s' : Elastic2DQueueState α maxWidth}
    (hb : QueueTraceBounded D W (trace.map Prod.snd))
    (hmtr : (elastic2DQueueLTS α maxWidth).MTr
      (Elastic2DQueueState.init maxWidth initDepth initWidth hd) (trace.map Prod.snd) s') :
    IsLinearizable (fun x ↦ kOutOfOrderQueueSpec P x (D * (W - 1)))
      (queueTraceHistory obj trace) := by
  obtain ⟨hseq, heven, hobj⟩ := queueTraceHistory_isSequential_and_even obj trace
  have hmem := elastic2DQueue_trace_legal_bounded hd hw_max hD hW obj trace hb hmtr
  have hleg : History.IsLegal (fun x ↦ kOutOfOrderQueueSpec P x (D * (W - 1)))
      (queueTraceHistory obj trace) := by
    intro y
    by_cases hy : y = obj
    · subst hy
      have heq : History.objSubhistory (queueTraceHistory y trace) y =
          queueTraceHistory y trace := by
        unfold History.objSubhistory
        rw [List.filter_eq_self]
        intro e he
        exact decide_eq_true (hobj e he)
      rw [heq]
      exact hmem
    · have hnil : History.objSubhistory (queueTraceHistory obj trace) y = [] := by
        unfold History.objSubhistory
        apply queueFilter_eq_nil
        intro e he
        simp only [decide_eq_false_iff_not]
        rw [hobj e he]
        exact Ne.symm hy
      rw [hnil]
      exact (kOutOfOrderQueueSpec P y (D * (W - 1))).nil_mem
  exact isLinearizable_of_complete_sequential_legal hseq heven hleg

/-! ### Bounded Tail Window Shifts Without Enqueue Progress (`main.tex:292`) -/

/-- Whether an elastic queue action is an `enqueue`. -/
def Elastic2DQueueAction.isEnqueue {α : Type u} {maxWidth : ℕ} :
    Elastic2DQueueAction α maxWidth → Bool
  | .enqueue _ _ => true
  | _ => false

/-- Whether an elastic queue action is a `shiftTail`. -/
def Elastic2DQueueAction.isShiftTail {α : Type u} {maxWidth : ℕ} :
    Elastic2DQueueAction α maxWidth → Bool
  | .shiftTail _ _ _ => true
  | _ => false

private theorem no_shiftTail_of_strict_enqCount {α : Type u} {maxWidth : ℕ}
    (j₀ : Fin maxWidth) :
    ∀ (μs : List (Elastic2DQueueAction α maxWidth)) {s s' : Elastic2DQueueState α maxWidth},
      (elastic2DQueueLTS α maxWidth).MTr s μs s' →
      (∀ a ∈ μs, a.isEnqueue = false) →
      j₀.val < s.tailNode.widthBound →
      s.enqCount j₀ < s.tailNode.rowEnd →
      (μs.filter Elastic2DQueueAction.isShiftTail).length = 0 := by
  intro μs
  induction μs with
  | nil => intro _ _ _ _ _ _; rfl
  | cons a rest ih =>
    intro s s' hmtr hno hj hlt
    have ha := hno a List.mem_cons_self
    have hrest : ∀ b ∈ rest, b.isEnqueue = false :=
      fun b hb ↦ hno b (List.mem_cons_of_mem a hb)
    cases hmtr with
    | stepL htr hmtr' =>
      rw [elastic2DQueueLTS_tr_iff] at htr
      cases htr with
      | enqueue _ _ _ _ => simp [Elastic2DQueueAction.isEnqueue] at ha
      | dequeue _ _ _ _ _ _ | dequeueEmpty _ | shiftHead _ _ =>
        simpa [Elastic2DQueueAction.isShiftTail] using ih hmtr' hrest hj hlt
      | shiftTail _ _ _ _ hfull =>
        have heq := hfull j₀ hj
        omega

/-- **Lock-freedom tail-shift progress lemma (`main.tex:292`)**: from any reachable state of the
elastic 2D queue (`0 < maxWidth`), whenever every `shiftTail` chooses positive active width
(`0 < width'`), any execution segment containing no `enqueue` steps performs at most `1` tail
window shift (and thus at most `1` `Lateral` update). -/
theorem elastic2DQueue_tailShifts_without_enqueue_le {α : Type u}
    {maxWidth initDepth initWidth : ℕ} {hd : 0 < initDepth}
    (hmax : 0 < maxWidth) (hw_init : initWidth ≤ maxWidth)
    {s s' : Elastic2DQueueState α maxWidth}
    (hs : Elastic2DQueueReachable maxWidth initDepth initWidth hd s)
    (μs : List (Elastic2DQueueAction α maxWidth))
    (hmtr : (elastic2DQueueLTS α maxWidth).MTr s μs s')
    (hno : ∀ a ∈ μs, a.isEnqueue = false)
    (hposW : ∀ a ∈ μs, ∀ d w hd', a = .shiftTail d w hd' → 0 < w) :
    (μs.filter Elastic2DQueueAction.isShiftTail).length ≤ 1 := by
  let j₀ : Fin maxWidth := ⟨0, hmax⟩
  have haux : ∀ (l : List (Elastic2DQueueAction α maxWidth)) {u v : Elastic2DQueueState α maxWidth},
      Elastic2DQueueInv u →
      (elastic2DQueueLTS α maxWidth).MTr u l v →
      (∀ a ∈ l, a.isEnqueue = false) →
      (∀ a ∈ l, ∀ d w hd', a = .shiftTail d w hd' → 0 < w) →
      (l.filter Elastic2DQueueAction.isShiftTail).length ≤ 1 := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro u v hu hmtr_l hno_l hpos_l
      have ha := hno_l a List.mem_cons_self
      have hrest_no : ∀ b ∈ rest, b.isEnqueue = false :=
        fun b hb ↦ hno_l b (List.mem_cons_of_mem a hb)
      have hrest_pos : ∀ b ∈ rest, ∀ d w hd', b = .shiftTail d w hd' → 0 < w :=
        fun b hb d w hd' heq ↦ hpos_l b (List.mem_cons_of_mem a hb) d w hd' heq
      cases hmtr_l with
      | stepL htr hmtr' =>
        have hu' := elastic2DQueueInv_step htr hu
        rw [elastic2DQueueLTS_tr_iff] at htr
        cases htr with
        | enqueue _ _ _ _ => simp [Elastic2DQueueAction.isEnqueue] at ha
        | dequeue _ _ _ _ _ _ | dequeueEmpty _ | shiftHead _ _ =>
          simpa [Elastic2DQueueAction.isShiftTail] using ih hu' hmtr' hrest_no hrest_pos
        | shiftTail depth' width' hd' _ _ =>
          have hw_pos : 0 < width' := hpos_l _ List.mem_cons_self depth' width' hd' rfl
          have hlen_u := hu.lateral_nonempty
          have hnextStart : u.lateral.nextRowStart = u.tailNode.rowEnd := by
            rw [u.lateral.nextRowStart_eq_getLast hlen_u, tailNode_eq_last hlen_u]
          have htail' :
              ({ u with
                enqCount := fun _ ↦ u.tailNode.rowEnd
                lateral := u.lateral.appendWindow depth' width' hd' } :
                Elastic2DQueueState α maxWidth).tailNode =
                ⟨u.tailNode.rowEnd, u.tailNode.rowEnd + depth', width', by omega⟩ := by
            dsimp only [Elastic2DQueueState.tailNode]
            rw [Lateral.nodes_appendWindow, List.getLast?_concat]
            ext <;> simp [hnextStart, Elastic2DQueueState.tailNode]
          have h0 := no_shiftTail_of_strict_enqCount j₀ rest hmtr' hrest_no
            (by rw [htail']; exact hw_pos)
            (by rw [htail']; dsimp only; omega)
          simp only [List.filter_cons, Elastic2DQueueAction.isShiftTail, ↓reduceIte,
            List.length_cons, h0]
          omega
  exact haux μs (elastic2DQueueInv_of_reachable hw_init hs) hmtr hno hposW

/-! ### Non-Degenerate Elastic 2D Queue Reconfiguration Witness -/

/-- Non-degenerate elastic witness (`maxWidth = 3`): starting with window `(depth = 2, width = 2)`,
filling all 4 slots across sub-queues `0` and `1`, shifting `Win^{tail}` elastically to a wider
deeper window `(depth = 3, width = 3)`, enqueueing into the newly activated sub-queue `2`, and
observing a reachable state whose `Lateral` is consistent and where dequeuing from sub-queue `1`
before sub-queue `0` incurs nonzero FIFO rank error `2 = 2 * (2 - 1)` matching the exact per-window
bound `depth * (width - 1)`. -/
theorem exists_elastic2DQueue_reconfig_witness :
    ∃ s : Elastic2DQueueState ℕ 3,
      Elastic2DQueueReachable 3 2 2 (by omega) s ∧
      s.lateral.nodes.length = 2 ∧
      s.lateral.IsConsistent s.rowWidth ∧
      s.queueRankError 2 = 2 ∧
      s.headNode.depth * (s.headNode.widthBound - 1) = 2 := by
  let lts := elastic2DQueueLTS ℕ 3
  let s0 := Elastic2DQueueState.init (α := ℕ) 3 2 2 (by omega)
  have htail0 : s0.tailNode = ⟨0, 2, 2, by omega⟩ := by
    dsimp [s0, Elastic2DQueueState.init, Elastic2DQueueState.tailNode]
    rw [Lateral.nodes_singleton]; rfl
  have h1 : lts.Tr s0 (.enqueue 0 10) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.enqueue s0 0 10
        (by rw [htail0]; decide)
        (by rw [htail0]; dsimp [s0, Elastic2DQueueState.init]; decide))
  let s1 : Elastic2DQueueState ℕ 3 :=
    { s0 with
      subQueues := Function.update s0.subQueues 0
        (s0.subQueues 0 ++ [⟨10, s0.clock, s0.enqCount 0⟩])
      enqCount := Function.update s0.enqCount 0 (s0.enqCount 0 + 1)
      clock := s0.clock + 1 }
  have h2 : lts.Tr s1 (.enqueue 0 20) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.enqueue s1 0 20
        (by change (0 : ℕ) < s0.tailNode.widthBound; rw [htail0]; decide)
        (by
          change Function.update s0.enqCount 0 (s0.enqCount 0 + 1) 0 < s0.tailNode.rowEnd
          rw [htail0, Function.update_self]; dsimp [s0, Elastic2DQueueState.init]; decide))
  let s2 : Elastic2DQueueState ℕ 3 :=
    { s1 with
      subQueues := Function.update s1.subQueues 0
        (s1.subQueues 0 ++ [⟨20, s1.clock, s1.enqCount 0⟩])
      enqCount := Function.update s1.enqCount 0 (s1.enqCount 0 + 1)
      clock := s1.clock + 1 }
  have h3 : lts.Tr s2 (.enqueue 1 30) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.enqueue s2 1 30
        (by change (1 : ℕ) < s0.tailNode.widthBound; rw [htail0]; decide)
        (by
          change s2.enqCount 1 < s0.tailNode.rowEnd
          rw [htail0]; simp [s2, s1, s0, Elastic2DQueueState.init]))
  let s3 : Elastic2DQueueState ℕ 3 :=
    { s2 with
      subQueues := Function.update s2.subQueues 1
        (s2.subQueues 1 ++ [⟨30, s2.clock, s2.enqCount 1⟩])
      enqCount := Function.update s2.enqCount 1 (s2.enqCount 1 + 1)
      clock := s2.clock + 1 }
  have h4 : lts.Tr s3 (.enqueue 1 40) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.enqueue s3 1 40
        (by change (1 : ℕ) < s0.tailNode.widthBound; rw [htail0]; decide)
        (by
          change s3.enqCount 1 < s0.tailNode.rowEnd
          rw [htail0]; simp [s3, s2, s1, s0, Elastic2DQueueState.init]))
  let s4 : Elastic2DQueueState ℕ 3 :=
    { s3 with
      subQueues := Function.update s3.subQueues 1
        (s3.subQueues 1 ++ [⟨40, s3.clock, s3.enqCount 1⟩])
      enqCount := Function.update s3.enqCount 1 (s3.enqCount 1 + 1)
      clock := s3.clock + 1 }
  have htail4 : s4.tailNode = ⟨0, 2, 2, by omega⟩ := htail0
  have hfull4 : ∀ j : Fin 3, j.val < s4.tailNode.widthBound → s4.enqCount j = s4.tailNode.rowEnd :=
    fun j hj ↦ by
      rw [htail4] at hj ⊢
      match j with
      | ⟨0, _⟩ => simp [s4, s3, s2, s1, s0, Elastic2DQueueState.init]
      | ⟨1, _⟩ => simp [s4, s3, s2, s1, s0, Elastic2DQueueState.init]
      | ⟨2, _⟩ => dsimp only at hj; omega
  have h5 : lts.Tr s4 (.shiftTail 3 3 (by omega)) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.shiftTail s4 3 3 (by omega) (by omega) hfull4)
  let s5 : Elastic2DQueueState ℕ 3 :=
    { s4 with
      enqCount := fun _ ↦ s4.tailNode.rowEnd
      lateral := s4.lateral.appendWindow 3 3 (by omega) }
  have hnext4 : s4.lateral.nextRowStart = 2 := by
    have hpos : 0 < s4.lateral.nodes.length := by
      simp [s4, s3, s2, s1, s0, Elastic2DQueueState.init]
    rw [s4.lateral.nextRowStart_eq_getLast hpos]
    simp [s4, s3, s2, s1, s0, Elastic2DQueueState.init]
  have htail5 : s5.tailNode = ⟨2, 5, 3, by omega⟩ := by
    dsimp only [s5, Elastic2DQueueState.tailNode]
    rw [Lateral.nodes_appendWindow, List.getLast?_concat]
    simp only [Option.getD_some, hnext4]
  have h6 : lts.Tr s5 (.enqueue 2 50) _ :=
    (elastic2DQueueLTS_tr_iff).mpr
      (Elastic2DQueueTr.enqueue s5 2 50
        (by rw [htail5]; decide)
        (by rw [htail5]; dsimp only [s5]; rw [htail4]; decide))
  let s6 : Elastic2DQueueState ℕ 3 :=
    { s5 with
      subQueues := Function.update s5.subQueues 2
        (s5.subQueues 2 ++ [⟨50, s5.clock, s5.enqCount 2⟩])
      enqCount := Function.update s5.enqCount 2 (s5.enqCount 2 + 1)
      clock := s5.clock + 1 }
  have hreach : Elastic2DQueueReachable 3 2 2 (by omega) s6 :=
    ⟨_, LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL h3 (LTS.MTr.stepL h4
      (LTS.MTr.stepL h5 (LTS.MTr.single lts h6)))))⟩
  have hhead6 : s6.headNode = ⟨0, 2, 2, by omega⟩ := by
    dsimp only [s6, s5, s4, s3, s2, s1, s0, Elastic2DQueueState.headNode, Elastic2DQueueState.init]
    rw [Lateral.nodes_appendWindow, Lateral.nodes_singleton]
    rfl
  refine ⟨s6, hreach, ?_, elastic2DQueue_lateral_consistent (by omega) hreach, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, s0, Elastic2DQueueState.init]
  · rw [Elastic2DQueueState.queueRankError_eq]
    have hsq0 : s6.subQueues 0 = [⟨10, 0, 0⟩, ⟨20, 1, 1⟩] := by
      simp [s6, s5, s4, s3, s2, s1, s0, Elastic2DQueueState.init]
    have hsq1 : s6.subQueues 1 = [⟨30, 2, 0⟩, ⟨40, 3, 1⟩] := by
      simp [s6, s5, s4, s3, s2, s1, s0, Elastic2DQueueState.init]
    have hsq2 : s6.subQueues 2 = [⟨50, 4, 2⟩] := by
      have h5c : s5.clock = 4 := rfl
      have h5e : s5.enqCount 2 = 2 := by
        change s4.tailNode.rowEnd = 2
        rw [htail4]
      have h5q : s5.subQueues 2 = [] := by
        simp [s5, s4, s3, s2, s1, s0, Elastic2DQueueState.init]
      change Function.update s5.subQueues 2 (s5.subQueues 2 ++ [⟨50, s5.clock, s5.enqCount 2⟩]) 2 =
        [⟨50, 4, 2⟩]
      rw [Function.update_self, h5q, h5c, h5e]
      rfl
    have hfin : List.finRange 3 = [0, 1, 2] := rfl
    rw [hfin]
    simp [hsq0, hsq1, hsq2]
  · rw [hhead6, LateralNode.depth_eq]
    rfl

end Papers.arxiv_2403_13644

end
