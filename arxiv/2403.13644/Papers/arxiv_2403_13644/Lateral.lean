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

/-!
# The Lateral Structure and Consistency

This module formalizes the *Lateral* algorithmic structure introduced in Section 3
(`main.tex`, Definition at lines 271–273) and its *consistency*
property (`main.tex`, line 275):

> A *Lateral* to a relaxed data structure is a set of nonoverlapping adjacent ranges of rows,
> where each range has a corresponding width bound.
> Furthermore, we call the *Lateral* *consistent* if the *width bound* of each node properly
> bounds the width of the corresponding rows in the main structure.

## Main definitions

- `LateralNode`: a nonempty half-open row interval `[rowStart, rowEnd)` (`rowStart < rowEnd`)
  paired with a `widthBound : ℕ`.
- `Lateral`: a chain of adjacent `LateralNode`s (`a.rowEnd = b.rowStart`), which automatically
  guarantees pairwise disjoint (nonoverlapping) row ranges partitioning a contiguous span of rows.
- `Lateral.IsConsistent`: consistency of a `Lateral` with respect to a row-width function
  `rowWidth : ℕ → ℕ` of the main relaxed data structure (`main.tex:275`).
- `Lateral.appendWindow`: appends the next adjacent window `[end, end + depth)` with width bound
  `widthBound` (matching the at-most-once-per-window update discipline of `main.tex:275`).
- `Lateral.widenNode`: widens a node's width bound via `max`.

## Main results

- `Lateral.rowStart_lt_rowStart`, `Lateral.rowEnd_le_rowStart`: strict monotonicity and
  separation of node intervals.
- `Lateral.pairwise_disjoint`: distinct nodes in a `Lateral` have disjoint row ranges.
- `Lateral.existsUnique_node_of_mem_span`: every row in the covered span belongs to a unique node.
- `Lateral.appendWindow_isConsistent` and `Lateral.widenNode_isConsistent`: update operations
  preserve consistency.
- `Lateral.exists_consistent_elastic_lateral_witness` and
  `Lateral.exists_inconsistent_lateral_witness`: concrete non-degenerate positive and negative
  sharpness witnesses.
-/

public section

namespace Papers.arxiv_2403_13644

/-- A single node in a `Lateral` (`main.tex:271-273`), representing the nonempty half-open row
range `[rowStart, rowEnd)` together with its corresponding `widthBound`. -/
@[ext]
structure LateralNode where
  /-- Inclusive lower endpoint of the row range. -/
  rowStart : ℕ
  /-- Exclusive upper endpoint of the row range. -/
  rowEnd : ℕ
  /-- Upper bound on the active width (number of accessible sub-structures) for rows in this range.
  -/
  widthBound : ℕ
  /-- Every range of rows in a Lateral node is nonempty (`rowStart < rowEnd`). -/
  rowStart_lt_rowEnd : rowStart < rowEnd
  deriving DecidableEq

namespace LateralNode

/-- The set of row indices covered by node `nd`: `[nd.rowStart, nd.rowEnd)`. -/
def rowRange (nd : LateralNode) : Set ℕ :=
  { r | nd.rowStart ≤ r ∧ r < nd.rowEnd }

/-- The depth (number of rows) spanned by node `nd`. -/
def depth (nd : LateralNode) : ℕ :=
  nd.rowEnd - nd.rowStart

theorem mem_rowRange_iff {nd : LateralNode} {r : ℕ} :
    r ∈ nd.rowRange ↔ nd.rowStart ≤ r ∧ r < nd.rowEnd :=
  Iff.rfl

theorem depth_pos (nd : LateralNode) : 0 < nd.depth := by
  have h := nd.rowStart_lt_rowEnd
  dsimp [depth]
  omega

theorem depth_eq (nd : LateralNode) : nd.depth = nd.rowEnd - nd.rowStart := by
  rfl

theorem rowStart_add_depth (nd : LateralNode) : nd.rowStart + nd.depth = nd.rowEnd := by
  have h := nd.rowStart_lt_rowEnd
  dsimp [depth]
  omega

theorem rowRange_nonempty (nd : LateralNode) : nd.rowRange.Nonempty :=
  ⟨nd.rowStart, le_rfl, nd.rowStart_lt_rowEnd⟩

/-- Widen the width bound of node `nd` to `max nd.widthBound w`. -/
def widen (nd : LateralNode) (w : ℕ) : LateralNode where
  rowStart := nd.rowStart
  rowEnd := nd.rowEnd
  widthBound := max nd.widthBound w
  rowStart_lt_rowEnd := nd.rowStart_lt_rowEnd

@[simp]
theorem widen_rowStart (nd : LateralNode) (w : ℕ) : (nd.widen w).rowStart = nd.rowStart := by
  rfl

@[simp]
theorem widen_rowEnd (nd : LateralNode) (w : ℕ) : (nd.widen w).rowEnd = nd.rowEnd := by
  rfl

@[simp]
theorem widen_widthBound (nd : LateralNode) (w : ℕ) :
    (nd.widen w).widthBound = max nd.widthBound w := by
  rfl

@[simp]
theorem widen_rowRange (nd : LateralNode) (w : ℕ) : (nd.widen w).rowRange = nd.rowRange := by
  rfl

end LateralNode

/-- **Definition (`main.tex:271–273`)**: A *Lateral* to a relaxed data structure is a set of
nonoverlapping adjacent ranges of rows, where each range has a corresponding width bound.

Represented canonically as an ordered list of nonempty `LateralNode`s whose consecutive ranges are
adjacent (`a.rowEnd = b.rowStart`), which entails strict monotonicity and pairwise disjointness
(`Lateral.pairwise_disjoint`). -/
@[ext]
structure Lateral where
  /-- Adjacent sequence of row-range nodes with width bounds. -/
  nodes : List LateralNode
  /-- Consecutive nodes have adjacent row intervals (`a.rowEnd = b.rowStart`). -/
  adjacent : List.IsChain (fun a b : LateralNode ↦ a.rowEnd = b.rowStart) nodes

namespace Lateral

/-- The empty `Lateral` containing no row ranges. -/
def empty : Lateral where
  nodes := []
  adjacent := List.IsChain.nil

/-- A single-window `Lateral` spanning `[start, start + depth)` with width bound `w`. -/
def singleton (start depth widthBound : ℕ) (hd : 0 < depth) : Lateral where
  nodes := [⟨start, start + depth, widthBound, by omega⟩]
  adjacent := List.IsChain.singleton _

@[simp]
theorem nodes_empty : empty.nodes = [] := by
  rfl

@[simp]
theorem nodes_singleton (start depth widthBound : ℕ) (hd : 0 < depth) :
    (singleton start depth widthBound hd).nodes = [⟨start, start + depth, widthBound, by omega⟩] :=
  by rfl

/-- Every earlier node ends at or before every later node's start. -/
theorem rowEnd_le_rowStart_of_lt (L : Lateral) {i j : ℕ}
    (hij : i < j) (hj : j < L.nodes.length) :
    L.nodes[i].rowEnd ≤ L.nodes[j].rowStart := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hchain := (List.isChain_iff_getElem.mp L.adjacent) j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · have h1 := ih hlt (Nat.lt_of_succ_lt hj)
      have h2 := L.nodes[j].rowStart_lt_rowEnd
      omega
    · omega

/-- Node start indices are strictly increasing along a `Lateral`. -/
theorem rowStart_lt_rowStart_of_lt (L : Lateral) {i j : ℕ}
    (hij : i < j) (hj : j < L.nodes.length) :
    L.nodes[i].rowStart < L.nodes[j].rowStart := by
  have h1 := L.nodes[i].rowStart_lt_rowEnd
  have h2 := L.rowEnd_le_rowStart_of_lt hij hj
  omega

/-- Node end indices are strictly increasing along a `Lateral`. -/
theorem rowEnd_lt_rowEnd_of_lt (L : Lateral) {i j : ℕ}
    (hij : i < j) (hj : j < L.nodes.length) :
    L.nodes[i].rowEnd < L.nodes[j].rowEnd := by
  have h1 := L.rowEnd_le_rowStart_of_lt hij hj
  have h2 := L.nodes[j].rowStart_lt_rowEnd
  omega

/-- **Nonoverlapping property (`main.tex:272`)**: distinct nodes of a `Lateral` have pairwise
disjoint row ranges. -/
theorem pairwise_disjoint (L : Lateral) {i j : ℕ}
    (hi : i < L.nodes.length) (hj : j < L.nodes.length) (hne : i ≠ j) :
    Disjoint L.nodes[i].rowRange L.nodes[j].rowRange := by
  rw [Set.disjoint_left]
  intro r hri hrj
  rw [LateralNode.mem_rowRange_iff] at hri hrj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := L.rowEnd_le_rowStart_of_lt hlt hj
    omega
  · have hsep := L.rowEnd_le_rowStart_of_lt hgt hi
    omega

/-- The union of all row ranges covered by the nodes of `L`. -/
def coveredRows (L : Lateral) : Set ℕ :=
  { r | ∃ nd ∈ L.nodes, r ∈ nd.rowRange }

/-- For any nonempty `Lateral`, every row in `[first.rowStart, last.rowEnd)` belongs to a
**unique** node index in `L`. -/
theorem existsUnique_node_of_mem_span (L : Lateral) (hne : 0 < L.nodes.length) {r : ℕ}
    (hlo : L.nodes[0].rowStart ≤ r)
    (hhi : r < L.nodes[L.nodes.length - 1].rowEnd) :
    ∃! i : Fin L.nodes.length, r ∈ L.nodes[i.val].rowRange := by
  have hex : ∀ m (hm : m < L.nodes.length), r < L.nodes[m].rowEnd →
      ∃ i : Fin L.nodes.length, i.val ≤ m ∧ r ∈ L.nodes[i.val].rowRange := by
    intro m
    induction m with
    | zero =>
      intro hm hlt
      exact ⟨⟨0, hm⟩, le_rfl, hlo, hlt⟩
    | succ m ih =>
      intro hm hlt
      by_cases hprev : r < L.nodes[m].rowEnd
      · obtain ⟨i, him, hmem⟩ := ih (Nat.lt_of_succ_lt hm) hprev
        exact ⟨i, Nat.le_succ_of_le him, hmem⟩
      · have hchain := (List.isChain_iff_getElem.mp L.adjacent) m hm
        exact ⟨⟨m + 1, hm⟩, le_rfl, by dsimp only; omega, hlt⟩
  obtain ⟨i, _, hi⟩ := hex (L.nodes.length - 1) (by omega) hhi
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne_ij
  have hdisj := L.pairwise_disjoint j.isLt i.isLt (fun h ↦ hne_ij (Fin.ext h))
  exact Set.disjoint_left.mp hdisj hj hi

/-- For any nonempty `Lateral`, its covered row set equals the contiguous interval
`[first.rowStart, last.rowEnd)`. -/
theorem coveredRows_eq_Ico (L : Lateral) (hne : 0 < L.nodes.length) :
    L.coveredRows = { r | L.nodes[0].rowStart ≤ r ∧ r < L.nodes[L.nodes.length - 1].rowEnd } := by
  ext r
  constructor
  · rintro ⟨nd, hnd, hlo, hhi⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
    have hstart : L.nodes[0].rowStart ≤ L.nodes[i].rowStart := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact Nat.le_of_lt (L.rowStart_lt_rowStart_of_lt hpos hi)
    have hend : L.nodes[i].rowEnd ≤ L.nodes[L.nodes.length - 1].rowEnd := by
      by_cases hlast : i = L.nodes.length - 1
      · simp [hlast]
      · exact Nat.le_of_lt (L.rowEnd_lt_rowEnd_of_lt (by omega) (by omega))
    exact ⟨Nat.le_trans hstart hlo, Nat.lt_of_lt_of_le hhi hend⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨i, hi, _⟩ := L.existsUnique_node_of_mem_span hne hlo hhi
    exact ⟨L.nodes[i.val], List.getElem_mem i.isLt, hi⟩

/-- **Consistency of a Lateral (`main.tex:275`)**: `L` is *consistent* with a main structure whose
active width at row `r` is `rowWidth r` if every node's `widthBound` upper-bounds `rowWidth r` on
every row `r` in that node's range. -/
def IsConsistent (L : Lateral) (rowWidth : ℕ → ℕ) : Prop :=
  ∀ nd ∈ L.nodes, ∀ r ∈ nd.rowRange, rowWidth r ≤ nd.widthBound

theorem isConsistent_iff {L : Lateral} {rowWidth : ℕ → ℕ} :
    L.IsConsistent rowWidth ↔ ∀ nd ∈ L.nodes, ∀ r ∈ nd.rowRange, rowWidth r ≤ nd.widthBound := by
  rfl

theorem isConsistent_empty (rowWidth : ℕ → ℕ) : empty.IsConsistent rowWidth := by
  intro nd hnd
  cases hnd

/-- Consistency is antitone in the main structure's row-width function. -/
theorem IsConsistent.mono_rowWidth {L : Lateral} {w₁ w₂ : ℕ → ℕ}
    (h : L.IsConsistent w₂) (hle : ∀ r, w₁ r ≤ w₂ r) :
    L.IsConsistent w₁ :=
  fun nd hnd r hr ↦ Nat.le_trans (hle r) (h nd hnd r hr)

/-- End row of the final node of a nonempty `Lateral` (or `0` when empty). -/
def nextRowStart (L : Lateral) : ℕ :=
  match L.nodes.getLast? with
  | some nd => nd.rowEnd
  | none => 0

theorem nextRowStart_eq_getLast (L : Lateral) (hne : 0 < L.nodes.length) :
    L.nextRowStart = L.nodes[L.nodes.length - 1].rowEnd := by
  unfold nextRowStart
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : L.nodes.length - 1 < _)]

/-- Append a new adjacent window `[L.nextRowStart, L.nextRowStart + depth)` with width bound
`widthBound` to the end of `L` (`main.tex:275`). -/
def appendWindow (L : Lateral) (depth widthBound : ℕ) (hd : 0 < depth) : Lateral where
  nodes := L.nodes ++ [⟨L.nextRowStart, L.nextRowStart + depth, widthBound, by omega⟩]
  adjacent := by
    rw [List.isChain_iff_getElem]
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j + 1 < L.nodes.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (List.isChain_iff_getElem.mp L.adjacent) j hlt
    · have hjeq : j + 1 = L.nodes.length := by omega
      have hjlt : j < L.nodes.length := by omega
      rw [List.getElem_append_left hjlt, List.getElem_append_right (by omega)]
      have hlast : L.nextRowStart = L.nodes[j].rowEnd := by
        unfold nextRowStart
        rw [List.getLast?_eq_getElem?]
        have hidx : L.nodes.length - 1 = j := by omega
        rw [hidx, List.getElem?_eq_getElem hjlt]
      simp [hlast]

@[simp]
theorem nodes_appendWindow (L : Lateral) (depth widthBound : ℕ) (hd : 0 < depth) :
    (L.appendWindow depth widthBound hd).nodes =
      L.nodes ++ [⟨L.nextRowStart, L.nextRowStart + depth, widthBound, by omega⟩] := by
  rfl

/-- Appending a new window whose width bound covers `rowWidth` on `[nextRowStart, nextRowStart +
depth)` preserves `Lateral` consistency. -/
theorem appendWindow_isConsistent {L : Lateral} {rowWidth : ℕ → ℕ}
    (hL : L.IsConsistent rowWidth) {depth widthBound : ℕ} (hd : 0 < depth)
    (hnew : ∀ r, L.nextRowStart ≤ r → r < L.nextRowStart + depth → rowWidth r ≤ widthBound) :
    (L.appendWindow depth widthBound hd).IsConsistent rowWidth := by
  intro nd hnd r hr
  simp only [nodes_appendWindow, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with hmem | rfl
  · exact hL nd hmem r hr
  · exact hnew r hr.1 hr.2

/-- Widen the `i`-th node of `L` to `max (L.nodes[i].widthBound) w`, preserving row ranges and
adjacency. -/
def widenNode (L : Lateral) (i : ℕ) (w : ℕ) : Lateral where
  nodes := L.nodes.modify i (fun nd ↦ nd.widen w)
  adjacent := by
    rw [List.isChain_iff_getElem]
    intro j hj
    rw [List.length_modify] at hj
    have hchain := (List.isChain_iff_getElem.mp L.adjacent) j hj
    simp only [List.getElem_modify]
    split <;> split <;> simpa using hchain

/-- Widening a node preserves consistency on all existing rows and covers any row width `≤ w` on
the widened node. -/
theorem widenNode_isConsistent {L : Lateral} {rowWidth : ℕ → ℕ}
    (hL : L.IsConsistent rowWidth) (i w : ℕ) :
    (L.widenNode i w).IsConsistent rowWidth := by
  intro nd hnd r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnd
  have hj' : j < L.nodes.length := by simpa [widenNode] using hj
  simp only [widenNode, List.getElem_modify] at hr ⊢
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, LateralNode.widen_rowRange, LateralNode.widen_widthBound] at hr ⊢
    exact Nat.le_trans (hL L.nodes[i] (List.getElem_mem hj') r hr) (le_max_left _ _)
  · simp only [hij, ↓reduceIte] at hr ⊢
    exact hL L.nodes[j] (List.getElem_mem hj') r hr

/-! ### Non-Degenerate Positive and Negative Witnesses -/

/-- Non-degenerate witness: a 3-node elastic `Lateral` spanning rows `[0, 7)` with varying depths
`(2, 3, 2)` and widths `(2, 4, 3)` is consistent with a non-constant main-structure row-width
profile, and its nodes partition `[0, 7)` disjointly. -/
theorem exists_consistent_elastic_lateral_witness :
    ∃ (L : Lateral) (rowWidth : ℕ → ℕ),
      L.nodes.length = 3 ∧
      L.coveredRows = { r | 0 ≤ r ∧ r < 7 } ∧
      L.IsConsistent rowWidth ∧
      rowWidth 0 = 2 ∧ rowWidth 3 = 4 ∧ rowWidth 6 = 3 := by
  let L0 := singleton 0 2 2 (by omega)
  let L1 := L0.appendWindow 3 4 (by omega)
  let L2 := L1.appendWindow 2 3 (by omega)
  let rwFn : ℕ → ℕ := fun r ↦ if r < 2 then 2 else if r < 5 then 4 else 3
  refine ⟨L2, rwFn, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simpa [L2, L1, L0, appendWindow, nextRowStart, singleton] using
      L2.coveredRows_eq_Ico (by decide)
  · intro nd hnd r hr
    simp only [L2, L1, L0, nodes_appendWindow, nodes_singleton, nextRowStart,
      List.cons_append, List.nil_append, List.getLast?_cons_cons, List.getLast?_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hnd
    rw [LateralNode.mem_rowRange_iff] at hr
    rcases hnd with rfl | rfl | rfl <;> dsimp only [rwFn] at hr ⊢
    · have h1 : r < 2 := by omega
      simp [h1]
    · have h1 : ¬ r < 2 := by omega
      have h2 : r < 5 := by omega
      simp [h1, h2]
    · have h1 : ¬ r < 2 := by omega
      have h2 : ¬ r < 5 := by omega
      simp [h1, h2]

/-- Sharpness witness: if a row's actual width exceeds its covering `Lateral` node's width bound,
the `Lateral` is not consistent. -/
theorem exists_inconsistent_lateral_witness :
    ∃ (L : Lateral) (rowWidth : ℕ → ℕ),
      L.nodes.length = 2 ∧ ¬ L.IsConsistent rowWidth := by
  let L0 := singleton 0 2 2 (by omega)
  let L1 := L0.appendWindow 2 3 (by omega)
  refine ⟨L1, fun _ ↦ 4, rfl, ?_⟩
  intro hcon
  have hmem : (⟨0, 2, 2, by omega⟩ : LateralNode) ∈ L1.nodes := by
    simp [L1, L0]
  have hr : 0 ∈ (⟨0, 2, 2, by omega⟩ : LateralNode).rowRange := by
    rw [LateralNode.mem_rowRange_iff]
    dsimp only
    omega
  have hle := hcon ⟨0, 2, 2, by omega⟩ hmem 0 hr
  dsimp only at hle
  omega

end Lateral

end Papers.arxiv_2403_13644

end
