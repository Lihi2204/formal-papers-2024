module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.BiSC
public import TauCeti.Combinatorics.Young.RSK

import Mathlib.Data.Finset.Max
import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Canonical RSK Shapes and Atkinson's Hook-Shaped RSK Theorem

Formalization in Lean under standard Lean axioms of the RSK diagram definitions, shape
avoidance, and the hook-shaped RSK characterization from Section 2.3 ("Forbidden shapes in Young
tableaux") of Ulfarsson's BiSC paper (`arXiv:2411.17778v1`):

1. **Canonical RSK shape and shape avoidance**: defines `rskDiagram` via `TauCeti.rsk`, bridges its
   row lengths and cell membership to `(TauCeti.robinsonSchensted (List.ofFn π.perm)).1`, defines
   `AvoidsDiagramShape`, `youngHook22` `(2, 2)`, and `youngShape32` `(3, 2)`, and proves
   `IsHookShapedRSK π ↔ AvoidsDiagramShape π youngHook22`.
2. **Atkinson's hook-shaped RSK theorem and `BiSC` verification**: defines `hookMesh1`–`hookMesh4`
   and `hookMeshBasis`, proves for all `π : FinPerm` that hook-shaped RSK tableaux, four-quadrant
   pivoted decompositions (`IsPivoted`), and avoidance of `hookMeshBasis` are equivalent, proves
   basis minimality (`isMeshBasis_hookMeshBasis`), and verifies
   `biscOnSet {π | IsHookShapedRSK π} 5 4 = hookMeshBasis`.

## Main declarations

- `evalRS`, `evalRS_eq`, `rskDiagram`, `AvoidsDiagramShape`, `youngHook22`, `youngShape32`,
  `IsHookShapedRSK`, `isHookShapedRSK_iff_avoidsDiagramShape_youngHook22`.
- `hookMesh1`, `hookMesh2`, `hookMesh3`, `hookMesh4`, `hookMeshBasis`, `mem_hookMeshBasis_iff`,
  `quadFun`, `quadEmb`, `eq_quadEmb_of_len_four`, `fst_gridBox_quadEmb`, `snd_gridBox_quadEmb`,
  `subpermAt_quadEmb_eq`, `isMeshOccurrence_box22_iff`, `idxFinset_of_pairwise_sublist`.
- `IsValidPivot`, `IsPivoted`, `isPivoted_iff_avoids_hookMeshBasis`,
  `isHookShapedRSK_iff_avoids_hookMeshBasis`,
  `avoidsDiagramShape_youngHook22_iff_avoids_hookMeshBasis`, `isMeshBasis_hookMeshBasis`,
  `isHookShapedRSKBool`, `biscOnSet_hookShapedRSK_five_four`.

## Source correspondence

- `bisc_subm.tex` Section 2.3, lines 544–561: `rskDiagram`, `hookMeshBasis`,
  `isHookShapedRSK_iff_avoids_hookMeshBasis`, `biscOnSet_hookShapedRSK_five_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

open scoped List

/-! ### 1. Canonical RSK Diagram, Shape Avoidance, and Hook-Shaped Tableaux -/

/-- Computable single-row Schensted bumping mirror used for kernel `decide` evaluation. -/
def evalBump {α : Type*} [LinearOrder α] (x : α) : List α → List α × Option α
  | [] => ([x], none)
  | y :: row => if x < y then (x :: row, some y) else
      let res := evalBump x row; (y :: res.1, res.2)

private lemma evalBump_eq {α : Type*} [LinearOrder α] (x : α) (row : List α) :
    evalBump x row = TauCeti.rowBump x row := by
  induction row with
  | nil => exact (TauCeti.rowBump_nil x).symm
  | cons y row ih => rw [evalBump, TauCeti.rowBump_cons, ih]

/-- Computable Schensted row-insertion mirror used for kernel `decide` evaluation. -/
def evalInsert {α : Type*} [LinearOrder α] (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | row :: rows => let res := evalBump x row; res.1 :: res.2.elim rows (evalInsert · rows)

private lemma evalInsert_eq {α : Type*} [LinearOrder α] (x : α) (rows : List (List α)) :
    evalInsert x rows = TauCeti.rowInsert x rows := by
  induction rows generalizing x with
  | nil => exact (TauCeti.rowInsert_nil x).symm
  | cons row rows ih =>
    dsimp [evalInsert]; rw [evalBump_eq]
    cases h : (TauCeti.rowBump x row).2 with
    | none => exact (TauCeti.rowInsert_cons_of_eq_none rows h).symm
    | some y =>
      change (TauCeti.rowBump x row).1 :: evalInsert y rows = TauCeti.rowInsert x (row :: rows)
      rw [ih y, TauCeti.rowInsert_cons_of_eq_some rows h]

/-- Computable insertion-tableau row list matching `(TauCeti.robinsonSchensted w).1`. -/
def evalRS {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  w.foldl (fun rows x ↦ evalInsert x rows) []

/-- `evalRS w` equals the first component of `TauCeti.robinsonSchensted w`. -/
theorem evalRS_eq {α : Type*} [LinearOrder α] (w : List α) :
    evalRS w = (TauCeti.robinsonSchensted w).1 := by
  induction w using List.reverseRecOn with
  | nil => exact congrArg Prod.fst TauCeti.robinsonSchensted_nil.symm
  | append_singleton w x ih =>
    dsimp [evalRS]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change evalInsert x (evalRS w) = (TauCeti.robinsonSchensted (w ++ [x])).1
    rw [ih, evalInsert_eq, TauCeti.robinsonSchensted_append_singleton]

/-- The common Young diagram shape of the RSK tableaux of `π` under `TauCeti.rsk`. -/
noncomputable def rskDiagram (π : FinPerm) : YoungDiagram :=
  YoungDiagram.ofPartition (TauCeti.rsk π.len π.perm).1

theorem rskDiagram_def (π : FinPerm) :
    rskDiagram π = YoungDiagram.ofPartition (TauCeti.rsk π.len π.perm).1 := rfl

/-- The row lengths of `rskDiagram π` match the row lengths of the word-level insertion tableau. -/
theorem rowLens_rskDiagram (π : FinPerm) :
    (rskDiagram π).rowLens =
      (TauCeti.robinsonSchensted (List.ofFn π.perm)).1.map List.length :=
  Equiv.Perm.rowLens_ofPartition_rsk_apply π.perm

/-- `rskDiagram π` coincides with `List.tableauShape` of the word-level insertion tableau. -/
theorem rskDiagram_eq_tableauShape (π : FinPerm) :
    rskDiagram π =
      List.tableauShape (TauCeti.robinsonSchensted (List.ofFn π.perm)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst (List.ofFn π.perm)) := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, rowLens_rskDiagram,
    List.rowLens_tableauShape]

/-- Row `i` of `rskDiagram π` has length equal to row `i` of the word-level insertion tableau. -/
theorem rowLen_rskDiagram (π : FinPerm) (i : ℕ) :
    (rskDiagram π).rowLen i =
      (((TauCeti.robinsonSchensted (List.ofFn π.perm)).1).getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_rskDiagram]
  exact List.getD_map (TauCeti.robinsonSchensted (List.ofFn π.perm)).1 [] List.length

/-- Cell-membership characterization for `rskDiagram π` via the word-level insertion tableau. -/
@[simp, grind =] theorem mem_rskDiagram_iff (π : FinPerm) (i j : ℕ) :
    (i, j) ∈ rskDiagram π ↔
      j < (((TauCeti.robinsonSchensted (List.ofFn π.perm)).1).getD i []).length := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rskDiagram]

@[simp, grind =] theorem card_rskDiagram (π : FinPerm) : (rskDiagram π).card = π.len :=
  YoungDiagram.card_ofPartition _

@[simp] theorem rskDiagram_epsilon : rskDiagram epsilon = ⊥ := by
  ext ⟨i, j⟩; have h0 : List.ofFn epsilon.perm = [] := List.ofFn_zero
  rw [YoungDiagram.mem_cells, mem_rskDiagram_iff, h0, TauCeti.robinsonSchensted_nil]; simp

/-- `π` avoids the Young diagram shape `μ` when `¬ μ ≤ rskDiagram π`. -/
def AvoidsDiagramShape (π : FinPerm) (μ : YoungDiagram) : Prop := ¬ μ ≤ rskDiagram π

theorem avoidsDiagramShape_def (π : FinPerm) (μ : YoungDiagram) :
    AvoidsDiagramShape π μ ↔ ¬ μ ≤ rskDiagram π := Iff.rfl

@[simp, grind =] theorem avoidsDiagramShape_iff {π : FinPerm} {μ : YoungDiagram} :
    AvoidsDiagramShape π μ ↔ ¬ μ ≤ rskDiagram π := Iff.rfl

instance instDecidableRelAvoidsDiagramShape : DecidableRel AvoidsDiagramShape := fun π μ ↦
  let rows := evalRS ((List.finRange π.len).map π.perm)
  decidable_of_iff (¬ ∀ c ∈ μ.cells, c.2 < (rows.getD c.1 []).length)
    (not_congr ⟨fun h c hc ↦ (mem_rskDiagram_iff π c.1 c.2).mpr
      (by simpa [rows, evalRS_eq, List.ofFn_eq_map] using h c hc),
      fun h c hc ↦ by
        simpa [rows, evalRS_eq, List.ofFn_eq_map] using (mem_rskDiagram_iff π c.1 c.2).mp (h hc)⟩)

/-- The `2 × 2` square Young diagram `(2, 2)`. -/
def youngHook22 : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)
/-- The Young diagram `(3, 2)`. -/
def youngShape32 : YoungDiagram := YoungDiagram.ofRowLens [3, 2] (by decide)

@[simp] theorem cells_youngHook22 :
    youngHook22.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
@[simp] theorem card_youngHook22 : youngHook22.card = 4 := by decide
@[simp] theorem cells_youngShape32 :
    youngShape32.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by decide
@[simp] theorem card_youngShape32 : youngShape32.card = 5 := by decide

/-- `π` has hook-shaped RSK tableaux when every cell `(i, j) ∈ rskDiagram π` satisfies
`i = 0 ∨ j = 0`. -/
def IsHookShapedRSK (π : FinPerm) : Prop :=
  ∀ i j : ℕ, (i, j) ∈ rskDiagram π → i = 0 ∨ j = 0

theorem isHookShapedRSK_def (π : FinPerm) :
    IsHookShapedRSK π ↔ ∀ i j : ℕ, (i, j) ∈ rskDiagram π → i = 0 ∨ j = 0 := Iff.rfl

/-- `π` has hook-shaped RSK tableaux if and only if `(1, 1) ∉ rskDiagram π`. -/
theorem isHookShapedRSK_iff_not_mem (π : FinPerm) :
    IsHookShapedRSK π ↔ (1, 1) ∉ rskDiagram π := by
  refine ⟨fun h h11 ↦ by rcases h 1 1 h11 with h0 | h0 <;> omega, fun h11 i j hij ↦ ?_⟩
  by_contra hne; push Not at hne
  exact h11 ((rskDiagram π).up_left_mem (Nat.one_le_iff_ne_zero.mpr hne.1)
    (Nat.one_le_iff_ne_zero.mpr hne.2) hij)

instance instDecidablePredIsHookShapedRSK : DecidablePred IsHookShapedRSK := fun π ↦
  decidable_of_iff (¬ 1 < ((evalRS ((List.finRange π.len).map π.perm)).getD 1 []).length)
    (by rw [isHookShapedRSK_iff_not_mem, mem_rskDiagram_iff, ← evalRS_eq, List.ofFn_eq_map])

/-- Having hook-shaped RSK tableaux is equivalent to avoiding the `2 × 2` diagram shape `(2, 2)`. -/
theorem isHookShapedRSK_iff_avoidsDiagramShape_youngHook22 (π : FinPerm) :
    IsHookShapedRSK π ↔ AvoidsDiagramShape π youngHook22 := by
  rw [isHookShapedRSK_iff_not_mem, avoidsDiagramShape_iff]
  refine not_congr ⟨fun h11 c hc ↦ ?_, fun hle ↦ hle (by decide : (1, 1) ∈ youngHook22)⟩
  have hc' : c ∈ youngHook22.cells := hc
  rw [cells_youngHook22] at hc'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
  rcases hc' with rfl | rfl | rfl | rfl <;>
    exact (rskDiagram π).up_left_mem (by omega) (by omega) h11

/-! ### 2. Row-Zero Bumping Sequence, Pivots, and Atkinson's Hook-Shaped RSK Theorem -/

private def rowZeroAndBumped {α : Type*} [LinearOrder α] (w : List α) : List α × List α :=
  w.foldl (fun st x ↦ let res := TauCeti.rowBump x st.1; (res.1, st.2 ++ res.2.toList)) ([], [])

private def r0Of {α : Type*} [LinearOrder α] (w : List α) : List α := (rowZeroAndBumped w).1
private def bumpedSeq {α : Type*} [LinearOrder α] (w : List α) : List α := (rowZeroAndBumped w).2

@[simp] private lemma r0Of_nil {α : Type*} [LinearOrder α] : r0Of ([] : List α) = [] := rfl
@[simp] private lemma bumpedSeq_nil {α : Type*} [LinearOrder α] :
    bumpedSeq ([] : List α) = [] := rfl

private lemma r0Of_append_singleton {α : Type*} [LinearOrder α] (w : List α) (x : α) :
    r0Of (w ++ [x]) = (TauCeti.rowBump x (r0Of w)).1 := by simp [r0Of, rowZeroAndBumped]
private lemma bumpedSeq_append_singleton {α : Type*} [LinearOrder α] (w : List α) (x : α) :
    bumpedSeq (w ++ [x]) = bumpedSeq w ++ (TauCeti.rowBump x (r0Of w)).2.toList := by
  simp [bumpedSeq, r0Of, rowZeroAndBumped]

private lemma r0Of_eq_headD_robinsonSchensted {α : Type*} [LinearOrder α] (w : List α) :
    r0Of w = (TauCeti.robinsonSchensted w).1.headD [] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [r0Of_append_singleton, TauCeti.robinsonSchensted_append_singleton,
      TauCeti.headD_rowInsert, ih]

private lemma tail_robinsonSchensted_eq_bumpedSeq {α : Type*} [LinearOrder α] (w : List α) :
    (TauCeti.robinsonSchensted w).1.tail = (TauCeti.robinsonSchensted (bumpedSeq w)).1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    have htl : ∀ rows : List (List α), (TauCeti.rowInsert x rows).tail =
        (TauCeti.rowBump x (rows.headD [])).2.elim rows.tail (TauCeti.rowInsert · rows.tail) := by
      rintro (_ | ⟨row, tl⟩)
      · rw [TauCeti.rowInsert_nil, List.headD_nil, TauCeti.rowBump_nil]; rfl
      · cases h : (TauCeti.rowBump x row).2 with
        | none => rw [TauCeti.rowInsert_cons_of_eq_none tl h]; simp [h]
        | some y => rw [TauCeti.rowInsert_cons_of_eq_some tl h]; simp [h]
    rw [TauCeti.robinsonSchensted_append_singleton, htl, ← r0Of_eq_headD_robinsonSchensted, ih,
      bumpedSeq_append_singleton]
    cases (TauCeti.rowBump x (r0Of w)).2 <;> simp

private lemma perm_r0Of_append_bumpedSeq {α : Type*} [LinearOrder α] (w : List α) :
    (r0Of w ++ bumpedSeq w).Perm w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [r0Of_append_singleton, bumpedSeq_append_singleton]
    have h1 : ((TauCeti.rowBump x (r0Of w)).1 ++
        (bumpedSeq w ++ (TauCeti.rowBump x (r0Of w)).2.toList)).Perm
        (((TauCeti.rowBump x (r0Of w)).1 ++
          (TauCeti.rowBump x (r0Of w)).2.toList) ++ bumpedSeq w) := by
      rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    exact h1.trans (((TauCeti.rowBump_perm x (r0Of w)).append_right _).trans
      ((ih.cons x).trans (List.perm_append_singleton x w).symm))

private lemma nodup_r0Of_append_bumpedSeq {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.Nodup) : (r0Of w ++ bumpedSeq w).Nodup :=
  (perm_r0Of_append_bumpedSeq w).nodup_iff.mpr hw

private lemma nodup_bumpedSeq {α : Type*} [LinearOrder α] {w : List α} (hw : w.Nodup) :
    (bumpedSeq w).Nodup := (nodup_r0Of_append_bumpedSeq hw).of_append_right

private lemma sortedLT_r0Of {α : Type*} [LinearOrder α] {w : List α} (hw : w.Nodup) :
    (r0Of w).SortedLT := by
  have hle : (r0Of w).SortedLE := by
    rw [r0Of_eq_headD_robinsonSchensted]
    have ht := TauCeti.isTableauRows_robinsonSchensted_fst w
    cases h : (TauCeti.robinsonSchensted w).1 with
    | nil => exact List.sortedLE_nil
    | cons row rows => exact (List.isTableauRows_cons.mp (h ▸ ht)).2.1
  exact hle.sortedLT_of_nodup (nodup_r0Of_append_bumpedSeq hw).of_append_left

private lemma mem_r0Of_iff {α : Type*} [LinearOrder α] {w : List α} (hw : w.Nodup) (y : α) :
    y ∈ r0Of w ↔ y ∈ w ∧ y ∉ bumpedSeq w := by
  have hperm := perm_r0Of_append_bumpedSeq w
  have hdisj := (List.nodup_append.mp (nodup_r0Of_append_bumpedSeq hw)).2.2
  refine ⟨fun hy ↦ ⟨hperm.mem_iff.mp (List.mem_append_left _ hy), fun hb ↦ hdisj y hy y hb rfl⟩,
    fun ⟨hyw, hnb⟩ ↦ (List.mem_append.mp (hperm.mem_iff.mpr hyw)).resolve_right hnb⟩

private lemma bumpedSeq_prefix_append {α : Type*} [LinearOrder α] (u v : List α) :
    bumpedSeq u <+: bumpedSeq (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← List.append_assoc, bumpedSeq_append_singleton]; exact ih.trans (List.prefix_append _ _)

private lemma bumpedSeq_take_prefix_of_le {α : Type*} [LinearOrder α] (w : List α)
    {a b : ℕ} (hab : a ≤ b) : bumpedSeq (w.take a) <+: bumpedSeq (w.take b) := by
  have h : w.take a = (w.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  rw [h]; simpa only [List.take_append_drop] using
    bumpedSeq_prefix_append ((w.take b).take a) ((w.take b).drop a)

private lemma pairwise_gt_iff_not_exists_sortedLT_two {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Nodup) :
    l.Pairwise (· > ·) ↔ ¬ ∃ s, s <+ l ∧ s.SortedLT ∧ s.length = 2 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl; rw [List.pairwise_cons, ih hl.2]
    refine ⟨fun ⟨hall, hno⟩ ⟨s, hs, hsort, hlen⟩ ↦ ?_, fun hno ↦ ?_⟩
    · cases hs with
      | cons _ hs' => exact hno ⟨s, hs', hsort, hlen⟩
      | @cons_cons s' _ _ hs' =>
        rcases s' with _ | ⟨b, _ | _⟩ <;> simp at hlen
        rw [List.sortedLT_iff_pairwise] at hsort
        exact lt_asymm ((List.pairwise_cons.mp hsort).1 b (by simp))
          (hall b (hs'.subset (by simp)))
    · refine ⟨fun b hb ↦ ?_, fun ⟨s, hs, h1, h2⟩ ↦ hno ⟨s, .cons a hs, h1, h2⟩⟩
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · exact hlt
      · exact absurd hb hl.1
      · refine absurd ⟨[a, b], .cons_cons a (List.singleton_sublist.mpr hb), ?_, rfl⟩ hno
        rw [List.sortedLT_iff_pairwise]; simp [hgt]

private lemma isHookShapedRSK_iff_bumpedSeq_pairwise_gt (π : FinPerm) :
    IsHookShapedRSK π ↔ (bumpedSeq (List.ofFn π.perm)).Pairwise (· > ·) := by
  let w := List.ofFn π.perm
  have hw : w.Nodup := List.nodup_ofFn.mpr π.perm.injective
  have hbw : (bumpedSeq w).Nodup := nodup_bumpedSeq hw
  have hget1 : ∀ rows : List (List (Fin π.len)), rows.getD 1 [] = rows.tail.headD [] := by
    rintro (_ | ⟨_, _ | _⟩) <;> rfl
  have hex :=
    TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst _ hbw 2
  dsimp only [w] at hex
  rw [isHookShapedRSK_iff_not_mem, mem_rskDiagram_iff, hget1,
    tail_robinsonSchensted_eq_bumpedSeq, pairwise_gt_iff_not_exists_sortedLT_two hbw, hex]
  omega

/-- The classical pattern `2143` used in Atkinson's hook-shape basis. -/
def hookPerm2143 : FinPerm := ofOneLine [2, 1, 4, 3] (by decide) (by decide)
/-- The classical pattern `3412` used in Atkinson's hook-shape basis. -/
def hookPerm3412 : FinPerm := ofOneLine [3, 4, 1, 2] (by decide) (by decide)
/-- The classical pattern `3142` used in Atkinson's hook-shape basis. -/
def hookPerm3142 : FinPerm := ofOneLine [3, 1, 4, 2] (by decide) (by decide)
/-- The classical pattern `2413` used in Atkinson's hook-shape basis. -/
def hookPerm2413 : FinPerm := ofOneLine [2, 4, 1, 3] (by decide) (by decide)

/-- First hook-shape basis pattern: unshaded classical `2143`. -/
def hookMesh1 : MeshPattern := classicalMesh hookPerm2143
/-- Second hook-shape basis pattern: unshaded classical `3412`. -/
def hookMesh2 : MeshPattern := classicalMesh hookPerm3412
/-- Third hook-shape basis pattern: `(3142, {(2, 2)})`. -/
def hookMesh3 : MeshPattern := mkMesh hookPerm3142 [(2, 2)]
/-- Fourth hook-shape basis pattern: `(2413, {(2, 2)})`. -/
def hookMesh4 : MeshPattern := mkMesh hookPerm2413 [(2, 2)]
/-- The four-element mesh-pattern basis for permutations with hook-shaped RSK tableaux. -/
def hookMeshBasis : Finset MeshPattern := {hookMesh1, hookMesh2, hookMesh3, hookMesh4}

@[simp] theorem card_hookMeshBasis : hookMeshBasis.card = 4 := by decide

/-- Membership characterization for `hookMeshBasis`. -/
theorem mem_hookMeshBasis_iff {mp : MeshPattern} :
    mp ∈ hookMeshBasis ↔
      mp = hookMesh1 ∨ mp = hookMesh2 ∨ mp = hookMesh3 ∨ mp = hookMesh4 := by
  simp only [hookMeshBasis, Finset.mem_insert, Finset.mem_singleton]

/-- Index a 4-tuple of elements by `Fin 4`. -/
def quadFun {α : Type*} (x₀ x₁ x₂ x₃ : α) (r : Fin 4) : α :=
  if r.val = 0 then x₀ else if r.val = 1 then x₁ else if r.val = 2 then x₂ else x₃

/-- Order embedding `Fin 4 ↪o Fin n` selecting four strictly increasing indices. -/
def quadEmb {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂)
    (h₂₃ : i₂ < i₃) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (quadFun i₀ i₁ i₂ i₃) fun r₁ r₂ hr ↦ by
    change r₁.val < r₂.val at hr
    have a : i₀.val < i₁.val := h₀₁; have b : i₁.val < i₂.val := h₁₂
    have c : i₂.val < i₃.val := h₂₃
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp [quadFun] at * <;> change (_ : ℕ) < _ <;> omega

@[simp] private lemma quadEmb_zero {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h₀₁ : i₀ < i₁)
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) : quadEmb h₀₁ h₁₂ h₂₃ 0 = i₀ := rfl
@[simp] private lemma quadEmb_one {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h₀₁ : i₀ < i₁)
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) : quadEmb h₀₁ h₁₂ h₂₃ 1 = i₁ := rfl
@[simp] private lemma quadEmb_two {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h₀₁ : i₀ < i₁)
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) : quadEmb h₀₁ h₁₂ h₂₃ 2 = i₂ := rfl
@[simp] private lemma quadEmb_three {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} (h₀₁ : i₀ < i₁)
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) : quadEmb h₀₁ h₁₂ h₂₃ 3 = i₃ := rfl

private lemma card_fin4_filter (P : Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]; repeat rw [Finset.filter_insert]
  rw [Finset.filter_singleton]; split_ifs <;> simp

/-- First coordinate of `gridBox π (quadEmb h₀₁ h₁₂ h₂₃) z`. -/
theorem fst_gridBox_quadEmb {π : FinPerm} {i₀ i₁ i₂ i₃ z : Fin π.len}
    (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) :
    (gridBox π (quadEmb h₀₁ h₁₂ h₂₃) z).1.val =
      (if i₀ < z then 1 else 0) + (if i₁ < z then 1 else 0) +
      (if i₂ < z then 1 else 0) + (if i₃ < z then 1 else 0) := by
  rw [gridBox_fst_val, card_fin4_filter, quadEmb_zero, quadEmb_one, quadEmb_two, quadEmb_three]

/-- Second coordinate of `gridBox π (quadEmb h₀₁ h₁₂ h₂₃) z`. -/
theorem snd_gridBox_quadEmb {π : FinPerm} {i₀ i₁ i₂ i₃ z : Fin π.len}
    (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) :
    (gridBox π (quadEmb h₀₁ h₁₂ h₂₃) z).2.val =
      (if π.perm i₀ < π.perm z then 1 else 0) + (if π.perm i₁ < π.perm z then 1 else 0) +
      (if π.perm i₂ < π.perm z then 1 else 0) + (if π.perm i₃ < π.perm z then 1 else 0) := by
  rw [gridBox_snd_val, card_fin4_filter, quadEmb_zero, quadEmb_one, quadEmb_two, quadEmb_three]

/-- Every order embedding `Fin 4 ↪o Fin n` equals `quadEmb` on its values. -/
theorem eq_quadEmb_of_len_four {n : ℕ} (e : Fin 4 ↪o Fin n) :
    e = quadEmb (e.strictMono (by decide : (0 : Fin 4) < 1))
      (e.strictMono (by decide : (1 : Fin 4) < 2))
      (e.strictMono (by decide : (2 : Fin 4) < 3)) :=
  DFunLike.ext _ _ fun r ↦ by fin_cases r <;> rfl

private lemma univ_eq_of_chain4 {β : Type*} [LinearOrder β] {f : Fin 4 → β} {r₀ r₁ r₂ r₃ : Fin 4}
    (h₀₁ : f r₀ < f r₁) (h₁₂ : f r₁ < f r₂) (h₂₃ : f r₂ < f r₃) :
    ({r₀, r₁, r₂, r₃} : Finset (Fin 4)) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ((Finset.card_eq_four.mpr ?_).trans (Fintype.card_fin 4).symm)
  exact ⟨r₀, r₁, r₂, r₃, fun h ↦ (h ▸ h₀₁).false, fun h ↦ (h ▸ h₀₁.trans h₁₂).false,
    fun h ↦ (h ▸ (h₀₁.trans h₁₂).trans h₂₃).false, fun h ↦ (h ▸ h₁₂).false,
    fun h ↦ (h ▸ h₁₂.trans h₂₃).false, fun h ↦ (h ▸ h₂₃).false, rfl⟩

/-- Value-chain characterization of `π.subpermAt (quadEmb h₀₁ h₁₂ h₂₃) = ⟨4, σ⟩`. -/
theorem subpermAt_quadEmb_eq {π : FinPerm} {σ : Equiv.Perm (Fin 4)} {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : σ r₀ < σ r₁) (hp₁₂ : σ r₁ < σ r₂) (hp₂₃ : σ r₂ < σ r₃)
    {i₀ i₁ i₂ i₃ : Fin π.len} (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃)
    (hv₁ : π.perm (quadFun i₀ i₁ i₂ i₃ r₀) < π.perm (quadFun i₀ i₁ i₂ i₃ r₁))
    (hv₂ : π.perm (quadFun i₀ i₁ i₂ i₃ r₁) < π.perm (quadFun i₀ i₁ i₂ i₃ r₂))
    (hv₃ : π.perm (quadFun i₀ i₁ i₂ i₃ r₂) < π.perm (quadFun i₀ i₁ i₂ i₃ r₃)) :
    π.subpermAt (quadEmb h₀₁ h₁₂ h₂₃) = ⟨4, σ⟩ := by
  have hset := univ_eq_of_chain4 hp₀₁ hp₁₂ hp₂₃
  have hqe : ∀ r : Fin 4, quadFun i₀ i₁ i₂ i₃ r = quadEmb h₀₁ h₁₂ h₂₃ r := fun r ↦ by
    fin_cases r <;> rfl
  refine (flattenTuple_eq_of_isOrderIsomorphic (π := ⟨4, σ⟩)
    (π.perm.injective.comp (quadEmb h₀₁ h₁₂ h₂₃).injective) rfl fun a b ↦ ?_).symm
  have ha : a ∈ ({r₀, r₁, r₂, r₃} : Finset (Fin 4)) := hset.symm ▸ Finset.mem_univ a
  have hb : b ∈ ({r₀, r₁, r₂, r₃} : Finset (Fin 4)) := hset.symm ▸ Finset.mem_univ b
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  change σ a < σ b ↔ π.perm (quadEmb h₀₁ h₁₂ h₂₃ a) < π.perm (quadEmb h₀₁ h₁₂ h₂₃ b)
  simp only [← hqe]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [Fin.lt_def] at hp₀₁ hp₁₂ hp₂₃ hv₁ hv₂ hv₃ ⊢ <;> omega

private lemma containsClassical_four_iff {π p : FinPerm} (hp : p.len = 4) {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : p.perm (r₀.cast hp.symm) < p.perm (r₁.cast hp.symm))
    (hp₁₂ : p.perm (r₁.cast hp.symm) < p.perm (r₂.cast hp.symm))
    (hp₂₃ : p.perm (r₂.cast hp.symm) < p.perm (r₃.cast hp.symm)) :
    ContainsMesh π (classicalMesh p) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₀) < π.perm (quadFun i₀ i₁ i₂ i₃ r₁) ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₁) < π.perm (quadFun i₀ i₁ i₂ i₃ r₂) ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₂) < π.perm (quadFun i₀ i₁ i₂ i₃ r₃) := by
  rw [containsMesh_classicalMesh_iff, containsClassical_def]
  cases p with | mk m σ =>
    dsimp only at hp hp₀₁ hp₁₂ hp₂₃ ⊢; subst hp
    refine ⟨fun ⟨e, hsub⟩ ↦ ?_, fun ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃⟩ ↦
      ⟨quadEmb h₀₁ h₁₂ h₂₃, subpermAt_quadEmb_eq hp₀₁ hp₁₂ hp₂₃ h₀₁ h₁₂ h₂₃ hv₁ hv₂ hv₃⟩⟩
    have iso := isOrderIsomorphic_of_subpermAt_eq (p := ⟨4, σ⟩) e hsub
    have hqe : ∀ r : Fin 4, quadFun (e 0) (e 1) (e 2) (e 3) r = e r := fun r ↦ by
      fin_cases r <;> rfl
    exact ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide : (0 : Fin 4) < 1),
      e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3),
      by simpa [hqe] using (iso r₀ r₁).mpr hp₀₁,
      by simpa [hqe] using (iso r₁ r₂).mpr hp₁₂, by simpa [hqe] using (iso r₂ r₃).mpr hp₂₃⟩

private lemma between_of_chain4_sum {α : Type*} [LinearOrder α] {a b c d x : α}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (_hnb : b ≠ x) (hnc : c ≠ x) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) = 2 ↔ b < x ∧ x < c := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · by_contra hbx
    have h₂ : ¬ c < x := fun hc ↦ hbx (hbc.trans hc)
    have h₃ : ¬ d < x := fun hd ↦ hbx ((hbc.trans hcd).trans hd)
    simp only [hbx, h₂, h₃, ↓reduceIte] at h; split_ifs at h <;> omega
  · by_contra hxc
    have hcx : c < x := lt_of_le_of_ne (le_of_not_gt hxc) hnc
    simp only [(hab.trans hbc).trans hcx, hbc.trans hcx, hcx, ↓reduceIte] at h
    split_ifs at h <;> omega
  · simp only [hab.trans h₁, h₁, not_lt_of_gt h₂, not_lt_of_gt (h₂.trans hcd), ↓reduceIte]

/-- Characterization of occurrences of length-`4` patterns with only box `(2, 2)` shaded. -/
theorem isMeshOccurrence_box22_iff {π p : FinPerm} (hp : p.len = 4) {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : p.perm (r₀.cast hp.symm) < p.perm (r₁.cast hp.symm))
    (hp₁₂ : p.perm (r₁.cast hp.symm) < p.perm (r₂.cast hp.symm))
    (hp₂₃ : p.perm (r₂.cast hp.symm) < p.perm (r₃.cast hp.symm))
    (e : Fin p.len ↪o Fin π.len) :
    IsMeshOccurrence π (mkMesh p [(2, 2)]) e ↔
      π.subpermAt e = p ∧
        ∀ z : Fin π.len, e (Fin.cast hp.symm 1) < z → z < e (Fin.cast hp.symm 2) →
          ¬ (π.perm (e (r₁.cast hp.symm)) < π.perm z ∧
             π.perm z < π.perm (e (r₂.cast hp.symm))) := by
  refine (isMeshOccurrence_def π (mkMesh p [(2, 2)]) e).trans ?_
  cases p with | mk m σ =>
    dsimp only [patt_mkMesh] at hp hp₀₁ hp₁₂ hp₂₃ e ⊢; subst hp
    dsimp at hp₀₁ hp₁₂ hp₂₃ ⊢
    refine and_congr_right fun hsub ↦ ?_
    have iso := isOrderIsomorphic_of_subpermAt_eq (p := ⟨4, σ⟩) e hsub
    have h₀₁ : e 0 < e 1 := e.strictMono (by decide)
    have h₁₂ : e 1 < e 2 := e.strictMono (by decide)
    have h₂₃ : e 2 < e 3 := e.strictMono (by decide)
    have hv₁ := (iso r₀ r₁).mpr hp₀₁; have hv₂ := (iso r₁ r₂).mpr hp₁₂
    have hv₃ := (iso r₂ r₃).mpr hp₂₃; have hset := univ_eq_of_chain4 hp₀₁ hp₁₂ hp₂₃
    have hcard_P : ∀ (P : Fin 4 → Prop) [DecidablePred P], (Finset.univ.filter P).card =
        (if P r₀ then 1 else 0) + (if P r₁ then 1 else 0) +
        (if P r₂ then 1 else 0) + (if P r₃ then 1 else 0) := fun P _ ↦ by
      have := fun h : r₀ = r₁ ↦ (h ▸ hp₀₁).false
      have := fun h : r₀ = r₂ ↦ (h ▸ hp₀₁.trans hp₁₂).false
      have := fun h : r₀ = r₃ ↦ (h ▸ (hp₀₁.trans hp₁₂).trans hp₂₃).false
      have := fun h : r₁ = r₂ ↦ (h ▸ hp₁₂).false
      have := fun h : r₁ = r₃ ↦ (h ▸ hp₁₂.trans hp₂₃).false
      have := fun h : r₂ = r₃ ↦ (h ▸ hp₂₃).false
      rw [← hset]; repeat rw [Finset.filter_insert]
      rw [Finset.filter_singleton]; split_ifs <;> simp_all
    refine ⟨fun hocc z hz₁ hz₂ ⟨hzv₁, hzv₂⟩ ↦ ?_, fun hem z hne hmem ↦ ?_⟩
    · have hnez : ∀ r : Fin 4, e r ≠ z := fun r hEq ↦ by
        fin_cases r <;> [exact absurd hEq (ne_of_lt (h₀₁.trans hz₁));
          exact absurd hEq (ne_of_lt hz₁); exact absurd hEq (ne_of_gt hz₂);
          exact absurd hEq (ne_of_gt (hz₂.trans h₂₃))]
      refine hocc z hnez ((mem_shading_mkMesh (p := ⟨4, σ⟩) (boxes := [(2, 2)])
        (box := gridBox π e z)).mpr (List.mem_singleton.mpr (Prod.ext ?_ ?_)))
      · rw [eq_quadEmb_of_len_four e, fst_gridBox_quadEmb h₀₁ h₁₂ h₂₃]
        exact (between_of_chain4_sum h₀₁ h₁₂ h₂₃ (hnez 1) (hnez 2)).mpr ⟨hz₁, hz₂⟩
      · rw [gridBox_snd_val, hcard_P]
        exact (between_of_chain4_sum hv₁ hv₂ hv₃ (fun h ↦ hnez r₁ (π.perm.injective h))
          (fun h ↦ hnez r₂ (π.perm.injective h))).mpr ⟨hzv₁, hzv₂⟩
    · rcases Prod.mk.inj (List.mem_singleton.mp ((mem_shading_mkMesh (p := ⟨4, σ⟩)
        (boxes := [(2, 2)]) (box := gridBox π e z)).mp hmem)) with ⟨hfst, hsnd⟩
      rw [eq_quadEmb_of_len_four e, fst_gridBox_quadEmb h₀₁ h₁₂ h₂₃] at hfst
      rw [gridBox_snd_val, hcard_P] at hsnd
      have hz_pos := (between_of_chain4_sum h₀₁ h₁₂ h₂₃ (hne 1) (hne 2)).mp hfst
      exact hem z hz_pos.1 hz_pos.2 ((between_of_chain4_sum hv₁ hv₂ hv₃
        (fun h ↦ hne r₁ (π.perm.injective h)) (fun h ↦ hne r₂ (π.perm.injective h))).mp hsnd)

private lemma containsMesh_box22_iff {π p : FinPerm} (hp : p.len = 4) {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : p.perm (r₀.cast hp.symm) < p.perm (r₁.cast hp.symm))
    (hp₁₂ : p.perm (r₁.cast hp.symm) < p.perm (r₂.cast hp.symm))
    (hp₂₃ : p.perm (r₂.cast hp.symm) < p.perm (r₃.cast hp.symm)) :
    ContainsMesh π (mkMesh p [(2, 2)]) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₀) < π.perm (quadFun i₀ i₁ i₂ i₃ r₁) ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₁) < π.perm (quadFun i₀ i₁ i₂ i₃ r₂) ∧
        π.perm (quadFun i₀ i₁ i₂ i₃ r₂) < π.perm (quadFun i₀ i₁ i₂ i₃ r₃) ∧
        ∀ z : Fin π.len, i₁ < z → z < i₂ →
          ¬ (π.perm (quadFun i₀ i₁ i₂ i₃ r₁) < π.perm z ∧
             π.perm z < π.perm (quadFun i₀ i₁ i₂ i₃ r₂)) := by
  rw [containsMesh_def]
  cases p with | mk m σ =>
    dsimp only [patt_mkMesh] at hp hp₀₁ hp₁₂ hp₂₃ ⊢; subst hp
    dsimp at hp₀₁ hp₁₂ hp₂₃ ⊢
    refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃, hem⟩ ↦ ?_⟩
    · let e₄ : Fin 4 ↪o Fin π.len := e
      rcases (isMeshOccurrence_box22_iff (p := ⟨4, σ⟩) rfl hp₀₁ hp₁₂ hp₂₃ e₄).mp he with
        ⟨hsub, hem⟩
      have iso := isOrderIsomorphic_of_subpermAt_eq (p := ⟨4, σ⟩) e₄ hsub
      have hqe : ∀ r : Fin 4, quadFun (e₄ 0) (e₄ 1) (e₄ 2) (e₄ 3) r = e₄ r := fun r ↦ by
        fin_cases r <;> rfl
      exact ⟨e₄ 0, e₄ 1, e₄ 2, e₄ 3, e₄.strictMono (by decide : (0 : Fin 4) < 1),
        e₄.strictMono (by decide : (1 : Fin 4) < 2), e₄.strictMono (by decide : (2 : Fin 4) < 3),
        by simpa [hqe] using (iso r₀ r₁).mpr hp₀₁, by simpa [hqe] using (iso r₁ r₂).mpr hp₁₂,
        by simpa [hqe] using (iso r₂ r₃).mpr hp₂₃, by simpa [hqe] using hem⟩
    · have hqe : ∀ r : Fin 4, quadEmb h₀₁ h₁₂ h₂₃ r = quadFun i₀ i₁ i₂ i₃ r := fun r ↦ by
        fin_cases r <;> rfl
      exact ⟨quadEmb h₀₁ h₁₂ h₂₃,
        (isMeshOccurrence_box22_iff (p := ⟨4, σ⟩) rfl hp₀₁ hp₁₂ hp₂₃ _).mpr
          ⟨subpermAt_quadEmb_eq hp₀₁ hp₁₂ hp₂₃ h₀₁ h₁₂ h₂₃ hv₁ hv₂ hv₃,
           fun z hz₁ hz₂ ↦ by simpa [hqe] using hem z hz₁ hz₂⟩⟩

private lemma containsMesh_hookMesh1_iff (π : FinPerm) :
    ContainsMesh π hookMesh1 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₁ < π.perm i₀ ∧ π.perm i₀ < π.perm i₃ ∧ π.perm i₃ < π.perm i₂ :=
  containsClassical_four_iff (p := hookPerm2143) rfl (r₀ := 1) (r₁ := 0) (r₂ := 3) (r₃ := 2)
    (by decide) (by decide) (by decide)

private lemma containsMesh_hookMesh2_iff (π : FinPerm) :
    ContainsMesh π hookMesh2 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₂ < π.perm i₃ ∧ π.perm i₃ < π.perm i₀ ∧ π.perm i₀ < π.perm i₁ :=
  containsClassical_four_iff (p := hookPerm3412) rfl (r₀ := 2) (r₁ := 3) (r₂ := 0) (r₃ := 1)
    (by decide) (by decide) (by decide)

private lemma containsMesh_hookMesh3_iff (π : FinPerm) :
    ContainsMesh π hookMesh3 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₁ < π.perm i₃ ∧ π.perm i₃ < π.perm i₀ ∧ π.perm i₀ < π.perm i₂ ∧
        ∀ z : Fin π.len, i₁ < z → z < i₂ → ¬ (π.perm i₃ < π.perm z ∧ π.perm z < π.perm i₀) :=
  containsMesh_box22_iff (p := hookPerm3142) rfl (r₀ := 1) (r₁ := 3) (r₂ := 0) (r₃ := 2)
    (by decide) (by decide) (by decide)

private lemma containsMesh_hookMesh4_iff (π : FinPerm) :
    ContainsMesh π hookMesh4 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₂ < π.perm i₀ ∧ π.perm i₀ < π.perm i₃ ∧ π.perm i₃ < π.perm i₁ ∧
        ∀ z : Fin π.len, i₁ < z → z < i₂ → ¬ (π.perm i₀ < π.perm z ∧ π.perm z < π.perm i₃) :=
  containsMesh_box22_iff (p := hookPerm2413) rfl (r₀ := 2) (r₁ := 0) (r₂ := 3) (r₃ := 1)
    (by decide) (by decide) (by decide)

/-- Position `p : Fin π.len` is a four-quadrant pivot of `π` when the lower-left and upper-right
quadrants around `(p, π.perm p)` are strictly increasing while the upper-left and lower-right
quadrants are strictly decreasing. -/
def IsValidPivot (π : FinPerm) (p : Fin π.len) : Prop :=
  (∀ i j : Fin π.len, i < j → j < p → π.perm i < π.perm p → π.perm j < π.perm p →
    π.perm i < π.perm j) ∧
  (∀ i j : Fin π.len, p < i → i < j → π.perm p < π.perm i → π.perm p < π.perm j →
    π.perm i < π.perm j) ∧
  (∀ i j : Fin π.len, i < j → j < p → π.perm p < π.perm i → π.perm p < π.perm j →
    π.perm j < π.perm i) ∧
  (∀ i j : Fin π.len, p < i → i < j → π.perm i < π.perm p → π.perm j < π.perm p →
    π.perm j < π.perm i)

/-- A finite permutation `π` is four-quadrant pivoted when it is empty or admits a pivot `p`. -/
def IsPivoted (π : FinPerm) : Prop := π.len = 0 ∨ ∃ p : Fin π.len, IsValidPivot π p

private def inIncArm (π : FinPerm) (p i : Fin π.len) : Prop :=
  i = p ∨ (i < p ∧ π.perm i < π.perm p) ∨ (p < i ∧ π.perm p < π.perm i)
private def inDecArm (π : FinPerm) (p i : Fin π.len) : Prop :=
  i = p ∨ (i < p ∧ π.perm p < π.perm i) ∨ (p < i ∧ π.perm i < π.perm p)

private lemma inIncArm_or_inDecArm (π : FinPerm) (p i : Fin π.len) :
    inIncArm π p i ∨ inDecArm π p i := by
  rcases lt_trichotomy i p with hip | rfl | hpi
  · rcases lt_trichotomy (π.perm i) (π.perm p) with hv | hv | hv <;>
      [exact Or.inl (Or.inr (Or.inl ⟨hip, hv⟩)); exact absurd (π.perm.injective hv) hip.ne;
       exact Or.inr (Or.inr (Or.inl ⟨hip, hv⟩))]
  · exact Or.inl (Or.inl rfl)
  · rcases lt_trichotomy (π.perm i) (π.perm p) with hv | hv | hv <;>
      [exact Or.inr (Or.inr (Or.inr ⟨hpi, hv⟩)); exact absurd (π.perm.injective hv) hpi.ne';
       exact Or.inl (Or.inr (Or.inr ⟨hpi, hv⟩))]

private lemma strictMono_inIncArm {π : FinPerm} {p : Fin π.len} (hp : IsValidPivot π p)
    {i j : Fin π.len} (hi : inIncArm π p i) (hj : inIncArm π p j) (hij : i < j) :
    π.perm i < π.perm j := by
  rcases hp with ⟨hq3, hq1, _, _⟩
  rcases hi with rfl | ⟨hip, hvi⟩ | ⟨hpi, hvi⟩ <;> rcases hj with rfl | ⟨hjp, hvj⟩ | ⟨_, hvj⟩ <;>
    first | exact hvj | exact hvi | exact hq3 i j hij hjp hvi hvj | exact hvi.trans hvj |
      exact hq1 i j hpi hij hvi hvj | (simp only [Fin.lt_def] at *; omega)

private lemma strictAnti_inDecArm {π : FinPerm} {p : Fin π.len} (hp : IsValidPivot π p)
    {i j : Fin π.len} (hi : inDecArm π p i) (hj : inDecArm π p j) (hij : i < j) :
    π.perm j < π.perm i := by
  rcases hp with ⟨_, _, hq2, hq4⟩
  rcases hi with rfl | ⟨hip, hvi⟩ | ⟨hpi, hvi⟩ <;> rcases hj with rfl | ⟨hjp, hvj⟩ | ⟨_, hvj⟩ <;>
    first | exact hvj | exact hvi | exact hq2 i j hij hjp hvi hvj | exact hvj.trans hvi |
      exact hq4 i j hpi hij hvi hvj | (simp only [Fin.lt_def] at *; omega)

private lemma avoids_hookMeshBasis_of_isPivoted {π : FinPerm} (hpiv : IsPivoted π) :
    ∀ mp ∈ hookMeshBasis, AvoidsMesh π mp := by
  intro mp hmp
  rcases hpiv with hzero | ⟨p, hq3, hq1, hq2, hq4⟩
  · intro hc; have hle := hc.len_le
    simp only [hookMeshBasis, Finset.mem_insert, Finset.mem_singleton] at hmp
    rcases hmp with rfl | rfl | rfl | rfl <;>
      simp [hookMesh1, hookMesh2, hookMesh3, hookMesh4, hookPerm2143, hookPerm3412,
        hookPerm3142, hookPerm2413, hzero] at hle
  have hp' : IsValidPivot π p := ⟨hq3, hq1, hq2, hq4⟩
  have hpI : inIncArm π p p := Or.inl rfl; have hpD : inDecArm π p p := Or.inl rfl
  simp only [hookMeshBasis, Finset.mem_insert, Finset.mem_singleton] at hmp
  rcases hmp with rfl | rfl | rfl | rfl
  · rw [avoidsMesh_iff, containsMesh_hookMesh1_iff]
    rintro ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃⟩
    obtain ⟨d₁, hd₁_eq, hd₁D⟩ : ∃ d₁, (d₁ = i₀ ∨ d₁ = i₁) ∧ inDecArm π p d₁ := by
      rcases inIncArm_or_inDecArm π p i₀ with h0 | h0
      · exact ⟨i₁, Or.inr rfl, (inIncArm_or_inDecArm π p i₁).resolve_left fun h1 ↦
          not_lt_of_gt hv₁ (strictMono_inIncArm hp' h0 h1 h₀₁)⟩
      · exact ⟨i₀, Or.inl rfl, h0⟩
    obtain ⟨d₂, hd₂_eq, hd₂D⟩ : ∃ d₂, (d₂ = i₂ ∨ d₂ = i₃) ∧ inDecArm π p d₂ := by
      rcases inIncArm_or_inDecArm π p i₂ with h2 | h2
      · exact ⟨i₃, Or.inr rfl, (inIncArm_or_inDecArm π p i₃).resolve_left fun h3 ↦
          not_lt_of_gt hv₃ (strictMono_inIncArm hp' h2 h3 h₂₃)⟩
      · exact ⟨i₂, Or.inl rfl, h2⟩
    rcases hd₁_eq with rfl | rfl <;> rcases hd₂_eq with rfl | rfl
    · exact lt_asymm (hv₂.trans hv₃) (strictAnti_inDecArm hp' hd₁D hd₂D (h₀₁.trans h₁₂))
    · exact lt_asymm hv₂ (strictAnti_inDecArm hp' hd₁D hd₂D ((h₀₁.trans h₁₂).trans h₂₃))
    · exact lt_asymm ((hv₁.trans hv₂).trans hv₃) (strictAnti_inDecArm hp' hd₁D hd₂D h₁₂)
    · exact lt_asymm (hv₁.trans hv₂) (strictAnti_inDecArm hp' hd₁D hd₂D (h₁₂.trans h₂₃))
  · rw [avoidsMesh_iff, containsMesh_hookMesh2_iff]
    rintro ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃⟩
    obtain ⟨u₁, hu₁_eq, hu₁I⟩ : ∃ u₁, (u₁ = i₀ ∨ u₁ = i₁) ∧ inIncArm π p u₁ := by
      rcases inIncArm_or_inDecArm π p i₀ with h0 | h0
      · exact ⟨i₀, Or.inl rfl, h0⟩
      · exact ⟨i₁, Or.inr rfl, (inIncArm_or_inDecArm π p i₁).resolve_right fun h1 ↦
          not_lt_of_gt hv₃ (strictAnti_inDecArm hp' h0 h1 h₀₁)⟩
    obtain ⟨u₂, hu₂_eq, hu₂I⟩ : ∃ u₂, (u₂ = i₂ ∨ u₂ = i₃) ∧ inIncArm π p u₂ := by
      rcases inIncArm_or_inDecArm π p i₂ with h2 | h2
      · exact ⟨i₂, Or.inl rfl, h2⟩
      · exact ⟨i₃, Or.inr rfl, (inIncArm_or_inDecArm π p i₃).resolve_right fun h3 ↦
          not_lt_of_gt hv₁ (strictAnti_inDecArm hp' h2 h3 h₂₃)⟩
    rcases hu₁_eq with rfl | rfl <;> rcases hu₂_eq with rfl | rfl
    · exact lt_asymm (hv₁.trans hv₂) (strictMono_inIncArm hp' hu₁I hu₂I (h₀₁.trans h₁₂))
    · exact lt_asymm hv₂ (strictMono_inIncArm hp' hu₁I hu₂I ((h₀₁.trans h₁₂).trans h₂₃))
    · exact lt_asymm ((hv₁.trans hv₂).trans hv₃) (strictMono_inIncArm hp' hu₁I hu₂I h₁₂)
    · exact lt_asymm (hv₂.trans hv₃) (strictMono_inIncArm hp' hu₁I hu₂I (h₁₂.trans h₂₃))
  · rw [avoidsMesh_iff, containsMesh_hookMesh3_iff]
    rintro ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃, hempty⟩
    have hp₁ : p ≠ i₁ := fun h ↦ by
      subst h; exact not_lt_of_gt (hv₂.trans hv₃)
        (hq1 i₂ i₃ h₁₂ h₂₃ ((hv₁.trans hv₂).trans hv₃) hv₁)
    have hp₂ : p ≠ i₂ := fun h ↦ by
      subst h; exact not_lt_of_gt (hv₁.trans hv₂)
        (hq3 i₀ i₁ h₀₁ h₁₂ hv₃ ((hv₁.trans hv₂).trans hv₃))
    have hi₀D : inDecArm π p i₀ := (inIncArm_or_inDecArm π p i₀).resolve_left fun h0 ↦
      not_lt_of_gt hv₁ (strictAnti_inDecArm hp'
        ((inIncArm_or_inDecArm π p i₁).resolve_left fun h1 ↦
          not_lt_of_gt (hv₁.trans hv₂) (strictMono_inIncArm hp' h0 h1 h₀₁))
        ((inIncArm_or_inDecArm π p i₃).resolve_left fun h3 ↦
          not_lt_of_gt hv₂ (strictMono_inIncArm hp' h0 h3 ((h₀₁.trans h₁₂).trans h₂₃)))
        (h₁₂.trans h₂₃))
    have hi₃D : inDecArm π p i₃ := (inIncArm_or_inDecArm π p i₃).resolve_left fun h3 ↦
      not_lt_of_gt hv₃ (strictAnti_inDecArm hp' hi₀D
        ((inIncArm_or_inDecArm π p i₂).resolve_left fun h2 ↦
          not_lt_of_gt (hv₂.trans hv₃) (strictMono_inIncArm hp' h2 h3 h₂₃)) (h₀₁.trans h₁₂))
    have hi₁I : inIncArm π p i₁ := (inIncArm_or_inDecArm π p i₁).resolve_right fun h1 ↦
      not_lt_of_gt hv₁ (strictAnti_inDecArm hp' h1 hi₃D (h₁₂.trans h₂₃))
    have hi₂I : inIncArm π p i₂ := (inIncArm_or_inDecArm π p i₂).resolve_right fun h2 ↦
      not_lt_of_gt hv₃ (strictAnti_inDecArm hp' hi₀D h2 (h₀₁.trans h₁₂))
    have hi₁p : i₁ < p := lt_of_le_of_ne (le_of_not_gt fun h ↦
      not_lt_of_gt (hv₁.trans (strictAnti_inDecArm hp' hpD hi₃D ((h.trans h₁₂).trans h₂₃)))
        (strictMono_inIncArm hp' hpI hi₁I h)) hp₁.symm
    have hpi₂ : p < i₂ := lt_of_le_of_ne (le_of_not_gt fun h ↦
      not_lt_of_gt ((strictAnti_inDecArm hp' hi₀D hpD ((h₀₁.trans h₁₂).trans h)).trans hv₃)
        (strictMono_inIncArm hp' hi₂I hpI h)) hp₂
    exact hempty p hi₁p hpi₂ ⟨strictAnti_inDecArm hp' hpD hi₃D (hpi₂.trans h₂₃),
      strictAnti_inDecArm hp' hi₀D hpD (h₀₁.trans hi₁p)⟩
  · rw [avoidsMesh_iff, containsMesh_hookMesh4_iff]
    rintro ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃, hv₁, hv₂, hv₃, hempty⟩
    have hp₁ : p ≠ i₁ := fun h ↦ by
      subst h; exact not_lt_of_gt (hv₁.trans hv₂)
        (hq4 i₂ i₃ h₁₂ h₂₃ (hv₁.trans (hv₂.trans hv₃)) hv₃)
    have hp₂ : p ≠ i₂ := fun h ↦ by
      subst h; exact not_lt_of_gt (hv₂.trans hv₃)
        (hq2 i₀ i₁ h₀₁ h₁₂ hv₁ (hv₁.trans (hv₂.trans hv₃)))
    have hi₀I : inIncArm π p i₀ := (inIncArm_or_inDecArm π p i₀).resolve_right fun h0 ↦
      not_lt_of_gt hv₃ (strictMono_inIncArm hp'
        ((inIncArm_or_inDecArm π p i₁).resolve_right fun h1 ↦
          not_lt_of_gt (hv₂.trans hv₃) (strictAnti_inDecArm hp' h0 h1 h₀₁))
        ((inIncArm_or_inDecArm π p i₃).resolve_right fun h3 ↦
          not_lt_of_gt hv₂ (strictAnti_inDecArm hp' h0 h3 ((h₀₁.trans h₁₂).trans h₂₃)))
        (h₁₂.trans h₂₃))
    have hi₃I : inIncArm π p i₃ := (inIncArm_or_inDecArm π p i₃).resolve_right fun h3 ↦
      not_lt_of_gt hv₁ (strictMono_inIncArm hp' hi₀I
        ((inIncArm_or_inDecArm π p i₂).resolve_right fun h2 ↦
          not_lt_of_gt (hv₁.trans hv₂) (strictAnti_inDecArm hp' h2 h3 h₂₃)) (h₀₁.trans h₁₂))
    have hi₁D : inDecArm π p i₁ := (inIncArm_or_inDecArm π p i₁).resolve_left fun h1 ↦
      not_lt_of_gt hv₃ (strictMono_inIncArm hp' h1 hi₃I (h₁₂.trans h₂₃))
    have hi₂D : inDecArm π p i₂ := (inIncArm_or_inDecArm π p i₂).resolve_left fun h2 ↦
      not_lt_of_gt hv₁ (strictMono_inIncArm hp' hi₀I h2 (h₀₁.trans h₁₂))
    have hi₁p : i₁ < p := lt_of_le_of_ne (le_of_not_gt fun h ↦
      not_lt_of_gt ((strictMono_inIncArm hp' hpI hi₃I ((h.trans h₁₂).trans h₂₃)).trans hv₃)
        (strictAnti_inDecArm hp' hpD hi₁D h)) hp₁.symm
    have hpi₂ : p < i₂ := lt_of_le_of_ne (le_of_not_gt fun h ↦
      not_lt_of_gt (hv₁.trans (strictMono_inIncArm hp' hi₀I hpI ((h₀₁.trans h₁₂).trans h)))
        (strictAnti_inDecArm hp' hi₂D hpD h)) hp₂
    exact hempty p hi₁p hpi₂ ⟨strictMono_inIncArm hp' hi₀I hpI (h₀₁.trans hi₁p),
      strictMono_inIncArm hp' hpI hi₃I (hpi₂.trans h₂₃)⟩

/-! #### Step-level properties and `avoids_hookMeshBasis → bumpedSeq` decreasing -/

private lemma rowBump_min_gt {α : Type*} [LinearOrder α] {x y : α} {row : List α}
    (hrow : row.SortedLE) (hb : (TauCeti.rowBump x row).2 = some y) :
    ∀ z ∈ row, x < z → y ≤ z := by
  obtain ⟨before, after, rfl, _, hle, _⟩ :=
    (TauCeti.rowBump_eq_some_iff x y row (TauCeti.rowBump x row).1).mp (Prod.ext rfl hb)
  rw [List.sortedLE_append, List.sortedLE_cons] at hrow
  intro z hz hxz; rcases List.mem_append.mp hz with hzb | hza
  · exact absurd (hle z hzb) (not_le_of_gt hxz)
  · rcases List.mem_cons.mp hza with rfl | hza' <;> [exact le_rfl; exact hrow.2.1.1 z hza']

private lemma bumpedSeq_take_succ {α : Type*} [LinearOrder α] (w : List α) {t : ℕ}
    (ht : t < w.length) :
    bumpedSeq (w.take (t + 1)) =
      bumpedSeq (w.take t) ++ (TauCeti.rowBump w[t] (r0Of (w.take t))).2.toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    bumpedSeq_append_singleton]

private lemma exists_bump_step_of_mem_bumpedSeq {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.Nodup) {b : α} (hb : b ∈ bumpedSeq w) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < w.length), w[i]'(hij.trans hj) = b ∧
      (TauCeti.rowBump w[j] (r0Of (w.take j))).2 = some b ∧ w[j] < b := by
  induction w using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton u x ih =>
    have hu : u.Nodup := hw.of_append_left
    rw [bumpedSeq_append_singleton, List.mem_append] at hb
    rcases hb with hbu | hlast
    · obtain ⟨i, j, hij, hj, hwi, hstep, hlt⟩ := ih hu hbu
      refine ⟨i, j, hij, by simp; omega, by rwa [List.getElem_append_left (hij.trans hj)],
        by rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj],
        by rwa [List.getElem_append_left hj]⟩
    · cases hopt : (TauCeti.rowBump x (r0Of u)).2 with
      | none => simp [hopt] at hlast
      | some y =>
        simp only [hopt, Option.toList_some, List.mem_singleton] at hlast; subst hlast
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem
          (((mem_r0Of_iff hu b).mp (TauCeti.mem_of_rowBump_snd_eq_some hopt)).1)
        exact ⟨i, u.length, hi, by simp, List.getElem_append_left hi,
          by simpa [List.take_left] using hopt,
          by simpa using TauCeti.lt_of_rowBump_snd_eq_some hopt⟩

private lemma exists_mem_bumpedSeq_of_gt {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.Nodup) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (hgt : w[j] < w[i]'(hij.trans hj)) :
    ∃ z ∈ bumpedSeq (w.take (j + 1)), w[j] < z ∧ z ≤ w[i]'(hij.trans hj) := by
  have htake_j : (w.take j).Nodup := hw.sublist (List.take_sublist j w)
  have hwi_in : w[i]'(hij.trans hj) ∈ w.take j :=
    List.mem_take_iff_getElem.mpr ⟨i, by simp [hj.le, hij], rfl⟩
  by_cases hbumped : w[i]'(hij.trans hj) ∈ bumpedSeq (w.take j)
  · exact ⟨w[i]'(hij.trans hj), (bumpedSeq_take_prefix_of_le w (Nat.le_succ j)).subset hbumped,
      hgt, le_rfl⟩
  · have hr0 : w[i]'(hij.trans hj) ∈ r0Of (w.take j) :=
      (mem_r0Of_iff htake_j _).mpr ⟨hwi_in, hbumped⟩
    cases hopt : (TauCeti.rowBump w[j] (r0Of (w.take j))).2 with
    | none =>
      exact absurd ((TauCeti.rowBump_snd_eq_none_iff w[j] _).mp hopt _ hr0) (not_le_of_gt hgt)
    | some z =>
      refine ⟨z, ?_, TauCeti.lt_of_rowBump_snd_eq_some hopt,
        rowBump_min_gt (sortedLT_r0Of htake_j).sortedLE hopt _ hr0 hgt⟩
      rw [bumpedSeq_take_succ w hj, hopt]; simp

private lemma bumpedSeq_pairwise_gt_of_avoids_hookMeshBasis {π : FinPerm}
    (hav : ∀ mp ∈ hookMeshBasis, AvoidsMesh π mp) :
    (bumpedSeq (List.ofFn π.perm)).Pairwise (· > ·) := by
  let w := List.ofFn π.perm
  have hw : w.Nodup := List.nodup_ofFn.mpr π.perm.injective
  have hlen_w : w.length = π.len := List.length_ofFn
  have hw_get : ∀ i : Fin π.len, π.perm i = w[i.val]'(i.isLt.trans_eq hlen_w.symm) :=
    fun _ ↦ (List.getElem_ofFn _).symm
  suffices hpref : ∀ t : ℕ, t ≤ w.length → (bumpedSeq (w.take t)).Pairwise (· > ·) by
    simpa [List.take_length] using hpref w.length le_rfl
  intro t ht; induction t with
  | zero => simp
  | succ idx ih =>
    have hidx : idx < w.length := Nat.lt_of_succ_le ht
    have hp_prev : (bumpedSeq (w.take idx)).Pairwise (· > ·) := ih hidx.le
    rw [bumpedSeq_take_succ w hidx]
    cases hopt : (TauCeti.rowBump w[idx] (r0Of (w.take idx))).2 with
    | none => simpa using hp_prev
    | some val =>
      simp only [Option.toList_some, List.pairwise_append, List.pairwise_singleton,
        List.mem_singleton, forall_eq, true_and]
      refine ⟨hp_prev, ?_⟩; by_contra hnot_all; push Not at hnot_all
      have htake_nd : (w.take idx).Nodup := hw.sublist (List.take_sublist idx w)
      have hbw_nd : (bumpedSeq (w.take idx)).Nodup := nodup_bumpedSeq htake_nd
      have hval_r0 : val ∈ r0Of (w.take idx) := TauCeti.mem_of_rowBump_snd_eq_some hopt
      obtain ⟨i₂, hi₂_take, hval_eq⟩ :=
        List.getElem_of_mem (((mem_r0Of_iff htake_nd val).mp hval_r0).1)
      have hi₂_idx : i₂ < idx := by simpa [hidx.le] using hi₂_take
      have hi₂_len : i₂ < w.length := hi₂_idx.trans hidx
      have hval_w : w[i₂] = val := by simpa [List.getElem_take] using hval_eq
      have hx_lt_val : w[idx] < val := TauCeti.lt_of_rowBump_snd_eq_some hopt
      have hval_min : ∀ y ∈ r0Of (w.take idx), w[idx] < y → val ≤ y :=
        rowBump_min_gt (sortedLT_r0Of htake_nd).sortedLE hopt
      let bs := bumpedSeq (w.take idx)
      obtain ⟨b₀, hb₀_mem, hb₀_le⟩ := hnot_all
      have hval_not_bs : val ∉ bs := ((mem_r0Of_iff htake_nd val).mp hval_r0).2
      let S_lt := (Finset.range bs.length).filter (fun s ↦ ∃ hs : s < bs.length, bs[s] < val)
      have hS_lt : S_lt.Nonempty := by
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb₀_mem
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hs,
          lt_of_le_of_ne hb₀_le fun hEq ↦ hval_not_bs (hEq ▸ List.getElem_mem hs)⟩⟩
      let r := S_lt.min' hS_lt
      obtain ⟨hr_lt, hbr_lt_val⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_lt hS_lt)).2
      have hr_min : ∀ (s : ℕ) (hs : s < bs.length), bs[s] < val → r ≤ s := fun s hs hlt ↦
        Finset.min'_le S_lt s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hs, hlt⟩)
      let k := bs.length - 1
      have hk_lt : k < bs.length :=
        Nat.sub_lt (List.length_pos_iff.mpr (List.ne_nil_of_mem hb₀_mem)) Nat.one_pos
      have hbk_le_all : ∀ y ∈ bs, bs[k] ≤ y := fun y hy ↦ by
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hs) with rfl | hslt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hp_prev s k hs hk_lt hslt).le
      have hno_between_x_bk : ∀ (u : ℕ) (hu : u < idx),
          ¬ (w[idx] < w[u]'(hu.trans hidx) ∧ w[u]'(hu.trans hidx) < bs[k]) := fun u hu ⟨h1, h2⟩ ↦ by
        have hwu_r0 : w[u]'(hu.trans hidx) ∈ r0Of (w.take idx) :=
          (mem_r0Of_iff htake_nd _).mpr
            ⟨List.mem_take_iff_getElem.mpr ⟨u, by simp [hidx.le, hu], rfl⟩,
             fun hm ↦ not_le_of_gt h2 (hbk_le_all _ hm)⟩
        exact not_le_of_gt (h2.trans ((hbk_le_all bs[r] (List.getElem_mem hr_lt)).trans_lt
          hbr_lt_val)) (hval_min _ hwu_r0 h1)
      have hstep_pos : ∀ (j : ℕ) (hj : j < idx) (y : Fin π.len),
          (TauCeti.rowBump (w[j]'(hj.trans hidx)) (r0Of (w.take j))).2 = some y →
          ∃ (s : ℕ) (hs : s < bs.length), s = (bumpedSeq (w.take j)).length ∧ bs[s] = y := by
        intro j hj y hstep_j
        have hp2 : bumpedSeq (w.take (j + 1)) <+: bs :=
          bumpedSeq_take_prefix_of_le w (Nat.succ_le_of_lt hj)
        have hbj : bumpedSeq (w.take (j + 1)) = bumpedSeq (w.take j) ++ [y] := by
          rw [bumpedSeq_take_succ w (hj.trans hidx), hstep_j]; rfl
        let s := (bumpedSeq (w.take j)).length
        have hs_bs : s < bs.length := by
          have := hp2.length_le; rw [hbj, List.length_append, List.length_singleton] at this; omega
        exact ⟨s, hs_bs, rfl,
          (hp2.getElem (i := s) (by rw [hbj]; simp [s])).symm.trans (by simp [hbj, s])⟩
      have hextract : ∀ (s : ℕ) (hs : s < bs.length),
          ∃ (is js : ℕ) (his : is < js) (hjs : js < idx),
            w[is]'(his.trans (hjs.trans hidx)) = bs[s] ∧
            (TauCeti.rowBump (w[js]'(hjs.trans hidx)) (r0Of (w.take js))).2 = some bs[s] ∧
            w[js]'(hjs.trans hidx) < bs[s] ∧ s = (bumpedSeq (w.take js)).length := fun s hs ↦ by
        obtain ⟨is, js, his, hjs_t, hwis, hst, hlt⟩ :=
          exists_bump_step_of_mem_bumpedSeq htake_nd (List.getElem_mem hs)
        have hjs : js < idx := by simpa [hidx.le] using hjs_t
        have hst' : (TauCeti.rowBump (w[js]'(hjs.trans hidx)) (r0Of (w.take js))).2 = some bs[s] :=
          by simpa [List.getElem_take, List.take_take, Nat.min_eq_left hjs.le] using hst
        obtain ⟨s', _, hs'_len, hs'_eq⟩ := hstep_pos js hjs bs[s] hst'
        exact ⟨is, js, his, hjs, by simpa [List.getElem_take] using hwis, hst',
          by simpa [List.getElem_take] using hlt,
          ((List.Nodup.getElem_inj_iff hbw_nd).mp hs'_eq).symm.trans hs'_len⟩
      obtain ⟨ir, jr, hir_jr, hjr_idx, hir_w, hstep_jr', hwjr_lt, _⟩ := hextract r hr_lt
      obtain ⟨_, jk, _, hjk_idx, _, hstep_jk', hwjk_lt, hk_eq_len⟩ := hextract k hk_lt
      have hir_len : ir < w.length := hir_jr.trans (hjr_idx.trans hidx)
      have hjr_len : jr < w.length := hjr_idx.trans hidx
      have hjk_len : jk < w.length := hjk_idx.trans hidx
      have hbump_before_jr : ∀ (t : ℕ), t < jr → ∀ z ∈ bumpedSeq (w.take (t + 1)),
          z ∈ bs ∧ val ≤ z := fun t ht_jr z hz ↦ by
        have hp1 := bumpedSeq_take_prefix_of_le w (Nat.succ_le_of_lt ht_jr)
        have hp2 : bumpedSeq (w.take jr) <+: bs := bumpedSeq_take_prefix_of_le w hjr_idx.le
        obtain ⟨s, hs_jr, rfl⟩ := List.getElem_of_mem (hp1.subset hz)
        have hs_bs : s < bs.length := lt_of_lt_of_le hs_jr hp2.length_le
        rw [hp2.getElem hs_jr]
        exact ⟨List.getElem_mem hs_bs, le_of_not_gt fun hlt_v ↦ by
          have := hr_min s hs_bs hlt_v; omega⟩
      have hir_lt_i₂ : ir < i₂ := by
        rcases lt_trichotomy i₂ ir with hlt | rfl | hgt
        · obtain ⟨z, hz_in, _, hz_le⟩ :=
            exists_mem_bumpedSeq_of_gt hw hlt hir_len (by rwa [hir_w, hval_w])
          rcases hbump_before_jr ir hir_jr z hz_in with ⟨hz_bs, hval_le_z⟩
          exact absurd (le_antisymm (hval_w ▸ hz_le) hval_le_z ▸ hz_bs) hval_not_bs
        · exact absurd hval_w (hir_w.symm ▸ ne_of_lt hbr_lt_val)
        · exact hgt
      have hno_step_after_jk : ∀ (jt : ℕ) (hjt : jt < idx) (y : Fin π.len), jk < jt →
          (TauCeti.rowBump (w[jt]'(hjt.trans hidx)) (r0Of (w.take jt))).2 ≠ some y := by
        intro jt hjt y hjk_jt hstep_jt
        obtain ⟨st, _, hst_len, _⟩ := hstep_pos jt hjt y hstep_jt
        have hlen1 := (bumpedSeq_take_prefix_of_le w (Nat.succ_le_of_lt hjk_jt)).length_le
        rw [bumpedSeq_take_succ w hjk_len, hstep_jk', Option.toList_some,
          List.length_append, List.length_singleton, ← hk_eq_len, ← hst_len] at hlen1
        omega
      have hno_bump_after_jk : ∀ (t : ℕ) (ht_idx : t < idx), jk < t →
          w[t]'(ht_idx.trans hidx) ∈ r0Of (w.take idx) := fun t ht_idx hjk_t ↦ by
        refine (mem_r0Of_iff htake_nd _).mpr
          ⟨List.mem_take_iff_getElem.mpr ⟨t, by simp [hidx.le, ht_idx], rfl⟩, fun hmem ↦ ?_⟩
        obtain ⟨it', jt', hit'_jt', hjt'_take, hwit', hstep_jt', _⟩ :=
          exists_bump_step_of_mem_bumpedSeq htake_nd hmem
        have hjt'_idx : jt' < idx := by simpa [hidx.le] using hjt'_take
        have ht_eq_it' : t = it' := ((List.Nodup.getElem_inj_iff hw).mp
          (by simpa [List.getElem_take] using hwit' :
            w[it']'(hit'_jt'.trans (hjt'_idx.trans hidx)) = w[t]'(ht_idx.trans hidx))).symm
        exact hno_step_after_jk jt' hjt'_idx _ (hjk_t.trans (ht_eq_it' ▸ hit'_jt'))
          (by simpa [List.getElem_take, List.take_take, Nat.min_eq_left hjt'_idx.le, hwit']
            using hstep_jt')
      have hne_x_br : bs[r] ≠ w[idx] := fun hEq ↦
        ne_of_lt (hir_jr.trans hjr_idx) ((List.Nodup.getElem_inj_iff hw).mp (hir_w.trans hEq))
      rcases lt_or_gt_of_ne hne_x_br with hbr_lt_x | hx_lt_br
      · have hjr_ne_i₂ : jr ≠ i₂ := fun hEq ↦ by
          subst hEq; exact lt_irrefl val (by simpa [hval_w] using hwjr_lt.trans hbr_lt_val)
        rcases lt_or_gt_of_ne hjr_ne_i₂ with hjr_lt_i₂ | hi₂_lt_jr
        · apply hav hookMesh1 (by simp [hookMeshBasis]); rw [containsMesh_hookMesh1_iff]
          refine ⟨⟨ir, hir_len.trans_eq hlen_w⟩, ⟨jr, hjr_len.trans_eq hlen_w⟩,
            ⟨i₂, hi₂_len.trans_eq hlen_w⟩, ⟨idx, hidx.trans_eq hlen_w⟩,
            hir_jr, hjr_lt_i₂, hi₂_idx, ?_, ?_, ?_⟩ <;>
            simp only [hw_get] <;> [rwa [hir_w]; rwa [hir_w]; rwa [hval_w]]
        · apply hav hookMesh4 (by simp [hookMeshBasis]); rw [containsMesh_hookMesh4_iff]
          refine ⟨⟨ir, hir_len.trans_eq hlen_w⟩, ⟨i₂, hi₂_len.trans_eq hlen_w⟩,
            ⟨jr, hjr_len.trans_eq hlen_w⟩, ⟨idx, hidx.trans_eq hlen_w⟩,
            hir_lt_i₂, hi₂_lt_jr, hjr_idx, by simp only [hw_get]; rwa [hir_w],
            by simp only [hw_get]; rwa [hir_w], by simp only [hw_get]; rwa [hval_w],
            fun z hz₁ hz₂ ⟨_, hvz₂⟩ ↦ ?_⟩
          have hz_jr : z.val < jr := hz₂
          have hzt_lt_val : w[z.val]'(hz_jr.trans hjr_len) < w[i₂] := by
            rw [← hw_get z, hval_w]; exact hvz₂.trans (by rwa [hw_get ⟨idx, _⟩])
          obtain ⟨b', hb'_in, _, hb'_le⟩ :=
            exists_mem_bumpedSeq_of_gt hw hz₁ (hz_jr.trans hjr_len) hzt_lt_val
          rcases hbump_before_jr z.val hz_jr b' hb'_in with ⟨hb'_bs, hval_le_b'⟩
          exact hval_not_bs (le_antisymm (hval_w ▸ hb'_le) hval_le_b' ▸ hb'_bs)
      · have hir_lt_jk : ir < jk :=
          hir_jr.trans_le (le_of_not_gt fun hgt ↦ hno_step_after_jk jr hjr_idx bs[r] hgt hstep_jr')
        have hwjk_lt_x : w[jk] < w[idx] := by
          rcases lt_trichotomy w[jk] w[idx] with hlt | hEq | hgt <;> [exact hlt;
            exact absurd ((List.Nodup.getElem_inj_iff hw).mp hEq) hjk_idx.ne;
            exact absurd ⟨hgt, hwjk_lt⟩ (hno_between_x_bk jk hjk_idx)]
        have hjk_ne_i₂ : jk ≠ i₂ := fun hEq ↦ by
          subst hEq; exact lt_irrefl val (by simpa [hval_w] using hwjk_lt_x.trans hx_lt_val)
        rcases lt_or_gt_of_ne hjk_ne_i₂ with hjk_lt_i₂ | hi₂_lt_jk
        · apply hav hookMesh3 (by simp [hookMeshBasis]); rw [containsMesh_hookMesh3_iff]
          refine ⟨⟨ir, hir_len.trans_eq hlen_w⟩, ⟨jk, hjk_len.trans_eq hlen_w⟩,
            ⟨i₂, hi₂_len.trans_eq hlen_w⟩, ⟨idx, hidx.trans_eq hlen_w⟩,
            hir_lt_jk, hjk_lt_i₂, hi₂_idx, by simp only [hw_get]; exact hwjk_lt_x,
            by simp only [hw_get]; rwa [hir_w], by simp only [hw_get]; rwa [hir_w, hval_w],
            fun z hz₁ hz₂ ⟨hvz₁, hvz₂⟩ ↦ ?_⟩
          have hz_i₂ : z.val < i₂ := hz₂
          have hzr0 := hno_bump_after_jk z.val (hz_i₂.trans hi₂_idx) hz₁
          have hx_lt_wz : w[idx] < w[z.val]'((hz_i₂.trans hi₂_idx).trans hidx) := by
            simpa only [hw_get] using hvz₁
          have hwz_lt_val : w[z.val]'((hz_i₂.trans hi₂_idx).trans hidx) < val :=
            (show w[z.val]'_ < bs[r] by rw [← hir_w]; simpa only [hw_get] using hvz₂).trans
              hbr_lt_val
          exact not_le_of_gt hwz_lt_val (hval_min _ hzr0 hx_lt_wz)
        · apply hav hookMesh2 (by simp [hookMeshBasis]); rw [containsMesh_hookMesh2_iff]
          refine ⟨⟨ir, hir_len.trans_eq hlen_w⟩, ⟨i₂, hi₂_len.trans_eq hlen_w⟩,
            ⟨jk, hjk_len.trans_eq hlen_w⟩, ⟨idx, hidx.trans_eq hlen_w⟩,
            hir_lt_i₂, hi₂_lt_jk, hjk_idx, ?_, ?_, ?_⟩ <;>
            simp only [hw_get] <;> [exact hwjk_lt_x; rwa [hir_w]; rwa [hir_w, hval_w]]

/-! #### `bumpedSeq` strictly decreasing implies `IsPivoted` -/

private lemma exists_decreasing_sublist_of_bumpedSeq_pairwise_gt {α : Type*} [LinearOrder α]
    {w : List α} (hw : w.Nodup) (hne : w ≠ []) (hb : (bumpedSeq w).Pairwise (· > ·)) :
    ∃ d, d <+ w ∧ d.Pairwise (· > ·) ∧ d.length = (bumpedSeq w).length + 1 := by
  suffices hinv : ((bumpedSeq w).length = 0 ∨
      ∃ d₀, d₀ <+ w ∧ d₀.Pairwise (· > ·) ∧ d₀.length = (bumpedSeq w).length ∧
        ∀ z ∈ d₀, ∃ b ∈ bumpedSeq w, b ≤ z) ∧
      (∃ d₁, d₁ <+ w ∧ d₁.Pairwise (· > ·) ∧ d₁.length = (bumpedSeq w).length + 1 ∧
        ∀ y ∈ r0Of w, (∀ b ∈ bumpedSeq w, y < b) → ∀ z ∈ d₁, y ≤ z) by
    rcases hinv.2 with ⟨d₁, hsub, hpw, hlen, _⟩; exact ⟨d₁, hsub, hpw, hlen⟩
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u x ih =>
    by_cases hu_nil : u = []
    · subst hu_nil
      have hr0 : r0Of ([] ++ [x]) = [x] := by
        rw [r0Of_append_singleton, r0Of_nil, TauCeti.rowBump_nil]
      have hbs : bumpedSeq ([] ++ [x]) = [] := by
        rw [bumpedSeq_append_singleton, bumpedSeq_nil, r0Of_nil, TauCeti.rowBump_nil]; rfl
      rw [hbs, hr0]; exact ⟨Or.inl rfl, ⟨[x], .refl _, List.pairwise_singleton _ x, rfl,
        fun y hy _ z hz ↦ by simp_all⟩⟩
    have hu_nd : u.Nodup := hw.of_append_left
    rcases ih hu_nd hu_nil (hb.sublist (bumpedSeq_prefix_append u [x]).sublist) with
      ⟨hc1, d₁, hd₁_sub, hd₁_pw, hd₁_len, hd₁_dom⟩
    rw [r0Of_append_singleton, bumpedSeq_append_singleton]
    cases hopt : (TauCeti.rowBump x (r0Of u)).2 with
    | none =>
      simp only [Option.toList_none, List.append_nil]
      have hx_ge : ∀ y ∈ r0Of u, y ≤ x := (TauCeti.rowBump_snd_eq_none_iff x (r0Of u)).mp hopt
      have hr0_perm : (TauCeti.rowBump x (r0Of u)).1.Perm (x :: r0Of u) := by
        simpa [hopt] using TauCeti.rowBump_perm x (r0Of u)
      have hall_le_x : ∀ y ∈ (TauCeti.rowBump x (r0Of u)).1, y ≤ x := fun y hy ↦ by
        rcases List.mem_cons.mp (hr0_perm.mem_iff.mp hy) with rfl | hyu <;>
          [exact le_rfl; exact hx_ge y hyu]
      refine ⟨?_, ?_⟩
      · rcases hc1 with h0 | ⟨d₀, hd₀_sub, hd₀_pw, hd₀_len, hd₀_ge⟩
        · exact Or.inl h0
        · exact Or.inr ⟨d₀, List.sublist_append_of_sublist_left hd₀_sub, hd₀_pw, hd₀_len, hd₀_ge⟩
      · rcases hc1 with h0 | ⟨d₀, hd₀_sub, hd₀_pw, hd₀_len, hd₀_ge⟩
        · exact ⟨[x], (List.nil_sublist u).append_right [x], List.pairwise_singleton _ x,
            by simp [h0], fun y hy _ z hz ↦ by rw [List.mem_singleton.mp hz]; exact hall_le_x y hy⟩
        · by_cases hx_lt_all : ∀ b ∈ bumpedSeq u, x < b
          · refine ⟨d₀ ++ [x], hd₀_sub.append_right [x], ?_, by simp [hd₀_len],
              fun y hy _ z hz ↦ ?_⟩
            · rw [List.pairwise_append]
              refine ⟨hd₀_pw, List.pairwise_singleton _ x, fun z hz w' hw' ↦ ?_⟩
              rw [List.mem_singleton.mp hw']; rcases hd₀_ge z hz with ⟨b, hb_mem, hb_le⟩
              exact (hx_lt_all b hb_mem).trans_le hb_le
            · rcases List.mem_append.mp hz with hzd | hzx
              · rcases hd₀_ge z hzd with ⟨b, hb_mem, hb_le⟩
                exact (hall_le_x y hy).trans ((hx_lt_all b hb_mem).le.trans hb_le)
              · rw [List.mem_singleton.mp hzx]; exact hall_le_x y hy
          · refine ⟨d₁, List.sublist_append_of_sublist_left hd₁_sub, hd₁_pw, hd₁_len,
              fun y hy hy_lt z hz ↦ ?_⟩
            rcases List.mem_cons.mp (hr0_perm.mem_iff.mp hy) with rfl | hyu <;>
              [exact absurd hy_lt hx_lt_all; exact hd₁_dom y hyu hy_lt z hz]
    | some val =>
      simp only [Option.toList_some, List.length_append, List.length_singleton]
      have hx_lt_val : x < val := TauCeti.lt_of_rowBump_snd_eq_some hopt
      have hval_lt_bs : ∀ b ∈ bumpedSeq u, val < b := fun b hb_u ↦ by
        rw [bumpedSeq_append_singleton, hopt, Option.toList_some, List.pairwise_append] at hb
        exact hb.2.2 b hb_u val (by simp)
      have hd₁_ge_val : ∀ z ∈ d₁, val ≤ z :=
        hd₁_dom val (TauCeti.mem_of_rowBump_snd_eq_some hopt) hval_lt_bs
      refine ⟨Or.inr ⟨d₁, List.sublist_append_of_sublist_left hd₁_sub, hd₁_pw, hd₁_len,
        fun z hz ↦ ⟨val, by simp, hd₁_ge_val z hz⟩⟩,
        ⟨d₁ ++ [x], hd₁_sub.append_right [x], ?_, by simp [hd₁_len], fun y hy hy_lt z hz ↦ ?_⟩⟩
      · rw [List.pairwise_append]
        refine ⟨hd₁_pw, List.pairwise_singleton _ x, fun z hz w' hw' ↦ ?_⟩
        rw [List.mem_singleton.mp hw']; exact hx_lt_val.trans_le (hd₁_ge_val z hz)
      · have hy_lt_val : y < val := hy_lt val (by simp)
        obtain ⟨before, after, hbef_eq, hr1_eq, hbef_le, _⟩ :=
          (TauCeti.rowBump_eq_some_iff x val (r0Of u) _).mp (Prod.ext rfl hopt)
        have hsort_r0 : (before ++ val :: after).SortedLT := hbef_eq ▸ sortedLT_r0Of hu_nd
        rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hsort_r0
        have hy' : y ∈ before ++ x :: after := hr1_eq ▸ hy
        have hy_le_x : y ≤ x := by
          rw [List.mem_append, List.mem_cons] at hy'
          rcases hy' with hyb | rfl | hya <;> [exact hbef_le y hyb; exact le_rfl;
            exact absurd (hsort_r0.2.1.1 y hya) (not_lt_of_gt hy_lt_val)]
        rcases List.mem_append.mp hz with hzd | hzx <;>
          [exact hy_le_x.trans (hx_lt_val.le.trans (hd₁_ge_val z hzd));
           (rw [List.mem_singleton.mp hzx]; exact hy_le_x)]

/-- Extract an index finset in `Finset.range w.length` from a pairwise-related sublist. -/
theorem idxFinset_of_pairwise_sublist {α : Type*} {R : α → α → Prop} {w s : List α}
    (hs : s <+ w) (hpw : s.Pairwise R) :
    ∃ J : Finset ℕ, J ⊆ Finset.range w.length ∧ J.card = s.length ∧
      (∀ (i : ℕ) (hi : i < w.length), i ∈ J → w[i] ∈ s) ∧
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        i ∈ J → j ∈ J → i < j → R w[i] w[j]) := by
  induction w using List.reverseRecOn generalizing s with
  | nil => cases List.sublist_nil.mp hs; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | append_singleton u x ih =>
    obtain ⟨t, r, rfl, ht, hr⟩ := List.sublist_append_iff.mp hs
    rcases List.sublist_singleton.mp hr with rfl | rfl
    · obtain ⟨J, hJsub, hJcard, hJmem, hJmono⟩ := ih (by simpa using ht) (by simpa using hpw)
      refine ⟨J, hJsub.trans (Finset.range_mono (by simp)), by simpa using hJcard,
        fun i _ hiJ ↦ ?_, fun i j _ _ hiJ hjJ hij ↦ ?_⟩
      · have hiu := Finset.mem_range.mp (hJsub hiJ)
        simpa [List.getElem_append_left hiu] using hJmem i hiu hiJ
      · have hiu := Finset.mem_range.mp (hJsub hiJ); have hju := Finset.mem_range.mp (hJsub hjJ)
        simpa [List.getElem_append_left hiu, List.getElem_append_left hju] using
          hJmono i j hiu hju hiJ hjJ hij
    · rw [List.pairwise_append] at hpw
      obtain ⟨J₀, hJsub, hJcard, hJmem, hJmono⟩ := ih ht hpw.1
      have hnot : u.length ∉ J₀ := fun hm ↦ lt_irrefl _ (Finset.mem_range.mp (hJsub hm))
      refine ⟨insert u.length J₀, fun i hi ↦ ?_, ?_, fun i _ hiJ ↦ ?_,
        fun i j _ _ hiJ hjJ hij ↦ ?_⟩
      · rw [Finset.mem_insert] at hi
        rw [List.length_append, List.length_singleton, Finset.mem_range]
        rcases hi with rfl | hi₀ <;> [omega; (have := Finset.mem_range.mp (hJsub hi₀); omega)]
      · rw [Finset.card_insert_of_notMem hnot, hJcard, List.length_append, List.length_singleton]
      · rw [Finset.mem_insert] at hiJ; rcases hiJ with rfl | hi₀; · simp
        have hiu := Finset.mem_range.mp (hJsub hi₀)
        rw [List.getElem_append_left hiu]; exact List.mem_append_left _ (hJmem i hiu hi₀)
      · rw [Finset.mem_insert] at hiJ hjJ; rcases hiJ with rfl | hi₀
        · rcases hjJ with rfl | hj₀ <;> [exact absurd hij (lt_irrefl _);
            exact absurd (hij.trans (Finset.mem_range.mp (hJsub hj₀))) (lt_irrefl _)]
        · have hiu := Finset.mem_range.mp (hJsub hi₀); rcases hjJ with rfl | hj₀
          · simpa [List.getElem_append_left hiu] using hpw.2.2 _ (hJmem i hiu hi₀) x (by simp)
          · have hju := Finset.mem_range.mp (hJsub hj₀)
            simpa [List.getElem_append_left hiu, List.getElem_append_left hju] using
              hJmono i j hiu hju hi₀ hj₀ hij

private lemma isPivoted_of_bumpedSeq_pairwise_gt {π : FinPerm}
    (hb : (bumpedSeq (List.ofFn π.perm)).Pairwise (· > ·)) : IsPivoted π := by
  rcases Nat.eq_zero_or_pos π.len with h0 | hpos; · exact Or.inl h0
  right; let w := List.ofFn π.perm
  have hw : w.Nodup := List.nodup_ofFn.mpr π.perm.injective
  have hlen_w : w.length = π.len := List.length_ofFn
  have hlt_w (t : Fin π.len) : t.val < w.length := t.isLt.trans_eq hlen_w.symm
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w, hpos])
  obtain ⟨sI, hsI_sub, hsI_sort, hsI_len⟩ :=
    (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst w hw
      (r0Of w).length).mpr (by rw [← r0Of_eq_headD_robinsonSchensted])
  obtain ⟨I₀, hI_sub, hI_card, _, hI_mono⟩ :=
    idxFinset_of_pairwise_sublist hsI_sub (List.sortedLT_iff_pairwise.mp hsI_sort)
  obtain ⟨sD, hsD_sub, hsD_pw, hsD_len⟩ :=
    exists_decreasing_sublist_of_bumpedSeq_pairwise_gt hw hne hb
  obtain ⟨D₀, hD_sub, hD_card, _, hD_anti⟩ := idxFinset_of_pairwise_sublist hsD_sub hsD_pw
  have hsum_len : (r0Of w).length + (bumpedSeq w).length = π.len := by
    have hp := (perm_r0Of_append_bumpedSeq w).length_eq; rwa [List.length_append, hlen_w] at hp
  have hinter_le : (I₀ ∩ D₀).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    rcases Finset.mem_inter.mp hi with ⟨hiI, hiD⟩; rcases Finset.mem_inter.mp hj with ⟨hjI, hjD⟩
    have hiw := Finset.mem_range.mp (hI_sub hiI); have hjw := Finset.mem_range.mp (hI_sub hjI)
    rcases lt_trichotomy i j with hij | rfl | hji <;>
      [exact absurd (hI_mono i j hiw hjw hiI hjI hij)
        (not_lt_of_gt (hD_anti i j hiw hjw hiD hjD hij)); rfl;
       exact absurd (hI_mono j i hjw hiw hjI hiI hji)
        (not_lt_of_gt (hD_anti j i hjw hiw hjD hiD hji))]
  have hcard_ie := Finset.card_union_add_card_inter I₀ D₀
  rw [hI_card, hD_card, hsI_len, hsD_len] at hcard_ie
  have hle_u : (I₀ ∪ D₀).card ≤ π.len :=
    (Finset.card_le_card (Finset.union_subset hI_sub hD_sub)).trans_eq (by simp [hlen_w])
  have hunion_eq : I₀ ∪ D₀ = Finset.range w.length :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hI_sub hD_sub)
      (by rw [Finset.card_range, hlen_w]; omega)
  obtain ⟨p_nat, hp_inter⟩ := Finset.card_pos.mp (by omega : 0 < (I₀ ∩ D₀).card)
  rcases Finset.mem_inter.mp hp_inter with ⟨hpI, hpD⟩
  have hpw : p_nat < w.length := Finset.mem_range.mp (hI_sub hpI)
  let p : Fin π.len := ⟨p_nat, hpw.trans_eq hlen_w⟩
  have hmem_or (i : Fin π.len) : i.val ∈ I₀ ∨ i.val ∈ D₀ :=
    Finset.mem_union.mp (hunion_eq ▸ Finset.mem_range.mpr (hlt_w i))
  have hw_get (t : Fin π.len) : w[t.val]'(hlt_w t) = π.perm t := List.getElem_ofFn _
  have hwp : w[p_nat]'hpw = π.perm p := List.getElem_ofFn _
  have hq3_I (i : Fin π.len) (hip : i < p) (hvi : π.perm i < π.perm p) : i.val ∈ I₀ :=
    (hmem_or i).resolve_right fun hiD ↦ not_lt_of_gt hvi
      (by simpa [hw_get i, hwp] using hD_anti i.val p_nat (hlt_w i) hpw hiD hpD hip)
  have hq1_I (i : Fin π.len) (hpi : p < i) (hvi : π.perm p < π.perm i) : i.val ∈ I₀ :=
    (hmem_or i).resolve_right fun hiD ↦ not_lt_of_gt hvi
      (by simpa [hwp, hw_get i] using hD_anti p_nat i.val hpw (hlt_w i) hpD hiD hpi)
  have hq2_D (i : Fin π.len) (hip : i < p) (hvi : π.perm p < π.perm i) : i.val ∈ D₀ :=
    (hmem_or i).resolve_left fun hiI ↦ not_lt_of_gt hvi
      (by simpa [hw_get i, hwp] using hI_mono i.val p_nat (hlt_w i) hpw hiI hpI hip)
  have hq4_D (i : Fin π.len) (hpi : p < i) (hvi : π.perm i < π.perm p) : i.val ∈ D₀ :=
    (hmem_or i).resolve_left fun hiI ↦ not_lt_of_gt hvi
      (by simpa [hwp, hw_get i] using hI_mono p_nat i.val hpw (hlt_w i) hpI hiI hpi)
  exact ⟨p,
    fun i j hij hjp hvi hvj ↦ by
      simpa [hw_get i, hw_get j] using hI_mono i.val j.val (hlt_w i) (hlt_w j)
        (hq3_I i (hij.trans hjp) hvi) (hq3_I j hjp hvj) hij,
    fun i j hpi hij hvi hvj ↦ by
      simpa [hw_get i, hw_get j] using hI_mono i.val j.val (hlt_w i) (hlt_w j)
        (hq1_I i hpi hvi) (hq1_I j (hpi.trans hij) hvj) hij,
    fun i j hij hjp hvi hvj ↦ by
      simpa [hw_get i, hw_get j] using hD_anti i.val j.val (hlt_w i) (hlt_w j)
        (hq2_D i (hij.trans hjp) hvi) (hq2_D j hjp hvj) hij,
    fun i j hpi hij hvi hvj ↦ by
      simpa [hw_get i, hw_get j] using hD_anti i.val j.val (hlt_w i) (hlt_w j)
        (hq4_D i hpi hvi) (hq4_D j (hpi.trans hij) hvj) hij⟩

/-- Four-quadrant pivoted permutations are characterized by avoiding `hookMeshBasis`. -/
theorem isPivoted_iff_avoids_hookMeshBasis (π : FinPerm) :
    IsPivoted π ↔ ∀ mp ∈ hookMeshBasis, AvoidsMesh π mp :=
  ⟨avoids_hookMeshBasis_of_isPivoted, fun hav ↦
    isPivoted_of_bumpedSeq_pairwise_gt (bumpedSeq_pairwise_gt_of_avoids_hookMeshBasis hav)⟩

/-- Hook-shaped RSK tableaux are equivalent to four-quadrant pivoted decompositions. -/
theorem isHookShapedRSK_iff_isPivoted (π : FinPerm) :
    IsHookShapedRSK π ↔ IsPivoted π :=
  (isHookShapedRSK_iff_bumpedSeq_pairwise_gt π).trans
    ⟨isPivoted_of_bumpedSeq_pairwise_gt, fun hpiv ↦
      bumpedSeq_pairwise_gt_of_avoids_hookMeshBasis (avoids_hookMeshBasis_of_isPivoted hpiv)⟩

/-- Atkinson's hook-shaped RSK characterization: for every finite permutation `π`, the RSK tableaux
of `π` are hook-shaped if and only if `π` avoids the four mesh patterns in `hookMeshBasis`. -/
theorem isHookShapedRSK_iff_avoids_hookMeshBasis (π : FinPerm) :
    IsHookShapedRSK π ↔ ∀ mp ∈ hookMeshBasis, AvoidsMesh π mp :=
  (isHookShapedRSK_iff_isPivoted π).trans (isPivoted_iff_avoids_hookMeshBasis π)

/-- Avoiding `(2, 2)` under RSK is equivalent to avoiding `hookMeshBasis`. -/
theorem avoidsDiagramShape_youngHook22_iff_avoids_hookMeshBasis (π : FinPerm) :
    AvoidsDiagramShape π youngHook22 ↔ ∀ mp ∈ hookMeshBasis, AvoidsMesh π mp :=
  (isHookShapedRSK_iff_avoidsDiagramShape_youngHook22 π).symm.trans
    (isHookShapedRSK_iff_avoids_hookMeshBasis π)

/-- Set-level equality between `{π | IsHookShapedRSK π}` and `avoidsSet hookMeshBasis`. -/
theorem setOf_isHookShapedRSK_eq_avoidsSet :
    {π : FinPerm | IsHookShapedRSK π} = avoidsSet (hookMeshBasis : Set MeshPattern) := by
  ext π; exact isHookShapedRSK_iff_avoids_hookMeshBasis π

/-- `hookMeshBasis` is an irredundant mesh-pattern basis for `{π | IsHookShapedRSK π}`. -/
theorem isMeshBasis_hookMeshBasis :
    IsMeshBasis (hookMeshBasis : Set MeshPattern) {π : FinPerm | IsHookShapedRSK π} := by
  refine ⟨setOf_isHookShapedRSK_eq_avoidsSet, fun P' hss hEq ↦ ?_⟩
  rcases Set.exists_of_ssubset hss with ⟨m, hmB, hmP'⟩
  have hmB' : m ∈ hookMeshBasis := hmB
  simp only [hookMeshBasis, Finset.mem_insert, Finset.mem_singleton] at hmB'
  have hwit : ∃ π : FinPerm, ¬ IsHookShapedRSK π ∧
      ∀ q ∈ hookMeshBasis, q ≠ m → AvoidsMesh π q := by
    rcases hmB' with rfl | rfl | rfl | rfl <;>
      [refine ⟨hookPerm2143, by decide, ?_⟩; refine ⟨hookPerm3412, by decide, ?_⟩;
       refine ⟨hookPerm3142, by decide, ?_⟩; refine ⟨hookPerm2413, by decide, ?_⟩] <;>
      (intro q hq hne; simp only [hookMeshBasis, Finset.mem_insert, Finset.mem_singleton] at hq
       rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
  rcases hwit with ⟨π, hnot, hav⟩
  exact hnot ((Set.ext_iff.mp hEq π).mpr fun q hq ↦ hav q (hss.1 hq) fun hqm ↦ hmP' (hqm ▸ hq))

/-- Fast boolean checker for `IsHookShapedRSK π` via `evalRS`. -/
def isHookShapedRSKBool (π : FinPerm) : Bool :=
  !natLtBool 1 (((evalRS ((List.finRange π.len).map π.perm)).getD 1 []).length)

/-- `isHookShapedRSKBool` decides `IsHookShapedRSK`. -/
theorem isHookShapedRSKBool_eq_true_iff (π : FinPerm) :
    isHookShapedRSKBool π = true ↔ IsHookShapedRSK π := by
  simp [isHookShapedRSKBool, natLtBool_eq_false_iff, isHookShapedRSK_iff_not_mem,
    ← evalRS_eq, List.ofFn_eq_map]

/-- Running `BiSC(A_{≤ 5}, 4)` on the hook-shaped RSK class recovers `hookMeshBasis`. -/
theorem biscOnSet_hookShapedRSK_five_four :
    biscOnSet {π : FinPerm | IsHookShapedRSK π} 5 4 = hookMeshBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset isHookShapedRSKBool_eq_true_iff]; decide


end Papers.arxiv_2411_17778
