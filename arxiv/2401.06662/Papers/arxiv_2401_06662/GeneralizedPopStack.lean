module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.Defs

import Mathlib.Data.List.SplitBy

/-!
# Generalized `(r, 1)`-Stacks and `(r, 1)`-Pop Stacks of Bounded Depth

Formalization of Section 3.2 ("Generalizing pop stacks") of Mansour, Skogman, and Smith,
*Sorting inversion sequences*, under standard Lean axioms.

## Main declarations

- **Value-position runs and insertion**: `valueRuns`, `insertAtValuePos`, with `_def` and
  `@[simp, grind =]` API lemmas, sorted-run cardinality (`length_valueRuns_eq_card_toFinset`), and
  last-run equivalence (`insertAtValuePos_pred_eq_of_sorted`).
- **Generalized `(r, 1)`-stacks and `(r, 1)`-pop stacks of depth `d`**: `GenStackStep`,
  `IsGenStackSortableWord`, `GenPopStackStep`, `IsGenPopStackSortableWord`, monotonicity in `r`
  and `d`, `r = 0` reductions (`isGenStackSortableWord_zero_iff`,
  `isGenPopStackSortableWord_zero_iff`), sublist heredity, and the four-stage Figure 3 trace
  witness (`fig3TraceWitness`).
- **Depth-truncation proposition**: `isGenStackSortableWord_iff_of_lt` and
  `isGenPopStackSortableWord_iff_of_lt` showing that for `d < r`, an `(r, 1)`-stack or
  `(r, 1)`-pop stack of depth `d` sorts the exact same words as when `r = d`.
- **Algorithm 3, characterization, and optimality for depth 2**: `popStackSort2Step`,
  `popStackSort2State`, `popStackSort2Alg`, `popStackSort2Alg_steps`,
  `isGenPopStackSortableWord_two_two_iff_avoids`, `isSortedWord_popStackSort2Alg_iff`,
  `popStackSort2Alg_optimal`, `popStackSort2Alg_sorts_of_sortable`, canonical `IsInversionSeq`/
  `InversionSequence`/`Perm` bridges, and `isGenPopStackSortableWord_two_two_witness`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6), Section 3.2
(lines 537–712):
- Definition of `(r, 1)`-stack and `(r, 1)`-pop stack of depth `d` (lines 541–545, 451):
  `valueRuns`, `insertAtValuePos`, `GenStackStep`, `IsGenStackSortableWord`, `GenPopStackStep`,
  `IsGenPopStackSortableWord`, `isGenStackSortableWord_zero_iff`,
  `isGenPopStackSortableWord_zero_iff`.
- Example and Figure 3 (lines 546–629): `fig3TraceWitness`.
- Proposition on `d < r` (lines 636–637): `isGenStackSortableWord_iff_of_lt`,
  `isGenPopStackSortableWord_iff_of_lt`.
- Theorem `T:2-1-2_pop` (lines 647–655): `isGenPopStackSortableWord_two_two_iff_avoids`,
  `canonicalInvSeq_isGenPopStackSortableWord_two_two_iff`,
  `filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs`.
- Algorithm 3 `A:(2,1)-popD2` (lines 661–699): `popStackSort2Step`, `popStackSort2State`,
  `popStackSort2Alg`, `popStackSort2Alg_steps`.
- Optimality Theorem (lines 703–712): `isSortedWord_popStackSort2Alg_iff`,
  `popStackSort2Alg_optimal`, `popStackSort2Alg_sorts_of_sortable`.

## Formalization Notes

- In Algorithm 3 (`InvSeqFinal.tex:686–687`), the pseudocode writes `p_i` for the current input
  entry `w_i`; `popStackSort2Step` reads this as `w_i`, and `popStackSort2Alg` flushes the
  remaining stack onto the output after consuming the input.
- The Optimality Theorem (`InvSeqFinal.tex:703`) states that Algorithm 3 is optimal for sorting
  words with an `(r, 1)`-pop stack of depth `2`. Because `popStackSort2Alg` uses `k = 1` pushes
  into the second value position, it executes directly as a `GenPopStackStep r 2` computation
  when `2 ≤ r` (`popStackSort2Alg_steps`, `popStackSort2Alg_optimal`), while for all `r : ℕ`
  (including `r = 0` and `r = 1`, where `(r, 1)`-pop-stack-sortability is strictly stronger)
  `popStackSort2Alg` still sorts every `(r, 1)`-pop-stack-sortable word of depth `2`
  (`popStackSort2Alg_sorts_of_sortable`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Value-position runs and insertion -/

/-- Partition a stack `s : List α` (ordered from top = head to bottom = last) into consecutive
maximal equal-value runs. -/
def valueRuns {α : Type*} [DecidableEq α] (s : List α) : List (List α) :=
  s.splitBy (fun x y ↦ decide (x = y))

theorem valueRuns_def {α : Type*} [DecidableEq α] (s : List α) :
    valueRuns s = s.splitBy (fun x y ↦ decide (x = y)) := rfl

@[simp, grind =] theorem valueRuns_nil {α : Type*} [DecidableEq α] :
    valueRuns ([] : List α) = [] := rfl

@[simp, grind =] theorem valueRuns_eq_nil {α : Type*} [DecidableEq α] {s : List α} :
    valueRuns s = [] ↔ s = [] := List.splitBy_eq_nil

@[simp, grind =] theorem flatten_valueRuns {α : Type*} [DecidableEq α] (s : List α) :
    (valueRuns s).flatten = s := List.flatten_splitBy _ s

@[simp] theorem nil_notMem_valueRuns {α : Type*} [DecidableEq α] (s : List α) :
    [] ∉ valueRuns s := List.nil_notMem_splitBy _ s

theorem ne_nil_of_mem_valueRuns {α : Type*} [DecidableEq α] {s r : List α}
    (hr : r ∈ valueRuns s) : r ≠ [] := List.ne_nil_of_mem_splitBy hr

theorem isChain_eq_of_mem_valueRuns {α : Type*} [DecidableEq α] {s r : List α}
    (hr : r ∈ valueRuns s) : r.IsChain (· = ·) := by
  simpa only [decide_eq_true_eq] using List.isChain_of_mem_splitBy hr

private lemma mem_eq_head_of_isChain_eq {α : Type*} {a : α} {t : List α}
    (hc : (a :: t).IsChain (· = ·)) : ∀ x ∈ a :: t, x = a := by
  induction t generalizing a with
  | nil => intro x hx; simpa using hx
  | cons b t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hab, hbt⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · rfl
    · exact (ih hbt x hxt).trans hab.symm

private lemma eq_of_isChain_eq {α : Type*} {r : List α} (hc : r.IsChain (· = ·))
    {v x : α} (hv : v ∈ r) (hx : x ∈ r) : x = v := by
  cases r with
  | nil => simp at hv
  | cons a t =>
    have hxv := mem_eq_head_of_isChain_eq hc x hx
    have hvv := mem_eq_head_of_isChain_eq hc v hv
    exact hxv.trans hvv.symm

theorem mem_valueRuns_const {α : Type*} [DecidableEq α] {s r : List α}
    (hr : r ∈ valueRuns s) : ∃ v : α, ∀ x ∈ r, x = v := by
  have hch := isChain_eq_of_mem_valueRuns hr
  cases r with
  | nil => exact absurd hr (nil_notMem_valueRuns s)
  | cons v t => exact ⟨v, mem_eq_head_of_isChain_eq hch⟩

private lemma isChain_ne_of_splitBy_aux {α : Type*} [DecidableEq α] {rs : List (List α)}
    (hconst : ∀ r ∈ rs, r.IsChain (· = ·))
    (hch : rs.IsChain fun r₁ r₂ ↦ ∃ h₁ h₂, decide (r₁.getLast h₁ = r₂.head h₂) = false) :
    rs.IsChain fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x ≠ y := by
  induction rs with
  | nil => exact List.isChain_nil
  | cons r₁ rs ih =>
    cases rs with
    | nil => exact List.isChain_singleton r₁
    | cons r₂ rs' =>
      rcases List.isChain_cons_cons.mp hch with ⟨⟨h₁, h₂, hne⟩, htail⟩
      rw [decide_eq_false_iff_not] at hne
      have hr₁ := hconst r₁ List.mem_cons_self
      have hr₂ := hconst r₂ (List.mem_cons_of_mem r₁ List.mem_cons_self)
      have hih := ih (fun r hr ↦ hconst r (List.mem_cons_of_mem r₁ hr)) htail
      refine List.isChain_cons_cons.mpr ⟨fun x hx y hy ↦ ?_, hih⟩
      have hx' : x = r₁.getLast h₁ := eq_of_isChain_eq hr₁ (List.getLast_mem h₁) hx
      have hy' : y = r₂.head h₂ := eq_of_isChain_eq hr₂ (List.head_mem h₂) hy
      rwa [hx', hy']

theorem isChain_ne_of_valueRuns {α : Type*} [DecidableEq α] (s : List α) :
    (valueRuns s).IsChain fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x ≠ y :=
  isChain_ne_of_splitBy_aux (fun _ hr ↦ isChain_eq_of_mem_valueRuns hr)
    (List.isChain_getLast_head_splitBy (fun x y : α ↦ decide (x = y)) s)

private lemma pairwise_lt_of_pairwise_le_and_isChain {α : Type*} [LinearOrder α]
    {rs : List (List α)} (hle : rs.flatten.Pairwise (· ≤ ·))
    (hch : rs.IsChain fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x ≠ y)
    (hne : [] ∉ rs) :
    rs.Pairwise fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x < y := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons r₁ rs ih =>
    have h₁ : r₁ ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_self)
    have hne' : [] ∉ rs := fun h ↦ hne (List.mem_cons_of_mem r₁ h)
    rw [List.flatten_cons, List.pairwise_append] at hle
    have hih := ih hle.2.1 hch.tail hne'
    rw [List.pairwise_cons]
    refine ⟨?_, hih⟩
    cases rs with
    | nil => intro _ h; simp at h
    | cons r₂ rs' =>
      have h₂ : r₂ ≠ [] := fun h ↦ hne' (h ▸ List.mem_cons_self)
      obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil r₂ h₂
      have h12 := (List.isChain_cons_cons.mp hch).1
      intro r hr x hx y hy
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact lt_of_le_of_ne (hle.2.2 x hx y (by simp [hy])) (h12 x hx y hy)
      · have hxy₀ : x < y₀ :=
          lt_of_le_of_ne (hle.2.2 x hx y₀ (by simp [hy₀])) (h12 x hx y₀ hy₀)
        have hy₀y : y₀ < y := (List.pairwise_cons.mp hih).1 r hr' y₀ hy₀ y hy
        exact hxy₀.trans hy₀y

theorem pairwise_lt_valueRuns {α : Type*} [LinearOrder α] {s : List α}
    (hs : s.Pairwise (· ≤ ·)) :
    (valueRuns s).Pairwise fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x < y :=
  pairwise_lt_of_pairwise_le_and_isChain (by simpa using hs) (isChain_ne_of_valueRuns s)
    (nil_notMem_valueRuns s)

private lemma card_toFinset_flatten_of_pairwise_lt {α : Type*} [LinearOrder α]
    {rs : List (List α)} (hconst : ∀ r ∈ rs, r.IsChain (· = ·)) (hne : [] ∉ rs)
    (hpw : rs.Pairwise fun r₁ r₂ ↦ ∀ x ∈ r₁, ∀ y ∈ r₂, x < y) :
    rs.flatten.toFinset.card = rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hrne : r ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_self)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil r hrne
    have hreq : ∀ x ∈ r, x = v := fun x hx ↦
      eq_of_isChain_eq (hconst r List.mem_cons_self) hv hx
    have hpw' := List.pairwise_cons.mp hpw
    have hlt_tail : ∀ y ∈ rs.flatten, v < y := by
      intro y hy
      rw [List.mem_flatten] at hy
      rcases hy with ⟨r', hr', hyr'⟩
      exact hpw'.1 r' hr' v hv y hyr'
    have hnotmem : v ∉ rs.flatten := fun h ↦ (hlt_tail v h).false
    have hr_toFinset : r.toFinset = {v} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨hreq x, fun h ↦ h ▸ hv⟩
    rw [List.flatten_cons, List.toFinset_append, hr_toFinset, Finset.singleton_union,
      Finset.card_insert_of_notMem (by simpa using hnotmem), List.length_cons,
      ih (fun r' hr' ↦ hconst r' (List.mem_cons_of_mem r hr'))
        (fun h ↦ hne (List.mem_cons_of_mem r h)) hpw'.2]

theorem length_valueRuns_eq_card_toFinset {α : Type*} [LinearOrder α] {s : List α}
    (hs : s.Pairwise (· ≤ ·)) : (valueRuns s).length = s.toFinset.card := by
  have h := card_toFinset_flatten_of_pairwise_lt
    (fun _ hr ↦ isChain_eq_of_mem_valueRuns hr) (nil_notMem_valueRuns s)
    (pairwise_lt_valueRuns hs)
  simpa using h.symm

private lemma card_toFinset_le_length_of_const_runs {α : Type*} [DecidableEq α]
    {rs : List (List α)} (hconst : ∀ r ∈ rs, r.IsChain (· = ·)) (hne : [] ∉ rs) :
    rs.flatten.toFinset.card ≤ rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hrne : r ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_self)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil r hrne
    have hreq : ∀ x ∈ r, x = v := fun x hx ↦
      eq_of_isChain_eq (hconst r List.mem_cons_self) hv hx
    have hr_toFinset : r.toFinset = {v} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨hreq x, fun h ↦ h ▸ hv⟩
    rw [List.flatten_cons, List.toFinset_append, hr_toFinset, Finset.singleton_union,
      List.length_cons]
    have hle := Finset.card_insert_le v rs.flatten.toFinset
    have hih := ih (fun r' hr' ↦ hconst r' (List.mem_cons_of_mem r hr'))
      (fun h ↦ hne (List.mem_cons_of_mem r h))
    omega

theorem valueRuns_append_of_ne {α : Type*} [DecidableEq α] {l m : List α}
    (h : ∀ x ∈ l.getLast?, ∀ y ∈ m.head?, x ≠ y) :
    valueRuns (l ++ m) = valueRuns l ++ valueRuns m :=
  List.splitBy_append fun x hx y hy ↦ decide_eq_false (h x hx y hy)

/-- Insert `x` immediately after the first `k` equal-value runs of `s`. When `k = 0`, this pushes
`x` onto the top of `s`. -/
def insertAtValuePos {α : Type*} [DecidableEq α] (x : α) (k : ℕ) (s : List α) : List α :=
  ((valueRuns s).take k).flatten ++ x :: ((valueRuns s).drop k).flatten

theorem insertAtValuePos_def {α : Type*} [DecidableEq α] (x : α) (k : ℕ) (s : List α) :
    insertAtValuePos x k s =
      ((valueRuns s).take k).flatten ++ x :: ((valueRuns s).drop k).flatten := rfl

@[simp, grind =] theorem insertAtValuePos_nil {α : Type*} [DecidableEq α] (x : α) (k : ℕ) :
    insertAtValuePos x k [] = [x] := by simp [insertAtValuePos]

@[simp, grind =] theorem insertAtValuePos_zero {α : Type*} [DecidableEq α] (x : α)
    (s : List α) : insertAtValuePos x 0 s = x :: s := by simp [insertAtValuePos]

theorem insertAtValuePos_eq_append_of_le {α : Type*} [DecidableEq α] (x : α) {k : ℕ}
    {s : List α} (hk : (valueRuns s).length ≤ k) :
    insertAtValuePos x k s = s ++ [x] := by
  simp [insertAtValuePos, List.take_of_length_le hk, List.drop_of_length_le hk]

theorem sublist_insertAtValuePos {α : Type*} [DecidableEq α] (x : α) (k : ℕ) (s : List α) :
    s <+ insertAtValuePos x k s := by
  have hcat : ((valueRuns s).take k).flatten ++ ((valueRuns s).drop k).flatten = s := by
    rw [← List.flatten_append, List.take_append_drop, flatten_valueRuns]
  conv_lhs => rw [← hcat]
  exact List.Sublist.append_left (List.sublist_cons_self x _) _

theorem perm_insertAtValuePos {α : Type*} [DecidableEq α] (x : α) (k : ℕ) (s : List α) :
    (insertAtValuePos x k s).Perm (x :: s) := by
  have hcat : ((valueRuns s).take k).flatten ++ ((valueRuns s).drop k).flatten = s := by
    rw [← List.flatten_append, List.take_append_drop, flatten_valueRuns]
  rw [insertAtValuePos_def]
  conv_rhs => rw [← hcat]
  exact List.perm_middle

@[simp, grind =] theorem mem_insertAtValuePos {α : Type*} [DecidableEq α] {x y : α} {k : ℕ}
    {s : List α} : y ∈ insertAtValuePos x k s ↔ y = x ∨ y ∈ s := by
  rw [(perm_insertAtValuePos x k s).mem_iff, List.mem_cons]

@[simp, grind =] theorem toFinset_insertAtValuePos {α : Type*} [DecidableEq α] (x : α) (k : ℕ)
    (s : List α) : (insertAtValuePos x k s).toFinset = insert x s.toFinset := by
  ext y
  simp

@[simp, grind =] theorem length_insertAtValuePos {α : Type*} [DecidableEq α] (x : α) (k : ℕ)
    (s : List α) : (insertAtValuePos x k s).length = s.length + 1 := by
  simpa using (perm_insertAtValuePos x k s).length_eq

theorem insertAtValuePos_pred_eq_of_sorted {α : Type*} [LinearOrder α] {x : α} {s : List α}
    (hs : s.Pairwise (· ≤ ·)) (hk : 0 < (valueRuns s).length) (hxs : x ∈ s)
    (hs' : (insertAtValuePos x (valueRuns s).length s).Pairwise (· ≤ ·)) :
    insertAtValuePos x ((valueRuns s).length - 1) s =
      insertAtValuePos x (valueRuns s).length s := by
  set m := (valueRuns s).length
  have hne : valueRuns s ≠ [] := List.ne_nil_of_length_pos hk
  set lastRun := (valueRuns s).getLast hne
  have hlast_mem : lastRun ∈ valueRuns s := List.getLast_mem hne
  have hlast_ne : lastRun ≠ [] := ne_nil_of_mem_valueRuns hlast_mem
  have hsplit : (valueRuns s).take (m - 1) ++ [lastRun] = valueRuns s := by
    have hdropLast : (valueRuns s).take (m - 1) = (valueRuns s).dropLast := by
      simp [List.dropLast_eq_take, m]
    rw [hdropLast]
    exact List.dropLast_append_getLast hne
  have hdrop : (valueRuns s).drop (m - 1) = [lastRun] := by
    have htd := List.take_append_drop (m - 1) (valueRuns s)
    conv_rhs at htd => rw [← hsplit]
    exact List.append_cancel_left htd
  have hflat : ((valueRuns s).take (m - 1)).flatten ++ lastRun = s := by
    conv_rhs => rw [← flatten_valueRuns s, ← hsplit]
    simp
  have hcat' : insertAtValuePos x m s = s ++ [x] := insertAtValuePos_eq_append_of_le x le_rfl
  rw [hcat'] at hs'
  have hle_x : ∀ y ∈ s, y ≤ x := fun y hy ↦ (List.pairwise_append.mp hs').2.2 y hy x (by simp)
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil lastRun hlast_ne
  have hvs : v ∈ s := hflat ▸ List.mem_append_right _ hv
  have hv_le_x : v ≤ x := hle_x v hvs
  have hx_le_v : x ≤ v := by
    rw [← hflat, List.mem_append] at hxs
    rcases hxs with hx_pfx | hx_last
    · rw [← hflat, List.pairwise_append] at hs
      exact hs.2.2 x hx_pfx v hv
    · exact (eq_of_isChain_eq (isChain_eq_of_mem_valueRuns hlast_mem) hv hx_last).le
  have hxv : x = v := le_antisymm hx_le_v hv_le_x
  have hlast_all_x : ∀ y ∈ lastRun, y = x := fun y hy ↦
    (eq_of_isChain_eq (isChain_eq_of_mem_valueRuns hlast_mem) hv hy).trans hxv.symm
  have hx_comm : ∀ r : List α, (∀ y ∈ r, y = x) → x :: r = r ++ [x] := fun r hr ↦ by
    induction r with
    | nil => rfl
    | cons a t ih =>
      have ha : a = x := hr a List.mem_cons_self
      subst ha
      exact congrArg (a :: ·) (ih (fun y hy ↦ hr y (List.mem_cons_of_mem a hy)))
  rw [insertAtValuePos_def, hdrop, List.flatten_singleton, hx_comm lastRun hlast_all_x,
    ← List.append_assoc, hflat, hcat']

/-! ### 2. Generalized `(r, 1)`-stacks and `(r, 1)`-pop stacks of depth `d` -/

/-- Nondeterministic `(r, 1)`-stack transition of depth `d` on configurations
`(input, stack, output)`: push the head of `input` into any of the top `r` value positions
provided the resulting stack has at most `d` distinct values, or pop the top element of `stack`
to the end of `output`. -/
inductive GenStackStep {α : Type*} [DecidableEq α] (r d : ℕ) :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (k : ℕ) (inp s out : List α) (hkr : k < r)
      (hks : k ≤ (valueRuns s).length)
      (hdepth : (insertAtValuePos x k s).toFinset.card ≤ d) :
      GenStackStep r d (x :: inp, s, out) (inp, insertAtValuePos x k s, out)
  | pop (top : α) (inp s out : List α) :
      GenStackStep r d (inp, top :: s, out) (inp, s, out ++ [top])

/-- A word `w : List α` is sortable by an `(r, 1)`-stack of depth `d` when `(w, [], [])` can
reach `([], [], out)` for some weakly increasing word `out`. -/
def IsGenStackSortableWord {α : Type*} [LinearOrder α] (r d : ℕ) (w : List α) : Prop :=
  ∃ out : List α,
    Relation.ReflTransGen (GenStackStep r d) (w, [], []) ([], [], out) ∧ IsSortedWord out

theorem isGenStackSortableWord_def {α : Type*} [LinearOrder α] (r d : ℕ) (w : List α) :
    IsGenStackSortableWord r d w ↔
      ∃ out : List α,
        Relation.ReflTransGen (GenStackStep r d) (w, [], []) ([], [], out) ∧
          IsSortedWord out := Iff.rfl

@[simp] theorem isGenStackSortableWord_nil {α : Type*} [LinearOrder α] (r d : ℕ) :
    IsGenStackSortableWord r d ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

/-- For `r = 0`, an `(0, 1)`-stack of depth `d` cannot push any entries, so it sorts only the
empty word. -/
@[simp] theorem isGenStackSortableWord_zero_iff {α : Type*} [LinearOrder α] {d : ℕ}
    {w : List α} : IsGenStackSortableWord 0 d w ↔ w = [] := by
  refine ⟨fun ⟨_, hsteps, _⟩ ↦ ?_, fun h ↦ h ▸ isGenStackSortableWord_nil 0 d⟩
  have hfix : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (GenStackStep 0 d) c₁ c₂ → c₁.1 = c₂.1 := by
    intro c₁ c₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih =>
      cases hstep with
      | push _ k _ _ _ hkr => exact absurd hkr (Nat.not_lt_zero k)
      | pop _ _ _ _ => exact ih
  exact hfix hsteps

/-- Nondeterministic `(r, 1)`-pop stack transition of depth `d` on configurations
`(input, stack, output)`: push into any of the top `r` value positions subject to depth `d`,
or flush the entire stack onto the end of `output`. -/
inductive GenPopStackStep {α : Type*} [DecidableEq α] (r d : ℕ) :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (k : ℕ) (inp s out : List α) (hkr : k < r)
      (hks : k ≤ (valueRuns s).length)
      (hdepth : (insertAtValuePos x k s).toFinset.card ≤ d) :
      GenPopStackStep r d (x :: inp, s, out) (inp, insertAtValuePos x k s, out)
  | pop (inp s out : List α) :
      GenPopStackStep r d (inp, s, out) (inp, [], out ++ s)

/-- A word `w : List α` is sortable by an `(r, 1)`-pop stack of depth `d` when `(w, [], [])`
can reach `([], [], out)` for some weakly increasing word `out`. -/
def IsGenPopStackSortableWord {α : Type*} [LinearOrder α] (r d : ℕ) (w : List α) : Prop :=
  ∃ out : List α,
    Relation.ReflTransGen (GenPopStackStep r d) (w, [], []) ([], [], out) ∧ IsSortedWord out

theorem isGenPopStackSortableWord_def {α : Type*} [LinearOrder α] (r d : ℕ) (w : List α) :
    IsGenPopStackSortableWord r d w ↔
      ∃ out : List α,
        Relation.ReflTransGen (GenPopStackStep r d) (w, [], []) ([], [], out) ∧
          IsSortedWord out := Iff.rfl

@[simp] theorem isGenPopStackSortableWord_nil {α : Type*} [LinearOrder α] (r d : ℕ) :
    IsGenPopStackSortableWord r d ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

/-- For `r = 0`, a `(0, 1)`-pop stack of depth `d` cannot push any entries, so it sorts only the
empty word. -/
@[simp] theorem isGenPopStackSortableWord_zero_iff {α : Type*} [LinearOrder α] {d : ℕ}
    {w : List α} : IsGenPopStackSortableWord 0 d w ↔ w = [] := by
  refine ⟨fun ⟨_, hsteps, _⟩ ↦ ?_, fun h ↦ h ▸ isGenPopStackSortableWord_nil 0 d⟩
  have hfix : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (GenPopStackStep 0 d) c₁ c₂ → c₁.1 = c₂.1 := by
    intro c₁ c₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih =>
      cases hstep with
      | push _ k _ _ _ hkr => exact absurd hkr (Nat.not_lt_zero k)
      | pop _ _ _ => exact ih
  exact hfix hsteps

theorem GenStackStep.mono_r {α : Type*} [DecidableEq α] {r₁ r₂ d : ℕ} (hr : r₁ ≤ r₂)
    {c₁ c₂ : List α × List α × List α} (h : GenStackStep r₁ d c₁ c₂) :
    GenStackStep r₂ d c₁ c₂ := by
  cases h with
  | push x k inp s out hkr hks hdepth =>
    exact .push x k inp s out (lt_of_lt_of_le hkr hr) hks hdepth
  | pop top inp s out => exact .pop top inp s out

theorem GenStackStep.mono_d {α : Type*} [DecidableEq α] {r d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {c₁ c₂ : List α × List α × List α} (h : GenStackStep r d₁ c₁ c₂) :
    GenStackStep r d₂ c₁ c₂ := by
  cases h with
  | push x k inp s out hkr hks hdepth =>
    exact .push x k inp s out hkr hks (le_trans hdepth hd)
  | pop top inp s out => exact .pop top inp s out

theorem IsGenStackSortableWord.mono_r {α : Type*} [LinearOrder α] {r₁ r₂ d : ℕ}
    (hr : r₁ ≤ r₂) {w : List α} (hw : IsGenStackSortableWord r₁ d w) :
    IsGenStackSortableWord r₂ d w := by
  rcases hw with ⟨out, hsteps, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ GenStackStep.mono_r hr h) (w, [], []) ([], [], out)
      hsteps,
    hsort⟩

theorem IsGenStackSortableWord.mono_d {α : Type*} [LinearOrder α] {r d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {w : List α} (hw : IsGenStackSortableWord r d₁ w) :
    IsGenStackSortableWord r d₂ w := by
  rcases hw with ⟨out, hsteps, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ GenStackStep.mono_d hd h) (w, [], []) ([], [], out)
      hsteps,
    hsort⟩

theorem GenPopStackStep.mono_r {α : Type*} [DecidableEq α] {r₁ r₂ d : ℕ} (hr : r₁ ≤ r₂)
    {c₁ c₂ : List α × List α × List α} (h : GenPopStackStep r₁ d c₁ c₂) :
    GenPopStackStep r₂ d c₁ c₂ := by
  cases h with
  | push x k inp s out hkr hks hdepth =>
    exact .push x k inp s out (lt_of_lt_of_le hkr hr) hks hdepth
  | pop inp s out => exact .pop inp s out

theorem GenPopStackStep.mono_d {α : Type*} [DecidableEq α] {r d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {c₁ c₂ : List α × List α × List α} (h : GenPopStackStep r d₁ c₁ c₂) :
    GenPopStackStep r d₂ c₁ c₂ := by
  cases h with
  | push x k inp s out hkr hks hdepth =>
    exact .push x k inp s out hkr hks (le_trans hdepth hd)
  | pop inp s out => exact .pop inp s out

theorem IsGenPopStackSortableWord.mono_r {α : Type*} [LinearOrder α] {r₁ r₂ d : ℕ}
    (hr : r₁ ≤ r₂) {w : List α} (hw : IsGenPopStackSortableWord r₁ d w) :
    IsGenPopStackSortableWord r₂ d w := by
  rcases hw with ⟨out, hsteps, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ GenPopStackStep.mono_r hr h) (w, [], [])
      ([], [], out) hsteps,
    hsort⟩

theorem IsGenPopStackSortableWord.mono_d {α : Type*} [LinearOrder α] {r d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {w : List α} (hw : IsGenPopStackSortableWord r d₁ w) :
    IsGenPopStackSortableWord r d₂ w := by
  rcases hw with ⟨out, hsteps, hsort⟩
  exact ⟨out,
    Relation.ReflTransGen.mono (fun _ _ h ↦ GenPopStackStep.mono_d hd h) (w, [], [])
      ([], [], out) hsteps,
    hsort⟩

/-- Four-stage Figure 3 witness for a `(3, 1)`-stack starting from stack `[0, 0, 3, 4, 6, 6]`
and remaining input `[2, 3, 0]`: pushing `2` at slot `1`, `3` at slot `2`, and `0` at slot `0`
(valid whenever depth `d ≥ 5`). -/
theorem fig3TraceWitness :
    valueRuns ([0, 0, 3, 4, 6, 6] : List ℕ) = [[0, 0], [3], [4], [6, 6]] ∧
      insertAtValuePos (2 : ℕ) 1 [0, 0, 3, 4, 6, 6] = [0, 0, 2, 3, 4, 6, 6] ∧
      insertAtValuePos (3 : ℕ) 2 [0, 0, 2, 3, 4, 6, 6] = [0, 0, 2, 3, 3, 4, 6, 6] ∧
      insertAtValuePos (0 : ℕ) 0 [0, 0, 2, 3, 3, 4, 6, 6] = [0, 0, 0, 2, 3, 3, 4, 6, 6] ∧
      ∀ {d : ℕ}, 5 ≤ d →
        Relation.ReflTransGen (GenStackStep 3 d)
          (([2, 3, 0] : List ℕ), [0, 0, 3, 4, 6, 6], [])
          ([], [0, 0, 0, 2, 3, 3, 4, 6, 6], []) := by
  refine ⟨by decide, by decide, by decide, by decide, fun {d} hd ↦ ?_⟩
  have h1 : GenStackStep 3 d ([2, 3, 0], [0, 0, 3, 4, 6, 6], [])
      ([3, 0], [0, 0, 2, 3, 4, 6, 6], []) := by
    have hs : insertAtValuePos (2 : ℕ) 1 [0, 0, 3, 4, 6, 6] = [0, 0, 2, 3, 4, 6, 6] := by decide
    have hc : (insertAtValuePos (2 : ℕ) 1 [0, 0, 3, 4, 6, 6]).toFinset.card ≤ d := by
      have h5 : (insertAtValuePos (2 : ℕ) 1 [0, 0, 3, 4, 6, 6]).toFinset.card = 5 := by decide
      omega
    exact hs ▸ .push 2 1 [3, 0] [0, 0, 3, 4, 6, 6] [] (by decide) (by decide) hc
  have h2 : GenStackStep 3 d ([3, 0], [0, 0, 2, 3, 4, 6, 6], [])
      ([0], [0, 0, 2, 3, 3, 4, 6, 6], []) := by
    have hs : insertAtValuePos (3 : ℕ) 2 [0, 0, 2, 3, 4, 6, 6] = [0, 0, 2, 3, 3, 4, 6, 6] := by
      decide
    have hc : (insertAtValuePos (3 : ℕ) 2 [0, 0, 2, 3, 4, 6, 6]).toFinset.card ≤ d := by
      have h5 : (insertAtValuePos (3 : ℕ) 2 [0, 0, 2, 3, 4, 6, 6]).toFinset.card = 5 := by decide
      omega
    exact hs ▸ .push 3 2 [0] [0, 0, 2, 3, 4, 6, 6] [] (by decide) (by decide) hc
  have h3 : GenStackStep 3 d ([0], [0, 0, 2, 3, 3, 4, 6, 6], [])
      ([], [0, 0, 0, 2, 3, 3, 4, 6, 6], []) := by
    have hs : insertAtValuePos (0 : ℕ) 0 [0, 0, 2, 3, 3, 4, 6, 6] =
        [0, 0, 0, 2, 3, 3, 4, 6, 6] := by decide
    have hc : (insertAtValuePos (0 : ℕ) 0 [0, 0, 2, 3, 3, 4, 6, 6]).toFinset.card ≤ d := by
      have h5 : (insertAtValuePos (0 : ℕ) 0 [0, 0, 2, 3, 3, 4, 6, 6]).toFinset.card = 5 := by
        decide
      omega
    exact hs ▸ .push 0 0 [] [0, 0, 2, 3, 3, 4, 6, 6] [] (by decide) (by decide) hc
  exact .head h1 (.head h2 (.single h3))

/-! #### Invariants and sublist heredity -/

private lemma genStack_sorted_append {α : Type*} [LinearOrder α] {r d : ℕ}
    {c : List α × List α × List α} {out_final : List α}
    (hr : Relation.ReflTransGen (GenStackStep r d) c ([], [], out_final))
    (hsort : IsSortedWord out_final) : IsSortedWord (c.2.2 ++ c.2.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => simpa using hsort
  | head hstep _ ih =>
    cases hstep with
    | push x k inp s out _ _ _ =>
      dsimp only at ih ⊢
      exact ih.sublist (List.Sublist.append_left (sublist_insertAtValuePos x k s) out)
    | pop top inp s out =>
      simpa [List.append_assoc] using ih

private lemma genPopStack_sorted_append {α : Type*} [LinearOrder α] {r d : ℕ}
    {c : List α × List α × List α} {out_final : List α}
    (hr : Relation.ReflTransGen (GenPopStackStep r d) c ([], [], out_final))
    (hsort : IsSortedWord out_final) : IsSortedWord (c.2.2 ++ c.2.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => simpa using hsort
  | head hstep _ ih =>
    cases hstep with
    | push x k inp s out _ _ _ =>
      dsimp only at ih ⊢
      exact ih.sublist (List.Sublist.append_left (sublist_insertAtValuePos x k s) out)
    | pop inp s out =>
      simpa using ih

private lemma genPopStack_exists_suffix_perm {α : Type*} [DecidableEq α] {r d : ℕ}
    {c : List α × List α × List α} {out_final : List α}
    (hr : Relation.ReflTransGen (GenPopStackStep r d) c ([], [], out_final)) :
    ∃ tail : List α, out_final = c.2.2 ++ tail ∧ tail.Perm (c.2.1 ++ c.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, .refl []⟩
  | head hstep _ ih =>
    rcases ih with ⟨tail, hcat, hperm⟩
    cases hstep with
    | push x k inp s out _ _ _ =>
      dsimp only at hcat hperm ⊢
      have h1 : (insertAtValuePos x k s ++ inp).Perm ((x :: s) ++ inp) :=
        (perm_insertAtValuePos x k s).append_right inp
      have h2 : ((x :: s) ++ inp).Perm (s ++ x :: inp) := by
        simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right inp
      exact ⟨tail, hcat, hperm.trans (h1.trans h2)⟩
    | pop inp s out =>
      dsimp only at hcat hperm ⊢
      exact ⟨s ++ tail, by simpa [List.append_assoc] using hcat, hperm.append_left s⟩

private lemma exists_insertAtValuePos_sublist_of_sorted {α : Type*} [LinearOrder α]
    {s s₀ : List α} (hs : s.Pairwise (· ≤ ·)) (hs₀ : s₀ <+ s) (k : ℕ) (x : α) :
    ∃ k₀ ≤ k, k₀ ≤ (valueRuns s₀).length ∧
      insertAtValuePos x k₀ s₀ <+ insertAtValuePos x k s := by
  let L := ((valueRuns s).take k).flatten
  let R := ((valueRuns s).drop k).flatten
  have hLR : L ++ R = s := by
    dsimp [L, R]
    rw [← List.flatten_append, List.take_append_drop, flatten_valueRuns]
  have hsplit : ∃ L₀ R₀, L₀ <+ L ∧ R₀ <+ R ∧ s₀ = L₀ ++ R₀ := by
    have hs' : s₀ <+ L ++ R := hLR.symm ▸ hs₀
    exact List.sublist_append_iff.mp hs' |> fun ⟨L₀, R₀, heq, hL, hR⟩ ↦ ⟨L₀, R₀, hL, hR, heq⟩
  rcases hsplit with ⟨L₀, R₀, hL₀, hR₀, rfl⟩
  have hpw_runs := pairwise_lt_valueRuns hs
  have hpw_split : (valueRuns s).take k ++ (valueRuns s).drop k = valueRuns s :=
    List.take_append_drop k (valueRuns s)
  have hpw_app := List.pairwise_append.mp (hpw_split ▸ hpw_runs)
  have hlt_LR : ∀ a ∈ L, ∀ b ∈ R, a < b := by
    intro a ha b hb
    rw [List.mem_flatten] at ha hb
    rcases ha with ⟨r₁, hr₁, har₁⟩
    rcases hb with ⟨r₂, hr₂, hbr₂⟩
    exact hpw_app.2.2 r₁ hr₁ r₂ hr₂ a har₁ b hbr₂
  have hlt_L₀R₀ : ∀ a ∈ L₀, ∀ b ∈ R₀, a < b := fun a ha b hb ↦
    hlt_LR a (hL₀.subset ha) b (hR₀.subset hb)
  have hvruns : valueRuns (L₀ ++ R₀) = valueRuns L₀ ++ valueRuns R₀ :=
    valueRuns_append_of_ne fun a ha b hb ↦
      (hlt_L₀R₀ a (List.mem_of_mem_getLast? ha) b (List.mem_of_mem_head? hb)).ne
  refine ⟨(valueRuns L₀).length, ?_, ?_, ?_⟩
  · have hL₀_pw : L₀.Pairwise (· ≤ ·) :=
      hs.sublist (hL₀.trans (hLR ▸ List.sublist_append_left L R))
    rw [length_valueRuns_eq_card_toFinset hL₀_pw]
    have hsub_fin : L₀.toFinset ⊆ L.toFinset := fun y hy ↦ by
      simp only [List.mem_toFinset] at hy ⊢; exact hL₀.subset hy
    have hcard_L : L.toFinset.card ≤ ((valueRuns s).take k).length :=
      card_toFinset_le_length_of_const_runs
        (fun r hr ↦ isChain_eq_of_mem_valueRuns (List.mem_of_mem_take hr))
        (fun h ↦ nil_notMem_valueRuns s (List.mem_of_mem_take h))
    have htake_le : ((valueRuns s).take k).length ≤ k := List.length_take_le k (valueRuns s)
    exact (Finset.card_le_card hsub_fin).trans (hcard_L.trans htake_le)
  · simp [hvruns]
  · simp only [insertAtValuePos_def, hvruns, List.take_left, List.drop_left, flatten_valueRuns]
    exact hL₀.append (hR₀.cons_cons x)

theorem IsGenStackSortableWord.sublist {α : Type*} [LinearOrder α] {r d : ℕ} {u w : List α}
    (hsub : u <+ w) (hw : IsGenStackSortableWord r d w) : IsGenStackSortableWord r d u := by
  rcases hw with ⟨out_final, hsteps, hsort⟩
  have hsim : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen (GenStackStep r d) c ([], [], out_final) →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c.1 → s₀ <+ c.2.1 → o₀ <+ c.2.2 →
      ∃ out' : List α,
        Relation.ReflTransGen (GenStackStep r d) (i₀, s₀, o₀) ([], [], out') ∧
          out' <+ out_final := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro i₀ s₀ o₀ hi hs ho
      cases List.eq_nil_of_sublist_nil hi
      cases List.eq_nil_of_sublist_nil hs
      exact ⟨o₀, .refl, ho⟩
    | head hstep hrest ih =>
      intro i₀ s₀ o₀ hi hs ho
      cases hstep with
      | push x k inp s out hkr hks hdepth =>
        have hss : IsSortedWord s :=
          (isSortedWord_append_iff.mp
            (genStack_sorted_append (.head (.push x k inp s out hkr hks hdepth) hrest) hsort)).2.1
        cases hi with
        | cons _ hi' =>
          exact ih hi' (hs.trans (sublist_insertAtValuePos x k s)) ho
        | cons_cons _ hi' =>
          obtain ⟨k₀, hk₀k, hk₀s, hsub_s⟩ :=
            exists_insertAtValuePos_sublist_of_sorted hss hs k x
          have hcard : (insertAtValuePos x k₀ s₀).toFinset.card ≤ d :=
            (Finset.card_le_card fun y hy ↦ by
              simp only [List.mem_toFinset] at hy ⊢; exact hsub_s.subset hy).trans hdepth
          obtain ⟨out', hr', hout'⟩ := ih hi' hsub_s ho
          exact ⟨out', .head (.push x k₀ _ s₀ o₀ (lt_of_le_of_lt hk₀k hkr) hk₀s hcard) hr',
            hout'⟩
      | pop top inp s out =>
        cases hs with
        | cons _ hs' =>
          exact ih hi hs' (ho.trans (List.sublist_append_left out [top]))
        | cons_cons _ hs' =>
          obtain ⟨out', hr', hout'⟩ := ih hi hs' (ho.append (.refl [top]))
          exact ⟨out', .head (.pop top i₀ _ o₀) hr', hout'⟩
  obtain ⟨out', hr', hout'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  exact ⟨out', hr', hsort.sublist hout'⟩

theorem IsGenPopStackSortableWord.sublist {α : Type*} [LinearOrder α] {r d : ℕ} {u w : List α}
    (hsub : u <+ w) (hw : IsGenPopStackSortableWord r d w) : IsGenPopStackSortableWord r d u := by
  rcases hw with ⟨out_final, hsteps, hsort⟩
  have hsim : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen (GenPopStackStep r d) c ([], [], out_final) →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c.1 → s₀ <+ c.2.1 → o₀ <+ c.2.2 →
      ∃ out' : List α,
        Relation.ReflTransGen (GenPopStackStep r d) (i₀, s₀, o₀) ([], [], out') ∧
          out' <+ out_final := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro i₀ s₀ o₀ hi hs ho
      cases List.eq_nil_of_sublist_nil hi
      cases List.eq_nil_of_sublist_nil hs
      exact ⟨o₀, .refl, ho⟩
    | head hstep hrest ih =>
      intro i₀ s₀ o₀ hi hs ho
      cases hstep with
      | push x k inp s out hkr hks hdepth =>
        have hss : IsSortedWord s :=
          (isSortedWord_append_iff.mp
            (genPopStack_sorted_append
              (.head (.push x k inp s out hkr hks hdepth) hrest) hsort)).2.1
        cases hi with
        | cons _ hi' =>
          exact ih hi' (hs.trans (sublist_insertAtValuePos x k s)) ho
        | cons_cons _ hi' =>
          obtain ⟨k₀, hk₀k, hk₀s, hsub_s⟩ :=
            exists_insertAtValuePos_sublist_of_sorted hss hs k x
          have hcard : (insertAtValuePos x k₀ s₀).toFinset.card ≤ d :=
            (Finset.card_le_card fun y hy ↦ by
              simp only [List.mem_toFinset] at hy ⊢; exact hsub_s.subset hy).trans hdepth
          obtain ⟨out', hr', hout'⟩ := ih hi' hsub_s ho
          exact ⟨out', .head (.push x k₀ _ s₀ o₀ (lt_of_le_of_lt hk₀k hkr) hk₀s hcard) hr',
            hout'⟩
      | pop inp s out =>
        obtain ⟨out', hr', hout'⟩ := ih hi (.refl []) (ho.append hs)
        exact ⟨out', .head (.pop i₀ s₀ o₀) hr', hout'⟩
  obtain ⟨out', hr', hout'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  exact ⟨out', hr', hsort.sublist hout'⟩

/-! ### 3. Depth-truncation proposition (`d < r`) -/

private lemma push_reduce_k_of_sorted {α : Type*} [LinearOrder α] {d : ℕ}
    {x : α} {k : ℕ} {s : List α} (hs : s.Pairwise (· ≤ ·))
    (hks : k ≤ (valueRuns s).length)
    (hs' : (insertAtValuePos x k s).Pairwise (· ≤ ·))
    (hdepth : (insertAtValuePos x k s).toFinset.card ≤ d) :
    ∃ k' < d, k' ≤ (valueRuns s).length ∧
      insertAtValuePos x k' s = insertAtValuePos x k s := by
  by_cases hkd : k < d
  · exact ⟨k, hkd, hks, rfl⟩
  · have hcard_s : s.toFinset.card ≤ d := by
      have hsub : s.toFinset ⊆ (insertAtValuePos x k s).toFinset := by
        intro y hy; simp only [List.mem_toFinset, mem_insertAtValuePos] at hy ⊢; exact Or.inr hy
      exact (Finset.card_le_card hsub).trans hdepth
    have hlen_s : (valueRuns s).length = s.toFinset.card := length_valueRuns_eq_card_toFinset hs
    have hkd_eq : k = d := by omega
    have hlen_eq : (valueRuns s).length = d := by omega
    have hcard_eq : s.toFinset.card = d := by omega
    have hd_pos : 0 < d := by
      have hx_mem : x ∈ (insertAtValuePos x k s).toFinset := by simp
      have hpos := Finset.card_pos.mpr ⟨x, hx_mem⟩
      omega
    have hxs : x ∈ s := by
      by_contra hxn
      have hcard_ins : (insertAtValuePos x k s).toFinset.card = s.toFinset.card + 1 := by
        rw [toFinset_insertAtValuePos, Finset.card_insert_of_notMem (by simpa using hxn)]
      omega
    have hk_eq_len : k = (valueRuns s).length := hkd_eq.trans hlen_eq.symm
    have hpred := insertAtValuePos_pred_eq_of_sorted hs (by omega) hxs (hk_eq_len ▸ hs')
    refine ⟨(valueRuns s).length - 1, by omega, by omega, ?_⟩
    simpa [hk_eq_len] using hpred

/-- For an `(r, 1)`-stack of depth `d` with `d < r`, the machine sorts the exact same words as
when `r = d`. -/
theorem isGenStackSortableWord_iff_of_lt {α : Type*} [LinearOrder α] {d r : ℕ}
    (hdr : d < r) (w : List α) :
    IsGenStackSortableWord r d w ↔ IsGenStackSortableWord d d w := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw.mono_r hdr.le⟩
  rcases hw with ⟨out, hsteps, hsort⟩
  have hred : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen (GenStackStep r d) c ([], [], out) →
      Relation.ReflTransGen (GenStackStep d d) c ([], [], out) := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hstep hrest ih =>
      cases hstep with
      | push x k inp s out₀ hkr hks hdepth =>
        have hs : s.Pairwise (· ≤ ·) :=
          (isSortedWord_append_iff.mp
            (genStack_sorted_append
              (.head (.push x k inp s out₀ hkr hks hdepth) hrest) hsort)).2.1
        have hs' : (insertAtValuePos x k s).Pairwise (· ≤ ·) :=
          (isSortedWord_append_iff.mp (genStack_sorted_append hrest hsort)).2.1
        obtain ⟨k', hk'd, hk's, heq⟩ := push_reduce_k_of_sorted hs hks hs' hdepth
        exact .head (heq ▸ .push x k' inp s out₀ hk'd hk's (by rw [heq]; exact hdepth)) ih
      | pop top inp s out₀ =>
        exact .head (.pop top inp s out₀) ih
  exact ⟨out, hred hsteps, hsort⟩

/-- For an `(r, 1)`-pop stack of depth `d` with `d < r`, the machine sorts the exact same words as
when `r = d`. -/
theorem isGenPopStackSortableWord_iff_of_lt {α : Type*} [LinearOrder α] {d r : ℕ}
    (hdr : d < r) (w : List α) :
    IsGenPopStackSortableWord r d w ↔ IsGenPopStackSortableWord d d w := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw.mono_r hdr.le⟩
  rcases hw with ⟨out, hsteps, hsort⟩
  have hred : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen (GenPopStackStep r d) c ([], [], out) →
      Relation.ReflTransGen (GenPopStackStep d d) c ([], [], out) := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hstep hrest ih =>
      cases hstep with
      | push x k inp s out₀ hkr hks hdepth =>
        have hs : s.Pairwise (· ≤ ·) :=
          (isSortedWord_append_iff.mp
            (genPopStack_sorted_append
              (.head (.push x k inp s out₀ hkr hks hdepth) hrest) hsort)).2.1
        have hs' : (insertAtValuePos x k s).Pairwise (· ≤ ·) :=
          (isSortedWord_append_iff.mp (genPopStack_sorted_append hrest hsort)).2.1
        obtain ⟨k', hk'd, hk's, heq⟩ := push_reduce_k_of_sorted hs hks hs' hdepth
        exact .head (heq ▸ .push x k' inp s out₀ hk'd hk's (by rw [heq]; exact hdepth)) ih
      | pop inp s out₀ =>
        exact .head (.pop inp s out₀) ih
  exact ⟨out, hred hsteps, hsort⟩

/-! ### 4. Algorithm 3, characterization (`T:2-1-2_pop`), and optimality for depth `2` -/

/-- One input-consuming step of `popStackSort2Alg` on `(st, out)` with next input entry `x`.
When `st` has one distinct value `a` and `x ≤ a` (or `st = []`), it pushes `x` to the top
(`k = 0`); when `st` has two distinct values `a, b` and `x = a` or `x = b`, it pushes `x` to slot
`0` or slot `1` (the `(s + 1)`st position); otherwise it pops all of `st` onto `out` and pushes
`x` onto the empty stack. -/
def popStackSort2Step {α : Type*} [LinearOrder α] (x : α) (st out : List α) :
    List α × List α :=
  match valueRuns st with
  | [] => ([x], out)
  | [a :: _] => if x ≤ a then (x :: st, out) else ([x], out ++ st)
  | [a :: _, b :: _] =>
    if x = a then (x :: st, out)
    else if x = b then (insertAtValuePos x 1 st, out)
    else ([x], out ++ st)
  | _ => ([x], out ++ st)

theorem popStackSort2Step_def {α : Type*} [LinearOrder α] (x : α) (st out : List α) :
    popStackSort2Step x st out =
      match valueRuns st with
      | [] => ([x], out)
      | [a :: _] => if x ≤ a then (x :: st, out) else ([x], out ++ st)
      | [a :: _, b :: _] =>
        if x = a then (x :: st, out)
        else if x = b then (insertAtValuePos x 1 st, out)
        else ([x], out ++ st)
      | _ => ([x], out ++ st) := rfl

@[simp, grind =] theorem popStackSort2Step_nil {α : Type*} [LinearOrder α] (x : α)
    (out : List α) : popStackSort2Step x [] out = ([x], out) := rfl

/-- Running `popStackSort2Step` over the remaining input `inp` from pop stack `st` and output
`out`. -/
def popStackSort2State {α : Type*} [LinearOrder α] :
    List α → List α → List α → List α × List α
  | [], st, out => (st, out)
  | x :: inp, st, out =>
    let next := popStackSort2Step x st out
    popStackSort2State inp next.1 next.2

@[simp, grind =] theorem popStackSort2State_nil {α : Type*} [LinearOrder α] (st out : List α) :
    popStackSort2State ([] : List α) st out = (st, out) := rfl

theorem popStackSort2State_cons {α : Type*} [LinearOrder α] (x : α) (inp st out : List α) :
    popStackSort2State (x :: inp) st out =
      popStackSort2State inp (popStackSort2Step x st out).1
        (popStackSort2Step x st out).2 := rfl

/-- Deterministic `(2, 1)`-pop stack sorting procedure of depth `2`, flushing the final stack
onto the output at the end of input. -/
def popStackSort2Alg {α : Type*} [LinearOrder α] (w : List α) : List α :=
  (popStackSort2State w [] []).2 ++ (popStackSort2State w [] []).1

theorem popStackSort2Alg_def {α : Type*} [LinearOrder α] (w : List α) :
    popStackSort2Alg w =
      (popStackSort2State w [] []).2 ++ (popStackSort2State w [] []).1 := rfl

@[simp, grind =] theorem popStackSort2Alg_nil {α : Type*} [LinearOrder α] :
    popStackSort2Alg ([] : List α) = [] := rfl

@[simp, grind =] theorem popStackSort2Alg_singleton {α : Type*} [LinearOrder α] (a : α) :
    popStackSort2Alg [a] = [a] := rfl

private lemma popStackSort2Step_genPopStack {α : Type*} [LinearOrder α] {r : ℕ} (hr : 2 ≤ r)
    (x : α) (inp st out : List α) :
    Relation.ReflTransGen (GenPopStackStep r 2) (x :: inp, st, out)
      (inp, (popStackSort2Step x st out).1, (popStackSort2Step x st out).2) := by
  have hpop_push : Relation.ReflTransGen (GenPopStackStep r 2)
      (x :: inp, st, out) (inp, [x], out ++ st) :=
    .head (.pop (x :: inp) st out)
      (.single (.push x 0 inp [] (out ++ st) (by omega) (by simp) (by simp)))
  rw [popStackSort2Step_def]
  cases hv : valueRuns st with
  | nil =>
    have hst : st = [] := valueRuns_eq_nil.mp hv
    subst hst
    exact .single (.push x 0 inp [] out (by omega) (by simp) (by simp))
  | cons r₁ rs =>
    cases r₁ with
    | nil => exact absurd (hv ▸ List.mem_cons_self) (nil_notMem_valueRuns st)
    | cons a t₁ =>
      cases rs with
      | nil =>
        have hst_flat : st = a :: t₁ := by simpa [hv] using (flatten_valueRuns st).symm
        have hr₁_mem : a :: t₁ ∈ valueRuns st := hv ▸ List.mem_cons_self
        have hall : ∀ y ∈ st, y = a := fun y hy ↦
          mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₁_mem) y (hst_flat ▸ hy)
        have hsub : st.toFinset ⊆ {a} := fun y hy ↦ by
          simp only [List.mem_toFinset] at hy
          simp [hall y hy]
        dsimp only
        split_ifs with hxa
        · have hcard : (insertAtValuePos x 0 st).toFinset.card ≤ 2 := by
            rw [toFinset_insertAtValuePos]
            have h1 := Finset.card_insert_le x st.toFinset
            have h2 := Finset.card_le_card hsub
            simp only [Finset.card_singleton] at h2
            omega
          have hstep0 : GenPopStackStep r 2 (x :: inp, st, out)
              (inp, insertAtValuePos x 0 st, out) :=
            .push x 0 inp st out (by omega) (by simp [hv]) hcard
          simpa using Relation.ReflTransGen.single hstep0
        · exact hpop_push
      | cons r₂ rs' =>
        cases r₂ with
        | nil =>
          exact absurd (hv ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            (nil_notMem_valueRuns st)
        | cons b t₂ =>
          cases rs' with
          | nil =>
            have hst_flat : st = (a :: t₁) ++ (b :: t₂) := by
              simpa [hv] using (flatten_valueRuns st).symm
            have hr₁_mem : a :: t₁ ∈ valueRuns st := hv ▸ List.mem_cons_self
            have hr₂_mem : b :: t₂ ∈ valueRuns st :=
              hv ▸ List.mem_cons_of_mem _ List.mem_cons_self
            have ha_all : ∀ y ∈ a :: t₁, y = a :=
              mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₁_mem)
            have hb_all : ∀ y ∈ b :: t₂, y = b :=
              mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₂_mem)
            have hsub : st.toFinset ⊆ {a, b} := fun y hy ↦ by
              rw [List.mem_toFinset, hst_flat, List.mem_append] at hy
              rcases hy with hy₁ | hy₂
              · simp [ha_all y hy₁]
              · simp [hb_all y hy₂]
            have hcard_st : st.toFinset.card ≤ 2 :=
              (Finset.card_le_card hsub).trans Finset.card_le_two
            dsimp only
            split_ifs with hxa hxb
            · have hins : (insertAtValuePos x 0 st).toFinset = st.toFinset := by
                rw [toFinset_insertAtValuePos, Finset.insert_eq_of_mem]
                rw [List.mem_toFinset, hst_flat, hxa]
                exact List.mem_append_left _ List.mem_cons_self
              have hstep0 : GenPopStackStep r 2 (x :: inp, st, out)
                  (inp, insertAtValuePos x 0 st, out) :=
                .push x 0 inp st out (by omega) (by simp [hv]) (hins.symm ▸ hcard_st)
              simpa using Relation.ReflTransGen.single hstep0
            · have hins : (insertAtValuePos x 1 st).toFinset = st.toFinset := by
                rw [toFinset_insertAtValuePos, Finset.insert_eq_of_mem]
                rw [List.mem_toFinset, hst_flat, hxb]
                exact List.mem_append_right _ List.mem_cons_self
              exact .single
                (.push x 1 inp st out (by omega) (by simp [hv]) (hins.symm ▸ hcard_st))
            · exact hpop_push
          | cons _ _ => exact hpop_push

/-- Soundness of `popStackSort2Alg`: `popStackSort2Alg w` is produced by a valid execution of
`GenPopStackStep r 2` for every `r ≥ 2`. -/
theorem popStackSort2Alg_steps {α : Type*} [LinearOrder α] {r : ℕ} (hr : 2 ≤ r)
    (w : List α) :
    Relation.ReflTransGen (GenPopStackStep r 2) (w, [], []) ([], [], popStackSort2Alg w) := by
  have hrun : ∀ inp st out : List α,
      Relation.ReflTransGen (GenPopStackStep r 2) (inp, st, out)
        ([], [], (popStackSort2State inp st out).2 ++ (popStackSort2State inp st out).1) := by
    intro inp
    induction inp with
    | nil => intro st out; exact .single (.pop [] st out)
    | cons x inp ih =>
      intro st out
      exact (popStackSort2Step_genPopStack hr x inp st out).trans (ih _ _)
  exact hrun w [] []

/-- `popStackSort2Alg` always outputs a permutation of its input word. -/
theorem popStackSort2Alg_perm {α : Type*} [LinearOrder α] (w : List α) :
    (popStackSort2Alg w).Perm w := by
  obtain ⟨tail, hcat, hperm⟩ := genPopStack_exists_suffix_perm (popStackSort2Alg_steps le_rfl w)
  simpa [hcat] using hperm

@[simp, grind =] theorem length_popStackSort2Alg {α : Type*} [LinearOrder α] (w : List α) :
    (popStackSort2Alg w).length = w.length := (popStackSort2Alg_perm w).length_eq

@[simp, grind =] theorem mem_popStackSort2Alg {α : Type*} [LinearOrder α] {w : List α}
    {x : α} : x ∈ popStackSort2Alg w ↔ x ∈ w := (popStackSort2Alg_perm w).mem_iff

private lemma not_isGenPopStackSortableWord_triple_of_distinct_gt {α : Type*} [LinearOrder α]
    {r : ℕ} {u v z : α} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (hzu : z < u) :
    ¬ IsGenPopStackSortableWord r 2 [u, v, z] := by
  rintro ⟨out, hr0, hsort⟩
  have hout_contr : ∀ {inp s o : List α},
      Relation.ReflTransGen (GenPopStackStep r 2) (inp, s, o) ([], [], out) →
      u ∈ o → z ∈ inp → False := by
    intro inp s o hr hu hz
    obtain ⟨tail, hcat, hperm⟩ := genPopStack_exists_suffix_perm hr
    have hztail : z ∈ tail := hperm.mem_iff.mpr (List.mem_append_right s hz)
    have huz_le : u ≤ z :=
      (isSortedWord_append_iff.mp (hcat ▸ hsort)).2.2 u hu z hztail
    exact not_lt_of_ge huz_le hzu
  let P : List α × List α × List α → Prop := fun c ↦
    (c.1 = [u, v, z] ∧ c.2.1 = [] ∧ c.2.2 = []) ∨
      (c.1 = [v, z] ∧ c.2.1 = [u] ∧ c.2.2 = []) ∨
      (c.1 = [z] ∧ u ∈ c.2.1 ∧ v ∈ c.2.1 ∧ z ∉ c.2.1)
  have hno_P : ∀ {c : List α × List α × List α},
      Relation.ReflTransGen (GenPopStackStep r 2) c ([], [], out) → ¬ P c := by
    intro c hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> simp at h1
    | head hstep hrest ih =>
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, hu, hv, hz⟩)
      · cases hstep with
        | push x k inp s out₀ _ _ _ =>
          simp only at h1 h2 h3
          rcases h1 with ⟨rfl, rfl⟩
          subst h2 h3
          exact ih (Or.inr (Or.inl ⟨rfl, by simp, rfl⟩))
        | pop inp s out₀ =>
          simp only at h1 h2 h3
          subst h1 h2 h3
          exact ih (Or.inl ⟨rfl, rfl, rfl⟩)
      · cases hstep with
        | push x k inp s out₀ _ _ _ =>
          simp only at h1 h2 h3
          rcases h1 with ⟨rfl, rfl⟩
          subst h2 h3
          refine ih (Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_⟩))
          · simp
          · simp
          · simp [hvz.symm, huz.symm]
        | pop inp s out₀ =>
          simp only at h1 h2 h3
          subst h1 h2 h3
          exact hout_contr hrest (by simp) (by simp)
      · cases hstep with
        | push x k inp s out₀ _ _ hdepth =>
          simp only at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hsub3 : ({u, v, z} : Finset α) ⊆ (insertAtValuePos z k s).toFinset := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, mem_insertAtValuePos]
            rcases hw with rfl | rfl | rfl
            · exact Or.inr hu
            · exact Or.inr hv
            · exact Or.inl rfl
          have hcard3 : ({u, v, z} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, huz]),
              Finset.card_insert_of_notMem (by simp [hvz]), Finset.card_singleton]
          have hle3 : 3 ≤ (insertAtValuePos z k s).toFinset.card :=
            hcard3 ▸ Finset.card_le_card hsub3
          omega
        | pop inp s out₀ =>
          simp only at h1
          subst h1
          exact hout_contr hrest (List.mem_append_right out₀ hu) (by simp)
  exact hno_P hr0 (Or.inl ⟨rfl, rfl, rfl⟩)

private lemma wordContains_120_of_sublist {α : Type*} [LinearOrder α] {w : List α}
    {a b c : α} (hsub : [a, b, c] <+ w) (hca : c < a) (hab : a < b) :
    WordContains w ([1, 2, 0] : List ℕ) :=
  (wordContains_120_iff.mpr ⟨0, 1, 2, by decide, by decide, by simp, hca, hab⟩).mono_sublist
    hsub

private lemma wordContains_201_of_sublist {α : Type*} [LinearOrder α] {w : List α}
    {a b c : α} (hsub : [a, b, c] <+ w) (hbc : b < c) (hca : c < a) :
    WordContains w ([2, 0, 1] : List ℕ) :=
  (wordContains_201_iff.mpr ⟨0, 1, 2, by decide, by decide, by simp, hbc, hca⟩).mono_sublist
    hsub

private lemma wordContains_210_of_sublist {α : Type*} [LinearOrder α] {w : List α}
    {a b c : α} (hsub : [a, b, c] <+ w) (hcb : c < b) (hba : b < a) :
    WordContains w ([2, 1, 0] : List ℕ) :=
  (wordContains_210_iff.mpr ⟨0, 1, 2, by decide, by decide, by simp, hcb, hba⟩).mono_sublist
    hsub

private lemma popStackSort2State_inv {α : Type*} [LinearOrder α] {w : List α}
    (h120 : WordAvoids w ([1, 2, 0] : List ℕ))
    (h201 : WordAvoids w ([2, 0, 1] : List ℕ))
    (h210 : WordAvoids w ([2, 1, 0] : List ℕ)) :
    ∀ (inp pfx st out : List α), pfx ++ inp = w →
      st.Pairwise (· ≤ ·) → (valueRuns st).length ≤ 2 →
      (∀ y ∈ st, y ∈ pfx) →
      (∀ r₁ r₂ : List α, valueRuns st = [r₁, r₂] → ∀ a ∈ r₁, ∀ b ∈ r₂, [b, a] <+ pfx) →
      (∀ y ∈ out, ∃ z : α, [y, z] <+ pfx ∧ y < z) →
      IsSortedWord (out ++ st) →
      IsSortedWord
        ((popStackSort2State inp st out).2 ++ (popStackSort2State inp st out).1) := by
  intro inp
  induction inp with
  | nil =>
    intro pfx st out _ _ _ _ _ _ hsort
    simpa using hsort
  | cons x inp ih =>
    intro pfx st out hcat hst_pw hlen hmem htwo hout_tr hsort
    have hpfx_sub : pfx ++ [x] <+ w :=
      hcat ▸ List.Sublist.append_left (List.cons_sublist_cons.mpr (List.nil_sublist inp)) pfx
    have hout_le_x : ∀ y ∈ out, y ≤ x := by
      intro y hy
      obtain ⟨z, hyz, hlt_yz⟩ := hout_tr y hy
      by_contra hx_lt
      have hxy : x < y := lt_of_not_ge hx_lt
      have hsub3 : [y, z, x] <+ pfx ++ [x] := by
        simpa [List.append_assoc] using hyz.append (.refl [x])
      exact h120 (wordContains_120_of_sublist (hsub3.trans hpfx_sub) hxy hlt_yz)
    have hsort_out : IsSortedWord out := hsort.sublist (List.sublist_append_left out st)
    have hvx_len : (valueRuns [x]).length = 1 := by
      rw [length_valueRuns_eq_card_toFinset (List.pairwise_singleton _ x)]
      simp
    have htwo_nil_x : ∀ r₁ r₂ : List α, valueRuns [x] = [r₁, r₂] →
        ∀ a ∈ r₁, ∀ b ∈ r₂, [b, a] <+ pfx ++ [x] := fun r₁ r₂ h _ _ _ _ ↦ by
      have hl := congrArg List.length h
      simp [hvx_len] at hl
    have htwo_pair : ∀ {st' : List α} {u₀ v₀ : α},
        st'.Pairwise (· ≤ ·) → st'.toFinset ⊆ {u₀, v₀} → u₀ ≤ v₀ → [v₀, u₀] <+ pfx ++ [x] →
        ∀ r₁ r₂ : List α, valueRuns st' = [r₁, r₂] →
          ∀ u ∈ r₁, ∀ v ∈ r₂, [v, u] <+ pfx ++ [x] := by
      intro st' u₀ v₀ hpw' hsub' huv hsub_vu s₁ s₂ hs' u hu v hv'
      have hpw2 := pairwise_lt_valueRuns hpw'
      rw [hs', List.pairwise_cons] at hpw2
      have hlt_uv : u < v := hpw2.1 s₂ List.mem_cons_self u hu v hv'
      have hfl := flatten_valueRuns st'
      rw [hs', List.flatten_cons, List.flatten_singleton] at hfl
      have hu_set : u ∈ ({u₀, v₀} : Finset α) :=
        hsub' (List.mem_toFinset.mpr (hfl ▸ List.mem_append_left s₂ hu))
      have hv_set : v ∈ ({u₀, v₀} : Finset α) :=
        hsub' (List.mem_toFinset.mpr (hfl ▸ List.mem_append_right s₁ hv'))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_set hv_set
      rcases hu_set with rfl | rfl <;> rcases hv_set with rfl | rfl
      · exact absurd hlt_uv (lt_irrefl _)
      · exact hsub_vu
      · exact absurd (lt_of_lt_of_le hlt_uv huv) (lt_irrefl _)
      · exact absurd hlt_uv (lt_irrefl _)
    have hstep_push : ∀ {st' : List α},
        st'.Pairwise (· ≤ ·) → (valueRuns st').length ≤ 2 →
        (∀ y ∈ st', y ∈ pfx ++ [x]) →
        (∀ r₁ r₂ : List α, valueRuns st' = [r₁, r₂] →
          ∀ a ∈ r₁, ∀ b ∈ r₂, [b, a] <+ pfx ++ [x]) →
        (∀ y ∈ st', y ∈ st ∨ y = x) →
        IsSortedWord
          ((popStackSort2State inp st' out).2 ++ (popStackSort2State inp st' out).1) := by
      intro st' hpw' hlen' hmem' htwo' hsub'
      refine ih (pfx ++ [x]) st' out (by simpa [List.append_assoc] using hcat)
        hpw' hlen' hmem' htwo' (fun y hy ↦ ?_) ?_
      · obtain ⟨z, hyz, hlt_yz⟩ := hout_tr y hy
        exact ⟨z, hyz.trans (List.sublist_append_left pfx [x]), hlt_yz⟩
      · rw [isSortedWord_append_iff]
        refine ⟨hsort_out, hpw', fun y hy u hu ↦ ?_⟩
        rcases hsub' u hu with hust | rfl
        · exact (isSortedWord_append_iff.mp hsort).2.2 y hy u hust
        · exact hout_le_x y hy
    have hstep_flush : (∀ y ∈ st, y < x) →
        IsSortedWord
          ((popStackSort2State inp [x] (out ++ st)).2 ++
            (popStackSort2State inp [x] (out ++ st)).1) := by
      intro hlt_st
      refine ih (pfx ++ [x]) [x] (out ++ st) (by simpa [List.append_assoc] using hcat)
        (List.pairwise_singleton _ x) (by omega) (by simp) htwo_nil_x (fun y hy ↦ ?_) ?_
      · rw [List.mem_append] at hy
        rcases hy with hy_out | hy_st
        · obtain ⟨z, hyz, hlt_yz⟩ := hout_tr y hy_out
          exact ⟨z, hyz.trans (List.sublist_append_left pfx [x]), hlt_yz⟩
        · have hy_pfx : y ∈ pfx := hmem y hy_st
          have hyx : [y, x] <+ pfx ++ [x] :=
            (List.singleton_sublist.mpr hy_pfx).append (.refl [x])
          exact ⟨x, hyx, hlt_st y hy_st⟩
      · rw [isSortedWord_append_iff]
        refine ⟨hsort, List.pairwise_singleton _ x, fun y hy u hu ↦ ?_⟩
        rcases List.mem_singleton.mp hu with rfl
        rw [List.mem_append] at hy
        rcases hy with hy_out | hy_st
        · exact hout_le_x y hy_out
        · exact (hlt_st y hy_st).le
    rw [popStackSort2State_cons, popStackSort2Step_def]
    cases hv : valueRuns st with
    | nil =>
      have hst : st = [] := valueRuns_eq_nil.mp hv
      subst hst
      dsimp only
      exact hstep_push (List.pairwise_singleton _ x) (by omega) (by simp) htwo_nil_x
        (fun y hy ↦ Or.inr (List.mem_singleton.mp hy))
    | cons r₁ rs =>
      cases r₁ with
      | nil => exact absurd (hv ▸ List.mem_cons_self) (nil_notMem_valueRuns st)
      | cons a t₁ =>
        cases rs with
        | nil =>
          have hst_flat : st = a :: t₁ := by simpa [hv] using (flatten_valueRuns st).symm
          have hr₁_mem : a :: t₁ ∈ valueRuns st := hv ▸ List.mem_cons_self
          have hall : ∀ y ∈ st, y = a := fun y hy ↦
            mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₁_mem) y (hst_flat ▸ hy)
          have ha_pfx : a ∈ pfx := hmem a (hst_flat ▸ List.mem_cons_self)
          dsimp only
          split_ifs with hxa
          · have hpw' : (x :: st).Pairwise (· ≤ ·) :=
              List.pairwise_cons.mpr ⟨fun y hy ↦ (hall y hy).symm ▸ hxa, hst_pw⟩
            have hsub_fin : (x :: st).toFinset ⊆ {x, a} := fun y hy ↦ by
              simp only [List.mem_toFinset, List.mem_cons] at hy
              rcases hy with rfl | hy
              · simp
              · simp [hall y hy]
            have hlen' : (valueRuns (x :: st)).length ≤ 2 := by
              rw [length_valueRuns_eq_card_toFinset hpw']
              exact (Finset.card_le_card hsub_fin).trans Finset.card_le_two
            refine hstep_push hpw' hlen' (fun y hy ↦ ?_)
              (htwo_pair hpw' hsub_fin hxa
                ((List.singleton_sublist.mpr ha_pfx).append (.refl [x])))
              (fun y hy ↦ (List.mem_cons.mp hy).elim Or.inr Or.inl)
            rcases List.mem_cons.mp hy with rfl | hy
            · simp
            · exact List.mem_append_left [x] (hmem y hy)
          · exact hstep_flush fun y hy ↦ (hall y hy).symm ▸ lt_of_not_ge hxa
        | cons r₂ rs' =>
          cases r₂ with
          | nil =>
            exact absurd (hv ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              (nil_notMem_valueRuns st)
          | cons b t₂ =>
            cases rs' with
            | nil =>
              have hst_flat : st = (a :: t₁) ++ (b :: t₂) := by
                simpa [hv] using (flatten_valueRuns st).symm
              have hr₁_mem : a :: t₁ ∈ valueRuns st := hv ▸ List.mem_cons_self
              have hr₂_mem : b :: t₂ ∈ valueRuns st :=
                hv ▸ List.mem_cons_of_mem _ List.mem_cons_self
              have ha_all : ∀ y ∈ a :: t₁, y = a :=
                mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₁_mem)
              have hb_all : ∀ y ∈ b :: t₂, y = b :=
                mem_eq_head_of_isChain_eq (isChain_eq_of_mem_valueRuns hr₂_mem)
              have hpw_st := pairwise_lt_valueRuns hst_pw
              rw [hv, List.pairwise_cons] at hpw_st
              have hab_lt : a < b :=
                hpw_st.1 (b :: t₂) List.mem_cons_self a List.mem_cons_self b List.mem_cons_self
              have hba_sub : [b, a] <+ pfx :=
                htwo (a :: t₁) (b :: t₂) hv a List.mem_cons_self b List.mem_cons_self
              have hst_sub : st.toFinset ⊆ {a, b} := fun y hy ↦ by
                rw [List.mem_toFinset, hst_flat, List.mem_append] at hy
                rcases hy with hy₁ | hy₂
                · simp [ha_all y hy₁]
                · simp [hb_all y hy₂]
              have hst_le : ∀ y ∈ st, a ≤ y := fun y hy ↦ by
                rw [hst_flat, List.mem_append] at hy
                rcases hy with hy₁ | hy₂
                · exact (ha_all y hy₁).symm ▸ le_rfl
                · exact ((hb_all y hy₂) ▸ hab_lt).le
              dsimp only
              split_ifs with hxa hxb
              · have hpw' : (x :: st).Pairwise (· ≤ ·) :=
                  List.pairwise_cons.mpr ⟨fun y hy ↦ hxa ▸ hst_le y hy, hst_pw⟩
                have hsub_fin : (x :: st).toFinset ⊆ {a, b} := fun y hy ↦ by
                  simp only [List.mem_toFinset, List.mem_cons] at hy
                  rcases hy with rfl | hy
                  · simp [hxa]
                  · exact hst_sub (List.mem_toFinset.mpr hy)
                have hlen' : (valueRuns (x :: st)).length ≤ 2 := by
                  rw [length_valueRuns_eq_card_toFinset hpw']
                  exact (Finset.card_le_card hsub_fin).trans Finset.card_le_two
                refine hstep_push hpw' hlen' (fun y hy ↦ ?_)
                  (htwo_pair hpw' hsub_fin hab_lt.le
                    (hba_sub.trans (List.sublist_append_left pfx [x])))
                  (fun y hy ↦ (List.mem_cons.mp hy).elim Or.inr Or.inl)
                rcases List.mem_cons.mp hy with rfl | hy
                · simp
                · exact List.mem_append_left [x] (hmem y hy)
              · have hst1 : insertAtValuePos x 1 st = (a :: t₁) ++ x :: (b :: t₂) := by
                  rw [insertAtValuePos_def, hv]
                  simp
                have hpw' : (insertAtValuePos x 1 st).Pairwise (· ≤ ·) := by
                  rw [hst1, List.pairwise_append]
                  refine ⟨hst_pw.sublist (hst_flat ▸ List.sublist_append_left _ _), ?_, ?_⟩
                  · exact List.pairwise_cons.mpr ⟨fun y hy ↦ by rw [hb_all y hy, hxb],
                      hst_pw.sublist (hst_flat ▸ List.sublist_append_right _ _)⟩
                  · intro u hu v hv'
                    rw [ha_all u hu]
                    rcases List.mem_cons.mp hv' with rfl | hv''
                    · exact hxb ▸ hab_lt.le
                    · exact ((hb_all v hv'') ▸ hab_lt).le
                have hsub_fin : (insertAtValuePos x 1 st).toFinset ⊆ {a, b} := by
                  intro y hy
                  rw [List.mem_toFinset, mem_insertAtValuePos] at hy
                  rcases hy with rfl | hy
                  · simp [hxb]
                  · exact hst_sub (List.mem_toFinset.mpr hy)
                have hlen' : (valueRuns (insertAtValuePos x 1 st)).length ≤ 2 := by
                  rw [length_valueRuns_eq_card_toFinset hpw']
                  exact (Finset.card_le_card hsub_fin).trans Finset.card_le_two
                refine hstep_push hpw' hlen' (fun y hy ↦ ?_)
                  (htwo_pair hpw' hsub_fin hab_lt.le
                    (hba_sub.trans (List.sublist_append_left pfx [x])))
                  (fun y hy ↦ (mem_insertAtValuePos.mp hy).symm)
                rw [mem_insertAtValuePos] at hy
                rcases hy with rfl | hy
                · simp
                · exact List.mem_append_left [x] (hmem y hy)
              · have hbx : b < x := by
                  by_contra hle_xb
                  have hxb_lt : x < b := lt_of_le_of_ne (le_of_not_gt hle_xb) hxb
                  have hsub3 : [b, a, x] <+ pfx ++ [x] := by
                    simpa [List.append_assoc] using hba_sub.append (.refl [x])
                  rcases lt_trichotomy x a with hxa_lt | rfl | hax_lt
                  · exact h210 (wordContains_210_of_sublist (hsub3.trans hpfx_sub) hxa_lt hab_lt)
                  · exact hxa rfl
                  · exact h201 (wordContains_201_of_sublist (hsub3.trans hpfx_sub) hax_lt hxb_lt)
                exact hstep_flush fun y hy ↦ by
                  rw [hst_flat, List.mem_append] at hy
                  rcases hy with hy₁ | hy₂
                  · exact (ha_all y hy₁).symm ▸ hab_lt.trans hbx
                  · exact (hb_all y hy₂).symm ▸ hbx
            | cons _ _ =>
              have hl : 3 ≤ (valueRuns st).length := by simp [hv]
              omega

private lemma sublist_pair_of_lt {α : Type*} :
    ∀ {w : List α} (i j : ℕ) (hij : i < j) (hj : j < w.length),
      [w[i]'(hij.trans hj), w[j]'hj] <+ w
  | [], _, _, _, hj => by simp at hj
  | _ :: _, 0, 0, hij, _ => by omega
  | a :: t, 0, j + 1, _, hj => by
    simp [List.getElem_mem (by simpa using hj)]
  | _ :: _, _ + 1, 0, hij, _ => by omega
  | a :: t, i + 1, j + 1, hij, hj => by
    simpa using (sublist_pair_of_lt i j (by omega) (by simpa using hj)).cons a

private lemma sublist_triple_of_lt {α : Type*} :
    ∀ {w : List α} (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
      [w[i]'(hij.trans (hjk.trans hk)), w[j]'(hjk.trans hk), w[k]'hk] <+ w
  | [], _, _, _, _, _, hk => by simp at hk
  | a :: t, 0, j, k, hij, hjk, hk => by
    rcases j with _ | j; · omega
    rcases k with _ | k; · omega
    simpa using (sublist_pair_of_lt j k (by omega) (by simpa using hk)).cons_cons a
  | a :: t, i + 1, j, k, hij, hjk, hk => by
    rcases j with _ | j; · omega
    rcases k with _ | k; · omega
    simpa using (sublist_triple_of_lt i j k (by omega) (by omega) (by simpa using hk)).cons a

private lemma avoids_of_isGenPopStackSortableWord_two_two {α : Type*} [LinearOrder α]
    {w : List α} (hw : IsGenPopStackSortableWord 2 2 w) :
    WordAvoids w ([1, 2, 0] : List ℕ) ∧
      WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([2, 1, 0] : List ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    rw [wordContains_120_iff] at hc
    rcases hc with ⟨i, j, k, hij, hjk, hk, hki, hij_v⟩
    have hsub := sublist_triple_of_lt i j k hij hjk hk
    exact not_isGenPopStackSortableWord_triple_of_distinct_gt
      hij_v.ne hki.ne' (hki.trans hij_v).ne' hki (hw.sublist hsub)
  · intro hc
    rw [wordContains_201_iff] at hc
    rcases hc with ⟨i, j, k, hij, hjk, hk, hjk_v, hki⟩
    have hsub := sublist_triple_of_lt i j k hij hjk hk
    exact not_isGenPopStackSortableWord_triple_of_distinct_gt
      (hjk_v.trans hki).ne' hki.ne' hjk_v.ne hki (hw.sublist hsub)
  · intro hc
    rw [wordContains_210_iff] at hc
    rcases hc with ⟨i, j, k, hij, hjk, hk, hkj, hji⟩
    have hsub := sublist_triple_of_lt i j k hij hjk hk
    exact not_isGenPopStackSortableWord_triple_of_distinct_gt
      hji.ne' (hkj.trans hji).ne' hkj.ne' (hkj.trans hji) (hw.sublist hsub)

/-- Avoidance characterization of words sorted by `popStackSort2Alg`:
`popStackSort2Alg w` is weakly increasing if and only if `w` avoids `[1, 2, 0]`, `[2, 0, 1]`, and
`[2, 1, 0]`. -/
theorem isSortedWord_popStackSort2Alg_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsSortedWord (popStackSort2Alg w) ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
        WordAvoids w ([2, 0, 1] : List ℕ) ∧
        WordAvoids w ([2, 1, 0] : List ℕ) := by
  constructor
  · intro hsort
    exact avoids_of_isGenPopStackSortableWord_two_two
      ⟨popStackSort2Alg w, popStackSort2Alg_steps le_rfl w, hsort⟩
  · rintro ⟨h120, h201, h210⟩
    exact popStackSort2State_inv h120 h201 h210 w [] [] [] rfl List.Pairwise.nil (by simp)
      (fun _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
      isSortedWord_nil

/-- A word `w` is sortable by a `(2, 1)`-pop stack of depth `2` if and only if `w` avoids `120`,
`201`, and `210`. -/
theorem isGenPopStackSortableWord_two_two_iff_avoids {α : Type*} [LinearOrder α] {w : List α} :
    IsGenPopStackSortableWord 2 2 w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
        WordAvoids w ([2, 0, 1] : List ℕ) ∧
        WordAvoids w ([2, 1, 0] : List ℕ) :=
  ⟨avoids_of_isGenPopStackSortableWord_two_two,
   fun hav ↦ ⟨popStackSort2Alg w, popStackSort2Alg_steps le_rfl w,
     isSortedWord_popStackSort2Alg_iff_avoids.mpr hav⟩⟩

/-- For every `r ≥ 2`, `w` is sortable by an `(r, 1)`-pop stack of depth `2` if and only if
`popStackSort2Alg w` is weakly increasing. -/
theorem isSortedWord_popStackSort2Alg_iff {α : Type*} [LinearOrder α] {r : ℕ} (hr : 2 ≤ r)
    {w : List α} : IsGenPopStackSortableWord r 2 w ↔ IsSortedWord (popStackSort2Alg w) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact isGenPopStackSortableWord_two_two_iff_avoids.trans
      isSortedWord_popStackSort2Alg_iff_avoids.symm
  · rw [isGenPopStackSortableWord_iff_of_lt hlt w]
    exact isGenPopStackSortableWord_two_two_iff_avoids.trans
      isSortedWord_popStackSort2Alg_iff_avoids.symm

/-- Optimality of `popStackSort2Alg`: for every `r ≥ 2`, `popStackSort2Alg` sorts every word
sortable by an `(r, 1)`-pop stack of depth `2`. -/
theorem popStackSort2Alg_optimal {α : Type*} [LinearOrder α] {r : ℕ} (hr : 2 ≤ r) {w : List α}
    (hw : IsGenPopStackSortableWord r 2 w) : IsSortedWord (popStackSort2Alg w) :=
  (isSortedWord_popStackSort2Alg_iff hr).mp hw

/-- For every `r : ℕ` (including `r = 0`, where only `[]` is sortable, and `r = 1`, where
`(1, 1)`-pop-stack-sortability implies `(2, 1)`-pop-stack-sortability), `popStackSort2Alg` sorts
every word sortable by an `(r, 1)`-pop stack of depth `2`. -/
theorem popStackSort2Alg_sorts_of_sortable {α : Type*} [LinearOrder α] (r : ℕ) {w : List α}
    (hw : IsGenPopStackSortableWord r 2 w) : IsSortedWord (popStackSort2Alg w) := by
  rcases r with _ | _ | r
  · rw [isGenPopStackSortableWord_zero_iff.mp hw]
    exact isSortedWord_nil
  · exact popStackSort2Alg_optimal le_rfl (hw.mono_r (by decide))
  · exact popStackSort2Alg_optimal (by omega) hw

theorem isGenPopStackSortableWord_r_two_iff_avoids {α : Type*} [LinearOrder α] {r : ℕ}
    (hr : 2 ≤ r) {w : List α} :
    IsGenPopStackSortableWord r 2 w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧
        WordAvoids w ([2, 0, 1] : List ℕ) ∧
        WordAvoids w ([2, 1, 0] : List ℕ) :=
  (isSortedWord_popStackSort2Alg_iff hr).trans isSortedWord_popStackSort2Alg_iff_avoids

instance instDecidablePredIsGenPopStackSortableWordTwoTwo {α : Type*} [LinearOrder α] :
    DecidablePred (@IsGenPopStackSortableWord α _ 2 2) :=
  fun w ↦ decidable_of_iff (IsSortedWord (popStackSort2Alg w))
    (isSortedWord_popStackSort2Alg_iff le_rfl).symm

/-- An inversion sequence is sortable by a `(2, 1)`-pop stack of depth `2` if and only if it
belongs to `𝐈({120, 201, 210})`. -/
theorem invSeq_isGenPopStackSortableWord_two_two_iff (e : List ℕ) :
    (IsInversionSeq e ∧ IsGenPopStackSortableWord 2 2 e) ↔
      e ∈ invSeqClass {[1, 2, 0], [2, 0, 1], [2, 1, 0]} := by
  simp [isGenPopStackSortableWord_two_two_iff_avoids]

/-- A canonical inversion sequence `ρ` is sortable by a `(2, 1)`-pop stack of depth `2` if and
only if it belongs to `canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]}`. -/
theorem canonicalInvSeq_isGenPopStackSortableWord_two_two_iff {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    IsGenPopStackSortableWord 2 2 (inversionSeqToList ρ) ↔
      ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]} := by
  simp [isGenPopStackSortableWord_two_two_iff_avoids]

/-- The `(2, 1)`-pop-stack-sortable (depth `2`) canonical inversion sequences of length `n` are
precisely `canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]}`. -/
theorem filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsGenPopStackSortableWord 2 2 (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]} := by
  ext ρ; simp [canonicalInvSeq_isGenPopStackSortableWord_two_two_iff]

theorem filter_isGenPopStackSortableWord_two_two_inversionSeqs (n : ℕ) :
    (inversionSeqs n).filter (IsGenPopStackSortableWord 2 2) =
      invSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]} := by
  ext e; simp [isGenPopStackSortableWord_two_two_iff_avoids, and_assoc]

theorem card_filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsGenPopStackSortableWord 2 2 (inversionSeqToList ρ)).card =
      (canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [2, 1, 0]}).card := by
  rw [filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs]

theorem isGenPopStackSortableWord_two_two_witness :
    IsGenPopStackSortableWord 2 2 ([0, 1, 0, 1] : List ℕ) ∧
      ¬ IsGenPopStackSortableWord 2 2 ([0, 1, 2, 0] : List ℕ) := by
  simp only [isGenPopStackSortableWord_two_two_iff_avoids]; decide

/-- A permutation `π : Equiv.Perm (Fin n)` has a `(2, 1)`-pop-stack-sortable (depth `2`) one-line
word if and only if `π` avoids `231`, `312`, and `321`. -/
theorem perm_isGenPopStackSortableWord_two_two_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsGenPopStackSortableWord 2 2 (List.ofFn π) ↔
      π.AvoidsPattern PatternPerm.perm231 ∧
        π.AvoidsPattern PatternPerm.perm312 ∧
        π.AvoidsPattern PatternPerm.perm321 := by
  rw [isGenPopStackSortableWord_two_two_iff_avoids,
    perm_avoidsPattern_perm231_iff_wordAvoids_120,
    perm_avoidsPattern_perm312_iff_wordAvoids_201,
    perm_avoidsPattern_perm321_iff_wordAvoids_210]

end Papers.arxiv_2401_06662
