module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.InversionBase
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sorting Inversion Sequences: Stack Sorting and Generating Trees

Stack-sorting characterizations for words and inversion sequences over linearly ordered alphabets,
together with the generating-tree and formal-power-series core API for pattern-avoiding inversion
sequences, building on `Papers.arxiv_2401_06662.InversionBase`.

## Main declarations

- **Stack sorting on words and inversion sequences**: `IsSortedWord`, `stackPushGreedy`,
  `stackSortState`, `stackSortAlg`, `StackStep`, `IsStackSortableWord`,
  `stackSortAlg_eq_list_stackSort`, `isSortedWord_stackSortAlg_iff_avoids_120`,
  `isStackSortableWord_iff_avoids_120`, `invSeq_isStackSortableWord_iff`,
  `filter_isStackSortableWord_inversionSeqs`, `canonicalInvSeq_isStackSortableWord_iff`,
  `filter_isStackSortableWord_canonicalInvSeqs`,
  `card_filter_isStackSortableWord_canonicalInvSeqs`.
- **Generating-tree core API**: `treeChildren`, `subtreeNodes`, `SubtreeDescendant`,
  `mem_subtreeNodes_iff`, `subtreeNodes_zero_root`, `SubtreeIso`, `SubtreeIso.of_letterMap`,
  `SuccessionRule`, `subtreeGF`, `subtreeGF_eq_x_add_sum_children`, `subtreeGF_zero_root`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2):
- Section 2, lines 199–247: `IsSortedWord`, `stackSortAlg`, `StackStep`, `IsStackSortableWord`,
  `isSortedWord_stackSortAlg_iff_avoids_120`, `isStackSortableWord_iff_avoids_120`,
  `invSeq_isStackSortableWord_iff`, `filter_isStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isStackSortableWord_iff`, `filter_isStackSortableWord_canonicalInvSeqs`,
  `card_filter_isStackSortableWord_canonicalInvSeqs`.
- Section 4, lines 733–746 and 775: `treeChildren`, `subtreeNodes`, `SubtreeDescendant`,
  `SubtreeIso`, `SuccessionRule`, `subtreeGF`, `subtreeGF_eq_x_add_sum_children`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 3. Stack sorting on words and `120`-avoidance -/

/-- A word `w : List α` is sorted when its entries appear in weakly increasing order. -/
def IsSortedWord {α : Type*} [LinearOrder α] (w : List α) : Prop := w.Pairwise (· ≤ ·)
theorem isSortedWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsSortedWord w ↔ w.Pairwise (· ≤ ·) := Iff.rfl
@[simp, grind =] theorem isSortedWord_iff {α : Type*} [LinearOrder α] {w : List α} :
    IsSortedWord w ↔ w.Pairwise (· ≤ ·) := Iff.rfl
instance instDecidablePredIsSortedWord {α : Type*} [LinearOrder α] :
    DecidablePred (@IsSortedWord α _) := fun w ↦ inferInstanceAs (Decidable (w.Pairwise (· ≤ ·)))
theorem isSortedWord_nil {α : Type*} [LinearOrder α] : IsSortedWord ([] : List α) :=
  List.Pairwise.nil
theorem isSortedWord_singleton {α : Type*} [LinearOrder α] (a : α) : IsSortedWord [a] :=
  List.pairwise_singleton _ a
theorem isSortedWord_cons_iff {α : Type*} [LinearOrder α] {a : α} {w : List α} :
    IsSortedWord (a :: w) ↔ (∀ x ∈ w, a ≤ x) ∧ IsSortedWord w := List.pairwise_cons
theorem isSortedWord_append_iff {α : Type*} [LinearOrder α] {w₁ w₂ : List α} :
    IsSortedWord (w₁ ++ w₂) ↔ IsSortedWord w₁ ∧ IsSortedWord w₂ ∧ ∀ x ∈ w₁, ∀ y ∈ w₂, x ≤ y :=
  List.pairwise_append

/-- Processing one input element `x` in the greedy stack-sorting algorithm. -/
def stackPushGreedy {α : Type*} [LinearOrder α] (x : α) : List α → List α → List α × List α
  | [], out => ([x], out)
  | top :: rest, out =>
    if x ≤ top then (x :: top :: rest, out) else stackPushGreedy x rest (out ++ [top])
@[simp, grind =] theorem stackPushGreedy_nil {α : Type*} [LinearOrder α] (x : α) (out : List α) :
    stackPushGreedy x [] out = ([x], out) := rfl
theorem stackPushGreedy_cons {α : Type*} [LinearOrder α] (x top : α) (rest out : List α) :
    stackPushGreedy x (top :: rest) out =
      if x ≤ top then (x :: top :: rest, out) else stackPushGreedy x rest (out ++ [top]) := rfl

/-- Running the greedy stack-sorting loop over `inp` from stack `s` and output `out`. -/
def stackSortState {α : Type*} [LinearOrder α] : List α → List α → List α → List α × List α
  | [], s, out => (s, out)
  | x :: inp, s, out => let st := stackPushGreedy x s out; stackSortState inp st.1 st.2
@[simp, grind =] theorem stackSortState_nil {α : Type*} [LinearOrder α] (s out : List α) :
    stackSortState ([] : List α) s out = (s, out) := rfl
theorem stackSortState_cons {α : Type*} [LinearOrder α] (x : α) (inp s out : List α) :
    stackSortState (x :: inp) s out =
      stackSortState inp (stackPushGreedy x s out).1 (stackPushGreedy x s out).2 := rfl

/-- The greedy stack-sorting algorithm on words. -/
def stackSortAlg {α : Type*} [LinearOrder α] (w : List α) : List α :=
  (stackSortState w [] []).2 ++ (stackSortState w [] []).1
theorem stackSortAlg_def {α : Type*} [LinearOrder α] (w : List α) :
    stackSortAlg w = (stackSortState w [] []).2 ++ (stackSortState w [] []).1 := rfl
@[simp, grind =] theorem stackSortAlg_nil {α : Type*} [LinearOrder α] :
    stackSortAlg ([] : List α) = [] := rfl
@[simp, grind =] theorem stackSortAlg_singleton {α : Type*} [LinearOrder α] (a : α) :
    stackSortAlg [a] = [a] := rfl

/-- Nondeterministic stack step `(input, stack, output) → (input', stack', output')`. -/
inductive StackStep {α : Type*} :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) : StackStep (x :: inp, s, out) (inp, x :: s, out)
  | pop (top : α) (inp s out : List α) : StackStep (inp, top :: s, out) (inp, s, out ++ [top])

/-- A word `w` is stack-sortable when some valid sequence of stack operations transforms
`(w, [], [])` into `([], [], out)` for a weakly increasing output word `out`. -/
def IsStackSortableWord {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  ∃ out : List α, Relation.ReflTransGen StackStep (w, [], []) ([], [], out) ∧ IsSortedWord out
theorem isStackSortableWord_def {α : Type*} [LinearOrder α] (w : List α) :
    IsStackSortableWord w ↔
      ∃ out : List α, Relation.ReflTransGen StackStep (w, [], []) ([], [], out) ∧
        IsSortedWord out := Iff.rfl

theorem stackSortAlg_steps {α : Type*} [LinearOrder α] (w : List α) :
    Relation.ReflTransGen StackStep (w, [], []) ([], [], stackSortAlg w) := by
  have hpush : ∀ x : α, ∀ inp s out : List α, Relation.ReflTransGen StackStep (x :: inp, s, out)
      (inp, (stackPushGreedy x s out).1, (stackPushGreedy x s out).2) := by
    intro x inp s; induction s with
    | nil => intro out; exact .single (.push x inp [] out)
    | cons top rest ih =>
      intro out; rw [stackPushGreedy_cons]; split_ifs
      · exact .single (.push x inp (top :: rest) out)
      · exact .head (.pop top (x :: inp) rest out) (ih (out ++ [top]))
  have hflush : ∀ s out : List α, Relation.ReflTransGen StackStep ([], s, out) ([], [], out ++ s) :=
    by
      intro s; induction s with
      | nil => intro out; rw [List.append_nil]
      | cons top rest ih =>
        intro out
        have h := Relation.ReflTransGen.head (StackStep.pop top [] rest out) (ih (out ++ [top]))
        simpa only [List.append_assoc, List.singleton_append] using h
  have hrun : ∀ inp s out : List α, Relation.ReflTransGen StackStep (inp, s, out)
      ([], [], (stackSortState inp s out).2 ++ (stackSortState inp s out).1) := by
    intro inp; induction inp with
    | nil => exact hflush
    | cons x inp ih => intro s out; exact (hpush x inp s out).trans (ih _ _)
  exact hrun w [] []

private lemma stackSortAlg_append_max_append {α : Type*} [LinearOrder α]
    (L R : List α) (m : α) (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x ≤ m) :
    stackSortAlg (L ++ m :: R) = stackSortAlg L ++ stackSortAlg R ++ [m] := by
  have h_out : ∀ inp s pfx out : List α, stackSortState inp s (pfx ++ out) =
      ((stackSortState inp s out).1, pfx ++ (stackSortState inp s out).2) := by
    have hp : ∀ x : α, ∀ pfx s' out' : List α, stackPushGreedy x s' (pfx ++ out') =
        ((stackPushGreedy x s' out').1, pfx ++ (stackPushGreedy x s' out').2) := by
      intro x pfx s'; induction s' with
      | nil => intro _; rfl
      | cons top rest ih =>
        intro out'; rw [stackPushGreedy_cons, stackPushGreedy_cons]; split_ifs
        · rfl
        · rw [List.append_assoc]; exact ih (out' ++ [top])
    intro inp; induction inp with
    | nil => intros; rfl
    | cons x inp ih =>
      intro s pfx out; rw [stackSortState_cons, stackSortState_cons, hp]; exact ih _ _ _
  have h_floor : ∀ {inp : List α} {b : α}, (∀ x ∈ inp, x ≤ b) → ∀ s₁ s₂ out : List α,
      stackSortState inp (s₁ ++ b :: s₂) out =
        ((stackSortState inp s₁ out).1 ++ b :: s₂, (stackSortState inp s₁ out).2) := by
    have hp : ∀ {x b : α}, x ≤ b → ∀ s' s₂ out' : List α,
        stackPushGreedy x (s' ++ b :: s₂) out' =
          ((stackPushGreedy x s' out').1 ++ b :: s₂, (stackPushGreedy x s' out').2) := by
      intro x b hxb s'; induction s' with
      | nil => intros; simp [stackPushGreedy, hxb]
      | cons top rest ih =>
        intro s₂ out'; simp only [List.cons_append, stackPushGreedy_cons]; split_ifs
        · rfl
        · exact ih s₂ (out' ++ [top])
    intro inp; induction inp with
    | nil => intros; rfl
    | cons x inp ih =>
      intro b hinp s₁ s₂ out
      rw [stackSortState_cons, stackSortState_cons, hp (hinp x List.mem_cons_self)]
      exact ih (fun y hy ↦ hinp y (List.mem_cons_of_mem x hy)) _ _ _
  have split_inp : ∀ u v s out : List α, stackSortState (u ++ v) s out =
      stackSortState v (stackSortState u s out).1 (stackSortState u s out).2 := by
    intro u; induction u with
    | nil => intros; rfl
    | cons _ _ ih => intros; rw [List.cons_append, stackSortState_cons, stackSortState_cons, ih]
  have hmem : ∀ {inp s out : List α} {z : α}, z ∈ (stackSortState inp s out).1 → z ∈ inp ∨ z ∈ s :=
    by
      have hp : ∀ {x z : α} {s' out' : List α},
          z ∈ (stackPushGreedy x s' out').1 → z = x ∨ z ∈ s' := by
        intro x z s'; induction s' with
        | nil => intro _ h; exact Or.inl (by simpa using h)
        | cons top rest ih =>
          intro out' h; rw [stackPushGreedy_cons] at h; split_ifs at h
          · exact List.mem_cons.mp h
          · exact (ih h).imp id (List.mem_cons_of_mem top)
      intro inp; induction inp with
      | nil => intro _ _ _ hz; exact Or.inr hz
      | cons x inp ih =>
        intro s out z hz; rcases ih hz with hinp | hs'
        · exact Or.inl (List.mem_cons_of_mem x hinp)
        · exact (hp hs').elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self)) Or.inr
  have hpop : ∀ {s₁ : List α}, (∀ z ∈ s₁, z < m) → ∀ s₂ out : List α,
      stackPushGreedy m (s₁ ++ s₂) out = stackPushGreedy m s₂ (out ++ s₁) := by
    intro s₁; induction s₁ with
    | nil => simp
    | cons top rest ih =>
      intro hs s₂ out; have hlt : ¬ m ≤ top := not_le_of_gt (hs top List.mem_cons_self)
      simp only [List.cons_append, stackPushGreedy_cons, hlt, ite_false]
      rw [ih (fun z hz ↦ hs z (List.mem_cons_of_mem top hz)), List.append_assoc]; rfl
  have hsL : ∀ z ∈ (stackSortState L [] []).1, z < m := fun z hz ↦ (hmem hz).elim (hL z) (by simp)
  have hpm : stackPushGreedy m (stackSortState L [] []).1 (stackSortState L [] []).2 =
      ([m], stackSortAlg L) := by
    simpa [stackSortAlg_def] using hpop hsL [] (stackSortState L [] []).2
  have hfl := h_floor hR [] [] (stackSortAlg L)
  have hou := h_out R [] (stackSortAlg L) []
  simp only [List.nil_append, List.append_nil] at hfl hou
  rw [stackSortAlg_def, split_inp L (m :: R) [] [], stackSortState_cons, hpm, hfl, hou]
  simp only [stackSortAlg_def, List.append_assoc]

theorem stackSortAlg_eq_list_stackSort {α : Type*} [LinearOrder α] (w : List α) :
    stackSortAlg w = w.stackSort := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hw : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h]); subst hw; rfl
  | (L, some m, R) =>
    have hLlen : L.length < w.length := List.splitMax_left_length_lt h
    have hRlen : R.length < w.length := List.splitMax_right_length_lt h
    have hL : ∀ x ∈ L, x < m := fun _ hx ↦ List.splitMax_left_lt h hx
    have hR : ∀ x ∈ R, x ≤ m := fun _ hx ↦ List.splitMax_right_le h hx
    rw [← List.splitMax_append_eq h, stackSortAlg_append_max_append L R m hL hR,
      List.stackSort_append_max_append L R m hL hR,
      stackSortAlg_eq_list_stackSort L, stackSortAlg_eq_list_stackSort R]
termination_by w.length

theorem stackSortAlg_perm {α : Type*} [LinearOrder α] (w : List α) : (stackSortAlg w).Perm w := by
  rw [stackSortAlg_eq_list_stackSort]; exact List.perm_stackSort w
@[simp, grind =] theorem length_stackSortAlg {α : Type*} [LinearOrder α] (w : List α) :
    (stackSortAlg w).length = w.length := (stackSortAlg_perm w).length_eq
@[simp, grind =] theorem mem_stackSortAlg {α : Type*} [LinearOrder α] {w : List α} {x : α} :
    x ∈ stackSortAlg w ↔ x ∈ w := (stackSortAlg_perm w).mem_iff

/-- `stackSortAlg w` is sorted if and only if `w` avoids `[1, 2, 0]`. -/
theorem isSortedWord_stackSortAlg_iff_avoids_120 {α : Type*} [LinearOrder α] {w : List α} :
    IsSortedWord (stackSortAlg w) ↔ WordAvoids w ([1, 2, 0] : List ℕ) := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hw : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h])
    subst hw; simp [wordAvoids_of_length_lt]
  | (L, some m, R) =>
    have hLlen : L.length < w.length := List.splitMax_left_length_lt h
    have hRlen : R.length < w.length := List.splitMax_right_length_lt h
    have hcat : L ++ m :: R = w := List.splitMax_append_eq h
    have hL : ∀ x ∈ L, x < m := fun _ hx ↦ List.splitMax_left_lt h hx
    have hR : ∀ x ∈ R, x ≤ m := fun _ hx ↦ List.splitMax_right_le h hx
    have ihL := isSortedWord_stackSortAlg_iff_avoids_120 (w := L)
    have ihR := isSortedWord_stackSortAlg_iff_avoids_120 (w := R)
    rw [← hcat, stackSortAlg_append_max_append L R m hL hR,
      isSortedWord_append_iff, isSortedWord_append_iff]
    simp only [isSortedWord_singleton, List.mem_append, mem_stackSortAlg, List.mem_singleton,
      true_and, ihL, ihR]
    have h120 : (WordAvoids L ([1, 2, 0] : List ℕ) ∧ WordAvoids R ([1, 2, 0] : List ℕ) ∧
        ∀ x ∈ L, ∀ y ∈ R, x ≤ y) ↔ WordAvoids (L ++ m :: R) ([1, 2, 0] : List ℕ) := by
      rw [wordAvoids_120_iff, wordAvoids_120_iff, wordAvoids_120_iff]
      have get_L : ∀ (i : ℕ) (hi : i < L.length), (L ++ m :: R)[i]'(by simp; omega) = L[i] :=
        fun _ hi ↦ List.getElem_append_left hi
      have get_m : (L ++ m :: R)[L.length]'(by simp) = m := by simp
      have get_R : ∀ (i : ℕ) (hi : i < R.length),
          (L ++ m :: R)[L.length + 1 + i]'(by simp; omega) = R[i] := fun i hi ↦ by
        rw [List.getElem_append_right (by omega)]
        simp [show L.length + 1 + i - L.length = i + 1 by omega]
      constructor
      · rintro ⟨hnoL, hnoR, hcross⟩ i j k hij hjk hk ⟨hki, hij_v⟩
        have hk_len : k < L.length + 1 + R.length := by simp at hk; omega
        rcases lt_trichotomy k L.length with hkL | rfl | hkL
        · exact hnoL i j k hij hjk hkL
            ⟨by simpa [get_L k hkL, get_L i (by omega)] using hki,
             by simpa [get_L i (by omega), get_L j (by omega)] using hij_v⟩
        · have hiL : i < L.length := hij.trans hjk
          rw [get_L i hiL, get_m] at hki; exact (hL _ (List.getElem_mem hiL)).not_gt hki
        · obtain ⟨k', rfl⟩ : ∃ k', k = L.length + 1 + k' := ⟨k - (L.length + 1), by omega⟩
          have hk' : k' < R.length := by omega
          rcases lt_trichotomy i L.length with hiL | rfl | hiL
          · have hle := hcross L[i] (List.getElem_mem hiL) R[k'] (List.getElem_mem hk')
            rw [← get_L i hiL, ← get_R k' hk'] at hle; exact not_lt_of_ge hle hki
          · obtain ⟨j', rfl⟩ : ∃ j', j = L.length + 1 + j' := ⟨j - (L.length + 1), by omega⟩
            have hj' : j' < R.length := by omega
            rw [get_m, get_R j' hj'] at hij_v
            exact not_lt_of_ge (hR _ (List.getElem_mem hj')) hij_v
          · obtain ⟨i', rfl⟩ : ∃ i', i = L.length + 1 + i' := ⟨i - (L.length + 1), by omega⟩
            obtain ⟨j', rfl⟩ : ∃ j', j = L.length + 1 + j' := ⟨j - (L.length + 1), by omega⟩
            exact hnoR i' j' k' (by omega) (by omega) hk'
              ⟨by simpa [get_R k' hk', get_R i' (by omega)] using hki,
               by simpa [get_R i' (by omega), get_R j' (by omega)] using hij_v⟩
      · intro hall
        refine ⟨fun i j k hij hjk hk hc ↦ hall i j k hij hjk (by simp; omega)
            (by simpa [get_L i (by omega), get_L j (by omega), get_L k hk] using hc),
          fun i j k hij hjk hk hc ↦ hall (L.length + 1 + i) (L.length + 1 + j) (L.length + 1 + k)
            (by omega) (by omega) (by simp; omega)
            (by simpa [get_R i (by omega), get_R j (by omega), get_R k hk] using hc),
          fun x hx y hy ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        by_contra hgt
        exact hall i L.length (L.length + 1 + k) hi (by omega) (by simp; omega)
          (by
            rw [get_L i hi, get_m, get_R k hk]
            exact ⟨lt_of_not_ge hgt, hL _ (List.getElem_mem hi)⟩)
    rw [← h120]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun x hx _ hz ↦ by
      cases hz; exact hx.elim (fun hxL ↦ (hL x hxL).le) (hR x)⟩⟩
termination_by w.length

/-- Stack-sortability is hereditary on sublists. -/
theorem IsStackSortableWord.sublist {α : Type*} [LinearOrder α] {u w : List α}
    (hsub : u <+ w) (hw : IsStackSortableWord w) : IsStackSortableWord u := by
  rcases hw with ⟨out, hsteps, hsort⟩
  have hstep : ∀ {c₁ c₂ : List α × List α × List α}, StackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen StackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hst i₀ s₀ o₀ hi hs ho
    cases hst with
    | push x inp s o =>
      cases hi with
      | cons _ hi' => exact ⟨i₀, s₀, o₀, .refl, hi', hs.cons x, ho⟩
      | cons_cons _ hi' =>
        exact ⟨_, x :: s₀, o₀, .single (.push x _ s₀ o₀), hi', hs.cons_cons x, ho⟩
    | pop top inp s o =>
      cases hs with
      | cons _ hs' =>
        exact ⟨i₀, s₀, o₀, .refl, hi, hs', ho.trans (List.sublist_append_left o [top])⟩
      | cons_cons _ hs' =>
        exact ⟨i₀, _, o₀ ++ [top], .single (.pop top i₀ _ o₀), hi, hs', ho.append (.refl [top])⟩
  have hsim : ∀ {c₁ c₂ : List α × List α × List α}, Relation.ReflTransGen StackStep c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen StackStep (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hr; induction hr with
    | refl => exact fun hi hs ho ↦ ⟨_, _, _, .refl, hi, hs, ho⟩
    | tail _ hst ih =>
      intro i₀ s₀ o₀ hi hs ho
      obtain ⟨i₁, s₁, o₁, hr₁, hi₁, hs₁, ho₁⟩ := ih hi hs ho
      obtain ⟨i₂, s₂, o₂, hr₂, hi₂, hs₂, ho₂⟩ := hstep hst hi₁ hs₁ ho₁
      exact ⟨i₂, s₂, o₂, hr₁.trans hr₂, hi₂, hs₂, ho₂⟩
  obtain ⟨i', s', out', hr, hi', hs', ho'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  cases List.eq_nil_of_sublist_nil hi'; cases List.eq_nil_of_sublist_nil hs'
  exact ⟨out', hr, hsort.sublist ho'⟩

private lemma not_isStackSortableWord_triple_120 {α : Type*} [LinearOrder α]
    {a b c : α} (hab : a < b) (hbc : b < c) : ¬ IsStackSortableWord [b, c, a] := by
  have hout_tail : ∀ {c₁ c₂ : List α × List α × List α}, Relation.ReflTransGen StackStep c₁ c₂ →
      c₂.1 = [] ∧ c₂.2.1 = [] →
      ∃ tail : List α, c₂.2.2 = c₁.2.2 ++ tail ∧ tail.Perm (c₁.2.1 ++ c₁.1) := by
    intro c₁ c₂ h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro ⟨h1, h2⟩; rcases c₂ with ⟨_, _, _⟩; dsimp only at h1 h2; subst h1 h2
      exact ⟨[], by simp, .refl []⟩
    | head hst _ ih =>
      intro hc₂; obtain ⟨tail, hcat, hperm⟩ := ih hc₂
      cases hst with
      | push x inp s out =>
        have hm : (x :: s) ++ inp ~ s ++ x :: inp := by
          simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right inp
        exact ⟨tail, hcat, hperm.trans hm⟩
      | pop top inp s out =>
        exact ⟨top :: tail, by simpa [List.append_assoc] using hcat, hperm.cons top⟩
  have hnil_inp : ∀ {c₁ c₂ : List α × List α × List α}, Relation.ReflTransGen StackStep c₁ c₂ →
      c₁.1 = [] → c₂.1 = [] ∧ c₂.2.1 = [] → c₂.2.2 = c₁.2.2 ++ c₁.2.1 := by
    intro c₁ c₂ h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro _ ⟨h1, h2⟩; rcases c₂ with ⟨_, _, _⟩; dsimp only at h1 h2; subst h1 h2; simp
    | head hst _ ih =>
      intro hi hc₂; cases hst with
      | push _ _ _ _ => simp at hi
      | pop top inp s out => dsimp only at hi ⊢; rw [ih hi hc₂, List.append_assoc]; rfl
  rintro ⟨out, hr0, hsort⟩
  have no_pop : ∀ {inp s o : List α} {top : α},
      Relation.ReflTransGen StackStep (inp, s, o ++ [top]) ([], [], out) →
      a ∈ inp → a < top → False := fun {inp s o top} hr ha hlt ↦ by
    obtain ⟨tail, hcat, hperm⟩ := hout_tail hr ⟨rfl, rfl⟩
    have hcat' : out = o ++ (top :: tail) := by simpa [List.append_assoc] using hcat
    have hsub : top :: tail <+ out := hcat' ▸ List.sublist_append_right o (top :: tail)
    have hta : top ≤ a := (List.pairwise_cons.mp (hsort.sublist hsub)).1 a
      (hperm.mem_iff.mpr (List.mem_append_right _ ha))
    exact not_lt_of_ge hta hlt
  rcases hr0.cases_head with h0 | ⟨_, hst1, hr1⟩
  · simp at h0
  · cases hst1 with
    | push _ _ _ _ =>
      rcases hr1.cases_head with h0 | ⟨_, hst2, hr2⟩
      · simp at h0
      · cases hst2 with
        | pop _ _ _ _ => exact no_pop hr2 (by simp) hab
        | push _ _ _ _ =>
          rcases hr2.cases_head with h0 | ⟨_, hst3, hr3⟩
          · simp at h0
          · cases hst3 with
            | pop _ _ _ _ => exact no_pop hr3 (by simp) (hab.trans hbc)
            | push _ _ _ _ =>
              have hout : out = [a, c, b] := hnil_inp hr3 rfl ⟨rfl, rfl⟩
              rw [hout] at hsort
              exact not_lt_of_ge
                ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 b List.mem_cons_self) hbc

/-- The words that are stack-sortable are exactly the words that avoid `[1, 2, 0]`. -/
theorem isStackSortableWord_iff_avoids_120 {α : Type*} [LinearOrder α] {w : List α} :
    IsStackSortableWord w ↔ WordAvoids w ([1, 2, 0] : List ℕ) := by
  refine ⟨fun hw hc ↦ ?_, fun hav ↦
    ⟨stackSortAlg w, stackSortAlg_steps w, isSortedWord_stackSortAlg_iff_avoids_120.mpr hav⟩⟩
  rw [wordContains_iff_sublist_or_indices] at hc
  rcases hc with ⟨u, hsub, hlen, hord⟩
  match u, hlen with
  | [a, b, c], _ =>
    have hca : c < a := (hord 2 0).mpr (by simp)
    have hab : a < b := (hord 0 1).mpr (by simp)
    exact not_isStackSortableWord_triple_120 hca hab (hw.sublist hsub)

theorem isStackSortableWord_iff_isSortedWord_stackSortAlg {α : Type*} [LinearOrder α]
    {w : List α} : IsStackSortableWord w ↔ IsSortedWord (stackSortAlg w) :=
  isStackSortableWord_iff_avoids_120.trans isSortedWord_stackSortAlg_iff_avoids_120.symm
instance instDecidablePredIsStackSortableWord {α : Type*} [LinearOrder α] :
    DecidablePred (@IsStackSortableWord α _) :=
  fun w ↦ decidable_of_iff (IsSortedWord (stackSortAlg w))
    isStackSortableWord_iff_isSortedWord_stackSortAlg.symm

/-- An inversion sequence is stack-sortable if and only if it belongs to `𝐈({120})`. -/
theorem invSeq_isStackSortableWord_iff (e : List ℕ) :
    (IsInversionSeq e ∧ IsStackSortableWord e) ↔ e ∈ invSeqClass {[1, 2, 0]} := by
  simp [isStackSortableWord_iff_avoids_120]

/-- The stack-sortable inversion sequences of length `n` are precisely `𝐈_n({120})`. -/
theorem filter_isStackSortableWord_inversionSeqs (n : ℕ) :
    (inversionSeqs n).filter IsStackSortableWord = invSeqsAvoiding n {[1, 2, 0]} := by
  ext e; simp [isStackSortableWord_iff_avoids_120, and_assoc]

/-- A canonical inversion sequence `ρ` is stack-sortable if and only if it belongs to
`canonicalInvSeqsAvoiding n {[1, 2, 0]}`. -/
theorem canonicalInvSeq_isStackSortableWord_iff {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    IsStackSortableWord (inversionSeqToList ρ) ↔ ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0]} := by
  simp [isStackSortableWord_iff_avoids_120]

/-- The stack-sortable canonical inversion sequences of length `n` are precisely
`canonicalInvSeqsAvoiding n {[1, 2, 0]}`. -/
theorem filter_isStackSortableWord_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsStackSortableWord (inversionSeqToList ρ)) = canonicalInvSeqsAvoiding n {[1, 2, 0]} := by
  ext ρ; simp [canonicalInvSeq_isStackSortableWord_iff]

/-- The number of stack-sortable canonical inversion sequences of length `n` equals
`|𝐈_n({120})|`. -/
theorem card_filter_isStackSortableWord_canonicalInvSeqs (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsStackSortableWord (inversionSeqToList ρ)).card = (invSeqsAvoiding n {[1, 2, 0]}).card := by
  rw [filter_isStackSortableWord_canonicalInvSeqs, card_canonicalInvSeqsAvoiding]

/-! ### 4. Generating-tree core API -/

/-- The left-to-right ordered list of children of `e` in the pattern-avoidance generating tree for
`R`: all one-letter extensions `e ++ [j]` (`0 ≤ j ≤ e.length`) avoiding `R`. -/
def treeChildren (R : Finset (List ℕ)) (e : List ℕ) : List (List ℕ) :=
  ((List.range (e.length + 1)).map fun j ↦ e ++ [j]).filter fun e' ↦ ∀ p ∈ R, WordAvoids e' p
theorem treeChildren_def (R : Finset (List ℕ)) (e : List ℕ) :
    treeChildren R e = ((List.range (e.length + 1)).map fun j ↦ e ++ [j]).filter fun e' ↦
      ∀ p ∈ R, WordAvoids e' p := rfl

@[simp, grind =] theorem mem_treeChildren_iff {R : Finset (List ℕ)} {e e' : List ℕ} :
    e' ∈ treeChildren R e ↔ (∃ j ≤ e.length, e' = e ++ [j]) ∧ ∀ p ∈ R, WordAvoids e' p := by
  simp only [treeChildren, List.mem_filter, List.mem_map, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨j, hj, h⟩, hav⟩ ↦ ⟨⟨j, hj, h.symm⟩, hav⟩,
    fun ⟨⟨j, hj, h⟩, hav⟩ ↦ ⟨⟨j, hj, h.symm⟩, hav⟩⟩

theorem nodup_treeChildren (R : Finset (List ℕ)) (e : List ℕ) : (treeChildren R e).Nodup :=
  (List.nodup_range.map fun _ _ h ↦ by simpa using h).filter _
theorem isInversionSeq_of_mem_treeChildren {R : Finset (List ℕ)} {e e' : List ℕ}
    (he : IsInversionSeq e) (h : e' ∈ treeChildren R e) : IsInversionSeq e' := by
  obtain ⟨⟨j, hj, rfl⟩, _⟩ := mem_treeChildren_iff.mp h
  exact isInversionSeq_append_singleton_iff.mpr ⟨he, hj⟩
theorem dropLast_of_mem_treeChildren {R : Finset (List ℕ)} {e e' : List ℕ}
    (h : e' ∈ treeChildren R e) : e'.dropLast = e := by
  obtain ⟨⟨j, _, rfl⟩, _⟩ := mem_treeChildren_iff.mp h; simp

/-- The finset of nodes at level `n` in the generating subtree rooted at `e`, where the root `e`
resides at level `1` (and level `0` is empty). -/
def subtreeNodes (R : Finset (List ℕ)) (e : List ℕ) : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => {e}
  | d + 2 => (subtreeNodes R e (d + 1)).biUnion fun u ↦ (treeChildren R u).toFinset
@[simp, grind =] theorem subtreeNodes_zero (R : Finset (List ℕ)) (e : List ℕ) :
    subtreeNodes R e 0 = ∅ := rfl
@[simp, grind =] theorem subtreeNodes_one (R : Finset (List ℕ)) (e : List ℕ) :
    subtreeNodes R e 1 = {e} := rfl
theorem subtreeNodes_succ_succ (R : Finset (List ℕ)) (e : List ℕ) (d : ℕ) :
    subtreeNodes R e (d + 2) =
      (subtreeNodes R e (d + 1)).biUnion fun u ↦ (treeChildren R u).toFinset := rfl

private lemma prefix_and_length_of_mem_subtreeNodes {R : Finset (List ℕ)} {e u : List ℕ}
    {d : ℕ} (hu : u ∈ subtreeNodes R e (d + 1)) : e <+: u ∧ u.length = e.length + d := by
  induction d generalizing u with
  | zero =>
    change u ∈ ({e} : Finset (List ℕ)) at hu
    rw [Finset.mem_singleton] at hu; rw [hu]; exact ⟨List.prefix_refl e, by simp⟩
  | succ d ih =>
    rw [subtreeNodes_succ_succ, Finset.mem_biUnion] at hu
    rcases hu with ⟨w, hw, hc⟩; obtain ⟨hp, hlen⟩ := ih hw
    obtain ⟨⟨j, _, rfl⟩, _⟩ := mem_treeChildren_iff.mp (List.mem_toFinset.mp hc)
    exact ⟨hp.trans (List.prefix_append w [j]), by simp [hlen]; omega⟩

theorem subtreeNodes_succ_succ_eq_biUnion_treeChildren (R : Finset (List ℕ)) (e : List ℕ)
    (d : ℕ) : subtreeNodes R e (d + 2) =
      (treeChildren R e).toFinset.biUnion fun c ↦ subtreeNodes R c (d + 1) := by
  induction d with
  | zero => simp [subtreeNodes_succ_succ]
  | succ d ih => rw [subtreeNodes_succ_succ, ih, Finset.biUnion_biUnion]; rfl

theorem card_subtreeNodes_eq_sum_treeChildren (R : Finset (List ℕ)) (e : List ℕ) (d : ℕ) :
    (subtreeNodes R e (d + 2)).card =
      ((treeChildren R e).map fun c ↦ (subtreeNodes R c (d + 1)).card).sum := by
  rw [subtreeNodes_succ_succ_eq_biUnion_treeChildren, Finset.card_biUnion,
    List.sum_toFinset _ (nodup_treeChildren R e)]
  intro c₁ hc₁ c₂ hc₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u hu₁ hu₂
  rcases (prefix_and_length_of_mem_subtreeNodes hu₁).1 with ⟨s₁, hs₁⟩
  rcases (prefix_and_length_of_mem_subtreeNodes hu₂).1 with ⟨s₂, hs₂⟩
  obtain ⟨⟨j₁, _, rfl⟩, _⟩ := mem_treeChildren_iff.mp (List.mem_toFinset.mp hc₁)
  obtain ⟨⟨j₂, _, rfl⟩, _⟩ := mem_treeChildren_iff.mp (List.mem_toFinset.mp hc₂)
  have htake : ((e ++ [j₁]) ++ s₁).take (e.length + 1) = ((e ++ [j₂]) ++ s₂).take (e.length + 1) :=
    by rw [hs₁, hs₂]
  have hl₁ : (e ++ [j₁]).length = e.length + 1 := by simp
  have hl₂ : (e ++ [j₂]).length = e.length + 1 := by simp
  rw [← hl₁, List.take_left, hl₁, ← hl₂, List.take_left] at htake; exact hne htake

/-- `u` is a descendant of `e` in the `R`-avoiding inversion-sequence tree when `e <+: u` and `u`
is an `R`-avoiding inversion sequence. -/
def SubtreeDescendant (R : Finset (List ℕ)) (e u : List ℕ) : Prop :=
  e <+: u ∧ IsInversionSeq u ∧ ∀ p ∈ R, WordAvoids u p
theorem subtreeDescendant_def (R : Finset (List ℕ)) (e u : List ℕ) :
    SubtreeDescendant R e u ↔ e <+: u ∧ IsInversionSeq u ∧ ∀ p ∈ R, WordAvoids u p := Iff.rfl
@[simp, grind =] theorem subtreeDescendant_iff {R : Finset (List ℕ)} {e u : List ℕ} :
    SubtreeDescendant R e u ↔ e <+: u ∧ IsInversionSeq u ∧ ∀ p ∈ R, WordAvoids u p := Iff.rfl

/-- Exact prefix characterization of `subtreeNodes R e (d + 1)` for `e ∈ invSeqClass R`. -/
theorem mem_subtreeNodes_iff {R : Finset (List ℕ)} {e u : List ℕ}
    (he : e ∈ invSeqClass (R : Set (List ℕ))) (d : ℕ) :
    u ∈ subtreeNodes R e (d + 1) ↔ SubtreeDescendant R e u ∧ u.length = e.length + d := by
  induction d generalizing u with
  | zero =>
    change u ∈ ({e} : Finset (List ℕ)) ↔ SubtreeDescendant R e u ∧ u.length = e.length + 0
    rw [Finset.mem_singleton, subtreeDescendant_iff, Nat.add_zero]
    refine ⟨fun h ↦ by rw [h]; exact ⟨⟨List.prefix_refl e, he.1, he.2⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨s, rfl⟩, _, _⟩, hlen⟩
    simp [List.eq_nil_of_length_eq_zero (by simpa using hlen)]
  | succ d ih =>
    rw [subtreeNodes_succ_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hu⟩
      obtain ⟨⟨hpw, hinvw, _⟩, hlenw⟩ := (ih (u := w)).mp hw
      have hmem := List.mem_toFinset.mp hu
      obtain ⟨⟨j, _, rfl⟩, havu⟩ := mem_treeChildren_iff.mp hmem
      exact ⟨⟨hpw.trans (List.prefix_append w [j]),
        isInversionSeq_of_mem_treeChildren hinvw hmem, havu⟩, by simp [hlenw]; omega⟩
    · rintro ⟨⟨hpu, hinvu, havu⟩, hlenu⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, j, hcat⟩
      · simp at hlenu
      · rw [List.concat_eq_append] at hcat; subst hcat
        rw [List.length_append, List.length_singleton] at hlenu
        have hlenw : w.length = e.length + d := by omega
        obtain ⟨hinvw, hj⟩ := isInversionSeq_append_singleton_iff.mp hinvu
        have hpw : e <+: w := by
          rcases hpu with ⟨s, hs⟩
          have htake := congrArg (List.take e.length) hs
          rw [List.take_left, List.take_append_of_le_length (by omega)] at htake
          exact ⟨w.drop e.length, by
            have := List.take_append_drop e.length w; rwa [← htake] at this⟩
        have hw : w ∈ subtreeNodes R e (d + 1) :=
          (ih (u := w)).mpr ⟨⟨hpw, hinvw, fun p hp ↦ (havu p hp).of_append_left⟩, hlenw⟩
        exact ⟨w, hw, List.mem_toFinset.mpr (mem_treeChildren_iff.mpr ⟨⟨j, hj, rfl⟩, havu⟩)⟩

/-- When `[0]` avoids `R`, level `n ≥ 1` of the generating tree rooted at `[0]` is `𝐈_n(R)`. -/
theorem subtreeNodes_zero_root (R : Finset (List ℕ)) (h0 : ∀ p ∈ R, WordAvoids [0] p)
    {n : ℕ} (hn : 1 ≤ n) : subtreeNodes R [0] n = invSeqsAvoiding n R := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hroot : [0] ∈ invSeqClass (R : Set (List ℕ)) := ⟨isInversionSeq_singleton_iff.mpr rfl, h0⟩
  ext u; rw [mem_subtreeNodes_iff hroot d, mem_invSeqsAvoiding, subtreeDescendant_iff]
  simp only [List.length_singleton, Nat.one_add]
  refine ⟨fun ⟨⟨_, hinv, hav⟩, hlen⟩ ↦ ⟨by omega, hinv, hav⟩, fun ⟨hlen, hinv, hav⟩ ↦ ?_⟩
  cases u with
  | nil => simp at hlen
  | cons a t => have ha := hinv.head_eq_zero; subst ha; exact ⟨⟨⟨t, rfl⟩, hinv, hav⟩, by omega⟩

/-- Plane-tree isomorphism `𝐓(e₁) ≅ 𝐓(e₂)` between the generating subtrees rooted at `e₁` and
`e₂`: existence of a node map sending `e₁` to `e₂` and preserving ordered `treeChildren`. -/
def SubtreeIso (R : Finset (List ℕ)) (e₁ e₂ : List ℕ) : Prop :=
  ∃ f : List ℕ → List ℕ, f e₁ = e₂ ∧
    ∀ d : ℕ, ∀ u ∈ subtreeNodes R e₁ (d + 1), (treeChildren R u).map f = treeChildren R (f u)
theorem subtreeIso_def (R : Finset (List ℕ)) (e₁ e₂ : List ℕ) :
    SubtreeIso R e₁ e₂ ↔ ∃ f : List ℕ → List ℕ, f e₁ = e₂ ∧
      ∀ d : ℕ, ∀ u ∈ subtreeNodes R e₁ (d + 1),
        (treeChildren R u).map f = treeChildren R (f u) := Iff.rfl
@[refl] theorem SubtreeIso.refl (R : Finset (List ℕ)) (e : List ℕ) : SubtreeIso R e e :=
  ⟨id, rfl, fun _ _ _ ↦ List.map_id _⟩

private lemma subtreeIso_image_and_injOn {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    {f : List ℕ → List ℕ} (hf0 : f e₁ = e₂)
    (hfc : ∀ d : ℕ, ∀ u ∈ subtreeNodes R e₁ (d + 1),
      (treeChildren R u).map f = treeChildren R (f u)) (d : ℕ) :
    (subtreeNodes R e₁ (d + 1)).image f = subtreeNodes R e₂ (d + 1) ∧
      ∀ u₁ ∈ subtreeNodes R e₁ (d + 1), ∀ u₂ ∈ subtreeNodes R e₁ (d + 1),
        f u₁ = f u₂ → u₁ = u₂ := by
  induction d with
  | zero =>
    change ({e₁} : Finset (List ℕ)).image f = {e₂} ∧
      ∀ u₁ ∈ ({e₁} : Finset (List ℕ)), ∀ u₂ ∈ ({e₁} : Finset (List ℕ)), f u₁ = f u₂ → u₁ = u₂
    refine ⟨by simp [hf0], fun u₁ hu₁ u₂ hu₂ _ ↦ ?_⟩
    rw [Finset.mem_singleton] at hu₁ hu₂; exact hu₁.trans hu₂.symm
  | succ d ih =>
    obtain ⟨himg, hinj⟩ := ih; refine ⟨?_, fun c₁ hc₁ c₂ hc₂ hfeq ↦ ?_⟩
    · ext v; simp only [subtreeNodes_succ_succ, Finset.mem_image, Finset.mem_biUnion,
        List.mem_toFinset]
      refine ⟨fun ⟨c, ⟨u, hu, hc⟩, hfv⟩ ↦ hfv ▸ ⟨f u, himg ▸ Finset.mem_image_of_mem f hu,
        hfc d u hu ▸ List.mem_map_of_mem hc⟩, fun ⟨w, hw, hv⟩ ↦ ?_⟩
      rw [← himg, Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩
      rw [← hfc d u hu, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
      exact ⟨c, ⟨u, hu, hc⟩, rfl⟩
    · rw [subtreeNodes_succ_succ, Finset.mem_biUnion] at hc₁ hc₂
      rcases hc₁ with ⟨u₁, hu₁, hc₁⟩; rcases hc₂ with ⟨u₂, hu₂, hc₂⟩
      have hfc₁ : f c₁ ∈ treeChildren R (f u₁) :=
        hfc d u₁ hu₁ ▸ List.mem_map_of_mem (List.mem_toFinset.mp hc₁)
      have hfc₂ : f c₂ ∈ treeChildren R (f u₂) :=
        hfc d u₂ hu₂ ▸ List.mem_map_of_mem (List.mem_toFinset.mp hc₂)
      have hu_eq : u₁ = u₂ := hinj u₁ hu₁ u₂ hu₂ <| by
        rw [← dropLast_of_mem_treeChildren hfc₁, hfeq, dropLast_of_mem_treeChildren hfc₂]
      subst hu_eq
      have hnd : ((treeChildren R u₁).map f).Nodup := hfc d u₁ hu₁ ▸ nodup_treeChildren R (f u₁)
      exact (List.nodup_map_iff_inj_on (nodup_treeChildren R u₁)).mp hnd
        c₁ (List.mem_toFinset.mp hc₁) c₂ (List.mem_toFinset.mp hc₂) hfeq

@[trans] theorem SubtreeIso.trans {R : Finset (List ℕ)} {e₁ e₂ e₃ : List ℕ}
    (h₁₂ : SubtreeIso R e₁ e₂) (h₂₃ : SubtreeIso R e₂ e₃) : SubtreeIso R e₁ e₃ := by
  rcases h₁₂ with ⟨f, hf0, hfc⟩; rcases h₂₃ with ⟨g, hg0, hgc⟩
  refine ⟨g ∘ f, by simp [hf0, hg0], fun d u hu ↦ ?_⟩
  have hfu : f u ∈ subtreeNodes R e₂ (d + 1) :=
    (subtreeIso_image_and_injOn hf0 hfc d).1 ▸ Finset.mem_image_of_mem f hu
  rw [← List.map_map, hfc d u hu, hgc d (f u) hfu]; rfl

@[symm] theorem SubtreeIso.symm {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (h : SubtreeIso R e₁ e₂) : SubtreeIso R e₂ e₁ := by
  classical
  rcases h with ⟨f, hf0, hfc⟩
  have hglob : ∀ {d₁ d₂ : ℕ} {u₁ u₂ : List ℕ},
      u₁ ∈ subtreeNodes R e₁ (d₁ + 1) → u₂ ∈ subtreeNodes R e₁ (d₂ + 1) →
      f u₁ = f u₂ → u₁ = u₂ := fun {d₁ d₂ u₁ u₂} hu₁ hu₂ hfeq ↦ by
    have hfu₁ : f u₁ ∈ subtreeNodes R e₂ (d₁ + 1) :=
      (subtreeIso_image_and_injOn hf0 hfc d₁).1 ▸ Finset.mem_image_of_mem f hu₁
    have hfu₂ : f u₂ ∈ subtreeNodes R e₂ (d₂ + 1) :=
      (subtreeIso_image_and_injOn hf0 hfc d₂).1 ▸ Finset.mem_image_of_mem f hu₂
    have hl₁ := (prefix_and_length_of_mem_subtreeNodes hfu₁).2
    have hl₂ := (prefix_and_length_of_mem_subtreeNodes hfu₂).2
    have hd : d₁ = d₂ := by rw [hfeq] at hl₁; omega
    subst hd; exact (subtreeIso_image_and_injOn hf0 hfc d₁).2 u₁ hu₁ u₂ hu₂ hfeq
  let g : List ℕ → List ℕ := fun v ↦
    if hv : ∃ d u, u ∈ subtreeNodes R e₁ (d + 1) ∧ f u = v then hv.choose_spec.choose else v
  have hgf : ∀ (d : ℕ) {u : List ℕ}, u ∈ subtreeNodes R e₁ (d + 1) → g (f u) = u :=
    fun d {u} hu ↦ by
      have hex : ∃ d' u', u' ∈ subtreeNodes R e₁ (d' + 1) ∧ f u' = f u := ⟨d, u, hu, rfl⟩
      have hge : g (f u) = hex.choose_spec.choose := by simp [g, hex]
      rw [hge]; exact hglob hex.choose_spec.choose_spec.1 hu hex.choose_spec.choose_spec.2
  refine ⟨g, ?_, fun d v hv ↦ ?_⟩
  · rw [← hf0]; exact hgf 0 (Finset.mem_singleton_self e₁)
  · rw [← (subtreeIso_image_and_injOn hf0 hfc d).1, Finset.mem_image] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rw [hgf d hu, ← hfc d u hu, List.map_map]
    conv_rhs => rw [← List.map_id (treeChildren R u)]
    refine List.map_congr_left fun c hc ↦ hgf (d + 1) ?_
    rw [subtreeNodes_succ_succ, Finset.mem_biUnion]; exact ⟨u, hu, List.mem_toFinset.mpr hc⟩

theorem SubtreeIso.card_subtreeNodes_eq {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (h : SubtreeIso R e₁ e₂) (n : ℕ) :
    (subtreeNodes R e₁ n).card = (subtreeNodes R e₂ n).card := by
  cases n with
  | zero => rfl
  | succ d =>
    rcases h with ⟨f, hf0, hfc⟩; obtain ⟨himg, hinj⟩ := subtreeIso_image_and_injOn hf0 hfc d
    rw [← himg, Finset.card_image_of_injOn (fun x hx y hy hxy ↦ hinj x hx y hy hxy)]

/-- Levelwise node bijection induced by `SubtreeIso`. -/
noncomputable def SubtreeIso.levelEquiv {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (h : SubtreeIso R e₁ e₂) (n : ℕ) :
    {u : List ℕ // u ∈ subtreeNodes R e₁ n} ≃ {v : List ℕ // v ∈ subtreeNodes R e₂ n} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h.card_subtreeNodes_eq])

/-- Suffix letter-map constructor for `SubtreeIso`. -/
theorem SubtreeIso.of_letterMap {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (he₁ : e₁ ∈ invSeqClass (R : Set (List ℕ))) (τ σ : ℕ → ℕ)
    (hmono : ∀ (s : List ℕ), e₁ ++ s ∈ invSeqClass (R : Set (List ℕ)) →
      ∀ ⦃x y : ℕ⦄, x ≤ e₁.length + s.length → y ≤ e₁.length + s.length →
        (∀ p ∈ R, WordAvoids (e₁ ++ s ++ [x]) p) →
        (∀ p ∈ R, WordAvoids (e₁ ++ s ++ [y]) p) → x < y → τ x < τ y)
    (hfwd : ∀ (s : List ℕ), e₁ ++ s ∈ invSeqClass (R : Set (List ℕ)) →
      ∀ ⦃x : ℕ⦄, x ≤ e₁.length + s.length → (∀ p ∈ R, WordAvoids (e₁ ++ s ++ [x]) p) →
        τ x ≤ e₂.length + s.length ∧ ∀ p ∈ R, WordAvoids (e₂ ++ s.map τ ++ [τ x]) p)
    (hbwd : ∀ (s : List ℕ), e₁ ++ s ∈ invSeqClass (R : Set (List ℕ)) →
      ∀ ⦃y : ℕ⦄, y ≤ e₂.length + s.length → (∀ p ∈ R, WordAvoids (e₂ ++ s.map τ ++ [y]) p) →
        σ y ≤ e₁.length + s.length ∧ τ (σ y) = y ∧
          ∀ p ∈ R, WordAvoids (e₁ ++ s ++ [σ y]) p) :
    SubtreeIso R e₁ e₂ := by
  have heq_pw : ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ _ _ hm; cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hm b).mpr List.mem_cons_self) List.not_mem_nil
    | cons a t₁ ih =>
      intro l₂ h₁ h₂ hm; cases l₂ with
      | nil => exact absurd ((hm a).mp List.mem_cons_self) List.not_mem_nil
      | cons b t₂ =>
        obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.mp h₁
        obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.mp h₂
        have hab : a = b := by
          rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with rfl | hb_mem
          · rfl
          · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with rfl | ha_mem
            · rfl
            · exact absurd (ha_lt b ha_mem) (not_lt_of_gt (hb_lt a hb_mem))
        subst hab; congr 1; refine ih ht₁ ht₂ fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left
            fun h ↦ (h ▸ ha_lt x hx).false
        · exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left
            fun h ↦ (h ▸ hb_lt x hx).false
  let f : List ℕ → List ℕ := fun u ↦ e₂ ++ (u.drop e₁.length).map τ
  refine ⟨f, by simp [f], fun d u hu ↦ ?_⟩
  obtain ⟨⟨⟨s, rfl⟩, hinv, hav⟩, _⟩ := (mem_subtreeNodes_iff he₁ d).mp hu
  have hs_cls : e₁ ++ s ∈ invSeqClass (R : Set (List ℕ)) := ⟨hinv, hav⟩
  have htc : ∀ w : List ℕ, treeChildren R w =
      ((List.range (w.length + 1)).filter fun j ↦ ∀ p ∈ R, WordAvoids (w ++ [j]) p).map
        fun j ↦ w ++ [j] := fun w ↦ by rw [treeChildren_def, List.filter_map]; rfl
  rw [show f (e₁ ++ s) = e₂ ++ s.map τ by simp [f],
    htc (e₁ ++ s), htc (e₂ ++ s.map τ), List.map_map,
    show (f ∘ fun j ↦ e₁ ++ s ++ [j]) = (fun y ↦ (e₂ ++ s.map τ) ++ [y]) ∘ τ
      from funext fun x ↦ by simp [f, List.append_assoc], ← List.map_map]
  congr 1
  have hp₁ : (((List.range ((e₁ ++ s).length + 1)).filter
      fun x ↦ ∀ p ∈ R, WordAvoids (e₁ ++ s ++ [x]) p).map τ).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem fun {x y} hx hy hxy ↦ ?_
    simp only [List.mem_filter, List.mem_range, List.length_append, Nat.lt_succ_iff,
      decide_eq_true_eq] at hx hy
    exact hmono s hs_cls hx.1 hy.1 hx.2 hy.2 hxy
  refine heq_pw hp₁ (List.pairwise_lt_range.filter _) fun y ↦ ?_
  simp only [List.mem_map, List.mem_filter, List.mem_range, List.length_append, List.length_map,
    Nat.lt_succ_iff, decide_eq_true_eq]
  exact ⟨fun ⟨x, ⟨hx, havx⟩, hxy⟩ ↦ hxy ▸ hfwd s hs_cls hx havx, fun ⟨hy, havy⟩ ↦ by
    obtain ⟨hσ, hτσ, havσ⟩ := hbwd s hs_cls hy havy; exact ⟨σ y, ⟨hσ, havσ⟩, hτσ⟩⟩

/-- A succession rule `x ⇝ y₁, ..., y_k` for the generating tree of `R`. -/
def SuccessionRule (R : Finset (List ℕ)) (x : List ℕ) (ys : List (List ℕ)) : Prop :=
  List.Forall₂ (SubtreeIso R) (treeChildren R x) ys
theorem successionRule_def (R : Finset (List ℕ)) (x : List ℕ) (ys : List (List ℕ)) :
    SuccessionRule R x ys ↔ List.Forall₂ (SubtreeIso R) (treeChildren R x) ys := Iff.rfl
@[simp, grind =] theorem successionRule_iff {R : Finset (List ℕ)} {x : List ℕ}
    {ys : List (List ℕ)} :
    SuccessionRule R x ys ↔ List.Forall₂ (SubtreeIso R) (treeChildren R x) ys := Iff.rfl
/-- Formal power series `∑_{n ≥ 0} |subtreeNodes R e n| x^n` over `ℚ` enumerating `𝐓(e)`. -/
noncomputable def subtreeGF (R : Finset (List ℕ)) (e : List ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((subtreeNodes R e n).card : ℚ)
theorem subtreeGF_def (R : Finset (List ℕ)) (e : List ℕ) :
    subtreeGF R e = PowerSeries.mk fun n ↦ ((subtreeNodes R e n).card : ℚ) := rfl
@[simp, grind =] theorem coeff_subtreeGF (R : Finset (List ℕ)) (e : List ℕ) (n : ℕ) :
    PowerSeries.coeff n (subtreeGF R e) = ((subtreeNodes R e n).card : ℚ) :=
  PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_subtreeGF (R : Finset (List ℕ)) (e : List ℕ) :
    PowerSeries.constantCoeff (subtreeGF R e) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subtreeGF, subtreeNodes_zero]; simp
theorem SubtreeIso.subtreeGF_eq {R : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (h : SubtreeIso R e₁ e₂) : subtreeGF R e₁ = subtreeGF R e₂ := by
  ext n; simp [h.card_subtreeNodes_eq n]
/-- Functional equation decomposing `subtreeGF R e` across `treeChildren R e`. -/
theorem subtreeGF_eq_x_add_sum_children (R : Finset (List ℕ)) (e : List ℕ) :
    subtreeGF R e = PowerSeries.X + PowerSeries.X * ((treeChildren R e).map (subtreeGF R)).sum := by
  ext n; rw [map_add, coeff_subtreeGF, PowerSeries.coeff_X]
  rcases n with _ | _ | d
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_list_sum,
      List.map_map]
    simp [Function.comp_def]
  · rw [PowerSeries.coeff_succ_X_mul, ite_eq_right_iff.mpr (by omega), zero_add, map_list_sum,
      List.map_map, card_subtreeNodes_eq_sum_treeChildren, Nat.cast_list_sum, List.map_map]
    simp [Function.comp_def]
theorem SuccessionRule.subtreeGF_eq {R : Finset (List ℕ)} {x : List ℕ} {ys : List (List ℕ)}
    (h : SuccessionRule R x ys) :
    subtreeGF R x = PowerSeries.X + PowerSeries.X * (ys.map (subtreeGF R)).sum := by
  have hmap : ∀ {l₁ l₂ : List (List ℕ)}, List.Forall₂ (SubtreeIso R) l₁ l₂ →
      l₁.map (subtreeGF R) = l₂.map (subtreeGF R) := by
    intro l₁ l₂ hf; induction hf with
    | nil => rfl
    | cons hh _ ih => simp [hh.subtreeGF_eq, ih]
  rw [subtreeGF_eq_x_add_sum_children, hmap h]
theorem subtreeGF_zero_root (R : Finset (List ℕ)) (h0 : ∀ p ∈ R, WordAvoids [0] p)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (subtreeGF R [0]) = ((invSeqsAvoiding n R).card : ℚ) := by
  rw [coeff_subtreeGF, subtreeNodes_zero_root R h0 hn]
end Papers.arxiv_2401_06662
