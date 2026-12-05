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
public import PaperLib.Combinatorics.PermutationPattern.StackSort

import Mathlib.Data.Finset.Max

/-!
# Sorting with `1324`-Restricted Stacks and Proof of the Four-Pattern Basis Conjecture

Formalization in Lean under standard Lean axioms of Section 2.2 ("Sorting with restricted
stacks") of Ulfarsson's `BiSC` paper (`arXiv:2411.17778v1`), including:

1. The `1324`-restricted stack pass `restrictedStackPass1324` (first stack avoids `1324`
   top-to-bottom), two-stack sortability `IsRestrictedStackSortable1324` via `List.stackSort`,
   and Knuth `231`-avoidance characterization `isRestrictedStackSortable1324_iff_avoids231`.
2. Indexed stack simulation (`popStep`), LIFO output-order invariants, the Pop Witness Lemma, and
   the universal descent invariant (Fact 1).
3. Complete unconditional all-`n` proof of Conjecture `\label{conj:stack}` characterizing
   `IsRestrictedStackSortable1324` by the four-pattern mesh basis
   `{(132, {(0, 1), (0, 2), (2, 0)}), (132, {(0, 3), (1, 2)}), 42315, 52314}`.
4. Basis irredundancy (`IsMeshBasis`) and `BiSC` verification at `(6, 5)`.

## Main declarations

- **Stack pass**: `ListContains1324`, `listContains1324Bool`, `listContains1324Bool_eq_true_iff`,
  `popWhile1324`, `restrictedStackPass1324`, `IsRestrictedStackSortable1324`,
  `isRestrictedStackSortable1324_def`, `isRestrictedStackSortable1324_iff_avoids231`,
  `isRestrictedStackSortable1324Bool`, `isRestrictedStackSortable1324Bool_eq_true_iff`.
- **Basis and characterization**: `perm132`, `restrictedStackMesh1`, `restrictedStackMesh2`,
  `restrictedStackPerm42315`, `restrictedStackPerm52314`, `restrictedStackBasis`,
  `isRestrictedStackSortable1324_iff_avoidsMesh`, `restrictedStackSortableSet_eq_avoidsSet`,
  `isMeshBasis_restrictedStackBasis`, `restrictedStackBasis_subset_biscOnSet_six_five`,
  `restrictedStackSortableLe_eq_avoidsLe_biscOnSet`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`), Section 2.2
("Sorting with restricted stacks", lines 630–647).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17778

/-! ### 1. `1324`-Restricted Stack Pass and Two-Stack Sortability -/

/-- A word `s : List ℕ` contains the pattern `1324` when there are indices `i < j < k < l` with
`s[i] < s[k] < s[j] < s[l]`. -/
def ListContains1324 (s : List ℕ) : Prop :=
  ∃ i j k l : Fin s.length, i < j ∧ j < k ∧ k < l ∧
    s[i.val] < s[k.val] ∧ s[k.val] < s[j.val] ∧ s[j.val] < s[l.val]

theorem listContains1324_def (s : List ℕ) :
    ListContains1324 s ↔
      ∃ i j k l : Fin s.length, i < j ∧ j < k ∧ k < l ∧
        s[i.val] < s[k.val] ∧ s[k.val] < s[j.val] ∧ s[j.val] < s[l.val] := Iff.rfl

/-- Fast computable boolean checker for `ListContains1324`. -/
def listContains1324Bool (s : List ℕ) : Bool :=
  (List.finRange s.length).any fun i ↦
    (List.finRange s.length).any fun j ↦
      natLtBool i.val j.val &&
        (List.finRange s.length).any fun k ↦
          natLtBool j.val k.val && natLtBool s[i.val] s[k.val] &&
            natLtBool s[k.val] s[j.val] &&
            (List.finRange s.length).any fun l ↦
              natLtBool k.val l.val && natLtBool s[j.val] s[l.val]

/-- Equivalence of `listContains1324Bool s = true` with `ListContains1324 s`. -/
theorem listContains1324Bool_eq_true_iff (s : List ℕ) :
    listContains1324Bool s = true ↔ ListContains1324 s := by
  simp only [listContains1324Bool, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    natLtBool_eq_true_iff, listContains1324_def, Fin.lt_def]
  constructor
  · rintro ⟨i, j, hij, k, ⟨⟨hjk, hik⟩, hkj⟩, l, hkl, hjl⟩
    exact ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hjl⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hjl⟩
    exact ⟨i, j, hij, k, ⟨⟨hjk, hik⟩, hkj⟩, l, hkl, hjl⟩

instance instDecidablePredListContains1324 : DecidablePred ListContains1324 := fun s ↦
  decidable_of_iff (listContains1324Bool s = true) (listContains1324Bool_eq_true_iff s)

/-- Pop from `st` (stored top-to-bottom) to `out` while `x :: st` contains `1324`, then push `x`
onto the top of `st`. -/
def popWhile1324 (x : ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | [], out => ([x], out)
  | y :: st, out =>
    if listContains1324Bool (x :: y :: st) then popWhile1324 x st (out ++ [y])
    else (x :: y :: st, out)

/-- Output word produced by one pass through a `1324`-restricted stack (reading left-to-right,
stack stored top-to-bottom, and flushing remaining stack elements top-to-bottom at the end). -/
def restrictedStackPass1324 (w : List ℕ) : List ℕ :=
  let res := w.foldl (fun p x ↦ popWhile1324 x p.1 p.2) ([], [])
  res.2 ++ res.1

@[simp] theorem restrictedStackPass1324_nil : restrictedStackPass1324 [] = [] := by
  simp [restrictedStackPass1324]

private lemma popWhile1324_perm (x : ℕ) (st out : List ℕ) :
    ((popWhile1324 x st out).2 ++ (popWhile1324 x st out).1).Perm (out ++ x :: st) := by
  induction st generalizing out with
  | nil => simp [popWhile1324]
  | cons y st ih =>
    dsimp only [popWhile1324]; split_ifs
    · exact (ih _).trans (by rw [List.perm_iff_count]; intro a; simp [List.count_cons]; omega)
    · exact .rfl

private lemma foldl_popWhile1324_perm (w st out : List ℕ) :
    let res := w.foldl (fun p x ↦ popWhile1324 x p.1 p.2) (st, out)
    (res.2 ++ res.1).Perm (out ++ st ++ w) := by
  induction w generalizing st out with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine (ih _ _).trans (((popWhile1324_perm x st out).append_right xs).trans ?_)
    rw [List.perm_iff_count]; intro a; simp [List.count_cons]; omega

/-- The output of `restrictedStackPass1324 w` is always a permutation of `w`. -/
theorem perm_restrictedStackPass1324 (w : List ℕ) : (restrictedStackPass1324 w).Perm w := by
  simpa [restrictedStackPass1324] using foldl_popWhile1324_perm w [] []

@[simp, grind =] theorem length_restrictedStackPass1324 (w : List ℕ) :
    (restrictedStackPass1324 w).length = w.length :=
  (perm_restrictedStackPass1324 w).length_eq

theorem nodup_restrictedStackPass1324 {w : List ℕ} (hw : w.Nodup) :
    (restrictedStackPass1324 w).Nodup :=
  (perm_restrictedStackPass1324 w).nodup_iff.mpr hw

/-- A permutation `π : FinPerm` is sortable by a `1324`-restricted stack followed by an
unrestricted stack (`List.stackSort`) when the resulting output is strictly increasing. -/
def IsRestrictedStackSortable1324 (π : FinPerm) : Prop :=
  (restrictedStackPass1324 ((List.finRange π.len).map fun i ↦ (π.perm i).val)).stackSort.Pairwise
    (· < ·)

theorem isRestrictedStackSortable1324_def (π : FinPerm) :
    IsRestrictedStackSortable1324 π ↔
      (restrictedStackPass1324
        ((List.finRange π.len).map fun i ↦ (π.perm i).val)).stackSort.Pairwise (· < ·) :=
  Iff.rfl

private lemma nodup_permWord (π : FinPerm) :
    ((List.finRange π.len).map fun i ↦ (π.perm i).val).Nodup :=
  (List.nodup_finRange π.len).map fun _ _ h ↦ π.perm.injective (Fin.ext h)

/-- Knuth characterization of two-stack sortability with a `1324`-restricted first stack: `π` is
sortable iff `restrictedStackPass1324` produces a `231`-avoiding word. -/
theorem isRestrictedStackSortable1324_iff_avoids231 (π : FinPerm) :
    IsRestrictedStackSortable1324 π ↔
      let out := restrictedStackPass1324 ((List.finRange π.len).map fun i ↦ (π.perm i).val)
      ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < out.length),
        ¬ (out[c] < out[a] ∧ out[a] < out[b]) := by
  rw [isRestrictedStackSortable1324_def]
  exact List.pairwise_lt_stackSort_iff (nodup_restrictedStackPass1324 (nodup_permWord π))

private def isStrictIncBoolRs : List ℕ → Bool
  | [] | [_] => true
  | x :: y :: rest => natLtBool x y && isStrictIncBoolRs (y :: rest)

private lemma isStrictIncBoolRs_eq_true_iff :
    ∀ l : List ℕ, isStrictIncBoolRs l = true ↔ l.Pairwise (· < ·)
  | [] | [_] => by simp [isStrictIncBoolRs]
  | x :: y :: rest => by
    have ih := isStrictIncBoolRs_eq_true_iff (y :: rest)
    simp only [isStrictIncBoolRs, Bool.and_eq_true, natLtBool_eq_true_iff, ih,
      List.pairwise_cons, List.mem_cons]
    exact ⟨fun ⟨hxy, hpw⟩ ↦ ⟨fun z hz ↦ hz.elim (· ▸ hxy) (hxy.trans ∘ hpw.1 z), hpw⟩,
      fun ⟨hx, hpw⟩ ↦ ⟨hx y (Or.inl rfl), hpw⟩⟩

/-- Fast computable boolean decision procedure for `IsRestrictedStackSortable1324`. -/
def isRestrictedStackSortable1324Bool (π : FinPerm) : Bool :=
  isStrictIncBoolRs
    ((restrictedStackPass1324 ((List.finRange π.len).map fun i ↦ (π.perm i).val)).stackSort)

/-- Equivalence of `isRestrictedStackSortable1324Bool π = true` with
`IsRestrictedStackSortable1324 π`. -/
theorem isRestrictedStackSortable1324Bool_eq_true_iff (π : FinPerm) :
    isRestrictedStackSortable1324Bool π = true ↔ IsRestrictedStackSortable1324 π := by
  simp [isRestrictedStackSortable1324Bool, isStrictIncBoolRs_eq_true_iff,
    isRestrictedStackSortable1324_def]

instance instDecidablePredIsRestrictedStackSortable1324 :
    DecidablePred IsRestrictedStackSortable1324 := fun π ↦
  decidable_of_iff (isRestrictedStackSortable1324Bool π = true)
    (isRestrictedStackSortable1324Bool_eq_true_iff π)

/-! ### 2. Indexed Stack Trace, `popStep`, and Universal Descent Invariant -/

/-- Index-tracked `popWhile1324` step on input indices `Fin w.length`. -/
def popWhileIdx (w : List ℕ) (t : Fin w.length) :
    List (Fin w.length) → List (Fin w.length) → List (Fin w.length) × List (Fin w.length)
  | [], out => ([t], out)
  | m :: st, out =>
    if listContains1324Bool (w[t.val] :: (m :: st).map fun i ↦ w[i.val]) then
      popWhileIdx w t st (out ++ [m])
    else (t :: m :: st, out)

/-- Stack and output index lists `(st_k, out_k)` immediately after processing the first `k` input
positions of `w`. -/
def stateAt (w : List ℕ) (k : ℕ) : List (Fin w.length) × List (Fin w.length) :=
  ((List.finRange w.length).take k).foldl (fun p t ↦ popWhileIdx w t p.1 p.2) ([], [])

/-- Full output order of input indices `Fin w.length` after the `1324`-restricted pass and final
stack flush. -/
def outIdx (w : List ℕ) : List (Fin w.length) :=
  (stateAt w w.length).2 ++ (stateAt w w.length).1

/-- The step `popStep w i` at which input position `i` is popped from the stack (or `w.length` if
`i` remains until the final flush). -/
def popStep (w : List ℕ) (i : Fin w.length) : ℕ :=
  match (List.finRange w.length).find? fun t ↦ decide (i < t ∧ i ∉ (stateAt w (t.val + 1)).1) with
  | some t => t.val
  | none => w.length

/-- Zero-based position of input index `i` in `outIdx w`. -/
def outPos (w : List ℕ) (i : Fin w.length) : ℕ := (outIdx w).idxOf i

private lemma popWhileIdx_map (w : List ℕ) (t : Fin w.length) (st out : List (Fin w.length)) :
    let res := popWhileIdx w t st out
    let resV := popWhile1324 w[t.val] (st.map fun i ↦ w[i.val]) (out.map fun i ↦ w[i.val])
    res.1.map (fun i ↦ w[i.val]) = resV.1 ∧ res.2.map (fun i ↦ w[i.val]) = resV.2 := by
  induction st generalizing out with
  | nil => simp [popWhileIdx, popWhile1324]
  | cons m st ih =>
    simp only [popWhileIdx, popWhile1324, List.map_cons]
    split_ifs <;> simp [ih, List.map_append]

private lemma stateAt_succ (w : List ℕ) {k : ℕ} (hk : k < w.length) :
    stateAt w (k + 1) = popWhileIdx w ⟨k, hk⟩ (stateAt w k).1 (stateAt w k).2 := by
  have hget : (List.finRange w.length)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hk)]; simp
  simp only [stateAt, List.take_add_one, hget, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private lemma stateAt_map_eq (w : List ℕ) : ∀ k : ℕ, k ≤ w.length →
    let res := (w.take k).foldl (fun p x ↦ popWhile1324 x p.1 p.2) ([], [])
    (stateAt w k).1.map (fun i ↦ w[i.val]) = res.1 ∧
      (stateAt w k).2.map (fun i ↦ w[i.val]) = res.2
  | 0, _ => by simp [stateAt]
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := stateAt_map_eq w k (Nat.le_of_lt hk)
    rw [stateAt_succ w hk, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    simpa [ih1, ih2] using popWhileIdx_map w ⟨k, hk⟩ (stateAt w k).1 (stateAt w k).2

/-- Mapping `i ↦ w[i.val]` over `outIdx w` recovers `restrictedStackPass1324 w`. -/
theorem outIdx_map_eq (w : List ℕ) :
    (outIdx w).map (fun i ↦ w[i.val]) = restrictedStackPass1324 w := by
  obtain ⟨h1, h2⟩ := stateAt_map_eq w w.length le_rfl
  simp only [outIdx, List.map_append, h1, h2, List.take_length]; rfl

private lemma popWhileIdx_spec (w : List ℕ) (t : Fin w.length) (st out : List (Fin w.length)) :
    ∃ popped rem : List (Fin w.length),
      st = popped ++ rem ∧ (popWhileIdx w t st out).1 = t :: rem ∧
      (popWhileIdx w t st out).2 = out ++ popped := by
  induction st generalizing out with
  | nil => exact ⟨[], [], rfl, rfl, (List.append_nil out).symm⟩
  | cons m st ih =>
    simp only [popWhileIdx]; split_ifs
    · obtain ⟨popped, rem, hst, h1, h2⟩ := ih (out ++ [m])
      exact ⟨m :: popped, rem, by simp [hst], h1, by simpa [List.append_assoc] using h2⟩
    · exact ⟨[], m :: st, rfl, rfl, (List.append_nil out).symm⟩

private lemma popWhileIdx_stop_witness (w : List ℕ) (t : Fin w.length)
    (pre : List (Fin w.length)) (m : Fin w.length) (rem : List (Fin w.length)) :
    ∀ st out : List (Fin w.length), st = pre ++ m :: rem →
      popWhileIdx w t st out = (t :: rem, out ++ pre ++ [m]) →
      ListContains1324 (w[t.val] :: (m :: rem).map fun i ↦ w[i.val]) ∧
        ¬ ListContains1324 (w[t.val] :: rem.map fun i ↦ w[i.val]) := by
  induction pre with
  | nil =>
    rintro st out rfl hpop; simp only [List.nil_append, popWhileIdx] at hpop
    split_ifs at hpop with hc
    · refine ⟨(listContains1324Bool_eq_true_iff _).mp hc, fun hnot ↦ ?_⟩
      cases rem with
      | nil =>
        rcases hnot with ⟨i, j, k, l, hij, hjk, hkl, _⟩
        have hl := l.isLt; simp only [List.map_nil, List.length_cons, List.length_nil] at hl
        have hil : i.val < l.val := hij.trans (hjk.trans hkl); omega
      | cons rh rt =>
        rw [popWhileIdx, ite_eq_left_iff.mpr fun h ↦
          absurd ((listContains1324Bool_eq_true_iff _).mpr hnot) h] at hpop
        obtain ⟨_, _, _, _, h2⟩ := popWhileIdx_spec w t rt ((out ++ [m]) ++ [rh])
        have := congrArg (·.2.length) hpop; rw [h2] at this; simp at this
    · exact absurd (congrArg (·.2.length) hpop) (by simp)
  | cons y pre' ih =>
    rintro st out rfl hpop; simp only [List.cons_append, popWhileIdx] at hpop; split_ifs at hpop
    · exact ih _ (out ++ [y]) rfl (by simpa [List.append_assoc] using hpop)
    · exact absurd (congrArg (·.2.length) hpop) (by simp)

private lemma listContains1324_of_append_left {pre s : List ℕ} (h : ListContains1324 s) :
    ListContains1324 (pre ++ s) := by
  rcases h with ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hjl⟩
  let f (x : Fin s.length) : Fin (pre ++ s).length := ⟨pre.length + x.val, by simp⟩
  refine ⟨f i, f j, f k, f l, Fin.lt_def.mpr (Nat.add_lt_add_left hij _),
    Fin.lt_def.mpr (Nat.add_lt_add_left hjk _), Fin.lt_def.mpr (Nat.add_lt_add_left hkl _),
    ?_, ?_, ?_⟩ <;> simpa [f, List.getElem_append_right]

private lemma popWhileIdx_avoids1324 (w : List ℕ) (t : Fin w.length)
    (st out : List (Fin w.length)) (hst : ¬ ListContains1324 (st.map fun i ↦ w[i.val])) :
    ¬ ListContains1324 ((popWhileIdx w t st out).1.map fun i ↦ w[i.val]) := by
  induction st generalizing out with
  | nil =>
    intro ⟨i, j, k, l, hij, hjk, hkl, _⟩; have : i.val < l.val := hij.trans (hjk.trans hkl)
    have := l.isLt; simp [popWhileIdx] at this; omega
  | cons m st ih =>
    simp only [popWhileIdx]; split_ifs with hc
    · exact ih (out ++ [m]) fun h ↦ hst (listContains1324_of_append_left (pre := [w[m.val]]) h)
    · exact fun h ↦ hc ((listContains1324Bool_eq_true_iff _).mpr h)

private lemma stateAt_invariants (w : List ℕ) : ∀ k : ℕ, k ≤ w.length →
    let st := (stateAt w k).1; let out := (stateAt w k).2
    (∀ i ∈ st, i.val < k) ∧ (∀ i ∈ out, i.val < k) ∧ st.Pairwise (· > ·) ∧
      (out ++ st).Perm ((List.finRange w.length).take k) ∧
      ¬ ListContains1324 (st.map fun i ↦ w[i.val])
  | 0, _ => ⟨fun _ h ↦ by simp [stateAt] at h, fun _ h ↦ by simp [stateAt] at h,
      by simp [stateAt], by simp [stateAt], fun ⟨i, _⟩ ↦ absurd i.isLt (by simp [stateAt])⟩
  | k + 1, hk => by
    obtain ⟨hst_lt, hout_lt, hpw, hperm, hav⟩ := stateAt_invariants w k (Nat.le_of_lt hk)
    rw [stateAt_succ w hk]
    obtain ⟨popped, rem, hst_eq, h1, h2⟩ :=
      popWhileIdx_spec w ⟨k, hk⟩ (stateAt w k).1 (stateAt w k).2
    have hav_nxt := popWhileIdx_avoids1324 w ⟨k, hk⟩ (stateAt w k).1 (stateAt w k).2 hav
    rw [h1] at hav_nxt; rw [h1, h2]
    have hsub_rem := hst_eq ▸ List.sublist_append_right popped rem
    have hsub_pop := hst_eq ▸ List.sublist_append_left popped rem
    have hget : (List.finRange w.length)[k]? = some ⟨k, hk⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hk)]; simp
    refine ⟨fun i hi ↦ (List.mem_cons.mp hi).elim (· ▸ Nat.lt_succ_self k)
        fun hir ↦ (hst_lt i (hsub_rem.mem hir)).trans (Nat.lt_succ_self k),
      fun i hi ↦ (List.mem_append.mp hi).elim
        (fun hio ↦ (hout_lt i hio).trans (Nat.lt_succ_self k))
        fun hip ↦ (hst_lt i (hsub_pop.mem hip)).trans (Nat.lt_succ_self k),
      List.pairwise_cons.mpr ⟨fun i hir ↦ hst_lt i (hsub_rem.mem hir), hpw.sublist hsub_rem⟩,
      ?_, hav_nxt⟩
    rw [List.take_add_one, hget, Option.toList_some]
    refine .trans ?_ (hperm.append_right [⟨k, hk⟩])
    simpa [hst_eq, List.append_assoc] using List.Perm.append_left _
      (List.Perm.append_left popped (List.perm_append_comm (l₁ := [⟨k, hk⟩]) (l₂ := rem)))

private lemma out_prefix_of_le (w : List ℕ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ w.length) :
    (stateAt w k₁).2 <+: (stateAt w k₂).2 := by
  induction k₂ with
  | zero => simp [Nat.eq_zero_of_le_zero h12]
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt; · exact List.prefix_rfl
    rw [stateAt_succ w hk₂]
    obtain ⟨popped, _, _, _, h2⟩ := popWhileIdx_spec w ⟨k₂, hk₂⟩ (stateAt w k₂).1 (stateAt w k₂).2
    rw [h2]; exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hk₂)).trans (List.prefix_append _ _)

private lemma mem_st_self_succ (w : List ℕ) (i : Fin w.length) : i ∈ (stateAt w (i.val + 1)).1 := by
  rw [stateAt_succ w i.isLt]
  obtain ⟨_, _, _, h1, _⟩ := popWhileIdx_spec w i (stateAt w i.val).1 (stateAt w i.val).2
  rw [h1]; exact List.mem_cons_self

private lemma not_mem_st_of_le (w : List ℕ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ w.length)
    {i : Fin w.length} (hi : i.val < k₁) (hnot : i ∉ (stateAt w k₁).1) :
    i ∉ (stateAt w k₂).1 := by
  have hp := (stateAt_invariants w k₁ (h12.trans hk₂)).2.2.2.1
  have him : i ∈ (stateAt w k₁).2 ++ (stateAt w k₁).1 := by
    rw [hp.mem_iff, List.mem_take_iff_getElem]; exact ⟨i.val, by simp [hi, h12.trans hk₂], by simp⟩
  have hi_out2 := (out_prefix_of_le w h12 hk₂).mem ((List.mem_append.mp him).resolve_right hnot)
  have hnd2 := (stateAt_invariants w k₂ hk₂).2.2.2.1.nodup_iff.mpr
    ((List.nodup_finRange w.length).sublist (List.take_sublist _ _))
  exact fun hst2 ↦ (List.nodup_append.mp hnd2).2.2 i hi_out2 i hst2 rfl

/-- Every position `i` is popped strictly after it is pushed (`i.val < popStep w i`). -/
theorem lt_popStep (w : List ℕ) (i : Fin w.length) : i.val < popStep w i := by
  dsimp only [popStep]
  cases h : (List.finRange w.length).find?
      fun t ↦ decide (i < t ∧ i ∉ (stateAt w (t.val + 1)).1) with
  | none => exact i.isLt
  | some t => exact (decide_eq_true_eq.mp (List.find?_eq_some_iff_append.mp h).1).1

/-- `popStep w i` never exceeds `w.length`. -/
theorem popStep_le (w : List ℕ) (i : Fin w.length) : popStep w i ≤ w.length := by
  dsimp only [popStep]
  cases (List.finRange w.length).find?
      fun t ↦ decide (i < t ∧ i ∉ (stateAt w (t.val + 1)).1) with
  | none => exact le_rfl
  | some t => exact t.isLt.le

private lemma find_lt_popStep_mem {w : List ℕ} {i t : Fin w.length} (hit : i < t)
    (ht : t.val < popStep w i) : i ∈ (stateAt w (t.val + 1)).1 := by
  dsimp only [popStep] at ht
  cases hf : (List.finRange w.length).find?
      fun s ↦ decide (i < s ∧ i ∉ (stateAt w (s.val + 1)).1) with
  | none => simpa [hit] using List.find?_eq_none.mp hf t (List.mem_finRange _)
  | some s =>
    rw [hf] at ht; dsimp only at ht
    rcases (List.find?_eq_some_iff_append.mp hf).2 with ⟨as, bs, hrange, hnot_as⟩
    have hpw : (as ++ s :: bs).Pairwise (· < ·) := hrange ▸ List.pairwise_lt_finRange w.length
    have ht_as : t ∈ as := (List.mem_append.mp (hrange ▸ List.mem_finRange t)).resolve_right
      fun hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ absurd (h ▸ ht) (lt_irrefl _))
        fun hbs ↦ absurd (ht.trans ((List.pairwise_cons.mp
          (List.pairwise_append.mp hpw).2.1).1 t hbs)) (lt_irrefl _)
    simpa [hit] using hnot_as t ht_as

private lemma mem_st_iff_le_popStep {w : List ℕ} {i : Fin w.length} {k : ℕ}
    (hik : i.val < k) (hk : k ≤ w.length) : i ∈ (stateAt w k).1 ↔ k ≤ popStep w i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik) with rfl | hlt
  · simp [mem_st_self_succ, lt_popStep]
  · refine ⟨fun hmem ↦ by_contra fun hltp ↦ ?_, fun hkp ↦ ?_⟩
    · have hltp := not_le.mp hltp; dsimp only [popStep] at hltp
      cases hf : (List.finRange w.length).find?
          fun s ↦ decide (i < s ∧ i ∉ (stateAt w (s.val + 1)).1) with
      | none => rw [hf] at hltp; dsimp only at hltp; omega
      | some s =>
        rw [hf] at hltp; have hs := decide_eq_true_eq.mp (List.find?_eq_some_iff_append.mp hf).1
        exact not_mem_st_of_le w hltp hk (Nat.lt_trans hs.1 (Nat.lt_succ_self _)) hs.2 hmem
    · simpa [show k - 1 + 1 = k by omega] using find_lt_popStep_mem (i := i)
        (t := ⟨k - 1, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)

private lemma mem_out_iff_popStep_lt {w : List ℕ} {i : Fin w.length} {k : ℕ} (hk : k ≤ w.length) :
    i ∈ (stateAt w k).2 ↔ popStep w i < k := by
  have inv := stateAt_invariants w k hk
  by_cases hik : i.val < k
  · have him : i ∈ (stateAt w k).2 ∨ i ∈ (stateAt w k).1 := by
      rw [← List.mem_append, inv.2.2.2.1.mem_iff, List.mem_take_iff_getElem]
      exact ⟨i.val, by simp [hik, hk], by simp⟩
    have hnd := inv.2.2.2.1.nodup_iff.mpr
      ((List.nodup_finRange w.length).sublist (List.take_sublist _ _))
    rw [← not_iff_not]
    exact ⟨fun hn ↦ not_lt_of_ge ((mem_st_iff_le_popStep hik hk).mp (him.resolve_left hn)),
      fun hge hm ↦ (List.nodup_append.mp hnd).2.2 i hm i
        ((mem_st_iff_le_popStep hik hk).mpr (not_lt.mp hge)) rfl⟩
  · exact ⟨fun hm ↦ absurd (inv.2.1 i hm) hik, fun hlt ↦ absurd ((lt_popStep w i).trans hlt) hik⟩

private lemma perm_outIdx (w : List ℕ) : (outIdx w).Perm (List.finRange w.length) := by
  have h := (stateAt_invariants w w.length le_rfl).2.2.2.1
  rwa [List.take_of_length_le (by simp)] at h

private lemma mem_outIdx (w : List ℕ) (i : Fin w.length) : i ∈ outIdx w :=
  (perm_outIdx w).mem_iff.mpr (List.mem_finRange i)

private lemma idxOf_eq_of_prefix_of_mem {α : Type*} [BEq α] [LawfulBEq α] {p l : List α}
    (hp : p <+: l) {a : α} (ha : a ∈ p) : l.idxOf a = p.idxOf a := by
  rcases hp with ⟨_, rfl⟩; exact List.idxOf_append_of_mem ha

private lemma idxOf_lt_of_prefix_mem_notMem {α : Type*} [BEq α] [LawfulBEq α] {p l : List α}
    (hp : p <+: l) {a b : α} (ha : a ∈ p) (hb : b ∉ p) : l.idxOf a < l.idxOf b := by
  rcases hp with ⟨_, rfl⟩; rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb]
  exact (List.idxOf_lt_length_iff.mpr ha).trans_le (Nat.le_add_right _ _)

private lemma idxOf_lt_of_pairwise_gt {n : ℕ} {l : List (Fin n)} (hpw : l.Pairwise (· > ·))
    {a b : Fin n} (hab : a < b) (ha : a ∈ l) (hb : b ∈ l) : l.idxOf b < l.idxOf a := by
  have hia := List.idxOf_lt_length_iff.mpr ha; have hib := List.idxOf_lt_length_iff.mpr hb
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt
  · have : l[l.idxOf a]'hia = l[l.idxOf b]'hib := by congr 1
    rw [List.getElem_idxOf hia, List.getElem_idxOf hib] at this; exact hab.ne this
  · have hgt := List.pairwise_iff_getElem.mp hpw _ _ hia hib hlt
    rw [List.getElem_idxOf hia, List.getElem_idxOf hib] at hgt; exact absurd hgt (not_lt_of_gt hab)

private lemma popWhileIdx_step_partition (w : List ℕ) (t : Fin w.length) :
    ∃ popped rem : List (Fin w.length),
      (stateAt w t.val).1 = popped ++ rem ∧ (stateAt w (t.val + 1)).1 = t :: rem ∧
      (stateAt w (t.val + 1)).2 = (stateAt w t.val).2 ++ popped ∧
      (∀ i : Fin w.length, i ∈ popped ↔ popStep w i = t.val) ∧
      (∀ i : Fin w.length, i ∈ rem ↔ i.val < t.val ∧ t.val < popStep w i) ∧
      popped.Pairwise (· > ·) := by
  obtain ⟨popped, rem, hst, h1, h2⟩ := popWhileIdx_spec w t (stateAt w t.val).1 (stateAt w t.val).2
  have inv := stateAt_invariants w t.val t.isLt.le
  have hst1 : (stateAt w (t.val + 1)).1 = t :: rem := by rw [stateAt_succ w t.isLt, h1]
  refine ⟨popped, rem, hst, hst1, by rw [stateAt_succ w t.isLt, h2],
    fun i ↦ ⟨fun hip ↦ ?_, fun hpop ↦ ?_⟩, fun i ↦ ⟨fun hir ↦ ?_, fun ⟨hit, hpop⟩ ↦ ?_⟩,
    inv.2.2.1.sublist (hst ▸ List.sublist_append_left _ _)⟩
  · have hit := inv.1 i (hst ▸ List.mem_append_left _ hip)
    have hge := (mem_st_iff_le_popStep hit t.isLt.le).mp (hst ▸ List.mem_append_left _ hip)
    have hpw := inv.2.2.1; rw [hst, List.pairwise_append] at hpw
    have hnst : i ∉ (stateAt w (t.val + 1)).1 := fun hm ↦
      (List.mem_cons.mp (hst1 ▸ hm)).elim (Fin.ne_of_lt hit) fun hir ↦
        lt_irrefl i (hpw.2.2 i hip i hir)
    have hlt := not_le.mp <|
      (mem_st_iff_le_popStep (hit.trans (Nat.lt_succ_self _)) t.isLt).not.mp hnst
    omega
  · have hit : i.val < t.val := hpop ▸ lt_popStep w i
    have hnst : i ∉ (stateAt w (t.val + 1)).1 := fun hm ↦ by
      have := (mem_st_iff_le_popStep (hit.trans (Nat.lt_succ_self _)) t.isLt).mp hm; omega
    exact (List.mem_append.mp
      (hst ▸ (mem_st_iff_le_popStep hit t.isLt.le).mpr hpop.ge)).resolve_right fun hir ↦
      hnst (hst1 ▸ List.mem_cons_of_mem _ hir)
  · have hit := inv.1 i (hst ▸ List.mem_append_right _ hir)
    exact ⟨hit, (mem_st_iff_le_popStep (hit.trans (Nat.lt_succ_self _)) t.isLt).mp
      (hst1 ▸ List.mem_cons_of_mem _ hir)⟩
  · exact (List.mem_cons.mp (hst1 ▸ (mem_st_iff_le_popStep
      (hit.trans (Nat.lt_succ_self _)) t.isLt).mpr hpop)).resolve_left (Fin.ne_of_lt hit)

private lemma popStep_le_of_lt_of_lt_popStep {w : List ℕ} {i j : Fin w.length} (hij : i < j)
    (hj : j.val < popStep w i) : popStep w j ≤ popStep w i := by
  by_contra hnot; have hj_gt := not_le.mp hnot
  set t : Fin w.length := ⟨popStep w i, lt_of_lt_of_le hj_gt (popStep_le w j)⟩
  obtain ⟨_, _, hst_eq, _, _, hpop_iff, hrem_iff, _⟩ := popWhileIdx_step_partition w t
  have hpw := (stateAt_invariants w t.val t.isLt.le).2.2.1; rw [hst_eq, List.pairwise_append] at hpw
  exact absurd (hpw.2.2 i ((hpop_iff i).mpr rfl) j ((hrem_iff j).mpr ⟨hj, hj_gt⟩))
    (not_lt_of_gt hij)

/-- **Invariant 1 (Output order)**: for `i < j`, `i` appears before `j` in `outIdx w` iff
`popStep w i ≤ j.val`. -/
theorem outPos_lt_iff_of_lt {w : List ℕ} {i j : Fin w.length} (hij : i < j) :
    outPos w i < outPos w j ↔ popStep w i ≤ j.val := by
  have hp_out : (stateAt w (j.val + 1)).2 <+: outIdx w :=
    (out_prefix_of_le w j.isLt le_rfl).trans (List.prefix_append _ _)
  refine ⟨fun hout ↦ by_contra fun hlt ↦ ?_, fun hle ↦ idxOf_lt_of_prefix_mem_notMem hp_out
    ((mem_out_iff_popStep_lt j.isLt).mpr (Nat.lt_succ_of_le hle))
    (by rw [mem_out_iff_popStep_lt j.isLt]; have := lt_popStep w j; omega)⟩
  have hlt := not_le.mp hlt; have hk_le := popStep_le_of_lt_of_lt_popStep hij hlt
  have hsame : ∀ {L R : List (Fin w.length)}, L ++ R <+: outIdx w → R.Pairwise (· > ·) →
      i ∉ L → j ∉ L → i ∈ R → j ∈ R → outPos w j < outPos w i := fun hp hpw hiL hjL hiR hjR ↦ by
    simp only [outPos, idxOf_eq_of_prefix_of_mem hp (List.mem_append_right _ hiR),
      idxOf_eq_of_prefix_of_mem hp (List.mem_append_right _ hjR),
      List.idxOf_append_of_notMem hiL, List.idxOf_append_of_notMem hjL]
    exact Nat.add_lt_add_left (idxOf_lt_of_pairwise_gt hpw hij hiR hjR) _
  have hji : outPos w j < outPos w i := by
    rcases lt_trichotomy (popStep w j) (popStep w i) with hlt' | heq' | hgt'
    · have hk : popStep w j + 1 ≤ w.length := lt_of_lt_of_le hlt' (popStep_le w i)
      exact idxOf_lt_of_prefix_mem_notMem ((out_prefix_of_le w hk le_rfl).trans
        (List.prefix_append _ _)) ((mem_out_iff_popStep_lt hk).mpr (Nat.lt_succ_self _))
        (by rw [mem_out_iff_popStep_lt hk]; omega)
    · by_cases hlen : popStep w j = w.length
      · exact hsame List.prefix_rfl (stateAt_invariants w w.length le_rfl).2.2.1
          (by rw [mem_out_iff_popStep_lt le_rfl]; omega)
          (by rw [mem_out_iff_popStep_lt le_rfl]; omega)
          ((mem_st_iff_le_popStep i.isLt le_rfl).mpr (heq'.symm.trans hlen).ge)
          ((mem_st_iff_le_popStep j.isLt le_rfl).mpr hlen.ge)
      · set t : Fin w.length := ⟨popStep w j, lt_of_le_of_ne (popStep_le w j) hlen⟩
        obtain ⟨popped, _, _, _, h2, hpop_iff, _, hpw_pop⟩ := popWhileIdx_step_partition w t
        exact hsame (h2 ▸ (out_prefix_of_le w t.isLt le_rfl).trans (List.prefix_append _ _))
          hpw_pop (by rw [mem_out_iff_popStep_lt t.isLt.le]; exact heq'.symm ▸ lt_irrefl _)
          (by rw [mem_out_iff_popStep_lt t.isLt.le]; exact lt_irrefl _)
          ((hpop_iff i).mpr heq'.symm) ((hpop_iff j).mpr rfl)
    · exact absurd hgt' (not_lt_of_ge hk_le)
  exact absurd (hout.trans hji) (lt_irrefl _)

/-- **Invariant 1 (LIFO output & pop-step order)**: if `i < j` and `j.val < popStep w i`, then
`j` appears before `i` in `outIdx w` and `popStep w j ≤ popStep w i`. -/
theorem outPos_lt_of_lt_of_lt_popStep {w : List ℕ} {i j : Fin w.length} (hij : i < j)
    (hj : j.val < popStep w i) : outPos w j < outPos w i ∧ popStep w j ≤ popStep w i := by
  have hnot : ¬ outPos w i < outPos w j := by rw [outPos_lt_iff_of_lt hij]; exact not_le_of_gt hj
  have hne : outPos w i ≠ outPos w j := fun h ↦ hij.ne ((List.idxOf_inj (mem_outIdx w i)).mp h)
  exact ⟨lt_of_le_of_ne (not_lt.mp hnot) hne.symm, popStep_le_of_lt_of_lt_popStep hij hj⟩

/-- Converse of LIFO output order for `i < j`: if `j` exits before `i`, then `j.val < popStep w i`
and `popStep w j ≤ popStep w i`. -/
theorem lt_popStep_of_lt_of_outPos_lt {w : List ℕ} {i j : Fin w.length} (hij : i < j)
    (hout : outPos w j < outPos w i) : j.val < popStep w i ∧ popStep w j ≤ popStep w i := by
  have hj : j.val < popStep w i := by_contra fun hle ↦
    absurd (hout.trans ((outPos_lt_iff_of_lt hij).mpr (not_lt.mp hle))) (lt_irrefl _)
  exact ⟨hj, (outPos_lt_of_lt_of_lt_popStep hij hj).2⟩

private lemma listContains1324_cons_cons_elim {x y : ℕ} {zs : List ℕ}
    (h1 : ListContains1324 (x :: y :: zs)) (h2 : ¬ ListContains1324 (x :: zs))
    (h3 : ¬ ListContains1324 (y :: zs)) :
    ∃ c d : Fin zs.length, c < d ∧ x < zs[c.val] ∧ zs[c.val] < y ∧ y < zs[d.val] := by
  rcases h1 with ⟨a, b, c, d, hab, hbc, hcd, hac, hcb, hbd⟩
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩; · exact absurd hab (Fin.not_lt_zero _)
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩; · exact absurd hbc (Fin.not_lt_zero _)
  rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d', rfl⟩; · exact absurd hcd (Fin.not_lt_zero _)
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ c' with rfl | ⟨c'', rfl⟩
    · exact absurd (Fin.succ_lt_succ_iff.mp hbc) (Fin.not_lt_zero _)
    rcases Fin.eq_zero_or_eq_succ d' with rfl | ⟨d'', rfl⟩
    · exact absurd (Fin.succ_lt_succ_iff.mp hcd) (Fin.not_lt_zero _)
    rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨b'', rfl⟩
    · exact ⟨c'', d'', Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hcd), hac, hcb, hbd⟩
    · exact absurd ⟨0, b''.succ, c''.succ, d''.succ, Fin.succ_pos _,
        Fin.succ_lt_succ_iff.mp hbc, Fin.succ_lt_succ_iff.mp hcd, hac, hcb, hbd⟩ h2
  · exact absurd ⟨a', b', c', d', Fin.succ_lt_succ_iff.mp hab, Fin.succ_lt_succ_iff.mp hbc,
      Fin.succ_lt_succ_iff.mp hcd, hac, hcb, hbd⟩ h3

/-- **Invariant 2 (Pop Witness Lemma)**: if `popStep w i < w.length`, there exist `r < q < m ≤ i`
such that `m` is popped at `t = popStep w i`, `q` and `r` remain on the stack strictly past `t`,
and `w[t] < w[q] < w[m] < w[r]`. -/
theorem pop_witness {w : List ℕ} {i : Fin w.length} (h : popStep w i < w.length) :
    ∃ r q m : Fin w.length, r < q ∧ q < m ∧ m ≤ i ∧
      popStep w m = popStep w i ∧ popStep w i < popStep w q ∧ popStep w i < popStep w r ∧
      w[popStep w i] < w[q.val] ∧ w[q.val] < w[m.val] ∧ w[m.val] < w[r.val] := by
  set t : Fin w.length := ⟨popStep w i, h⟩
  obtain ⟨popped, rem, hst_eq, h1, h2⟩ :=
    popWhileIdx_spec w t (stateAt w t.val).1 (stateAt w t.val).2
  obtain ⟨popped', rem', hst_eq', h1', _, hpop_iff, hrem_iff, _⟩ := popWhileIdx_step_partition w t
  have hr_eq : rem = rem' := by
    have hi1 := congrArg (·.1) (stateAt_succ w h); rw [h1', h1] at hi1
    exact (List.cons.inj hi1).2.symm
  have hp_eq : popped = popped' := List.append_cancel_right (hr_eq ▸ (hst_eq.symm.trans hst_eq'))
  have hi_pop : i ∈ popped := hp_eq ▸ (hpop_iff i).mpr rfl
  have hne : popped ≠ [] := List.ne_nil_of_mem hi_pop
  let pre := popped.dropLast; let m := popped.getLast hne
  have hpop_cat : pre ++ [m] = popped := List.dropLast_append_getLast hne
  have hst_m : (stateAt w t.val).1 = pre ++ m :: rem := by
    rw [hst_eq, ← hpop_cat, List.append_assoc]; rfl
  obtain ⟨hc1, hnc2⟩ := popWhileIdx_stop_witness w t pre m rem (stateAt w t.val).1
    (stateAt w t.val).2 hst_m (Prod.ext h1 (by rw [h2, ← hpop_cat, List.append_assoc]))
  have inv := stateAt_invariants w t.val h.le
  have hm_le_i : m ≤ i := by
    rw [← hpop_cat] at hi_pop; rcases List.mem_append.mp hi_pop with hip | him
    · have hpw' := inv.2.2.1; rw [hst_m, List.pairwise_append] at hpw'
      exact (hpw'.2.2 i hip m List.mem_cons_self).le
    · rw [List.mem_singleton.mp him]
  have hav_mr : ¬ ListContains1324 ((m :: rem).map fun u ↦ w[u.val]) := fun hc ↦ inv.2.2.2.2 <|
    by rw [hst_m, List.map_append]; exact listContains1324_of_append_left (pre := pre.map _) hc
  obtain ⟨c, d, hcd, htc, hcm, hmd⟩ := listContains1324_cons_cons_elim hc1 hnc2 hav_mr
  have hc_lt : c.val < rem.length := by simpa using c.isLt
  have hd_lt : d.val < rem.length := by simpa using d.isLt
  let q := rem[c.val]; let r := rem[d.val]
  have hpw_mrem := inv.2.2.1.sublist (hst_m ▸ List.sublist_append_right pre (m :: rem))
  simp only [List.getElem_map] at htc hcm hmd
  exact ⟨r, q, m,
    List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpw_mrem).2 _ _ hc_lt hd_lt hcd,
    (List.pairwise_cons.mp hpw_mrem).1 q (List.getElem_mem hc_lt), hm_le_i,
    (hpop_iff m).mp (hp_eq ▸ hpop_cat ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)),
    ((hrem_iff q).mp (hr_eq ▸ List.getElem_mem hc_lt)).2,
    ((hrem_iff r).mp (hr_eq ▸ List.getElem_mem hd_lt)).2, htc, hcm, hmd⟩

/-- **Invariant 3 (Non-pop condition)**: if `r < q < m < k` and `r, q, m` all stay on the stack
strictly past step `k`, then `(r, q, m, k)` cannot form a `4231` pattern. -/
theorem non_pop_cond {w : List ℕ} {r q m k : Fin w.length}
    (hrq : r < q) (hqm : q < m) (hmk : m < k)
    (hk_m : k.val < popStep w m) (hk_q : k.val < popStep w q) (hk_r : k.val < popStep w r) :
    ¬ (w[k.val] < w[q.val] ∧ w[q.val] < w[m.val] ∧ w[m.val] < w[r.val]) := by
  intro ⟨hkq, hqm_v, hmr_v⟩
  have hst : ∀ {x : Fin w.length},
      x < k → k.val < popStep w x → x ∈ (stateAt w (k.val + 1)).1 := fun hxk hkx ↦
    (mem_st_iff_le_popStep (Nat.lt_succ_of_lt (Fin.lt_def.mp hxk)) k.isLt).mpr hkx
  have inv := stateAt_invariants w (k.val + 1) k.isLt
  set st := (stateAt w (k.val + 1)).1
  have hlen : st.length = (st.map fun i ↦ w[i.val]).length := (List.length_map _).symm
  let idx (x : Fin w.length) (hx : x ∈ st) : Fin (st.map fun i ↦ w[i.val]).length :=
    ⟨st.idxOf x, hlen ▸ List.idxOf_lt_length_iff.mpr hx⟩
  have hk_st := mem_st_self_succ w k; have hm_st := hst hmk hk_m
  have hq_st := hst (hqm.trans hmk) hk_q; have hr_st := hst ((hrq.trans hqm).trans hmk) hk_r
  refine inv.2.2.2.2 ⟨idx k hk_st, idx m hm_st, idx q hq_st, idx r hr_st,
    idxOf_lt_of_pairwise_gt inv.2.2.1 hmk hm_st hk_st,
    idxOf_lt_of_pairwise_gt inv.2.2.1 hqm hq_st hm_st,
    idxOf_lt_of_pairwise_gt inv.2.2.1 hrq hr_st hq_st, ?_, ?_, ?_⟩ <;>
    simpa only [idx, List.getElem_map, List.getElem_idxOf] using ‹_›

/-- **Invariant 4 (Universal Descent Lemma / Fact 1)**: whenever an element `t` is popped before
the end (`popStep w t < w.length`), the element that pops `t` is strictly smaller in value:
`w[popStep w t] < w[t.val]`. -/
theorem popStep_val_lt {w : List ℕ} {t : Fin w.length} (h : popStep w t < w.length) :
    w[popStep w t] < w[t.val] := by
  obtain ⟨r, q, m, hrq, hqm, hmt, hpop_m, hq_pop, hr_pop, htq, hqm_v, hmr_v⟩ := pop_witness h
  rcases eq_or_lt_of_le hmt with rfl | hmt_lt
  · exact htq.trans hqm_v
  · have ht_lt := lt_popStep w t
    have hnot := non_pop_cond hrq hqm hmt_lt (hpop_m.symm ▸ ht_lt) (ht_lt.trans hq_pop)
      (ht_lt.trans hr_pop)
    exact htq.trans_le (not_lt.mp fun hlt ↦ hnot ⟨hlt, hqm_v, hmr_v⟩)

/-- **Descent Corollary**: if `t < u` and `w[t.val] < w[u.val]`, then following Fact 1 drops from
`t` produces `tStar` with `t ≤ tStar < u < popStep w tStar` and `w[tStar.val] ≤ w[t.val]`. -/
theorem exists_straddle_of_lt {w : List ℕ} {t u : Fin w.length} (htu : t < u)
    (hval : w[t.val] < w[u.val]) :
    ∃ tStar : Fin w.length, t ≤ tStar ∧ tStar < u ∧ u.val < popStep w tStar ∧
      w[tStar.val] ≤ w[t.val] := by
  have hrec : ∀ n : ℕ, ∀ s : Fin w.length, u.val - s.val = n → s < u →
      w[s.val] ≤ w[t.val] → t ≤ s → ∃ tStar, t ≤ tStar ∧ tStar < u ∧ u.val < popStep w tStar ∧
        w[tStar.val] ≤ w[t.val] := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    rintro s rfl hsu hws hts
    by_cases hpop : u.val < popStep w s; · exact ⟨s, hts, hsu, hpop, hws⟩
    have hlt_u : popStep w s < u.val := lt_of_le_of_ne (not_lt.mp hpop) fun heq ↦ by
      have hlt := popStep_val_lt (heq ▸ u.isLt); simp only [heq] at hlt
      exact absurd (hlt.trans_le hws) (not_lt_of_gt hval)
    let s' : Fin w.length := ⟨popStep w s, hlt_u.trans u.isLt⟩
    have hss' : s < s' := lt_popStep w s
    have hdec : u.val - s'.val < u.val - s.val := by
      have : s.val < s'.val := hss'; have : s'.val < u.val := hlt_u; omega
    exact ih (u.val - s'.val) hdec s' rfl hlt_u ((popStep_val_lt (hlt_u.trans u.isLt)).le.trans hws)
      (hts.trans hss'.le)
  exact hrec (u.val - t.val) t rfl htu le_rfl le_rfl

/-! ### 3. Four-Pattern Basis and Unconditional Proof of Conjecture `\label{conj:stack}` -/

/-- The classical permutation `132`. -/
@[expose] def perm132 : FinPerm := ofOneLine [1, 3, 2] (by decide) (by decide)

/-- First mesh pattern `(132, {(0, 1), (0, 2), (2, 0)})` (`bisc_subm.tex`, line 642). -/
@[expose] def restrictedStackMesh1 : MeshPattern := mkMesh perm132 [(0, 1), (0, 2), (2, 0)]

/-- Second mesh pattern `(132, {(0, 3), (1, 2)})` (`bisc_subm.tex`, line 643). -/
@[expose] def restrictedStackMesh2 : MeshPattern := mkMesh perm132 [(0, 3), (1, 2)]

/-- Classical permutation `42315` (`bisc_subm.tex`, line 644). -/
@[expose] def restrictedStackPerm42315 : FinPerm :=
  ofOneLine [4, 2, 3, 1, 5] (by decide) (by decide)

/-- Classical permutation `52314` (`bisc_subm.tex`, line 645). -/
@[expose] def restrictedStackPerm52314 : FinPerm :=
  ofOneLine [5, 2, 3, 1, 4] (by decide) (by decide)

/-- The conjectured four-pattern mesh basis for `1324`-restricted two-stack sortability
(`bisc_subm.tex`, lines 638–647). -/
@[expose] def restrictedStackBasis : Finset MeshPattern :=
  {restrictedStackMesh1, restrictedStackMesh2,
   classicalMesh restrictedStackPerm42315, classicalMesh restrictedStackPerm52314}

private def permWord (π : FinPerm) : List ℕ := (List.finRange π.len).map fun i ↦ (π.perm i).val

@[simp] private lemma length_permWord (π : FinPerm) : (permWord π).length = π.len := by
  simp [permWord]

@[simp] private lemma getElem_permWord (π : FinPerm) {i : ℕ} (hi : i < (permWord π).length) :
    (permWord π)[i] = (π.perm ⟨i, by simpa using hi⟩).val := by simp [permWord]

private def embTripleRs {n : ℕ} (i₀ i₁ i₂ : Fin n) (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private def embQuintRs {n : ℕ} (i₀ i₁ i₂ i₃ i₄ : Fin n) (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) (h34 : i₃ < i₄) : Fin 5 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃ | ⟨4, _⟩ => i₄)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private abbrev castWord {π : FinPerm} (i : Fin (permWord π).length) : Fin π.len :=
  i.cast (length_permWord π)

private lemma castWord_perm_lt {π : FinPerm} {i j : Fin (permWord π).length} :
    π.perm (castWord i) < π.perm (castWord j) ↔ (permWord π)[i.val] < (permWord π)[j.val] := by
  simp only [Fin.lt_def, getElem_permWord]; rfl

private lemma subpermAt_eq_perm132_iff {π : FinPerm} (e : Fin 3 ↪o Fin π.len) :
    π.subpermAt e = perm132 ↔
      π.perm (e 0) < π.perm (e 2) ∧ π.perm (e 2) < π.perm (e 1) := by
  have hs0 : perm132.perm.symm (0 : Fin 3) = (0 : Fin 3) := (Equiv.symm_apply_eq _).mpr rfl
  have hs1 : perm132.perm.symm (1 : Fin 3) = (2 : Fin 3) := (Equiv.symm_apply_eq _).mpr rfl
  have hs2 : perm132.perm.symm (2 : Fin 3) = (1 : Fin 3) := (Equiv.symm_apply_eq _).mpr rfl
  refine ⟨fun hsub ↦ ?_, fun ⟨h02, h21⟩ ↦ ?_⟩
  · have hiso := isOrderIsomorphic_of_subpermAt_eq (π := π) (p := perm132) e hsub
    exact ⟨(hiso (0 : Fin 3) (2 : Fin 3)).mpr (by decide),
      (hiso (2 : Fin 3) (1 : Fin 3)).mpr (by decide)⟩
  · have hsm : StrictMono (fun r : Fin 3 ↦ π.perm (e (perm132.perm.symm r))) := by
      rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> simp [hs0, hs1, hs2, h02, h21]
    refine (flattenTuple_eq_of_isOrderIsomorphic (π := perm132)
      (π.perm.injective.comp e.injective) rfl fun u v ↦ ?_).symm
    change perm132.perm u < perm132.perm v ↔ π.perm (e u) < π.perm (e v)
    have h := (hsm.lt_iff_lt (a := perm132.perm (u.cast rfl))
      (b := perm132.perm (v.cast rfl))).symm
    simp only [Equiv.symm_apply_apply] at h; exact h

private lemma subpermAt_eq_of_len5_iff (π p : FinPerm) (hp : p.len = 5) (a b c d f : Fin 5)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (hs3 : p.perm.symm (Fin.cast hp.symm 3) = Fin.cast hp.symm d)
    (hs4 : p.perm.symm (Fin.cast hp.symm 4) = Fin.cast hp.symm f)
    (e : Fin p.len ↪o Fin π.len) :
    π.subpermAt e = p ↔
      π.perm (e (Fin.cast hp.symm a)) < π.perm (e (Fin.cast hp.symm b)) ∧
        π.perm (e (Fin.cast hp.symm b)) < π.perm (e (Fin.cast hp.symm c)) ∧
        π.perm (e (Fin.cast hp.symm c)) < π.perm (e (Fin.cast hp.symm d)) ∧
        π.perm (e (Fin.cast hp.symm d)) < π.perm (e (Fin.cast hp.symm f)) := by
  cases p with | mk l q =>
    dsimp only at hp hs0 hs1 hs2 hs3 hs4; subst hp
    simp only [Fin.cast_refl, id_eq] at hs0 hs1 hs2 hs3 hs4 ⊢
    have h01 : q a < q b := by rw [← hs0, ← hs1, q.apply_symm_apply, q.apply_symm_apply]; decide
    have h12 : q b < q c := by rw [← hs1, ← hs2, q.apply_symm_apply, q.apply_symm_apply]; decide
    have h23 : q c < q d := by rw [← hs2, ← hs3, q.apply_symm_apply, q.apply_symm_apply]; decide
    have h34 : q d < q f := by rw [← hs3, ← hs4, q.apply_symm_apply, q.apply_symm_apply]; decide
    refine ⟨fun hsub ↦ ?_, fun ⟨v0, v1, v2, v3⟩ ↦ ?_⟩
    · have hiso := isOrderIsomorphic_of_subpermAt_eq (π := π) (p := ⟨5, q⟩) e hsub
      exact ⟨(hiso a b).mpr h01, (hiso b c).mpr h12, (hiso c d).mpr h23, (hiso d f).mpr h34⟩
    · have hsm : StrictMono (fun r : Fin 5 ↦ π.perm (e (q.symm r))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro r
        fin_cases r <;> simp [hs0, hs1, hs2, hs3, hs4, v0, v1, v2, v3]
      refine (flattenTuple_eq_of_isOrderIsomorphic (π := ⟨5, q⟩)
        (π.perm.injective.comp e.injective) rfl fun u v ↦ ?_).symm
      change q u < q v ↔ π.perm (e u) < π.perm (e v)
      have h := (hsm.lt_iff_lt (a := q u) (b := q v)).symm
      simp only [Equiv.symm_apply_apply] at h; exact h

private lemma card_fin3_order {P : Fin 3 → Prop} [DecidablePred P] (a b c : Fin 3)
    (h1 : P b → P a) (h2 : P c → P b) (hne01 : a ≠ b) (hne02 : a ≠ c) (hne12 : b ≠ c) :
    ((Finset.univ.filter P).card = 0 ↔ ¬ P a) ∧
      ((Finset.univ.filter P).card = 1 ↔ P a ∧ ¬ P b) ∧
      ((Finset.univ.filter P).card = 2 ↔ P b ∧ ¬ P c) ∧
      ((Finset.univ.filter P).card = 3 ↔ P c) := by
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.filter_insert,
      Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> simp
  rw [hcard]; fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals (by_cases p0 : P 0 <;> by_cases p1 : P 1 <;> by_cases p2 : P 2 <;> simp_all)

private lemma gb132 {π : FinPerm} (e : Fin 3 ↪o Fin π.len)
    (h02 : π.perm (e 0) < π.perm (e 2)) (h21 : π.perm (e 2) < π.perm (e 1))
    {u : Fin π.len} (hu : ∀ r : Fin 3, e r ≠ u) :
    ((gridBox π e u).1.val = 0 ↔ u < e 0) ∧
      ((gridBox π e u).1.val = 1 ↔ e 0 < u ∧ u < e 1) ∧
      ((gridBox π e u).1.val = 2 ↔ e 1 < u ∧ u < e 2) ∧
      ((gridBox π e u).2.val = 0 ↔ π.perm u < π.perm (e 0)) ∧
      ((gridBox π e u).2.val = 1 ↔ π.perm (e 0) < π.perm u ∧ π.perm u < π.perm (e 2)) ∧
      ((gridBox π e u).2.val = 2 ↔ π.perm (e 2) < π.perm u ∧ π.perm u < π.perm (e 1)) ∧
      ((gridBox π e u).2.val = 3 ↔ π.perm (e 1) < π.perm u) := by
  have hf := card_fin3_order (P := fun r : Fin 3 ↦ e r < u) 0 1 2
    (fun h ↦ (e.strictMono (by decide : (0 : Fin 3) < 1)).trans h)
    (fun h ↦ (e.strictMono (by decide : (1 : Fin 3) < 2)).trans h)
    (by decide) (by decide) (by decide)
  have hs := card_fin3_order (P := fun r : Fin 3 ↦ π.perm (e r) < π.perm u) 0 2 1
    (fun h ↦ h02.trans h) (fun h ↦ h21.trans h) (by decide) (by decide) (by decide)
  have flip : ∀ r : Fin 3, (¬ e r < u ↔ u < e r) ∧
      (¬ π.perm (e r) < π.perm u ↔ π.perm u < π.perm (e r)) := fun r ↦
    ⟨⟨fun hn ↦ (lt_or_gt_of_ne (hu r).symm).resolve_right hn, lt_asymm⟩,
     ⟨fun hn ↦ (lt_or_gt_of_ne fun h ↦ hu r (π.perm.injective h.symm)).resolve_right hn, lt_asymm⟩⟩
  simp only [gridBox_fst_val, gridBox_snd_val]
  exact ⟨hf.1.trans (flip 0).1, hf.2.1.trans (and_congr_right fun _ ↦ (flip 1).1),
    hf.2.2.1.trans (and_congr_right fun _ ↦ (flip 2).1), hs.1.trans (flip 0).2,
    hs.2.1.trans (and_congr_right fun _ ↦ (flip 2).2),
    hs.2.2.1.trans (and_congr_right fun _ ↦ (flip 1).2), hs.2.2.2⟩

private def WordContainsP1 (w : List ℕ) : Prop :=
  ∃ x z y : Fin w.length, x < z ∧ z < y ∧ w[x.val] < w[y.val] ∧ w[y.val] < w[z.val] ∧
    (∀ u : Fin w.length, u < x → ¬ (w[x.val] < w[u.val] ∧ w[u.val] < w[y.val])) ∧
    (∀ u : Fin w.length, u < x → ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val])) ∧
    (∀ u : Fin w.length, z < u → u < y → ¬ (w[u.val] < w[x.val]))

private def WordContainsP2 (w : List ℕ) : Prop :=
  ∃ x z y : Fin w.length, x < z ∧ z < y ∧ w[x.val] < w[y.val] ∧ w[y.val] < w[z.val] ∧
    (∀ u : Fin w.length, u < x → ¬ (w[z.val] < w[u.val])) ∧
    (∀ u : Fin w.length, x < u → u < z → ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val]))

private def WordContains4231_5 (w : List ℕ) : Prop :=
  ∃ r q m t u : Fin w.length, r < q ∧ q < m ∧ m < t ∧ t < u ∧
    w[t.val] < w[q.val] ∧ w[q.val] < w[m.val] ∧ w[m.val] < w[r.val] ∧ w[m.val] < w[u.val]

private def WordAvoids231Out (w : List ℕ) : Prop :=
  ∀ a b c : Fin w.length, outPos w a < outPos w b → outPos w b < outPos w c →
    ¬ (w[c.val] < w[a.val] ∧ w[a.val] < w[b.val])

private lemma ne_bet {π : FinPerm} {e : Fin 3 ↪o Fin π.len} {u : Fin (permWord π).length}
    (h : castWord u < e 0 ∨ (e 0 < castWord u ∧ castWord u < e 1) ∨
      (e 1 < castWord u ∧ castWord u < e 2)) : ∀ r : Fin 3, e r ≠ castWord u := fun r hEq ↦ by
  rw [← hEq] at h
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  simp only [e.strictMono.lt_iff_lt] at h
  rcases h with h0 | ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> omega

private lemma no_box {π : FinPerm} {e : Fin 3 ↪o Fin π.len} {boxes : List (ℕ × ℕ)}
    (hbox : ∀ i : Fin π.len, (∀ r : Fin 3, e r ≠ i) →
      gridBox π e i ∉ (mkMesh perm132 boxes).shading)
    {u : Fin (permWord π).length} (hu : ∀ r : Fin 3, e r ≠ castWord u) {a b : ℕ}
    (ha : (gridBox π e (castWord u)).1.val = a) (hb : (gridBox π e (castWord u)).2.val = b)
    (hab : (a, b) ∈ boxes) : False :=
  hbox (castWord u) hu ((mem_shading_mkMesh (p := perm132)).mpr (ha ▸ hb ▸ hab))

private lemma containsMesh_p1_iff_word (π : FinPerm) :
    ContainsMesh π restrictedStackMesh1 ↔ WordContainsP1 (permWord π) := by
  rw [containsMesh_def]
  change (∃ e : Fin 3 ↪o Fin π.len,
    IsMeshOccurrence π (mkMesh perm132 [(0, 1), (0, 2), (2, 0)]) e) ↔ _
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hsub, hbox⟩; simp only [patt_mkMesh] at hbox
    have hord := (subpermAt_eq_perm132_iff e).mp (hsub.trans (patt_mkMesh _ _))
    refine ⟨(e 0).cast (length_permWord π).symm, (e 1).cast (length_permWord π).symm,
      (e 2).cast (length_permWord π).symm, e.strictMono (by decide : (0 : Fin 3) < 1),
      e.strictMono (by decide : (1 : Fin 3) < 2), castWord_perm_lt.mp hord.1,
      castWord_perm_lt.mp hord.2, fun u hux ⟨h1, h2⟩ ↦ ?_,
      fun u hux ⟨h1, h2⟩ ↦ ?_, fun u hzu huy h1 ↦ ?_⟩
    · have hu := ne_bet (Or.inl hux); have hg := gb132 e hord.1 hord.2 hu
      exact no_box hbox hu (hg.1.mpr hux)
        (hg.2.2.2.2.1.mpr ⟨castWord_perm_lt.mpr h1, castWord_perm_lt.mpr h2⟩) (by simp)
    · have hu := ne_bet (Or.inl hux); have hg := gb132 e hord.1 hord.2 hu
      exact no_box hbox hu (hg.1.mpr hux)
        (hg.2.2.2.2.2.1.mpr ⟨castWord_perm_lt.mpr h1, castWord_perm_lt.mpr h2⟩) (by simp)
    · have hu := ne_bet (Or.inr (Or.inr ⟨hzu, huy⟩)); have hg := gb132 e hord.1 hord.2 hu
      exact no_box hbox hu (hg.2.2.1.mpr ⟨hzu, huy⟩)
        (hg.2.2.2.1.mpr (castWord_perm_lt.mpr h1)) (by simp)
  · rintro ⟨x, z, y, hxz, hzy, hxy, hyz, b01, b02, b20⟩
    let e := embTripleRs (castWord x) (castWord z) (castWord y) hxz hzy
    have h02 := castWord_perm_lt.mpr hxy; have h21 := castWord_perm_lt.mpr hyz
    refine ⟨e, (subpermAt_eq_perm132_iff e).mpr ⟨h02, h21⟩, fun u hu hmem ↦ ?_⟩
    have hm := (mem_shading_mkMesh (p := perm132)).mp hmem; have hg := gb132 e h02 h21 hu
    let u' : Fin (permWord π).length := u.cast (length_permWord π).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact b01 u' (hg.1.mp h1) ⟨castWord_perm_lt.mp (hg.2.2.2.2.1.mp h2).1,
        castWord_perm_lt.mp (hg.2.2.2.2.1.mp h2).2⟩
    · exact b02 u' (hg.1.mp h1) ⟨castWord_perm_lt.mp (hg.2.2.2.2.2.1.mp h2).1,
        castWord_perm_lt.mp (hg.2.2.2.2.2.1.mp h2).2⟩
    · exact b20 u' (hg.2.2.1.mp h1).1 (hg.2.2.1.mp h1).2 (castWord_perm_lt.mp (hg.2.2.2.1.mp h2))

private lemma containsMesh_p2_iff_word (π : FinPerm) :
    ContainsMesh π restrictedStackMesh2 ↔ WordContainsP2 (permWord π) := by
  rw [containsMesh_def]
  change (∃ e : Fin 3 ↪o Fin π.len, IsMeshOccurrence π (mkMesh perm132 [(0, 3), (1, 2)]) e) ↔ _
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hsub, hbox⟩; simp only [patt_mkMesh] at hbox
    have hord := (subpermAt_eq_perm132_iff e).mp (hsub.trans (patt_mkMesh _ _))
    refine ⟨(e 0).cast (length_permWord π).symm, (e 1).cast (length_permWord π).symm,
      (e 2).cast (length_permWord π).symm, e.strictMono (by decide : (0 : Fin 3) < 1),
      e.strictMono (by decide : (1 : Fin 3) < 2), castWord_perm_lt.mp hord.1,
      castWord_perm_lt.mp hord.2, fun u hux hzu ↦ ?_, fun u hxu huz ⟨h1, h2⟩ ↦ ?_⟩
    · have hu := ne_bet (Or.inl hux); have hg := gb132 e hord.1 hord.2 hu
      exact no_box hbox hu (hg.1.mpr hux)
        (hg.2.2.2.2.2.2.mpr (castWord_perm_lt.mpr hzu)) (by simp)
    · have hu := ne_bet (Or.inr (Or.inl ⟨hxu, huz⟩)); have hg := gb132 e hord.1 hord.2 hu
      exact no_box hbox hu (hg.2.1.mpr ⟨hxu, huz⟩)
        (hg.2.2.2.2.2.1.mpr ⟨castWord_perm_lt.mpr h1, castWord_perm_lt.mpr h2⟩) (by simp)
  · rintro ⟨x, z, y, hxz, hzy, hxy, hyz, b03, b12⟩
    let e := embTripleRs (castWord x) (castWord z) (castWord y) hxz hzy
    have h02 := castWord_perm_lt.mpr hxy; have h21 := castWord_perm_lt.mpr hyz
    refine ⟨e, (subpermAt_eq_perm132_iff e).mpr ⟨h02, h21⟩, fun u hu hmem ↦ ?_⟩
    have hm := (mem_shading_mkMesh (p := perm132)).mp hmem; have hg := gb132 e h02 h21 hu
    let u' : Fin (permWord π).length := u.cast (length_permWord π).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact b03 u' (hg.1.mp h1) (castWord_perm_lt.mp (hg.2.2.2.2.2.2.mp h2))
    · exact b12 u' (hg.2.1.mp h1).1 (hg.2.1.mp h1).2
        ⟨castWord_perm_lt.mp (hg.2.2.2.2.2.1.mp h2).1,
         castWord_perm_lt.mp (hg.2.2.2.2.2.1.mp h2).2⟩

private lemma contains42315_or_52314_iff_word (π : FinPerm) :
    (ContainsClassical π restrictedStackPerm42315 ∨
      ContainsClassical π restrictedStackPerm52314) ↔ WordContains4231_5 (permWord π) := by
  have hnd : (permWord π).Nodup := nodup_permWord π
  constructor
  · rintro (⟨e, he⟩ | ⟨e, he⟩) <;>
      [have he' := (subpermAt_eq_of_len5_iff π restrictedStackPerm42315 rfl 3 1 2 0 4
          (by decide) (by decide) (by decide) (by decide) (by decide) e).mp he;
       have he' := (subpermAt_eq_of_len5_iff π restrictedStackPerm52314 rfl 3 1 2 4 0
          (by decide) (by decide) (by decide) (by decide) (by decide) e).mp he] <;>
      (let f (r : Fin 5) : Fin (permWord π).length := (e (r.cast rfl)).cast (length_permWord π).symm
       exact ⟨f 0, f 1, f 2, f 3, f 4, e.strictMono (by decide : (0 : Fin 5) < 1),
         e.strictMono (by decide : (1 : Fin 5) < 2), e.strictMono (by decide : (2 : Fin 5) < 3),
         e.strictMono (by decide : (3 : Fin 5) < 4), castWord_perm_lt.mp he'.1,
         castWord_perm_lt.mp he'.2.1,
         by first | exact castWord_perm_lt.mp he'.2.2.1 |
             exact castWord_perm_lt.mp (he'.2.2.1.trans he'.2.2.2),
         by first | exact castWord_perm_lt.mp he'.2.2.1 |
             exact castWord_perm_lt.mp (he'.2.2.1.trans he'.2.2.2)⟩)
  · rintro ⟨r, q, m, t, u, hrq, hqm, hmt, htu, htq, hqm_v, hmr, hmu⟩
    let e := embQuintRs (castWord r) (castWord q) (castWord m) (castWord t) (castWord u)
      hrq hqm hmt htu
    have hne : (permWord π)[r.val] ≠ (permWord π)[u.val] := fun hEq ↦ by
      have hru := (List.Nodup.getElem_inj_iff hnd).mp hEq
      have : r.val < u.val := ((hrq.trans hqm).trans hmt).trans htu; omega
    rcases lt_or_gt_of_ne hne with hru | hur
    · exact Or.inl ⟨e, (subpermAt_eq_of_len5_iff π restrictedStackPerm42315 rfl 3 1 2 0 4
        (by decide) (by decide) (by decide) (by decide) (by decide) e).mpr
        ⟨castWord_perm_lt.mpr htq, castWord_perm_lt.mpr hqm_v,
         castWord_perm_lt.mpr hmr, castWord_perm_lt.mpr hru⟩⟩
    · exact Or.inr ⟨e, (subpermAt_eq_of_len5_iff π restrictedStackPerm52314 rfl 3 1 2 4 0
        (by decide) (by decide) (by decide) (by decide) (by decide) e).mpr
        ⟨castWord_perm_lt.mpr htq, castWord_perm_lt.mpr hqm_v,
         castWord_perm_lt.mpr hmu, castWord_perm_lt.mpr hur⟩⟩

private lemma wordAvoids231Out_iff (π : FinPerm) :
    WordAvoids231Out (permWord π) ↔ IsRestrictedStackSortable1324 π := by
  rw [isRestrictedStackSortable1324_iff_avoids231]; dsimp only
  change _ ↔ ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (hc : c < (restrictedStackPass1324 (permWord π)).length),
    ¬ ((restrictedStackPass1324 (permWord π))[c] < (restrictedStackPass1324 (permWord π))[a] ∧
      (restrictedStackPass1324 (permWord π))[a] < (restrictedStackPass1324 (permWord π))[b])
  set w := permWord π; have hmap := outIdx_map_eq w
  have hlen : (outIdx w).length = (restrictedStackPass1324 w).length := by
    rw [← hmap, List.length_map]
  refine ⟨fun hav a b c hab hbc hc ⟨hca, hab_v⟩ ↦ ?_, fun hav a b c hab hbc ⟨hca, hab_v⟩ ↦ ?_⟩
  · have hc' : c < (outIdx w).length := hlen ▸ hc
    have hb' := hbc.trans hc'; have ha' := hab.trans hb'
    have hnd : (outIdx w).Nodup := (perm_outIdx w).nodup_iff.mpr (List.nodup_finRange w.length)
    have hg : ∀ (k : ℕ) (hk : k < (outIdx w).length), outPos w (outIdx w)[k] = k ∧
        (restrictedStackPass1324 w)[k]'(hlen ▸ hk) = w[(outIdx w)[k].val] := fun k hk ↦
      ⟨hnd.idxOf_getElem k hk, by simp only [← hmap, List.getElem_map]⟩
    exact hav (outIdx w)[a] (outIdx w)[b] (outIdx w)[c] ((hg a ha').1 ▸ (hg b hb').1 ▸ hab)
      ((hg b hb').1 ▸ (hg c hc').1 ▸ hbc)
      ⟨(hg c hc').2 ▸ (hg a ha').2 ▸ hca, (hg a ha').2 ▸ (hg b hb').2 ▸ hab_v⟩
  · have hget : ∀ x : Fin w.length, ∃ hx : outPos w x < (restrictedStackPass1324 w).length,
        (restrictedStackPass1324 w)[outPos w x]'hx = w[x.val] := fun x ↦ by
      have hx := List.idxOf_lt_length_iff.mpr (mem_outIdx w x)
      refine ⟨hlen ▸ hx, ?_⟩; simp only [← hmap, List.getElem_map]
      exact congrArg (fun i : Fin w.length ↦ w[i.val]) (List.getElem_idxOf hx)
    obtain ⟨_, hwa⟩ := hget a; obtain ⟨_, hwb⟩ := hget b; obtain ⟨hc', hwc⟩ := hget c
    exact hav (outPos w a) (outPos w b) (outPos w c) hab hbc hc'
      ⟨hwc ▸ hwa ▸ hca, hwa ▸ hwb ▸ hab_v⟩

private lemma fin_exists_min {n : ℕ} {P : Fin n → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ x', P x' → x ≤ x' := by
  classical
  rcases h with ⟨x₀, hx₀⟩; let S := Finset.univ.filter P
  have hs : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  exact ⟨S.min' hs, (Finset.mem_filter.mp (Finset.min'_mem S hs)).2,
    fun x' hx' ↦ Finset.min'_le S x' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)⟩

private lemma word_ne_of_ne {w : List ℕ} (hnd : w.Nodup) {i j : Fin w.length} (hne : i ≠ j) :
    w[i.val] ≠ w[j.val] :=
  fun h ↦ hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))

private lemma word_lt_of_not_lt {w : List ℕ} (hnd : w.Nodup) {i j : Fin w.length}
    (hne : i ≠ j) (hnot : ¬ w[i.val] < w[j.val]) : w[j.val] < w[i.val] :=
  lt_of_le_of_ne (not_lt.mp hnot) (word_ne_of_ne hnd hne).symm

private lemma pop_mono_of_avoids4231_5 {w : List ℕ} (hnd : w.Nodup) (hav : ¬ WordContains4231_5 w)
    {i j : Fin w.length} (hij : i < j) (hpop : popStep w i ≤ j.val) : w[j.val] < w[i.val] := by
  by_contra hle; have hij_v := word_lt_of_not_lt hnd hij.ne' hle
  have ht_lt : popStep w i < w.length := lt_of_le_of_lt hpop j.isLt
  obtain ⟨r, q, m, hrq, hqm, hmi, hpop_m, hq_pop, hr_pop, htq, hqm_v, hmr_v⟩ := pop_witness ht_lt
  set t : Fin w.length := ⟨popStep w i, ht_lt⟩
  have hqi : w[q.val] < w[i.val] := by
    rcases eq_or_lt_of_le hmi with rfl | hmi_lt; · exact hqm_v
    have hi_lt_t := lt_popStep w i; by_contra hnot_qi
    exact non_pop_cond hrq hqm hmi_lt (hpop_m.symm ▸ hi_lt_t) (hi_lt_t.trans hq_pop)
      (hi_lt_t.trans hr_pop) ⟨word_lt_of_not_lt hnd (hqm.trans hmi_lt).ne hnot_qi, hqm_v, hmr_v⟩
  have htj : t < j := (eq_or_lt_of_le hpop).elim (fun heq ↦
    absurd ((show j = t from Fin.ext heq.symm) ▸ hij_v) (lt_asymm (htq.trans hqi))) id
  rcases lt_or_gt_of_ne (word_ne_of_ne hnd ((hrq.trans hqm).trans (hmi.trans_lt hij)).ne) with
      hrj | hjr
  · exact hav ⟨r, q, m, t, j, hrq, hqm, hmi.trans_lt (lt_popStep w i), htj, htq, hqm_v, hmr_v,
      hmr_v.trans hrj⟩
  · exact hav ⟨r, q, i, t, j, hrq, hqm.trans_le hmi, lt_popStep w i, htj, htq, hqi,
      hij_v.trans hjr, hij_v⟩

private lemma avoids231Out_of_avoidsBasis {w : List ℕ} (hnd : w.Nodup) (h1 : ¬ WordContainsP1 w)
    (h2 : ¬ WordContainsP2 w) (h34 : ¬ WordContains4231_5 w) : WordAvoids231Out w := by
  have hpm := fun {i j : Fin w.length} (hij : i < j) (hpop : popStep w i ≤ j.val) ↦
    pop_mono_of_avoids4231_5 hnd h34 hij hpop
  let IsOrderB (x z y : Fin w.length) : Prop :=
    x < z ∧ z < y ∧ w[x.val] < w[y.val] ∧ w[y.val] < w[z.val] ∧
      outPos w y < outPos w z ∧ outPos w z < outPos w x
  intro y₀ z₀ x₀ hoyz hozx ⟨hxy, hyz⟩
  have hB0 : ∃ x z y, IsOrderB x z y := by
    have hnot_yz : ¬ y₀ < z₀ := fun hyz_lt ↦
      lt_asymm hyz (hpm hyz_lt ((outPos_lt_iff_of_lt hyz_lt).mp hoyz))
    have hzy : z₀ < y₀ := lt_of_le_of_ne (not_lt.mp hnot_yz) fun hEq ↦ lt_irrefl _ (hEq ▸ hyz)
    rcases lt_or_gt_of_ne (fun hEq ↦ lt_irrefl _ (hEq ▸ hxy.trans hyz) : z₀ ≠ x₀) with hzx | hxz
    · rcases lt_or_gt_of_ne (fun hEq ↦ lt_irrefl _ (hEq ▸ hxy) : y₀ ≠ x₀) with hyx | hxy_pos
      · have hpop_z_x := (outPos_lt_iff_of_lt hzx).mp hozx
        have hy_pop_z := (lt_popStep_of_lt_of_outPos_lt hzy hoyz).1
        obtain ⟨r, q, m, hrq, hqm, hmz, hpop_m, hq_pop, hr_pop, _, hqm_v, hmr_v⟩ :=
          pop_witness (lt_of_le_of_lt hpop_z_x x₀.isLt)
        have hqy : w[q.val] < w[y₀.val] := by_contra fun hle ↦
          non_pop_cond hrq hqm (hmz.trans_lt hzy) (hpop_m.symm ▸ hy_pop_z)
            (hy_pop_z.trans hq_pop) (hy_pop_z.trans hr_pop)
            ⟨word_lt_of_not_lt hnd ((hqm.trans_le hmz).trans hzy).ne hle, hqm_v, hmr_v⟩
        exact ⟨q, z₀, y₀, hqm.trans_le hmz, hzy, hqy, hyz, hoyz,
          (outPos_lt_of_lt_of_lt_popStep (hqm.trans_le hmz)
            (Nat.lt_trans (Nat.lt_trans hzy hy_pop_z) hq_pop)).1⟩
      · exact absurd ((outPos_lt_iff_of_lt hzy).mpr
          (((outPos_lt_iff_of_lt hzx).mp hozx).trans_lt hxy_pos).le) (not_lt_of_gt hoyz)
    · exact ⟨x₀, z₀, y₀, hxz, hzy, hxy, hyz, hoyz, hozx⟩
  obtain ⟨y, hy_mem, hy_min⟩ := fin_exists_min (P := fun y ↦ ∃ x z, IsOrderB x z y)
    (by rcases hB0 with ⟨x, z, y, h⟩; exact ⟨y, x, z, h⟩)
  obtain ⟨z, hz_mem, hz_min⟩ := fin_exists_min (P := fun z ↦ ∃ x, IsOrderB x z y)
    (by rcases hy_mem with ⟨x, z, h⟩; exact ⟨z, x, h⟩)
  obtain ⟨x, ⟨hxz, hzy, hxy, hyz, hoyz, hozx⟩, hx_min⟩ :=
    fin_exists_min (P := fun x ↦ IsOrderB x z y) hz_mem
  have hy_pop_z := (lt_popStep_of_lt_of_outPos_lt hzy hoyz).1
  have hz_pop_x := (lt_popStep_of_lt_of_outPos_lt hxz hozx).1
  have hpop_zx := (lt_popStep_of_lt_of_outPos_lt hxz hozx).2
  have hb01 : ∀ u : Fin w.length, u < x →
      ¬ (w[x.val] < w[u.val] ∧ w[u.val] < w[y.val]) := fun u hux ⟨_, huy⟩ ↦ by
    have hu_pop : z.val < popStep w u := by_contra fun hle ↦
      lt_asymm (huy.trans hyz) (hpm (hux.trans hxz) (not_lt.mp hle))
    exact not_lt_of_ge (hx_min _ ⟨hux.trans hxz, hzy, huy, hyz, hoyz,
      hozx.trans (outPos_lt_of_lt_of_lt_popStep hux (Nat.lt_trans hxz hu_pop)).1⟩) hux
  have hb12 : ∀ u : Fin w.length, x < u → u < z →
      ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val]) := fun u hxu huz ⟨hyu, huz_v⟩ ↦ by
    have hu_pop : z.val < popStep w u := by_contra fun hle ↦
      lt_asymm huz_v (hpm huz (not_lt.mp hle))
    exact not_lt_of_ge (hz_min _ ⟨x, hxu, huz.trans hzy, hxy, hyu,
      hoyz.trans (outPos_lt_of_lt_of_lt_popStep huz hu_pop).1,
      (outPos_lt_of_lt_of_lt_popStep hxu (Nat.lt_trans huz hz_pop_x)).1⟩) huz
  by_cases hs03 : ∃ u : Fin w.length, u < x ∧ w[z.val] < w[u.val]
  · obtain ⟨wStar, ⟨hwStar_x, hzwStar⟩, hwStar_min⟩ := fin_exists_min hs03
    have hx_pop_wStar : x.val < popStep w wStar := by
      by_contra hle; have hle := not_lt.mp hle
      have hpop_lt : popStep w wStar < w.length := lt_of_le_of_lt hle x.isLt
      obtain ⟨r, q, m, hrq, hqm, hmw, hpop_m, _, _, htq, hqm_v, hmr_v⟩ := pop_witness hpop_lt
      have hr_x : r < x := (lt_of_lt_of_le (hrq.trans hqm) hmw).trans hwStar_x
      have hzr : w[z.val] < w[r.val] := by_contra fun hnot ↦
        h34 ⟨r, q, m, ⟨popStep w wStar, hpop_lt⟩, z, hrq, hqm,
          Fin.lt_def.mpr ((lt_popStep w m).trans_eq hpop_m), lt_of_le_of_lt hle hxz, htq, hqm_v,
          hmr_v, hmr_v.trans (word_lt_of_not_lt hnd (hr_x.trans hxz).ne' hnot)⟩
      exact not_lt_of_ge (hwStar_min r ⟨hr_x, hzr⟩) (lt_of_lt_of_le (hrq.trans hqm) hmw)
    have hy_pop_wStar : y.val < popStep w wStar :=
      hy_pop_z.trans_le (hpop_zx.trans (outPos_lt_of_lt_of_lt_popStep hwStar_x hx_pop_wStar).2)
    have hb20 : ∀ u : Fin w.length, z < u → u < y → ¬ (w[u.val] < w[x.val]) := fun u hzu huy hux ↦
      non_pop_cond hwStar_x hxz hzu (Nat.lt_trans huy hy_pop_z)
        (Nat.lt_trans huy (hy_pop_z.trans_le hpop_zx)) (Nat.lt_trans huy hy_pop_wStar)
        ⟨hux, hxy.trans hyz, hzwStar⟩
    have hb02 : ∀ u : Fin w.length, u < x →
        ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val]) := fun u hux ⟨hyu, huz_v⟩ ↦ by
      have hu_pop : z.val < popStep w u := by_contra fun hle ↦
        lt_asymm huz_v (hpm (hux.trans hxz) (not_lt.mp hle))
      have hy_pop_u : y.val < popStep w u :=
        hy_pop_z.trans_le (hpop_zx.trans (outPos_lt_of_lt_of_lt_popStep hux
          (Nat.lt_trans hxz hu_pop)).2)
      rcases lt_trichotomy u wStar with huw | rfl | hwu
      · have hwz := hwStar_x.trans hxz
        exact not_lt_of_ge (hy_min _ ⟨u, wStar, huw, hwz, huz_v, hzwStar,
          (outPos_lt_of_lt_of_lt_popStep hwz (Nat.lt_trans hzy hy_pop_wStar)).1,
          (outPos_lt_of_lt_of_lt_popStep huw (Nat.lt_trans hwz hu_pop)).1⟩) hzy
      · exact lt_asymm huz_v hzwStar
      · exact non_pop_cond hwu (hux.trans hxz) hzy hy_pop_z hy_pop_u hy_pop_wStar
          ⟨hyu, huz_v, hzwStar⟩
    exact h1 ⟨x, z, y, hxz, hzy, hxy, hyz, hb01, hb02, hb20⟩
  · exact h2 ⟨x, z, y, hxz, hzy, hxy, hyz, fun u hux hzu ↦ hs03 ⟨u, hux, hzu⟩, hb12⟩

private lemma avoids4231_5_of_wordAvoids231Out {w : List ℕ} (hnd : w.Nodup)
    (hav : WordAvoids231Out w) : ¬ WordContains4231_5 w := by
  intro hEx
  let IsQ (r q m t u : Fin w.length) : Prop :=
    r < q ∧ q < m ∧ m < t ∧ t < u ∧
      w[t.val] < w[q.val] ∧ w[q.val] < w[m.val] ∧ w[m.val] < w[r.val] ∧ w[m.val] < w[u.val]
  obtain ⟨t, ht_mem, ht_min⟩ := fin_exists_min (P := fun t ↦ ∃ r q m u, IsQ r q m t u)
    (by rcases hEx with ⟨r, q, m, t, u, h⟩; exact ⟨t, r, q, m, u, h⟩)
  obtain ⟨r, ⟨q, m, u, hrq, hqm, hmt, htu, htq, hqm_v, hmr_v, hmu_v⟩, hr_min⟩ :=
    fin_exists_min (P := fun r ↦ ∃ q m u, IsQ r q m t u) ht_mem
  have hpop_u : ∀ (v : Fin w.length), v < t → ∀ (hlt : popStep w v < t.val),
      ∃ r' q' m' : Fin w.length, r' < q' ∧ q' < m' ∧ m' ≤ v ∧ popStep w m' = popStep w v ∧
        popStep w v < popStep w q' ∧ popStep w v < popStep w r' ∧
        w[popStep w v]'(hlt.trans t.isLt) < w[q'.val] ∧ w[q'.val] < w[m'.val] ∧
        w[m'.val] < w[r'.val] ∧ w[u.val] < w[m'.val] := fun v _ hlt ↦ by
    have hpop_lt : popStep w v < w.length := hlt.trans t.isLt
    set t' : Fin w.length := ⟨popStep w v, hpop_lt⟩
    obtain ⟨r', q', m', hrq', hqm', hmv', hpop_m', hq_pop', hr_pop', htq', hqm'_v, hmr'_v⟩ :=
      pop_witness hpop_lt
    have hm'_t' : m' < t' :=
      Fin.lt_def.mpr (by dsimp [t']; exact (lt_popStep w m').trans_eq hpop_m')
    by_contra hnot
    have hmu : w[m'.val] < w[u.val] := word_lt_of_not_lt hnd (hm'_t'.trans (hlt.trans htu)).ne'
      fun hu ↦ hnot ⟨r', q', m', hrq', hqm', hmv', hpop_m', hq_pop', hr_pop',
        htq', hqm'_v, hmr'_v, hu⟩
    exact not_lt_of_ge (ht_min t' ⟨r', q', m', u, hrq', hqm', hm'_t', hlt.trans htu,
      htq', hqm'_v, hmr'_v, hmu⟩) hlt
  have hge_of_lt : ∀ v : Fin w.length, v < t → w[v.val] < w[u.val] → t.val ≤ popStep w v := by
    intro v hvt hvu; by_contra hlt; have hlt := not_le.mp hlt
    obtain ⟨r', q', m', hrq', hqm', hmv', hpop_m', hq_pop', hr_pop', htq', hqm'_v, hmr'_v, hu_m'⟩ :=
      hpop_u v hvt hlt
    have hq'v : w[q'.val] < w[v.val] := by
      rcases eq_or_lt_of_le hmv' with rfl | hm'_v; · exact hqm'_v
      have hvt' := lt_popStep w v; by_contra hle
      exact non_pop_cond hrq' hqm' hm'_v (hpop_m' ▸ hvt') (hvt'.trans hq_pop')
        (hvt'.trans hr_pop') ⟨word_lt_of_not_lt hnd (hqm'.trans hm'_v).ne hle, hqm'_v, hmr'_v⟩
    exact not_lt_of_ge (ht_min ⟨popStep w v, hlt.trans t.isLt⟩ ⟨r', q', v, u, hrq',
      hqm'.trans_le hmv', lt_popStep w v, hlt.trans htu, htq', hq'v,
      (hvu.trans hu_m').trans hmr'_v, hvu⟩) hlt
  have ht_m := hge_of_lt m hmt hmu_v
  have ht_q := hge_of_lt q (hqm.trans hmt) (hqm_v.trans hmu_v)
  have ht_r : t.val ≤ popStep w r := by_contra fun hlt ↦ by
    obtain ⟨r', q', m', hrq', hqm', hmr', _, _, _, _, _, hmr'_v, hu_m'⟩ :=
      hpop_u r ((hrq.trans hqm).trans hmt) (not_le.mp hlt)
    have hr'_r : r' < r := lt_of_lt_of_le (hrq'.trans hqm') hmr'
    exact not_lt_of_ge (hr_min _ ⟨q, m, u, hr'_r.trans hrq, hqm, hmt, htu, htq, hqm_v,
      (hmu_v.trans hu_m').trans hmr'_v, hmu_v⟩) hr'_r
  have hpop_m_eq : popStep w m = t.val := by
    refine le_antisymm ?_ ht_m; by_contra hlt; have hlt := not_le.mp hlt
    have hq_pop := hlt.trans_le (outPos_lt_of_lt_of_lt_popStep hqm (Nat.lt_of_lt_of_le hmt ht_q)).2
    have hr_pop := hq_pop.trans_le
      (outPos_lt_of_lt_of_lt_popStep hrq (Nat.lt_of_lt_of_le (hqm.trans hmt) ht_r)).2
    exact non_pop_cond hrq hqm hmt hlt hq_pop hr_pop ⟨htq, hqm_v, hmr_v⟩
  obtain ⟨tStar, _, htsu, hu_pop, hwts⟩ :=
    exists_straddle_of_lt htu (htq.trans (hqm_v.trans hmu_v))
  exact hav m u tStar ((outPos_lt_iff_of_lt (hmt.trans htu)).mpr (hpop_m_eq ▸ htu.le))
    (outPos_lt_of_lt_of_lt_popStep htsu hu_pop).1 ⟨hwts.trans_lt (htq.trans hqm_v), hmu_v⟩

private lemma avoidsP2_of_wordAvoids231Out {w : List ℕ} (hnd : w.Nodup) (hav : WordAvoids231Out w)
    (hpm : ∀ {i j : Fin w.length}, i < j → popStep w i ≤ j.val → w[j.val] < w[i.val]) :
    ¬ WordContainsP2 w := by
  intro hEx
  let IsP2 (x z y : Fin w.length) : Prop :=
    x < z ∧ z < y ∧ w[x.val] < w[y.val] ∧ w[y.val] < w[z.val] ∧
      (∀ u : Fin w.length, u < x → ¬ (w[z.val] < w[u.val])) ∧
      (∀ u : Fin w.length, x < u → u < z → ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val]))
  obtain ⟨y, ⟨x, z, hxz, hzy, hxy, hyz, b03, b12⟩, hy_min⟩ := fin_exists_min
    (P := fun y ↦ ∃ x z, IsP2 x z y) (by rcases hEx with ⟨x, z, y, h⟩; exact ⟨y, x, z, h⟩)
  have hy_pop_x : y.val < popStep w x := by
    by_contra hle; exact lt_asymm hxy (hpm (hxz.trans hzy) (not_lt.mp hle))
  have hpop_z_le : popStep w z ≤ y.val := by
    by_contra hlt
    exact hav y z x (outPos_lt_of_lt_of_lt_popStep hzy (not_le.mp hlt)).1
      (outPos_lt_of_lt_of_lt_popStep hxz (Nat.lt_trans hzy hy_pop_x)).1 ⟨hxy, hyz⟩
  have hlt_y : popStep w z < w.length := lt_of_le_of_lt hpop_z_le y.isLt
  obtain ⟨r, q, m, hrq, hqm, hmz, hpop_m, hq_pop, hr_pop, htq, hqm_v, hmr_v⟩ := pop_witness hlt_y
  have hxm : x < m := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hmx
    · exact absurd (hpop_m ▸ hpop_z_le) (not_le_of_gt hy_pop_x)
    · exact absurd (((hy_pop_x.trans_le (outPos_lt_of_lt_of_lt_popStep hmx
        (hpop_m ▸ Nat.lt_trans hxz (lt_popStep w z))).2).trans_eq hpop_m).trans_le hpop_z_le)
        (lt_irrefl _)
  have hxr_of : w[y.val] < w[m.val] → x < r := fun hym ↦ by
    have hzm_le : w[z.val] ≤ w[m.val] := by
      rcases eq_or_lt_of_le hmz with rfl | hmz_lt; · exact le_rfl
      by_contra hnot; exact b12 m hxm hmz_lt ⟨hym, not_le.mp hnot⟩
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hrx
    · exact lt_asymm (hxy.trans hyz) (hzm_le.trans_lt hmr_v)
    · exact b03 r hrx (hzm_le.trans_lt hmr_v)
  have hdone : w[y.val] < w[m.val] → w[y.val] < w[q.val] → False := fun hym hyq ↦ by
    have hzq : w[z.val] < w[q.val] := by
      by_contra hle; exact b12 q ((hxr_of hym).trans hrq) (hqm.trans_le hmz)
        ⟨hyq, word_lt_of_not_lt hnd (hqm.trans_le hmz).ne' hle⟩
    rcases eq_or_lt_of_le hmz with rfl | hmz_lt; · exact lt_asymm hzq hqm_v
    exact non_pop_cond hrq hqm hmz_lt (hpop_m.symm ▸ lt_popStep w z)
      ((lt_popStep w z).trans hq_pop) ((lt_popStep w z).trans hr_pop) ⟨hzq, hqm_v, hmr_v⟩
  rcases eq_or_lt_of_le hpop_z_le with hpop_z_eq | hlt
  · have hyq : w[y.val] < w[q.val] := by simpa [hpop_z_eq] using htq
    exact hdone (hyq.trans hqm_v) hyq
  · set t : Fin w.length := ⟨popStep w z, hlt_y⟩
    have hty_fin : t < y := hlt
    rcases lt_or_gt_of_ne (word_ne_of_ne hnd hty_fin.ne) with hty | hyt
    · obtain ⟨tStar, _, htsy, hy_pop_ts, hwts⟩ := exists_straddle_of_lt hty_fin hty
      have hym : w[y.val] < w[m.val] := by
        by_contra hle
        exact hav m y tStar ((outPos_lt_iff_of_lt (hmz.trans_lt hzy)).mpr (hpop_m.symm ▸ hlt.le))
          (outPos_lt_of_lt_of_lt_popStep htsy hy_pop_ts).1
          ⟨hwts.trans_lt (htq.trans hqm_v), word_lt_of_not_lt hnd (hmz.trans_lt hzy).ne' hle⟩
      have hpop_r_le : popStep w r ≤ y.val := by
        by_contra hle; have hry := (hrq.trans hqm).trans (hmz.trans_lt hzy)
        exact hav y r x (outPos_lt_of_lt_of_lt_popStep hry (not_le.mp hle)).1
          (outPos_lt_of_lt_of_lt_popStep (hxr_of hym) (Nat.lt_trans hry hy_pop_x)).1
          ⟨hxy, hym.trans hmr_v⟩
      have hqt := (Nat.lt_trans (lt_of_lt_of_le hqm hmz) (lt_popStep w z)).trans hr_pop
      have hyq : w[y.val] < w[q.val] := by
        by_contra hle
        exact hav q y tStar
          ((outPos_lt_iff_of_lt ((hqm.trans_le hmz).trans hzy)).mpr
            ((outPos_lt_of_lt_of_lt_popStep hrq hqt).2.trans hpop_r_le))
          (outPos_lt_of_lt_of_lt_popStep htsy hy_pop_ts).1
          ⟨hwts.trans_lt htq, word_lt_of_not_lt hnd ((hqm.trans_le hmz).trans hzy).ne' hle⟩
      exact hdone hym hyq
    · exact not_lt_of_ge (hy_min _ ⟨x, z, hxz, lt_popStep w z, hxy.trans hyt, popStep_val_lt hlt_y,
        b03, fun u hxu huz ⟨htu, huz_v⟩ ↦ b12 u hxu huz ⟨hyt.trans htu, huz_v⟩⟩) hty_fin

private lemma avoidsP1_of_wordAvoids231Out {w : List ℕ} (hnd : w.Nodup) (hav : WordAvoids231Out w)
    (hpm : ∀ {i j : Fin w.length}, i < j → popStep w i ≤ j.val → w[j.val] < w[i.val]) :
    ¬ WordContainsP1 w := by
  intro hEx
  let IsP1 (x z y : Fin w.length) : Prop :=
    x < z ∧ z < y ∧ w[x.val] < w[y.val] ∧ w[y.val] < w[z.val] ∧
      (∀ u : Fin w.length, u < x → ¬ (w[x.val] < w[u.val] ∧ w[u.val] < w[y.val])) ∧
      (∀ u : Fin w.length, u < x → ¬ (w[y.val] < w[u.val] ∧ w[u.val] < w[z.val])) ∧
      (∀ u : Fin w.length, z < u → u < y → ¬ (w[u.val] < w[x.val]))
  obtain ⟨y, ⟨x, z, hxz, hzy, hxy, hyz, b01, b02, b20⟩, hy_min⟩ := fin_exists_min
    (P := fun y ↦ ∃ x z, IsP1 x z y) (by rcases hEx with ⟨x, z, y, h⟩; exact ⟨y, x, z, h⟩)
  have hy_pop_x : y.val < popStep w x :=
    by_contra fun hle ↦ lt_asymm hxy (hpm (hxz.trans hzy) (not_lt.mp hle))
  have hpop_z_le : popStep w z ≤ y.val := by_contra fun hlt ↦
    hav y z x (outPos_lt_of_lt_of_lt_popStep hzy (not_le.mp hlt)).1
      (outPos_lt_of_lt_of_lt_popStep hxz (Nat.lt_trans hzy hy_pop_x)).1 ⟨hxy, hyz⟩
  have hpop_z_eq : popStep w z = y.val := by
    refine le_antisymm hpop_z_le ?_; by_contra hlt; have hlt := not_le.mp hlt
    have ht_lt : popStep w z < w.length := hlt.trans y.isLt
    set t : Fin w.length := ⟨popStep w z, ht_lt⟩
    have hzt := lt_popStep w z; have htz := popStep_val_lt ht_lt
    have hxt : w[x.val] < w[t.val] := word_lt_of_not_lt hnd (hxz.trans hzt).ne' (b20 t hzt hlt)
    refine absurd (hy_min _ ⟨x, z, hxz, hzt, hxt, htz, fun u hux ⟨hxu, hut⟩ ↦ ?_,
      fun u hux ⟨htu, huz⟩ ↦ ?_, fun u hzu hut ↦ b20 u hzu (hut.trans hlt)⟩) (not_le_of_gt hlt)
    · rcases lt_or_gt_of_ne (word_ne_of_ne hnd (hux.trans (hxz.trans hzy)).ne) with huy | hyu <;>
        [exact b01 u hux ⟨hxu, huy⟩; exact b02 u hux ⟨hyu, hut.trans htz⟩]
    · rcases lt_or_gt_of_ne (word_ne_of_ne hnd (hux.trans (hxz.trans hzy)).ne) with huy | hyu <;>
        [exact b01 u hux ⟨hxt.trans htu, huy⟩; exact b02 u hux ⟨hyu, huz⟩]
  obtain ⟨r, q, m, hrq, hqm, hmz, hpop_m, hq_pop, _, htq, hqm_v, _⟩ :=
    pop_witness (hpop_z_eq ▸ y.isLt)
  have hyq : w[y.val] < w[q.val] := by simpa [hpop_z_eq] using htq
  rw [hpop_z_eq] at hpop_m hq_pop
  have hxm : x < m := by_contra fun hle ↦ (eq_or_lt_of_le (not_lt.mp hle)).elim
    (fun hEq ↦ absurd (hEq ▸ hpop_m) (ne_of_gt hy_pop_x)) fun hmx ↦
      absurd (hy_pop_x.trans_le (outPos_lt_of_lt_of_lt_popStep hmx
        (hpop_m ▸ hxz.trans hzy)).2) (by rw [hpop_m]; exact lt_irrefl _)
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hqy := (hqm.trans_le hmz).trans hzy
    exact hav y q x (outPos_lt_of_lt_of_lt_popStep hqy hq_pop).1
      (outPos_lt_of_lt_of_lt_popStep hxq (Nat.lt_trans hqy hy_pop_x)).1 ⟨hxy, hyq⟩
  · exact lt_asymm hxy hyq
  · have hzq : w[z.val] < w[q.val] := by_contra fun hle ↦
      b02 q hqx ⟨hyq, word_lt_of_not_lt hnd (hqm.trans_le hmz).ne' hle⟩
    have hzm := hzq.trans hqm_v
    have hmz_lt : m < z := lt_of_le_of_ne hmz fun hEq ↦ lt_irrefl _ (hEq ▸ hzm)
    exact hav z m y (outPos_lt_of_lt_of_lt_popStep hmz_lt (hpop_m ▸ hzy)).1
      ((outPos_lt_iff_of_lt (hmz.trans_lt hzy)).mpr hpop_m.le) ⟨hyz, hzm⟩

/-- Unconditional all-`n` proof of `\label{conj:stack}` (`bisc_subm.tex`, lines 638–647): a
permutation `π` is two-stack sortable using a `1324`-restricted first stack if and only if `π`
avoids all four patterns in `restrictedStackBasis`. -/
theorem isRestrictedStackSortable1324_iff_avoidsMesh (π : FinPerm) :
    IsRestrictedStackSortable1324 π ↔ ∀ mp ∈ restrictedStackBasis, AvoidsMesh π mp := by
  have hmem : (∀ mp ∈ restrictedStackBasis, AvoidsMesh π mp) ↔
      ¬ WordContainsP1 (permWord π) ∧ ¬ WordContainsP2 (permWord π) ∧
        ¬ WordContains4231_5 (permWord π) := by
    simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, avoidsMesh_iff, containsMesh_classicalMesh_iff, containsMesh_p1_iff_word,
      containsMesh_p2_iff_word, ← contains42315_or_52314_iff_word]
    tauto
  rw [hmem, ← wordAvoids231Out_iff]
  have hnd := nodup_permWord π
  refine ⟨fun hav ↦ ?_, fun ⟨hp1, hp2, hp34⟩ ↦ avoids231Out_of_avoidsBasis hnd hp1 hp2 hp34⟩
  have hp34 := avoids4231_5_of_wordAvoids231Out hnd hav
  have hpm := fun {i j : Fin (permWord π).length} (hij : i < j)
      (hpop : popStep (permWord π) i ≤ j.val) ↦ pop_mono_of_avoids4231_5 hnd hp34 hij hpop
  exact ⟨avoidsP1_of_wordAvoids231Out hnd hav hpm, avoidsP2_of_wordAvoids231Out hnd hav hpm, hp34⟩

/-- Set-level equality between `1324`-restricted two-stack-sortable permutations and
`avoidsSet restrictedStackBasis`. -/
theorem restrictedStackSortableSet_eq_avoidsSet :
    {π : FinPerm | IsRestrictedStackSortable1324 π} =
      avoidsSet (restrictedStackBasis : Set MeshPattern) := by
  ext π; exact isRestrictedStackSortable1324_iff_avoidsMesh π

/-! ### 4. Basis Irredundancy and `BiSC` Verification at `(6, 5)` -/

/-- The four-pattern set `restrictedStackBasis` is a minimal (irredundant) mesh-pattern basis for
the `1324`-restricted two-stack-sortable permutations. -/
theorem isMeshBasis_restrictedStackBasis :
    IsMeshBasis (restrictedStackBasis : Set MeshPattern)
      {π : FinPerm | IsRestrictedStackSortable1324 π} := by
  refine ⟨restrictedStackSortableSet_eq_avoidsSet, fun P' ⟨hsub, hne⟩ hEq ↦ ?_⟩
  have ⟨mp, hmp, hnp⟩ : ∃ mp ∈ restrictedStackBasis, mp ∉ P' := by
    by_contra hall; push Not at hall; exact hne fun mp hmp ↦ hall mp hmp
  have kill : ∀ (w : FinPerm), ContainsMesh w mp →
      (∀ q ∈ restrictedStackBasis, q ≠ mp → AvoidsMesh w q) → False := fun w hc hav ↦ by
    have hw : w ∈ avoidsSet P' := fun q hq ↦
      if he : q = mp then absurd (he ▸ hq) hnp else hav q (Finset.mem_coe.mp (hsub hq)) he
    rw [← hEq, restrictedStackSortableSet_eq_avoidsSet] at hw; exact hw mp hmp hc
  simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hmp
  rcases hmp with rfl | rfl | rfl | rfl <;>
    [refine kill (ofOneLine [4, 1, 3, 2] (by decide) (by decide)) (by decide) ?_;
     refine kill (ofOneLine [3, 1, 4, 2] (by decide) (by decide)) (by decide) ?_;
     refine kill restrictedStackPerm42315 (containsMesh_self _) ?_;
     refine kill restrictedStackPerm52314 (containsMesh_self _) ?_] <;>
    (intro q hq hne
     simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hq
     rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)

private lemma rs_drop_witnesses :
    (let w := ofOneLine [6, 3, 1, 5, 2, 4] (by decide) (by decide)
     IsRestrictedStackSortable1324 w ∧ w.len ≤ 6 ∧
       ContainsMesh w (mkMesh perm132 [(0, 2), (2, 0)])) ∧
    (let w := ofOneLine [5, 3, 1, 4, 2] (by decide) (by decide)
     IsRestrictedStackSortable1324 w ∧ w.len ≤ 6 ∧
       ContainsMesh w (mkMesh perm132 [(0, 1), (2, 0)])) ∧
    (let w := ofOneLine [5, 2, 4, 1, 3] (by decide) (by decide)
     IsRestrictedStackSortable1324 w ∧ w.len ≤ 6 ∧
       ContainsMesh w (mkMesh perm132 [(0, 1), (0, 2)]) ∧
       ContainsMesh w (mkMesh perm132 [(1, 2)])) ∧
    (let w := ofOneLine [5, 3, 1, 4, 6, 2] (by decide) (by decide)
     IsRestrictedStackSortable1324 w ∧ w.len ≤ 6 ∧
       ContainsMesh w (mkMesh perm132 [(0, 3)])) := by dsimp only; decide

private lemma unpruned_perm132_of_drop_mine {A : Set FinPerm}
    (huniv : ∀ {q : FinPerm}, IsRestrictedStackSortable1324 q → q.len ≤ 5 →
      minForbiddenShadings (mineShadings (setRestrictLe A 6) 5 q) = ∅)
    (hsort3 : ∀ {q : FinPerm}, q.len < 3 → IsRestrictedStackSortable1324 q)
    (boxes : List (ℕ × ℕ))
    (hforb : ∀ T ∈ mineShadings (setRestrictLe A 6) 5 perm132,
      ¬ (mkMesh perm132 boxes).shading ⊆ T)
    (hdrop : ∀ b ∈ (mkMesh perm132 boxes).shading,
      ∃ T ∈ mineShadings (setRestrictLe A 6) 5 perm132,
        (mkMesh perm132 boxes).shading.erase b ⊆ T) :
    (mkMesh perm132 boxes).patt.len ≤ 5 ∧
      IsMinForbiddenShading (mineShadings (setRestrictLe A 6) 5 (mkMesh perm132 boxes).patt)
        (mkMesh perm132 boxes).shading ∧
      ∀ q : FinPerm, q.len < (mkMesh perm132 boxes).patt.len →
        ∀ Rq ∈ minForbiddenShadings (mineShadings (setRestrictLe A 6) 5 q),
          ¬ IsMeshConsequence ⟨q, Rq⟩
            ⟨(mkMesh perm132 boxes).patt, (mkMesh perm132 boxes).shading⟩ := by
  have hp5 : perm132.len ≤ 5 := by decide
  refine ⟨hp5, isMinForbiddenShading_iff.mpr ⟨hforb, fun R' hR' ↦ ?_⟩, fun q hq Rq hRq _ ↦ ?_⟩
  · obtain ⟨b, hbR, hbR'⟩ := Finset.not_subset.mp hR'.not_subset
    obtain ⟨T, hT, hTsub⟩ := hdrop b hbR
    exact ⟨T, hT, (Finset.subset_erase.mpr ⟨hR'.subset, hbR'⟩).trans hTsub⟩
  · rw [huniv (hsort3 hq) ((Nat.le_of_lt hq).trans hp5)] at hRq
    exact absurd hRq (Finset.notMem_empty _)

/-- Every pattern of `restrictedStackBasis` is discovered by `BiSC` on length-`≤ 6` sortable
permutations with pattern bound `m = 5`. -/
theorem restrictedStackBasis_subset_biscOnSet_six_five :
    restrictedStackBasis ⊆ biscOnSet {π : FinPerm | IsRestrictedStackSortable1324 π} 6 5 := by
  have hforb : ∀ mp ∈ restrictedStackBasis,
      ∀ T ∈ mineShadings (setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) 5 mp.patt,
        ¬ mp.shading ⊆ T := by
    intro mp hmp T hT hsub; rcases containsMesh_of_mem_mineShadings hT with ⟨_, π, hπ, hc⟩
    exact (isRestrictedStackSortable1324_iff_avoidsMesh π).mp (mem_setRestrictLe.mp hπ).1 mp hmp
      (ContainsMesh.mono_shading hsub hc)
  have huniv_mine : ∀ {q : FinPerm}, IsRestrictedStackSortable1324 q → q.len ≤ 5 →
      minForbiddenShadings (mineShadings
        (setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) 5 q) = ∅ := fun {q} hqA hq5 ↦
    minForbiddenShadings_eq_empty_of_univ_mem (mem_maximalShadings.mpr
      ⟨mem_rawOccShadings.mpr ⟨hq5, q, mem_setRestrictLe.mpr ⟨hqA, hq5.trans (by decide)⟩,
        FinPerm.reflEmb q.len, subpermAt_refl q, maxShading_refl q⟩,
       fun T _ hsub ↦ Finset.Subset.antisymm hsub (Finset.subset_univ T)⟩)
  have hsort_lt3 : ∀ {q : FinPerm}, q.len < 3 → IsRestrictedStackSortable1324 q := fun {q} hq3 ↦ by
    rw [isRestrictedStackSortable1324_iff_avoidsMesh]; intro mp hmp hc
    have hle : 3 ≤ mp.patt.len := by
      simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hmp
      rcases hmp with rfl | rfl | rfl | rfl <;> decide
    exact absurd (hle.trans hc.len_le) (not_le_of_gt hq3)
  have has_drop : ∀ {b : Fin (perm132.len + 1) × Fin (perm132.len + 1)}
      {bs₁ bs₂ : List (ℕ × ℕ)} {u v : ℕ} {π : FinPerm},
      IsRestrictedStackSortable1324 π ∧ π.len ≤ 6 ∧ ContainsMesh π (mkMesh perm132 bs₂) →
      (b.1.val, b.2.val) = (u, v) → (∀ ab ∈ bs₁, ab ≠ (u, v) → ab ∈ bs₂) →
      ∃ T ∈ mineShadings (setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) 5 perm132,
        (mkMesh perm132 bs₁).shading.erase b ⊆ T := by
    intro b bs₁ bs₂ u v π h huv hsub
    obtain ⟨T, hT, hTs⟩ := exists_mineShading_superset
      (A := setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) (mp := mkMesh perm132 bs₂)
      (show perm132.len ≤ 5 by decide) ⟨π, mem_setRestrictLe.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
    refine ⟨T, hT, fun x hx ↦ hTs ?_⟩; rcases Finset.mem_erase.mp hx with ⟨hne, hx1⟩
    exact (mem_shading_mkMesh (p := perm132) (box := (x : Fin _ × Fin _))).mpr
      (hsub _ ((mem_shading_mkMesh (p := perm132) (box := (x : Fin _ × Fin _))).mp hx1)
        fun heq ↦ hne (Prod.ext (Fin.ext ((congrArg Prod.fst heq).trans
          (congrArg Prod.fst huv).symm)) (Fin.ext ((congrArg Prod.snd heq).trans
          (congrArg Prod.snd huv).symm))))
  have len5_unpruned : ∀ p : FinPerm, p ∈ ({restrictedStackPerm42315, restrictedStackPerm52314} :
      Finset FinPerm) → p.len ≤ 5 → AvoidsClassical p perm132 →
      p.len ≤ 5 ∧ IsMinForbiddenShading (mineShadings
        (setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) 5 p) ∅ ∧
        ∀ q : FinPerm, q.len < p.len →
          ∀ Rq ∈ minForbiddenShadings (mineShadings
            (setRestrictLe {π | IsRestrictedStackSortable1324 π} 6) 5 q),
            ¬ IsMeshConsequence ⟨q, Rq⟩ ⟨p, ∅⟩ := by
    intro p hp_mem hp5 hp132
    have hmp_mem : classicalMesh p ∈ restrictedStackBasis := by
      simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hp_mem ⊢
      rcases hp_mem with rfl | rfl <;> simp
    refine ⟨hp5, isMinForbiddenShading_iff.mpr ⟨fun T hT hsub ↦ hforb _ hmp_mem T hT hsub,
        fun R' hR' ↦ absurd hR'.not_subset (not_not.mpr (Finset.empty_subset _))⟩,
        fun q hq Rq hRq hcons ↦ ?_⟩
    have hq_av132 : AvoidsClassical q perm132 := fun hc ↦ hp132
      (ContainsClassical.trans ⟨hcons.choose, hcons.choose_spec.1.1⟩ hc)
    have hq_sort : IsRestrictedStackSortable1324 q := by
      rw [isRestrictedStackSortable1324_iff_avoidsMesh]; intro mp' hmp' hc
      simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hmp'
      rcases hmp' with rfl | rfl | rfl | rfl <;>
        first | exact hq_av132 ⟨hc.choose, hc.choose_spec.1⟩ |
          exact absurd (show 5 ≤ q.len from hc.len_le) (not_le_of_gt (hq.trans_le hp5))
    rw [huniv_mine hq_sort ((Nat.le_of_lt hq).trans hp5)] at hRq
    exact absurd hRq (Finset.notMem_empty _)
  simp only [restrictedStackBasis, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mem_biscOnSet, mem_genForb_iff_unpruned, mem_minForbiddenShadings]
  · dsimp only [restrictedStackMesh1]
    refine unpruned_perm132_of_drop_mine huniv_mine hsort_lt3 [(0, 1), (0, 2), (2, 0)]
      (hforb restrictedStackMesh1 (by simp [restrictedStackBasis])) fun b hb ↦ ?_
    have hm := (mem_shading_mkMesh (p := perm132)).mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h0 | h0
    · exact has_drop rs_drop_witnesses.1 h0 (by decide)
    · exact has_drop rs_drop_witnesses.2.1 h0 (by decide)
    · exact has_drop ⟨rs_drop_witnesses.2.2.1.1, rs_drop_witnesses.2.2.1.2.1,
        rs_drop_witnesses.2.2.1.2.2.1⟩ h0 (by decide)
  · dsimp only [restrictedStackMesh2]
    refine unpruned_perm132_of_drop_mine huniv_mine hsort_lt3 [(0, 3), (1, 2)]
      (hforb restrictedStackMesh2 (by simp [restrictedStackBasis])) fun b hb ↦ ?_
    have hm := (mem_shading_mkMesh (p := perm132)).mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h0
    · exact has_drop ⟨rs_drop_witnesses.2.2.1.1, rs_drop_witnesses.2.2.1.2.1,
        rs_drop_witnesses.2.2.1.2.2.2⟩ h0 (by decide)
    · exact has_drop rs_drop_witnesses.2.2.2 h0 (by decide)
  · simp only [patt_classicalMesh, shading_classicalMesh]
    exact len5_unpruned restrictedStackPerm42315 (by simp) (by decide) (by decide)
  · simp only [patt_classicalMesh, shading_classicalMesh]
    exact len5_unpruned restrictedStackPerm52314 (by simp) (by decide) (by decide)

/-- Bounded completeness of `BiSC` for `1324`-restricted two-stack-sortable permutations at
`(N, m) = (6, 5)` for `n ≤ 6` (in particular `5 ≤ n ≤ 6`). -/
theorem restrictedStackSortableLe_eq_avoidsLe_biscOnSet {n : ℕ} (hn6 : n ≤ 6) :
    {π : FinPerm | IsRestrictedStackSortable1324 π ∧ π.len ≤ n} =
      avoidsLe (biscOnSet {π : FinPerm | IsRestrictedStackSortable1324 π} 6 5 : Set MeshPattern)
        n := by
  have hlen : ∀ mp ∈ restrictedStackBasis, mp.patt.len ≤ 5 := fun mp hmp ↦ by
    simp only [restrictedStackBasis, Finset.mem_insert, Finset.mem_singleton] at hmp
    rcases hmp with rfl | rfl | rfl | rfl <;> decide
  simpa [← restrictedStackSortableSet_eq_avoidsSet] using
    eq_avoidsLe_biscOnSet_of_finite_basis restrictedStackBasis hlen hn6 le_rfl

end Papers.arxiv_2411_17778
