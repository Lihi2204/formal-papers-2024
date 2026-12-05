module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.RelClasses

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# The Deletion Order on Words

Formalization of Section 2 ("The Deletion Order") of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881`).

## Main declarations

* `Papers.arxiv_2407_07881.deletionSeq`, `Papers.arxiv_2407_07881.lambdaCount`:
  the `a`-deletion sequence of a word `w : List α` and its length `w.count a + 1`.
* `Papers.arxiv_2407_07881.deletionLTOfSet`, `Papers.arxiv_2407_07881.deletionLT`,
  `Papers.arxiv_2407_07881.deletionLE`:
  the inductive deletion order `<_Δ` and its reflexive closure `≤_Δ`.
* `Papers.arxiv_2407_07881.overlineDelta`, `Papers.arxiv_2407_07881.tauStep`,
  `Papers.arxiv_2407_07881.deltaRemainder`, `Papers.arxiv_2407_07881.deltaPart`:
  greedy decomposition `w = δ_n(w) ⋯ δ_1(w)`.
* `Papers.arxiv_2407_07881.example_deletionSequences`,
  `Papers.arxiv_2407_07881.example_deletionOrder`, `Papers.arxiv_2407_07881.example_deltas`.
-/

public section

namespace Papers.arxiv_2407_07881

private theorem dropLast_append_getLast! {β : Type*} [Inhabited β] :
    ∀ {l : List β}, l ≠ [] → l.dropLast ++ [l.getLast!] = l
  | [], h => absurd rfl h
  | [_], _ => by simp
  | _ :: y :: xs, _ => by simpa using dropLast_append_getLast! (List.cons_ne_nil y xs)

private theorem take_append_getElem_drop {β : Type*} :
    ∀ (w : List β) {i : ℕ} (hi : i < w.length), w.take i ++ w[i] :: w.drop (i + 1) = w
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    have := take_append_getElem_drop xs (Nat.lt_of_succ_lt_succ hi)
    simp only [List.take_succ_cons, List.drop_succ_cons]
    exact congrArg (x :: ·) this

private theorem eraseIdx_append_cons_length {β : Type*} :
    ∀ (u : List β) (c : β) (v : List β), (u ++ c :: v).eraseIdx u.length = u ++ v
  | [], _, _ => by simp
  | _ :: xs, c, v => by simp [eraseIdx_append_cons_length xs c v]

private theorem intercalate_cons_of_ne_nil {β : Type*} (sep x : List β) {l : List (List β)}
    (hl : l ≠ []) : List.intercalate sep (x :: l) = x ++ sep ++ List.intercalate sep l := by
  rcases l with _ | ⟨y, ys⟩
  · exact absurd rfl hl
  · simp [List.intercalate, List.intersperse]

/-! ### Deletion sequences and deletion counts -/

section DeletionSeq

variable {α : Type*} [DecidableEq α]

/-- The `a`-deletion sequence of `w : List α`: the nonempty list of maximal `a`-free factors
obtained by splitting `w` at every occurrence of `a`. -/
def deletionSeq (a : α) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    if x = a then [] :: deletionSeq a xs
    else match deletionSeq a xs with | [] => [[x]] | b :: bs => (x :: b) :: bs

@[simp]
theorem deletionSeq_ne_nil (a : α) : ∀ w : List α, deletionSeq a w ≠ []
  | [] => by simp [deletionSeq]
  | _ :: xs => by simp only [deletionSeq]; split_ifs <;> cases deletionSeq a xs <;> simp

/-- Defining equation for `deletionSeq`. -/
theorem deletionSeq_def (a : α) (w : List α) :
    deletionSeq a w = match w with
      | [] => [[]]
      | x :: xs =>
        if x = a then [] :: deletionSeq a xs
        else (x :: (deletionSeq a xs).head!) :: (deletionSeq a xs).tail := by
  cases w with
  | nil => simp [deletionSeq]
  | cons x xs =>
    simp only [deletionSeq]; split_ifs
    · rfl
    · rcases h : deletionSeq a xs with _ | ⟨b, bs⟩
      · exact absurd h (deletionSeq_ne_nil a xs)
      · rfl

@[simp, grind =] theorem deletionSeq_nil (a : α) : deletionSeq a [] = [[]] := by simp [deletionSeq]

@[simp, grind =]
theorem deletionSeq_cons_self (a : α) (xs : List α) :
    deletionSeq a (a :: xs) = [] :: deletionSeq a xs := by simp [deletionSeq]

theorem deletionSeq_cons_eq {a x : α} (h : x = a) (xs : List α) :
    deletionSeq a (x :: xs) = [] :: deletionSeq a xs := by subst h; exact deletionSeq_cons_self x xs

@[simp, grind =]
theorem deletionSeq_cons_of_ne {a x : α} (h : x ≠ a) (xs : List α) :
    deletionSeq a (x :: xs) = (x :: (deletionSeq a xs).head!) :: (deletionSeq a xs).tail := by
  rw [deletionSeq_def]; simp [h]

theorem deletionSeq_cons (a x : α) (xs : List α) :
    deletionSeq a (x :: xs) = if x = a then [] :: deletionSeq a xs
      else (x :: (deletionSeq a xs).head!) :: (deletionSeq a xs).tail := by rw [deletionSeq_def]

@[simp, grind =]
theorem intercalate_deletionSeq (a : α) :
    ∀ w : List α, List.intercalate [a] (deletionSeq a w) = w
  | [] => by simp
  | x :: xs => by
    by_cases hx : x = a
    · subst hx
      rw [deletionSeq_cons_self, intercalate_cons_of_ne_nil [x] [] (deletionSeq_ne_nil x xs),
        intercalate_deletionSeq x xs]; simp
    · have ih := intercalate_deletionSeq a xs
      rw [deletionSeq_cons_of_ne hx]
      rcases hds : deletionSeq a xs with _ | ⟨b, bs⟩
      · exact absurd hds (deletionSeq_ne_nil a xs)
      · rw [hds] at ih; cases bs <;> simp_all [List.intercalate, List.intersperse]

theorem deletionSeq_injective (a : α) : Function.Injective (deletionSeq a) := fun u v h ↦ by
  simpa using congrArg (List.intercalate [a]) h

theorem notMem_of_mem_deletionSeq {a : α} : ∀ {w b : List α}, b ∈ deletionSeq a w → a ∉ b
  | [], b, hb => by simp only [deletionSeq_nil, List.mem_singleton] at hb; subst hb; simp
  | x :: xs, b, hb => by
    by_cases hx : x = a
    · subst hx; rcases List.mem_cons.mp (by simpa using hb) with rfl | hb
      · simp
      · exact notMem_of_mem_deletionSeq hb
    · rw [deletionSeq_cons_of_ne hx] at hb
      rcases hds : deletionSeq a xs with _ | ⟨c, cs⟩
      · exact absurd hds (deletionSeq_ne_nil a xs)
      · rw [hds, List.head!_cons, List.tail_cons, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp [Ne.symm hx, notMem_of_mem_deletionSeq (hds ▸ List.mem_cons_self)]
        · exact notMem_of_mem_deletionSeq (hds ▸ List.mem_cons_of_mem c hb)

private theorem mem_intercalate_of_mem {β : Type*} (sep : List β) :
    ∀ {l : List (List β)} {b : List β} {y : β}, b ∈ l → y ∈ b → y ∈ List.intercalate sep l
  | [], _, _, hb, _ => by simp at hb
  | [_], _, _, hb, hy => by simp_all [List.intercalate]
  | x :: z :: zs, _, _, hb, hy => by
    rw [intercalate_cons_of_ne_nil sep x (List.cons_ne_nil z zs)]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hy)
    · exact List.mem_append_right _ (mem_intercalate_of_mem sep hb hy)

theorem mem_of_mem_deletionSeq {a : α} {w b : List α} (hb : b ∈ deletionSeq a w) {y : α}
    (hy : y ∈ b) : y ∈ w := by
  rw [← intercalate_deletionSeq a w]; exact mem_intercalate_of_mem [a] hb hy

@[simp, grind =]
theorem length_deletionSeq (a : α) : ∀ w : List α, (deletionSeq a w).length = w.count a + 1
  | [] => by simp
  | x :: xs => by
    by_cases hx : x = a
    · subst hx; simp [length_deletionSeq x xs, List.count_cons_self]
    · simp [deletionSeq_cons_of_ne hx, length_deletionSeq a xs, List.count_cons_of_ne hx]

theorem deletionSeq_eq_singleton_of_notMem {a : α} :
    ∀ {w : List α}, a ∉ w → deletionSeq a w = [w]
  | [], _ => by simp
  | x :: xs, h => by
    have hxa : x ≠ a := fun h' ↦ h (by simp [h'])
    rw [deletionSeq_cons_of_ne hxa,
      deletionSeq_eq_singleton_of_notMem fun h' ↦ h (List.mem_cons_of_mem x h')]
    simp

@[simp, grind =]
theorem deletionSeq_eq_singleton_iff (a : α) (w : List α) : deletionSeq a w = [w] ↔ a ∉ w := by
  refine ⟨fun h ha ↦ ?_, deletionSeq_eq_singleton_of_notMem⟩
  have hlen := congrArg List.length h
  simp only [length_deletionSeq, List.length_singleton, Nat.add_eq_right] at hlen
  exact absurd (List.count_pos_iff.mpr ha) (by omega)

/-- Length of the `a`-deletion sequence (`λ_a(w)` in the paper). -/
def lambdaCount (a : α) (w : List α) : ℕ := (deletionSeq a w).length

theorem lambdaCount_def (a : α) (w : List α) : lambdaCount a w = (deletionSeq a w).length := by
  simp [lambdaCount]

@[simp, grind =]
theorem lambdaCount_eq (a : α) (w : List α) :
    lambdaCount a w = w.count a + 1 := by simp [lambdaCount]

theorem lambdaCount_pos (a : α) (w : List α) : 0 < lambdaCount a w := by simp

theorem lambdaCount_eq_one_iff (a : α) (w : List α) : lambdaCount a w = 1 ↔ a ∉ w := by
  simp [List.count_eq_zero]

theorem deletionSeq_append (a : α) :
    ∀ u v : List α, deletionSeq a (u ++ v) =
      (deletionSeq a u).dropLast ++
        ((deletionSeq a u).getLast! ++ (deletionSeq a v).head!) :: (deletionSeq a v).tail
  | [], v => by
    rcases hv : deletionSeq a v with _ | ⟨b, bs⟩
    · exact absurd hv (deletionSeq_ne_nil a v)
    · simp [hv]
  | x :: xs, v => by
    by_cases hx : x = a
    · subst hx; rw [List.cons_append, deletionSeq_cons_self, deletionSeq_append x xs v,
        deletionSeq_cons_self]
      rcases hdu : deletionSeq x xs with _ | ⟨b, bs⟩
      · exact absurd hdu (deletionSeq_ne_nil x xs)
      · simp
    · rw [List.cons_append, deletionSeq_cons_of_ne hx, deletionSeq_cons_of_ne hx,
        deletionSeq_append a xs v]
      rcases hdu : deletionSeq a xs with _ | ⟨b, bs⟩
      · exact absurd hdu (deletionSeq_ne_nil a xs)
      · cases bs <;> simp

@[simp, grind =]
theorem deletionSeq_append_cons_self (a : α) (u v : List α) :
    deletionSeq a (u ++ a :: v) = deletionSeq a u ++ deletionSeq a v := by
  rw [deletionSeq_append, deletionSeq_cons_self, List.head!_cons, List.tail_cons,
    List.append_nil, ← List.singleton_append, ← List.append_assoc,
    dropLast_append_getLast! (deletionSeq_ne_nil a u)]

@[grind =]
theorem deletionSeq_append_singleton_eq (a : α) (w : List α) :
    deletionSeq a (w ++ [a]) = deletionSeq a w ++ [[]] := by
  simp [deletionSeq_append_cons_self]

theorem deletionSeq_append_of_notMem (a : α) (w : List α) {v : List α} (hv : a ∉ v) :
    deletionSeq a (w ++ v) = (deletionSeq a w).dropLast ++ [(deletionSeq a w).getLast! ++ v] := by
  rw [deletionSeq_append, deletionSeq_eq_singleton_of_notMem hv]; simp

@[simp, grind =]
theorem deletionSeq_append_of_ne {a x : α} (hx : x ≠ a) (w : List α) :
    deletionSeq a (w ++ [x]) = (deletionSeq a w).dropLast ++ [(deletionSeq a w).getLast! ++ [x]] :=
  deletionSeq_append_of_notMem a w (by simp [Ne.symm hx])

theorem deletionSeq_eraseIdx_of_eq {a : α} {w : List α} {i : ℕ}
    (hi : i < w.length) (hwa : w[i] = a) :
    ∃ (l₁ l₂ : List (List α)) (x y : List α),
      deletionSeq a w = l₁ ++ [x, y] ++ l₂ ∧
      deletionSeq a (w.eraseIdx i) = l₁ ++ [x ++ y] ++ l₂ := by
  have hw : w = w.take i ++ a :: w.drop (i + 1) := hwa ▸ (take_append_getElem_drop w hi).symm
  let u := w.take i; let v := w.drop (i + 1)
  refine ⟨(deletionSeq a u).dropLast, (deletionSeq a v).tail,
    (deletionSeq a u).getLast!, (deletionSeq a v).head!, ?_, ?_⟩
  · conv_lhs => rw [hw, deletionSeq_append_cons_self]
    rw [← dropLast_append_getLast! (deletionSeq_ne_nil a u)]
    rcases hv : deletionSeq a v with _ | ⟨b, bs⟩
    · exact absurd hv (deletionSeq_ne_nil a v)
    · simp [u]
  · rw [List.eraseIdx_eq_take_drop_succ w i, deletionSeq_append]; simp [u, v]

theorem length_deletionSeq_eraseIdx_of_eq {a : α} {w : List α} {i : ℕ}
    (hi : i < w.length) (hwa : w[i] = a) :
    (deletionSeq a (w.eraseIdx i)).length + 1 = (deletionSeq a w).length := by
  obtain ⟨l₁, l₂, x, y, h1, h2⟩ := deletionSeq_eraseIdx_of_eq hi hwa; rw [h1, h2]; simp; omega

theorem deletionSeq_eraseIdx_of_ne {a : α} {w : List α} {i : ℕ}
    (hi : i < w.length) (hwa : w[i] ≠ a) :
    ∃ (l₁ l₂ : List (List α)) (b : List α) (j : ℕ),
      j < b.length ∧ deletionSeq a w = l₁ ++ [b] ++ l₂ ∧
      deletionSeq a (w.eraseIdx i) = l₁ ++ [b.eraseIdx j] ++ l₂ := by
  have hw : w = w.take i ++ w[i] :: w.drop (i + 1) := (take_append_getElem_drop w hi).symm
  let u := w.take i; let v := w.drop (i + 1)
  refine ⟨(deletionSeq a u).dropLast, (deletionSeq a v).tail,
    (deletionSeq a u).getLast! ++ w[i] :: (deletionSeq a v).head!,
    (deletionSeq a u).getLast!.length, by simp, ?_, ?_⟩
  · conv_lhs => rw [hw]
    rw [deletionSeq_append, deletionSeq_cons_of_ne hwa]; simp [u, v]
  · rw [List.eraseIdx_eq_take_drop_succ w i, deletionSeq_append]
    simp [u, v, eraseIdx_append_cons_length]

theorem deletionSeq_map_of_injective {ι : Type*} [DecidableEq ι] {f : ι → α}
    (hf : Function.Injective f) (a : ι) :
    ∀ w : List ι, deletionSeq (f a) (w.map f) = (deletionSeq a w).map (List.map f)
  | [] => by simp
  | x :: xs => by
    by_cases hx : x = a
    · subst hx; simp [deletionSeq_map_of_injective hf x xs]
    · rw [List.map_cons, deletionSeq_cons_of_ne (fun h ↦ hx (hf h)), deletionSeq_cons_of_ne hx,
        deletionSeq_map_of_injective hf a xs]
      rcases hds : deletionSeq a xs with _ | ⟨b, bs⟩
      · exact absurd hds (deletionSeq_ne_nil a xs)
      · simp

end DeletionSeq

/-! ### The inductive deletion order -/

section DeletionOrder

variable {α : Type*} [LinearOrder α]

/-- The inductive deletion order `<_Δ^s` restricted to `s : Finset α`. -/
def deletionLTOfSet (s : Finset α) (u v : List α) : Prop :=
  if hs : s.Nonempty then
    List.Shortlex (deletionLTOfSet (s.erase (s.max' hs)))
      (deletionSeq (s.max' hs) u) (deletionSeq (s.max' hs) v)
  else False
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

theorem deletionLTOfSet_def (s : Finset α) (u v : List α) :
    deletionLTOfSet s u v =
      if hs : s.Nonempty then
        List.Shortlex (deletionLTOfSet (s.erase (s.max' hs)))
          (deletionSeq (s.max' hs) u) (deletionSeq (s.max' hs) v)
      else False := by rw [deletionLTOfSet]

theorem deletionLTOfSet_empty (u v : List α) : deletionLTOfSet (∅ : Finset α) u v ↔ False := by
  rw [deletionLTOfSet_def]; simp

@[simp]
theorem not_deletionLTOfSet_empty (u v : List α) : ¬ deletionLTOfSet (∅ : Finset α) u v :=
  (deletionLTOfSet_empty u v).mp

theorem deletionLTOfSet_iff_shortlex {s : Finset α} (hs : s.Nonempty) (u v : List α) :
    deletionLTOfSet s u v ↔
      List.Shortlex (deletionLTOfSet (s.erase (s.max' hs)))
        (deletionSeq (s.max' hs) u) (deletionSeq (s.max' hs) v) := by
  rw [deletionLTOfSet_def]; simp [hs]

theorem deletionLTOfSet_eq_of_notMem {s : Finset α} (hs : s.Nonempty) {m : α}
    (hm : m = s.max' hs) {u v : List α} (hu : m ∉ u) (hv : m ∉ v) :
    deletionLTOfSet s u v ↔ deletionLTOfSet (s.erase m) u v := by
  subst hm
  rw [deletionLTOfSet_iff_shortlex hs, deletionSeq_eq_singleton_of_notMem hu,
    deletionSeq_eq_singleton_of_notMem hv, List.shortlex_singleton_iff]

private theorem list_lex_congr_on {β : Type*} {r₁ r₂ : β → β → Prop} {P : β → Prop}
    (hr : ∀ ⦃x y⦄, P x → P y → (r₁ x y ↔ r₂ x y)) :
    ∀ {a b : List β}, (∀ x ∈ a, P x) → (∀ y ∈ b, P y) → (List.Lex r₁ a b ↔ List.Lex r₂ a b)
  | [], [], _, _ => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | [], _ :: _, _, _ => ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | _ :: _, [], _, _ => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | a :: as, b :: bs, ha, hb => by
    have ih := list_lex_congr_on hr (fun x hx ↦ ha x (List.mem_cons_of_mem a hx))
      (fun y hy ↦ hb y (List.mem_cons_of_mem b hy))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | rel h => exact .rel ((hr (ha _ List.mem_cons_self) (hb _ List.mem_cons_self)).mp h)
      | cons h => exact .cons (ih.mp h)
    · cases h with
      | rel h => exact .rel ((hr (ha _ List.mem_cons_self) (hb _ List.mem_cons_self)).mpr h)
      | cons h => exact .cons (ih.mpr h)

theorem deletionLTOfSet_eq_subset (s t : Finset α) (hts : t ⊆ s) {u v : List α}
    (hu : ∀ x ∈ u, x ∈ t) (hv : ∀ x ∈ v, x ∈ t) :
    deletionLTOfSet s u v ↔ deletionLTOfSet t u v := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    by_cases hm : m ∈ t
    · have ht : t.Nonempty := ⟨m, hm⟩
      have hmt : t.max' ht = m := le_antisymm
        (Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' s y (hts hy)) (Finset.le_max' t m hm)
      rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex ht, hmt]
      simp only [List.shortlex_def]
      refine or_congr_right (and_congr_right fun _ ↦ list_lex_congr_on
        (P := fun b ↦ ∀ x ∈ b, x ∈ t.erase m)
        (fun b c hb hc ↦ deletionLTOfSet_eq_subset (s.erase m) (t.erase m)
          (Finset.erase_subset_erase m hts) hb hc)
        (fun b hb x hx ↦ Finset.mem_erase.mpr
          ⟨fun e ↦ by subst e; exact notMem_of_mem_deletionSeq hb hx,
            hu x (mem_of_mem_deletionSeq hb hx)⟩)
        (fun b hb x hx ↦ Finset.mem_erase.mpr
          ⟨fun e ↦ by subst e; exact notMem_of_mem_deletionSeq hb hx,
            hv x (mem_of_mem_deletionSeq hb hx)⟩))
    · rw [deletionLTOfSet_eq_of_notMem hs rfl (fun h ↦ hm (hu m h)) (fun h ↦ hm (hv m h))]
      exact deletionLTOfSet_eq_subset (s.erase m) t (Finset.subset_erase.mpr ⟨hts, hm⟩) hu hv
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; rw [Finset.subset_empty.mp hts]
termination_by s.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

private theorem not_lex_emptyRel {β : Type*} :
    ∀ {a b : List β}, a.length = b.length → ¬ List.Lex (fun _ _ ↦ False) a b
  | [], [], _, h => by cases h
  | _ :: _, _ :: _, _, .rel hf => hf
  | _ :: _, _ :: _, hlen, .cons h => not_lex_emptyRel (by simpa using hlen) h

@[simp, grind =]
theorem deletionLTOfSet_singleton_iff (a : α) (u v : List α) :
    deletionLTOfSet {a} u v ↔ u.count a < v.count a := by
  rw [deletionLTOfSet_iff_shortlex (Finset.singleton_nonempty a)]
  simp only [Finset.max'_singleton, Finset.erase_singleton, List.shortlex_def,
    length_deletionSeq, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  refine ⟨fun | .inl h => h | .inr ⟨hlen, hlex⟩ => absurd hlex ?_, Or.inl⟩
  have hrel : deletionLTOfSet (∅ : Finset α) = fun _ _ ↦ False := by
    ext x y; exact deletionLTOfSet_empty x y
  rw [hrel]; exact not_lex_emptyRel (by simpa using hlen)

theorem deletionLTOfSet_singleton_iff_length {a : α} {u v : List α}
    (hu : ∀ x ∈ u, x = a) (hv : ∀ x ∈ v, x = a) :
    deletionLTOfSet {a} u v ↔ u.length < v.length := by
  rw [deletionLTOfSet_singleton_iff,
    List.count_eq_length.mpr (fun x hx ↦ (hu x hx).symm),
    List.count_eq_length.mpr (fun x hx ↦ (hv x hx).symm)]

private theorem list_lex_trans {β : Type*} {r : β → β → Prop}
    (ht : ∀ x y z : β, r x y → r y z → r x z) :
    ∀ {a b c : List β}, List.Lex r a b → List.Lex r b c → List.Lex r a c
  | [], _ :: _, _ :: _, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .rel h1, .rel h2 => .rel (ht _ _ _ h1 h2)
  | _ :: _, _ :: _, _ :: _, .rel h1, .cons _ => .rel h1
  | _ :: _, _ :: _, _ :: _, .cons _, .rel h2 => .rel h2
  | _ :: _, _ :: _, _ :: _, .cons h1, .cons h2 => .cons (list_lex_trans ht h1 h2)

private theorem list_lex_irrefl {β : Type*} {r : β → β → Prop}
    (hirr : ∀ x : β, ¬ r x x) : ∀ a : List β, ¬ List.Lex r a a
  | [], h => by cases h
  | x :: _, .rel hx => hirr x hx
  | _ :: xs, .cons hxs => list_lex_irrefl hirr xs hxs

theorem deletionLTOfSet_irrefl (s : Finset α) (u : List α) : ¬ deletionLTOfSet s u u := by
  by_cases hs : s.Nonempty
  · rw [deletionLTOfSet_iff_shortlex hs]
    rintro h
    rcases List.shortlex_def.mp h with hlt | ⟨_, hlex⟩
    · exact lt_irrefl _ hlt
    · exact list_lex_irrefl (deletionLTOfSet_irrefl (s.erase (s.max' hs))) _ hlex
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; exact not_deletionLTOfSet_empty u u
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

theorem deletionLTOfSet_trans (s : Finset α) {u v w : List α}
    (h1 : deletionLTOfSet s u v) (h2 : deletionLTOfSet s v w) : deletionLTOfSet s u w := by
  by_cases hs : s.Nonempty
  · rw [deletionLTOfSet_iff_shortlex hs] at h1 h2 ⊢
    rcases List.shortlex_def.mp h1 with hlen1 | ⟨hlen1, hlex1⟩ <;>
      rcases List.shortlex_def.mp h2 with hlen2 | ⟨hlen2, hlex2⟩
    · exact List.Shortlex.of_length_lt (hlen1.trans hlen2)
    · exact List.Shortlex.of_length_lt (hlen2 ▸ hlen1)
    · exact List.Shortlex.of_length_lt (hlen1.symm ▸ hlen2)
    · exact List.Shortlex.of_lex (hlen1.trans hlen2)
        (list_lex_trans (r := deletionLTOfSet (s.erase (s.max' hs)))
          (fun _ _ _ h1' h2' ↦ deletionLTOfSet_trans (s.erase (s.max' hs)) h1' h2') hlex1 hlex2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact (not_deletionLTOfSet_empty u v h1).elim
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

theorem deletionLTOfSet_asymm (s : Finset α) {u v : List α}
    (h1 : deletionLTOfSet s u v) : ¬ deletionLTOfSet s v u :=
  fun h2 ↦ deletionLTOfSet_irrefl s u (deletionLTOfSet_trans s h1 h2)

private theorem list_lex_trichotomous_on {β : Type*} {r : β → β → Prop} {P : β → Prop}
    (htr : ∀ ⦃x y : β⦄, P x → P y → r x y ∨ x = y ∨ r y x) :
    ∀ {a b : List β}, a.length = b.length → (∀ x ∈ a, P x) → (∀ y ∈ b, P y) →
      List.Lex r a b ∨ a = b ∨ List.Lex r b a
  | [], [], _, _, _ => Or.inr (Or.inl rfl)
  | a :: as, b :: bs, hlen, ha, hb => by
    rcases htr (ha a List.mem_cons_self) (hb b List.mem_cons_self) with hab | rfl | hba
    · exact Or.inl (.rel hab)
    · rcases list_lex_trichotomous_on htr (by simpa using hlen)
          (fun x hx ↦ ha x (List.mem_cons_of_mem a hx))
          (fun y hy ↦ hb y (List.mem_cons_of_mem a hy)) with h | rfl | h
      · exact Or.inl (.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h))
    · exact Or.inr (Or.inr (.rel hba))

theorem deletionLTOfSet_trichotomous (s : Finset α) {u v : List α}
    (hu : ∀ x ∈ u, x ∈ s) (hv : ∀ x ∈ v, x ∈ s) :
    deletionLTOfSet s u v ∨ u = v ∨ deletionLTOfSet s v u := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex hs]
    rcases Nat.lt_trichotomy (deletionSeq m u).length (deletionSeq m v).length with h | h | h
    · exact Or.inl (List.Shortlex.of_length_lt h)
    · rcases list_lex_trichotomous_on (P := fun b ↦ ∀ x ∈ b, x ∈ s.erase m)
          (fun _ _ hx hy ↦ deletionLTOfSet_trichotomous (s.erase m) hx hy) h
          (fun b hb x hx ↦ Finset.mem_erase.mpr
            ⟨fun e ↦ by subst e; exact notMem_of_mem_deletionSeq hb hx,
              hu x (mem_of_mem_deletionSeq hb hx)⟩)
          (fun b hb x hx ↦ Finset.mem_erase.mpr
            ⟨fun e ↦ by subst e; exact notMem_of_mem_deletionSeq hb hx,
              hv x (mem_of_mem_deletionSeq hb hx)⟩) with hlex | heq | hlex
      · exact Or.inl (List.Shortlex.of_lex h hlex)
      · exact Or.inr (Or.inl (deletionSeq_injective m heq))
      · exact Or.inr (Or.inr (List.Shortlex.of_lex h.symm hlex))
    · exact Or.inr (Or.inr (List.Shortlex.of_length_lt h))
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    have hu0 : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hu x hx
    have hv0 : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hv x hx
    exact Or.inr (Or.inl (hu0.trans hv0.symm))
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

private theorem isStrictTotalOrder_of {β : Type*} {r : β → β → Prop}
    (hirr : ∀ a, ¬ r a a) (htr : ∀ a b c, r a b → r b c → r a c)
    (htri : ∀ a b, r a b ∨ a = b ∨ r b a) : IsStrictTotalOrder β r where
  irrefl := hirr
  trans := htr
  trichotomous a b h1 h2 := (htri a b).resolve_left h1 |>.resolve_right h2

theorem isStrictTotalOrder_deletionLTOfSet (s : Finset α) :
    IsStrictTotalOrder {w : List α // ∀ x ∈ w, x ∈ s} (fun u v ↦ deletionLTOfSet s u.1 v.1) :=
  isStrictTotalOrder_of (fun u ↦ deletionLTOfSet_irrefl s u.1)
    (fun _ _ _ ↦ deletionLTOfSet_trans s)
    (fun u v ↦ (deletionLTOfSet_trichotomous s u.2 v.2).imp id (Or.imp_left Subtype.ext))

@[instance_reducible]
instance instDecidableRelDeletionLTOfSet (s : Finset α) : DecidableRel (deletionLTOfSet s) :=
  fun u v ↦
    if hs : s.Nonempty then
      @decidable_of_iff' _ _ (deletionLTOfSet_iff_shortlex hs u v)
        (let _ := instDecidableRelDeletionLTOfSet (s.erase (s.max' hs))
        decidable_of_iff' _ List.shortlex_def)
    else
      isFalse (by rw [Finset.not_nonempty_iff_eq_empty.mp hs]; exact not_deletionLTOfSet_empty u v)
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

theorem deletionLTOfSet_nil_iff (s : Finset α) (w : List α) :
    deletionLTOfSet s [] w ↔ ∃ x ∈ w, x ∈ s := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    rw [deletionLTOfSet_iff_shortlex hs]
    by_cases hm : m ∈ w
    · exact ⟨fun _ ↦ ⟨m, hm, Finset.max'_mem s hs⟩,
        fun _ ↦ List.Shortlex.of_length_lt (by simpa using List.count_pos_iff.mpr hm)⟩
    · rw [deletionSeq_nil, deletionSeq_eq_singleton_of_notMem hm, List.shortlex_singleton_iff,
        deletionLTOfSet_nil_iff (s.erase m) w]
      exact ⟨fun ⟨x, hx, hxs⟩ ↦ ⟨x, hx, Finset.mem_of_mem_erase hxs⟩,
        fun ⟨x, hx, hxs⟩ ↦ ⟨x, hx, Finset.mem_erase.mpr ⟨fun e ↦ hm (e ▸ hx), hxs⟩⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

@[simp]
theorem not_deletionLTOfSet_nil_right (s : Finset α) (w : List α) : ¬ deletionLTOfSet s w [] := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    rw [deletionLTOfSet_iff_shortlex hs, List.shortlex_def]
    rintro (hlt | ⟨hlen, hlex⟩)
    · simp at hlt
    · have hm : m ∉ w := by simpa [List.count_eq_zero] using hlen
      rw [deletionSeq_nil, deletionSeq_eq_singleton_of_notMem hm] at hlex
      cases hlex with
      | rel h => exact not_deletionLTOfSet_nil_right (s.erase m) w h
      | cons h => cases h
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; exact not_deletionLTOfSet_empty w []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

private lemma list_lex_cons_cons {β : Type*} {r : β → β → Prop} {a b : β} {as bs : List β} :
    List.Lex r (a :: as) (b :: bs) ↔ r a b ∨ (a = b ∧ List.Lex r as bs) :=
  ⟨fun h ↦ by
    cases h with
    | rel h => exact Or.inl h
    | cons h => exact Or.inr ⟨rfl, h⟩,
   by
    rintro (h | ⟨rfl, h⟩)
    · exact .rel h
    · exact .cons h⟩

private theorem list_lex_map_iff {β γ : Type*} {r : β → β → Prop} {r' : γ → γ → Prop}
    {f : β → γ} (hinj : Function.Injective f) (hf : ∀ x y, r' (f x) (f y) ↔ r x y) :
    ∀ a b : List β, List.Lex r' (a.map f) (b.map f) ↔ List.Lex r a b
  | [], [] => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | [], _ :: _ => ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | _ :: _, [] => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | a :: as, b :: bs => by
    rw [List.map_cons, List.map_cons, list_lex_cons_cons, list_lex_cons_cons, hf, hinj.eq_iff,
      list_lex_map_iff hinj hf as bs]

@[simp, grind =]
theorem deletionLTOfSet_map {ι : Type*} [LinearOrder ι] (f : ι ↪o α)
    (s : Finset ι) (u v : List ι) :
    deletionLTOfSet (s.map f.toEmbedding) (u.map f) (v.map f) ↔ deletionLTOfSet s u v := by
  by_cases hs : s.Nonempty
  · have hsf : (s.map f.toEmbedding).Nonempty :=
      ⟨f hs.choose, Finset.mem_map_of_mem _ hs.choose_spec⟩
    have hmax : (s.map f.toEmbedding).max' hsf = f (s.max' hs) := by
      refine (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_map_of_mem _ (Finset.max'_mem s hs),
        fun b hb ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb; exact f.monotone (Finset.le_max' s y hy)
    have herase : (s.map f.toEmbedding).erase (f (s.max' hs)) =
        (s.erase (s.max' hs)).map f.toEmbedding := by
      ext x; simp only [Finset.mem_erase, Finset.mem_map]
      exact ⟨fun ⟨h, y, hy, e⟩ ↦ ⟨y, ⟨fun eq ↦ h (e ▸ congrArg f eq), hy⟩, e⟩,
        fun ⟨y, ⟨h, hy⟩, e⟩ ↦ ⟨fun eq ↦ h (f.injective (e ▸ eq)), y, hy, e⟩⟩
    rw [deletionLTOfSet_iff_shortlex hsf, deletionLTOfSet_iff_shortlex hs, hmax, herase,
      deletionSeq_map_of_injective f.injective, deletionSeq_map_of_injective f.injective]
    simp only [List.shortlex_def, List.length_map]
    exact or_congr_right (and_congr_right fun _ ↦
      list_lex_map_iff (List.map_injective_iff.mpr f.injective)
        (fun x y ↦ deletionLTOfSet_map f (s.erase (s.max' hs)) x y) _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp [deletionLTOfSet_empty]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

section FintypeOrder

variable [Fintype α]

/-- The deletion order `<_Δ` on `List α` for a finite linearly ordered alphabet `α`. -/
def deletionLT (u v : List α) : Prop := deletionLTOfSet Finset.univ u v

/-- The reflexive closure `≤_Δ` of the deletion order on `List α`. -/
def deletionLE (u v : List α) : Prop := deletionLT u v ∨ u = v

theorem deletionLT_def (u v : List α) : deletionLT u v = deletionLTOfSet Finset.univ u v := by
  simp [deletionLT]

theorem deletionLT_iff_ofSet (u v : List α) :
    deletionLT u v ↔ deletionLTOfSet Finset.univ u v := by rw [deletionLT_def]

theorem deletionLT_irrefl (u : List α) : ¬ deletionLT u u := deletionLTOfSet_irrefl Finset.univ u

theorem deletionLT_trans {u v w : List α} : deletionLT u v → deletionLT v w → deletionLT u w :=
  deletionLTOfSet_trans Finset.univ

theorem deletionLT_asymm {u v : List α} : deletionLT u v → ¬ deletionLT v u :=
  deletionLTOfSet_asymm Finset.univ

theorem deletionLT_trichotomous (u v : List α) : deletionLT u v ∨ u = v ∨ deletionLT v u :=
  deletionLTOfSet_trichotomous Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)

theorem ne_of_deletionLT {u v : List α} (h : deletionLT u v) : u ≠ v := by
  rintro rfl; exact deletionLT_irrefl u h

instance isStrictTotalOrder_deletionLT : IsStrictTotalOrder (List α) deletionLT :=
  isStrictTotalOrder_of deletionLT_irrefl (fun _ _ _ ↦ deletionLT_trans) deletionLT_trichotomous

instance instDecidableRelDeletionLT : DecidableRel (deletionLT (α := α)) :=
  fun u v ↦ decidable_of_iff' _ (deletionLT_iff_ofSet u v)

@[simp]
theorem deletionLT_nil_iff (w : List α) : deletionLT [] w ↔ w ≠ [] := by
  cases w <;> simp [deletionLT_iff_ofSet, deletionLTOfSet_nil_iff]

@[simp]
theorem not_deletionLT_nil_right (w : List α) : ¬ deletionLT w [] :=
  not_deletionLTOfSet_nil_right Finset.univ w

@[simp, grind =]
theorem deletionLT_singleton_iff (a b : α) : deletionLT [a] [b] ↔ a < b := by
  rw [deletionLT_iff_ofSet, deletionLTOfSet_eq_subset Finset.univ {a, b} (Finset.subset_univ _)
    (by simp) (by simp)]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [deletionLTOfSet_iff_shortlex (Finset.insert_nonempty _ _), Finset.max'_pair,
      max_eq_right hab.le, deletionSeq_eq_singleton_of_notMem (by simp [hab.ne']),
      deletionSeq_cons_self, deletionSeq_nil]
    exact ⟨fun _ ↦ hab, fun _ ↦ List.Shortlex.of_length_lt (by simp)⟩
  · simp [deletionLTOfSet_irrefl]
  · rw [deletionLTOfSet_iff_shortlex (Finset.insert_nonempty _ _), Finset.max'_pair,
      max_eq_left hba.le, deletionSeq_cons_self, deletionSeq_nil,
      deletionSeq_eq_singleton_of_notMem (by simp [hba.ne'])]
    refine ⟨fun h ↦ ?_, fun hab ↦ absurd hab hba.asymm⟩
    rcases List.shortlex_def.mp h with hlt | ⟨hlen, _⟩ <;> simp at *

@[simp, grind =]
theorem deletionLT_map_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι ↪o α) (u v : List ι) : deletionLT (u.map f) (v.map f) ↔ deletionLT u v := by
  have hmem : ∀ w : List ι, ∀ x ∈ w.map f, x ∈ Finset.univ.map f.toEmbedding := fun w x hx ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact Finset.mem_map_of_mem _ (Finset.mem_univ y)
  rw [deletionLT_iff_ofSet, deletionLT_iff_ofSet,
    deletionLTOfSet_eq_subset Finset.univ (Finset.univ.map f.toEmbedding) (Finset.subset_univ _)
      (hmem u) (hmem v)]
  exact deletionLTOfSet_map f Finset.univ u v

theorem deletionLT_mono_subset {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι ↪o α) {u v : List ι} (h : deletionLT u v) : deletionLT (u.map f) (v.map f) :=
  (deletionLT_map_iff f u v).mpr h

theorem deletionLE_def (u v : List α) : deletionLE u v = (deletionLT u v ∨ u = v) := by
  simp [deletionLE]

theorem deletionLE_iff_lt_or_eq (u v : List α) : deletionLE u v ↔ deletionLT u v ∨ u = v := by
  rw [deletionLE_def]

@[simp] theorem deletionLE_refl (u : List α) : deletionLE u u := by
  rw [deletionLE_def]; exact Or.inr rfl

theorem deletionLE_of_lt {u v : List α} (h : deletionLT u v) : deletionLE u v :=
  (deletionLE_iff_lt_or_eq u v).mpr (Or.inl h)

theorem deletionLE_trans {u v w : List α} (h1 : deletionLE u v) (h2 : deletionLE v w) :
    deletionLE u w := by
  rw [deletionLE_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · exact Or.inl (deletionLT_trans h1 h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr rfl

theorem deletionLE_antisymm {u v : List α} (h1 : deletionLE u v) (h2 : deletionLE v u) :
    u = v := by
  rw [deletionLE_iff_lt_or_eq] at h1 h2
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2 (deletionLT_asymm h1)
  · exact h2.symm
  · rfl
  · rfl

theorem deletionLE_total (u v : List α) : deletionLE u v ∨ deletionLE v u := by
  rcases deletionLT_trichotomous u v with h | rfl | h
  · exact Or.inl (deletionLE_of_lt h)
  · exact Or.inl (deletionLE_refl u)
  · exact Or.inr (deletionLE_of_lt h)

theorem not_deletionLT_of_le {u v : List α} (h : deletionLE u v) : ¬ deletionLT v u := by
  rcases (deletionLE_iff_lt_or_eq u v).mp h with h | rfl
  · exact deletionLT_asymm h
  · exact deletionLT_irrefl u

theorem deletionLT_of_not_le {u v : List α} (h : ¬ deletionLE u v) : deletionLT v u := by
  rcases deletionLT_trichotomous u v with hlt | heq | hlt
  · exact absurd (deletionLE_of_lt hlt) h
  · exact absurd (heq ▸ deletionLE_refl u) h
  · exact hlt

theorem deletionLE_iff_not_lt (u v : List α) : deletionLE u v ↔ ¬ deletionLT v u :=
  ⟨not_deletionLT_of_le, fun h ↦ by
    rcases deletionLE_total u v with hle | hle
    · exact hle
    · rcases (deletionLE_iff_lt_or_eq v u).mp hle with hlt | rfl
      · exact absurd hlt h
      · exact deletionLE_refl v⟩

instance instDecidableRelDeletionLE : DecidableRel (deletionLE (α := α)) :=
  fun u v ↦ decidable_of_iff' _ (deletionLE_iff_lt_or_eq u v)

end FintypeOrder

end DeletionOrder

/-! ### Greedy decomposition `overlineDelta`, `tauStep`, `deltaRemainder`, and `deltaPart` -/

section DeltaDecomposition

private theorem flatten_map_append_singleton {β : Type*} (a : β) :
    ∀ l : List (List β), l ≠ [] →
      (l.map (· ++ [a])).flatten = List.intercalate [a] l ++ [a]
  | [], h => absurd rfl h
  | [b], _ => by simp [List.intercalate]
  | b :: c :: cs, _ => by
    have ih := flatten_map_append_singleton a (c :: cs) (List.cons_ne_nil _ _)
    rw [List.map_cons, List.flatten_cons, ih,
      intercalate_cons_of_ne_nil [a] b (List.cons_ne_nil c cs), List.append_assoc]
    simp

section Decidable

variable {α : Type*} [DecidableEq α]

/-- `overlineDelta a w` (`\overline{\delta_a}(w)`) is the prefix of `w` up to and including its
last occurrence of `a`, or `[]` when `a ∉ w`. -/
def overlineDelta (a : α) : List α → List α
  | [] => []
  | x :: xs => if a ∈ xs then x :: overlineDelta a xs else if x = a then [a] else []

/-- `tauStep a w` (`\tau_a(w)`) is the suffix of `w` strictly after its last occurrence of `a`. -/
def tauStep (a : α) : List α → List α
  | [] => []
  | x :: xs => if a ∈ xs then tauStep a xs else if x = a then xs else x :: xs

theorem overlineDelta_def (a : α) (w : List α) :
    overlineDelta a w = match w with
      | [] => []
      | x :: xs => if a ∈ xs then x :: overlineDelta a xs else if x = a then [a] else [] := by
  cases w <;> simp [overlineDelta]

theorem tauStep_def (a : α) (w : List α) :
    tauStep a w = match w with
      | [] => []
      | x :: xs => if a ∈ xs then tauStep a xs else if x = a then xs else x :: xs := by
  cases w <;> simp [tauStep]

@[simp, grind =] theorem overlineDelta_nil (a : α) : overlineDelta a [] = [] := by
  simp [overlineDelta]

@[simp, grind =] theorem tauStep_nil (a : α) : tauStep a [] = [] := by simp [tauStep]

theorem overlineDelta_cons (a x : α) (xs : List α) :
    overlineDelta a (x :: xs) =
      if a ∈ xs then x :: overlineDelta a xs else if x = a then [a] else [] := by
  simp [overlineDelta]

theorem tauStep_cons (a x : α) (xs : List α) :
    tauStep a (x :: xs) =
      if a ∈ xs then tauStep a xs else if x = a then xs else x :: xs := by simp [tauStep]

@[simp] theorem overlineDelta_cons_of_mem {a x : α} {xs : List α} (h : a ∈ xs) :
    overlineDelta a (x :: xs) = x :: overlineDelta a xs := by simp [overlineDelta_cons, h]

@[simp] theorem overlineDelta_cons_self_of_notMem {a : α} {xs : List α} (h : a ∉ xs) :
    overlineDelta a (a :: xs) = [a] := by simp [overlineDelta_cons, h]

@[simp] theorem tauStep_cons_of_mem {a x : α} {xs : List α} (h : a ∈ xs) :
    tauStep a (x :: xs) = tauStep a xs := by simp [tauStep_cons, h]

@[simp] theorem tauStep_cons_self_of_notMem {a : α} {xs : List α} (h : a ∉ xs) :
    tauStep a (a :: xs) = xs := by simp [tauStep_cons, h]

theorem overlineDelta_of_notMem {a : α} : ∀ {w : List α}, a ∉ w → overlineDelta a w = []
  | [], _ => overlineDelta_nil a
  | x :: xs, h => by
    simp [overlineDelta_cons, show a ∉ xs from fun h' ↦ h (List.mem_cons_of_mem x h'),
      show x ≠ a from fun h' ↦ h (by simp [h'])]

theorem tauStep_of_notMem {a : α} : ∀ {w : List α}, a ∉ w → tauStep a w = w
  | [], _ => tauStep_nil a
  | x :: xs, h => by
    simp [tauStep_cons, show a ∉ xs from fun h' ↦ h (List.mem_cons_of_mem x h'),
      show x ≠ a from fun h' ↦ h (by simp [h'])]

@[simp, grind =]
theorem overlineDelta_append_tauStep (a : α) : ∀ w : List α, overlineDelta a w ++ tauStep a w = w
  | [] => by simp
  | x :: xs => by
    rw [overlineDelta_cons, tauStep_cons]; split_ifs with h1 h2
    · simp [overlineDelta_append_tauStep a xs]
    · simp [h2]
    · rfl

@[simp]
theorem notMem_tauStep (a : α) : ∀ w : List α, a ∉ tauStep a w
  | [] => by simp
  | x :: xs => by
    rw [tauStep_cons]; split_ifs with h1 h2
    · exact notMem_tauStep a xs
    · exact h1
    · simp [Ne.symm h2, h1]

theorem mem_of_mem_overlineDelta {a : α} {w : List α} {x : α} (hx : x ∈ overlineDelta a w) :
    x ∈ w := by rw [← overlineDelta_append_tauStep a w]; exact List.mem_append_left _ hx

theorem mem_of_mem_tauStep {a : α} {w : List α} {x : α} (hx : x ∈ tauStep a w) : x ∈ w := by
  rw [← overlineDelta_append_tauStep a w]; exact List.mem_append_right _ hx

@[simp, grind =]
theorem overlineDelta_eq_nil_iff (a : α) (w : List α) : overlineDelta a w = [] ↔ a ∉ w := by
  refine ⟨fun h ha ↦ ?_, overlineDelta_of_notMem⟩
  have h1 := overlineDelta_append_tauStep a w
  rw [h, List.nil_append] at h1; exact notMem_tauStep a w (h1.symm ▸ ha)

private theorem overlineDelta_eq_append_singleton {a : α} :
    ∀ {w : List α}, a ∈ w → ∃ u : List α, overlineDelta a w = u ++ [a]
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hxs : a ∈ xs
    · obtain ⟨u, hu⟩ := overlineDelta_eq_append_singleton hxs
      exact ⟨x :: u, by simp [hxs, hu]⟩
    · obtain rfl : a = x := (List.mem_cons.mp h).resolve_right hxs
      exact ⟨[], by simp [hxs]⟩

private theorem deletionSeq_of_mem {a : α} {w : List α} (haw : a ∈ w) :
    ∃ u : List α, overlineDelta a w = u ++ [a] ∧
      deletionSeq a w = deletionSeq a u ++ [tauStep a w] := by
  obtain ⟨u, hu⟩ := overlineDelta_eq_append_singleton haw
  refine ⟨u, hu, ?_⟩
  have hw : w = u ++ a :: tauStep a w := by
    conv_lhs =>
      rw [← overlineDelta_append_tauStep a w, hu, List.append_assoc, List.singleton_append]
  conv_lhs => rw [hw, deletionSeq_append_cons_self,
    deletionSeq_eq_singleton_of_notMem (notMem_tauStep a w)]

theorem tauStep_eq_getLast_deletionSeq (a : α) (w : List α) :
    tauStep a w = (deletionSeq a w).getLast (deletionSeq_ne_nil a w) := by
  by_cases haw : a ∈ w
  · obtain ⟨u, _, hds⟩ := deletionSeq_of_mem haw; simp [hds]
  · simp [tauStep_of_notMem haw, deletionSeq_eq_singleton_of_notMem haw]

theorem overlineDelta_eq_flatten_deletionSeq (a : α) (w : List α) :
    overlineDelta a w = ((deletionSeq a w).dropLast.map (· ++ [a])).flatten := by
  by_cases haw : a ∈ w
  · obtain ⟨u, hu, hds⟩ := deletionSeq_of_mem haw
    rw [hds, List.dropLast_concat, flatten_map_append_singleton a _ (deletionSeq_ne_nil a u),
      intercalate_deletionSeq, hu]
  · simp [overlineDelta_of_notMem haw, deletionSeq_eq_singleton_of_notMem haw]

theorem deletionSeq_overlineDelta (a : α) (w : List α) :
    deletionSeq a (overlineDelta a w) = (deletionSeq a w).dropLast ++ [[]] := by
  by_cases haw : a ∈ w
  · obtain ⟨u, hu, hds⟩ := deletionSeq_of_mem haw
    rw [hu, deletionSeq_append_singleton_eq, hds, List.dropLast_concat]
  · simp [overlineDelta_of_notMem haw, deletionSeq_eq_singleton_of_notMem haw]

@[grind =]
theorem lambdaCount_overlineDelta (a : α) (w : List α) :
    lambdaCount a (overlineDelta a w) = lambdaCount a w := by
  rw [lambdaCount_def, lambdaCount_def, deletionSeq_overlineDelta, List.length_append,
    List.length_dropLast, List.length_singleton]
  have := List.length_pos_of_ne_nil (deletionSeq_ne_nil a w); omega

@[simp, grind =]
theorem count_overlineDelta (a : α) (w : List α) :
    (overlineDelta a w).count a = w.count a := by
  have h := lambdaCount_overlineDelta a w
  simp only [lambdaCount_eq] at h
  omega

@[simp, grind =]
theorem overlineDelta_overlineDelta (a : α) (w : List α) :
    overlineDelta a (overlineDelta a w) = overlineDelta a w := by
  have h1 := overlineDelta_eq_flatten_deletionSeq a (overlineDelta a w)
  have h2 := overlineDelta_eq_flatten_deletionSeq a w
  rw [deletionSeq_overlineDelta, List.dropLast_concat] at h1; exact h1.trans h2.symm

@[simp, grind =]
theorem tauStep_overlineDelta (a : α) (w : List α) : tauStep a (overlineDelta a w) = [] := by
  rw [tauStep_eq_getLast_deletionSeq]; simp [deletionSeq_overlineDelta]

@[simp, grind =]
theorem overlineDelta_tauStep (a : α) (w : List α) : overlineDelta a (tauStep a w) = [] :=
  overlineDelta_of_notMem (notMem_tauStep a w)

@[simp, grind =]
theorem tauStep_tauStep (a : α) (w : List α) : tauStep a (tauStep a w) = tauStep a w :=
  tauStep_of_notMem (notMem_tauStep a w)

@[simp, grind =]
theorem overlineDelta_append_self (a : α) :
    ∀ u v : List α, overlineDelta a (u ++ a :: v) = u ++ a :: overlineDelta a v
  | [], v => by by_cases hv : a ∈ v <;> simp [hv, overlineDelta_of_notMem]
  | x :: xs, v => by
    rw [List.cons_append, overlineDelta_cons_of_mem (by simp), overlineDelta_append_self a xs v,
      List.cons_append]

theorem overlineDelta_append_of_notMem (a : α) :
    ∀ (u : List α) {v : List α}, a ∉ v → overlineDelta a (u ++ v) = overlineDelta a u
  | [], v, hv => by simp [overlineDelta_of_notMem hv]
  | x :: xs, v, hv => by
    by_cases hmem : a ∈ xs <;>
      simp [overlineDelta_cons, hmem, hv, overlineDelta_append_of_notMem a xs hv]

@[simp, grind =]
theorem tauStep_append_self (a : α) :
    ∀ u v : List α, tauStep a (u ++ a :: v) = tauStep a v
  | [], v => by by_cases hv : a ∈ v <;> simp [hv, tauStep_of_notMem]
  | x :: xs, v => by
    rw [List.cons_append, tauStep_cons_of_mem (by simp), tauStep_append_self a xs v]

theorem tauStep_append_of_notMem (a : α) :
    ∀ (u : List α) {v : List α}, a ∉ v → tauStep a (u ++ v) = tauStep a u ++ v
  | [], v, hv => by simp [tauStep_of_notMem hv]
  | x :: xs, v, hv => by
    by_cases hmem : a ∈ xs <;> by_cases hx : x = a <;>
      simp [tauStep_cons, hmem, hx, hv, tauStep_append_of_notMem a xs hv]

end Decidable

section LinearOrderDelta

variable {α : Type*} [LinearOrder α]

/-- `deltaRemainder k w` is the longest suffix of `w` all of whose letters are `≤ k`. -/
def deltaRemainder (k : α) : List α → List α
  | [] => []
  | x :: xs => if ∀ y ∈ x :: xs, y ≤ k then x :: xs else deltaRemainder k xs

/-- `deltaPart k w` (`δ_k(w)` in the paper) is `overlineDelta k (deltaRemainder k w)`. -/
def deltaPart (k : α) (w : List α) : List α := overlineDelta k (deltaRemainder k w)

theorem deltaRemainder_def (k : α) (w : List α) :
    deltaRemainder k w = match w with
      | [] => []
      | x :: xs => if ∀ y ∈ x :: xs, y ≤ k then x :: xs else deltaRemainder k xs := by
  cases w <;> simp [deltaRemainder]

theorem deltaPart_def (k : α) (w : List α) :
    deltaPart k w = overlineDelta k (deltaRemainder k w) := by simp [deltaPart]

@[simp, grind =] theorem deltaRemainder_nil (k : α) : deltaRemainder k [] = [] := by
  simp [deltaRemainder]

@[simp, grind =] theorem deltaPart_nil (k : α) : deltaPart k [] = [] := by simp [deltaPart]

theorem deltaRemainder_cons (k x : α) (xs : List α) :
    deltaRemainder k (x :: xs) =
      if ∀ y ∈ x :: xs, y ≤ k then x :: xs else deltaRemainder k xs := by simp [deltaRemainder]

theorem deltaRemainder_of_forall_le {k : α} :
    ∀ {w : List α}, (∀ x ∈ w, x ≤ k) → deltaRemainder k w = w
  | [], _ => deltaRemainder_nil k
  | x :: xs, h => by rw [deltaRemainder_cons, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem mem_deltaRemainder_le {k : α} :
    ∀ {w : List α} {x : α}, x ∈ deltaRemainder k w → x ≤ k
  | [], _, hx => by simp at hx
  | _ :: ys, x, hx => by
    rw [deltaRemainder_cons] at hx; split_ifs at hx with h
    · exact h x hx
    · exact mem_deltaRemainder_le hx

theorem deltaRemainder_isSuffix (k : α) : ∀ w : List α, deltaRemainder k w <:+ w
  | [] => ⟨[], rfl⟩
  | x :: xs => by
    rw [deltaRemainder_cons]; split_ifs
    · exact List.suffix_rfl
    · exact (deltaRemainder_isSuffix k xs).trans (List.suffix_cons x xs)

theorem mem_of_mem_deltaRemainder {k : α} {w : List α} {x : α} (hx : x ∈ deltaRemainder k w) :
    x ∈ w := (deltaRemainder_isSuffix k w).mem hx

private theorem deltaRemainder_append_cons_of_lt {k x : α} (hx : k < x) :
    ∀ u v : List α, deltaRemainder k (u ++ x :: v) = deltaRemainder k v
  | [], v => by
    rw [List.nil_append, deltaRemainder_cons,
      ite_eq_right_iff.mpr fun h ↦ absurd (h x List.mem_cons_self) hx.not_ge]
  | _ :: ys, v => by
    rw [List.cons_append, deltaRemainder_cons,
      ite_eq_right_iff.mpr fun h ↦ absurd (h x (by simp)) hx.not_ge]
    exact deltaRemainder_append_cons_of_lt hx ys v

theorem deltaRemainder_tauStep_of_lt {k a : α} (hka : k < a) (w : List α) :
    deltaRemainder k (tauStep a w) = deltaRemainder k w := by
  by_cases haw : a ∈ w
  · obtain ⟨u, hu⟩ := overlineDelta_eq_append_singleton haw
    have hw : w = u ++ a :: tauStep a w := by
      conv_lhs =>
        rw [← overlineDelta_append_tauStep a w, hu, List.append_assoc, List.singleton_append]
    conv_rhs => rw [hw, deltaRemainder_append_cons_of_lt hka u (tauStep a w)]
  · rw [tauStep_of_notMem haw]

private theorem foldl_tauStep_eq_deltaRemainder {k : α} :
    ∀ {l : List α} (w : List α), (∀ a ∈ l, k < a) → (∀ x ∈ w, k < x → x ∈ l) →
      l.foldl (fun u a ↦ tauStep a u) w = deltaRemainder k w
  | [], w, _, hl₂ => by
    simp only [List.foldl_nil]
    refine (deltaRemainder_of_forall_le fun x hx ↦ ?_).symm
    by_contra! hkx; simpa using hl₂ x hx hkx
  | a :: l, w, hl₁, hl₂ => by
    simp only [List.foldl_cons]
    have hl₂' : ∀ x ∈ tauStep a w, k < x → x ∈ l := fun x hx hkx ↦
      (List.mem_cons.mp (hl₂ x (mem_of_mem_tauStep hx) hkx)).resolve_left
        (fun e ↦ notMem_tauStep a w (e ▸ hx))
    rw [foldl_tauStep_eq_deltaRemainder (tauStep a w)
      (fun b hb ↦ hl₁ b (List.mem_cons_of_mem a hb)) hl₂',
      deltaRemainder_tauStep_of_lt (hl₁ a List.mem_cons_self) w]

omit [LinearOrder α] in
private theorem foldl_reverse_eq_foldr {β : Type*} (f : β → List α → List α) :
    ∀ (l : List β) (w : List α), l.reverse.foldl (fun u a ↦ f a u) w = l.foldr f w
  | [], _ => by simp
  | a :: l, w => by simp [foldl_reverse_eq_foldr f l w]

theorem deltaRemainder_eq_foldr_tauStep [Fintype α] (k : α) (w : List α) :
    deltaRemainder k w = ((Finset.univ.filter (k < ·)).sort (· ≤ ·)).foldr tauStep w := by
  rw [← foldl_reverse_eq_foldr]
  refine (foldl_tauStep_eq_deltaRemainder w ?_ ?_).symm
  · intro a ha; rw [List.mem_reverse, Finset.mem_sort] at ha; exact (Finset.mem_filter.mp ha).2
  · intro _ _ hkx
    rw [List.mem_reverse, Finset.mem_sort]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩

theorem deltaPart_of_forall_le {k : α} {w : List α} (h : ∀ x ∈ w, x ≤ k) :
    deltaPart k w = overlineDelta k w := by rw [deltaPart_def, deltaRemainder_of_forall_le h]

theorem deltaPart_max [Fintype α] [Nonempty α] (w : List α) :
    deltaPart (Finset.univ.max' Finset.univ_nonempty) w =
      overlineDelta (Finset.univ.max' Finset.univ_nonempty) w :=
  deltaPart_of_forall_le fun x _ ↦ Finset.le_max' Finset.univ x (Finset.mem_univ x)

theorem mem_deltaPart_le {k : α} {w : List α} {x : α} (hx : x ∈ deltaPart k w) : x ≤ k := by
  rw [deltaPart_def] at hx; exact mem_deltaRemainder_le (mem_of_mem_overlineDelta hx)

theorem deltaPart_append_tauStep_deltaRemainder (k : α) (w : List α) :
    deltaPart k w ++ tauStep k (deltaRemainder k w) = deltaRemainder k w := by
  rw [deltaPart_def, overlineDelta_append_tauStep]

theorem flatten_map_deltaPart_of_subset (s : Finset α) (w : List α) (hw : ∀ x ∈ w, x ∈ s) :
    ((s.sort (· ≥ ·)).map (fun k ↦ deltaPart k w)).flatten = w := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs; let s' := s.erase m
    have hsort : s.sort (· ≥ ·) = m :: s'.sort (· ≥ ·) := by
      conv_lhs => rw [← Finset.insert_erase (Finset.max'_mem s hs)]
      exact Finset.sort_insert (· ≥ ·)
        (fun b hb ↦ Finset.le_max' s b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase m s)
    have htau : ∀ x ∈ tauStep m w, x ∈ s' := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun e ↦ notMem_tauStep m w (e ▸ hx), hw x (mem_of_mem_tauStep hx)⟩
    have hcongr : (s'.sort (· ≥ ·)).map (fun k ↦ deltaPart k w) =
        (s'.sort (· ≥ ·)).map (fun k ↦ deltaPart k (tauStep m w)) :=
      List.map_congr_left fun k hk ↦ by
        rw [Finset.mem_sort] at hk
        rw [deltaPart_def, deltaPart_def,
          deltaRemainder_tauStep_of_lt (Finset.lt_max'_of_mem_erase_max' s hs hk)]
    rw [hsort, List.map_cons, List.flatten_cons, hcongr,
      flatten_map_deltaPart_of_subset s' (tauStep m w) htau,
      deltaPart_of_forall_le (fun x hx ↦ Finset.le_max' s x (hw x hx)),
      overlineDelta_append_tauStep]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    have : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hw x hx
    subst this; simp
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

@[simp]
theorem flatten_map_deltaPart [Fintype α] (w : List α) :
    ((Finset.univ.sort (· ≥ ·)).map (fun k ↦ deltaPart k w)).flatten = w :=
  flatten_map_deltaPart_of_subset Finset.univ w fun _ _ ↦ Finset.mem_univ _

end LinearOrderDelta

end DeltaDecomposition

/-! ### Examples from Section 2 -/

section Examples

/-- Example 2.1 (`Table 1`): deletion sequences of `u`, `v`, `w` on `Fin 3` (`a_i ↦ i - 1`). -/
theorem example_deletionSequences :
    let u : List (Fin 3) := [0, 1, 2, 0, 1, 1]
    let v : List (Fin 3) := [0, 1, 2, 1, 0]
    let w : List (Fin 3) := [2, 2]
    deletionSeq 2 u = [[0, 1], [0, 1, 1]] ∧ deletionSeq 1 u = [[0], [2, 0], [], []] ∧
    deletionSeq 0 u = [[], [1, 2], [1, 1]] ∧ deletionSeq 2 v = [[0, 1], [1, 0]] ∧
    deletionSeq 1 v = [[0], [2], [0]] ∧ deletionSeq 0 v = [[], [1, 2, 1], []] ∧
    deletionSeq 2 w = [[], [], []] ∧ deletionSeq 1 w = [[2, 2]] ∧
    deletionSeq 0 w = [[2, 2]] := by simp [deletionSeq]

/-- Example 2.2: `v <_Δ u <_Δ w` for `u`, `v`, `w` on `Fin 3`. -/
theorem example_deletionOrder :
    let u : List (Fin 3) := [0, 1, 2, 0, 1, 1]
    let v : List (Fin 3) := [0, 1, 2, 1, 0]
    let w : List (Fin 3) := [2, 2]
    deletionLT v u ∧ deletionLT u w := by
  have hmax3 : (Finset.univ : Finset (Fin 3)).max' Finset.univ_nonempty = 2 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Nat.lt_succ_iff.mp b.isLt⟩
  have her3 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by ext x; fin_cases x <;> simp
  have hmax2 : ({0, 1} : Finset (Fin 3)).max' (Finset.insert_nonempty _ _) = 1 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨by simp, by simp⟩
  have her2 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by ext x; fin_cases x <;> simp
  refine ⟨?_, ?_⟩
  · rw [deletionLT_iff_ofSet, deletionLTOfSet_iff_shortlex Finset.univ_nonempty, hmax3, her3]
    refine List.Shortlex.of_lex (by simp [deletionSeq]) ?_
    simp only [deletionSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine List.Lex.cons (List.Lex.rel ?_)
    rw [deletionLTOfSet_iff_shortlex (Finset.insert_nonempty _ _), hmax2, her2]
    exact List.Shortlex.of_length_lt (by simp [deletionSeq])
  · rw [deletionLT_iff_ofSet, deletionLTOfSet_iff_shortlex Finset.univ_nonempty, hmax3]
    exact List.Shortlex.of_length_lt (by simp [deletionSeq])

/-- Example 2.3: the `δ_k` decomposition of `u`, `v`, `w` on `Fin 3`. -/
theorem example_deltas :
    let u : List (Fin 3) := [0, 1, 2, 0, 1, 1]
    let v : List (Fin 3) := [0, 1, 2, 1, 0]
    let w : List (Fin 3) := [2, 2]
    deltaPart 2 u = [0, 1, 2] ∧ deltaPart 1 u = [0, 1, 1] ∧ deltaPart 0 u = [] ∧
    deltaPart 2 v = [0, 1, 2] ∧ deltaPart 1 v = [1] ∧ deltaPart 0 v = [0] ∧
    deltaPart 2 w = [2, 2] ∧ deltaPart 1 w = [] ∧ deltaPart 0 w = [] := by
  simp [deltaPart, deltaRemainder, overlineDelta]

end Examples

end Papers.arxiv_2407_07881
