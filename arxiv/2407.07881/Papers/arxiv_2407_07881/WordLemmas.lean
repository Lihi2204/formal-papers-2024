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

public import Papers.arxiv_2407_07881.DeletionOrder

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.FinCases

/-!
# Auxiliary Lemmas on General Words in the Deletion Order

Formalization of Section 3 ("Auxiliary Lemmas on General Words") of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881`).

## Main declarations

* `Papers.arxiv_2407_07881.deletionLT_of_sublist_ne`:
  proper subwords are strictly smaller in `<_Δ` (Lemma `LemmaSubwords`).
* `Papers.arxiv_2407_07881.deletionLT_iff_deltaPart_tauStep`:
  delta-tau dichotomy `u <_Δ v ↔ δ_n(u) <_Δ δ_n(v) ∨ (δ_n(u) = δ_n(v) ∧ τ_n(u) <_Δ^{n-1} τ_n(v))`.
* `Papers.arxiv_2407_07881.deletionLT_append_singleton_iff`,
  `Papers.arxiv_2407_07881.deletionLT_cons_iff`:
  right and left cancellation / reductive order property.
* `Papers.arxiv_2407_07881.deletionLT_split_right_iff`:
  right-split comparison (`ua_i <_Δ va_j ↔ a_i < a_j ∨ (a_i = a_j ∧ u <_Δ v)`).
* `Papers.arxiv_2407_07881.alphaVec`, `Papers.arxiv_2407_07881.alphaLambdaVec`,
  `Papers.arxiv_2407_07881.deletionLT_split_left_tfae`:
  reverse-delta vector `α` and left-split TFAE equivalence (`Lemma 3.8`).
  Note that `alphaLambdaVec` implements the literal `λ_k(δ_k(w^{-1}))` formula of Definition 3.6
  while `alphaVec` implements the appearance-count convention matching the accompanying prose and
  Example 3.7; both induce the exact same `<_Lex` ordering.
-/

public section

namespace Papers.arxiv_2407_07881

/-! ### List helpers for Shortlex and Lex -/

private lemma list_lex_cons_cons {β : Type*} {r : β → β → Prop} {a b : β} {as bs : List β} :
    List.Lex r (a :: as) (b :: bs) ↔ r a b ∨ (a = b ∧ List.Lex r as bs) :=
  ⟨fun h ↦ by cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩,
   by
     rintro (h | ⟨rfl, h⟩)
     · exact .rel h
     · exact .cons h⟩

private theorem list_lex_replace_one {β : Type*} {r : β → β → Prop} {x y : β} (hxy : r x y) :
    ∀ (l₁ l₂ : List β), List.Lex r (l₁ ++ [x] ++ l₂) (l₁ ++ [y] ++ l₂)
  | [], _ => .rel hxy
  | _ :: xs, l₂ => .cons (list_lex_replace_one hxy xs l₂)

private theorem list_lex_concat_concat {β : Type*} {r : β → β → Prop} {x y : β} :
    ∀ {a b : List β}, a.length = b.length →
      (List.Lex r (a ++ [x]) (b ++ [y]) ↔ List.Lex r a b ∨ (a = b ∧ r x y))
  | [], [], _ => by simp [list_lex_cons_cons]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := by simpa using hlen
    rw [List.cons_append, List.cons_append, list_lex_cons_cons, list_lex_cons_cons,
      list_lex_concat_concat hlen']
    simp only [List.cons.injEq]
    tauto

private theorem list_lex_append_singleton_of_head {β : Type*} {r : β → β → Prop}
    {l₁ l₂ : List β} {a b : β}
    (hlen : l₁.length = l₂.length) (hlex : List.Lex r (l₁ ++ [a]) (l₂ ++ [b])) :
    List.Lex r l₁ l₂ ∨ l₁ = l₂ := by
  rcases (list_lex_concat_concat hlen).mp hlex with h | ⟨rfl, _⟩
  · exact Or.inl h
  · exact Or.inr rfl

private theorem list_shortlex_cons_cons_nil {β : Type*} {r : List β → List β → Prop}
    (hirr : ¬ r [] []) (a b : List (List β)) :
    List.Shortlex r (([] : List β) :: a) (([] : List β) :: b) ↔ List.Shortlex r a b := by
  simp [List.shortlex_def, list_lex_cons_cons, hirr]

private theorem list_lex_irrefl {β : Type*} {r : β → β → Prop}
    (hirr : ∀ x : β, ¬ r x x) : ∀ a : List β, ¬ List.Lex r a a
  | [], h => by cases h
  | x :: _, .rel hx => hirr x hx
  | _ :: xs, .cons hxs => list_lex_irrefl hirr xs hxs

private theorem dropLast_append_getLast! {β : Type*} [Inhabited β] :
    ∀ {l : List β}, l ≠ [] → l.dropLast ++ [l.getLast!] = l
  | [], h => absurd rfl h
  | [_], _ => by simp
  | _ :: y :: xs, _ => by simpa using dropLast_append_getLast! (List.cons_ne_nil y xs)

/-! ### Lemma 3.1: Proper subwords -/

section Subwords

variable {α : Type*} [LinearOrder α]

/-- Deleting any single letter produces a word strictly smaller in `deletionLTOfSet`. -/
theorem deletionLTOfSet_eraseIdx (s : Finset α) {w : List α} (hw : ∀ x ∈ w, x ∈ s)
    {i : ℕ} (hi : i < w.length) : deletionLTOfSet s (w.eraseIdx i) w := by
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm_def⟩ : ∃ m, m = s.max' hs := ⟨_, rfl⟩
    have hm_mem : m ∈ s := hm_def ▸ Finset.max'_mem s hs
    rw [deletionLTOfSet_iff_shortlex hs, ← hm_def]
    by_cases hwi : w[i] = m
    · refine List.Shortlex.of_length_lt ?_
      have hlen := length_deletionSeq_eraseIdx_of_eq hi hwi
      omega
    · obtain ⟨l₁, l₂, b, j, hj, h1, h2⟩ := deletionSeq_eraseIdx_of_ne hi hwi
      have hb_mem : b ∈ deletionSeq m w := by rw [h1]; simp
      have hbm : ∀ x ∈ b, x ∈ s.erase m := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun e ↦ notMem_of_mem_deletionSeq hb_mem (e ▸ hx),
          hw x (mem_of_mem_deletionSeq hb_mem hx)⟩
      have hrec : deletionLTOfSet (s.erase m) (b.eraseIdx j) b :=
        deletionLTOfSet_eraseIdx (s.erase m) hbm hj
      refine List.Shortlex.of_lex (by rw [h1, h2]; simp) ?_
      rw [h2, h1]
      exact list_lex_replace_one hrec l₁ l₂
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    have hw0 : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hw x hx
    subst hw0; simp at hi
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- Deleting any single letter produces a word strictly smaller in `<_Δ` (`[Fintype α]`). -/
theorem deletionLT_eraseIdx [Fintype α] {w : List α} {i : ℕ} (hi : i < w.length) :
    deletionLT (w.eraseIdx i) w := by
  rw [deletionLT_iff_ofSet]
  exact deletionLTOfSet_eraseIdx Finset.univ (fun _ _ ↦ Finset.mem_univ _) hi

private theorem sublist_eq_of_length {β : Type*} :
    ∀ {u v : List β}, u.Sublist v → u.length = v.length → u = v
  | _, _, .slnil, _ => rfl
  | _, _ :: _, .cons _ h, hlen => by
    have := h.length_le; simp only [List.length_cons] at hlen; omega
  | _ :: _, _ :: _, .cons_cons x h, hlen => by
    congr 1; exact sublist_eq_of_length h (by simpa using hlen)

private theorem exists_eraseIdx_sublist_of_sublist_ne {β : Type*} :
    ∀ {u v : List β}, u.Sublist v → u ≠ v → ∃ i < v.length, u.Sublist (v.eraseIdx i)
  | _, [], .slnil, hne => absurd rfl hne
  | _, x :: xs, hsub, hne => by
    cases hsub with
    | cons _ h => exact ⟨0, by simp, by simpa using h⟩
    | cons_cons x h =>
      have hne' : _ ≠ xs := fun heq ↦ hne (congrArg (x :: ·) heq)
      obtain ⟨i, hi, hsub'⟩ := exists_eraseIdx_sublist_of_sublist_ne h hne'
      exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi,
        by simpa using List.Sublist.cons_cons x hsub'⟩

/-- If `u` is a proper subword of `v` with letters in `s`, then `u <_Δ^s v`. -/
theorem deletionLTOfSet_of_sublist_ne (s : Finset α) {u v : List α}
    (hv : ∀ x ∈ v, x ∈ s) (hsub : u.Sublist v) (hne : u ≠ v) :
    deletionLTOfSet s u v := by
  have hlen : u.length < v.length :=
    Nat.lt_of_le_of_ne hsub.length_le fun h ↦ hne (sublist_eq_of_length hsub h)
  obtain ⟨i, hi, hsub'⟩ := exists_eraseIdx_sublist_of_sublist_ne hsub hne
  have hstep := deletionLTOfSet_eraseIdx s hv hi
  by_cases heq : u = v.eraseIdx i
  · exact heq ▸ hstep
  · have hmem' : ∀ x ∈ v.eraseIdx i, x ∈ s := fun x hx ↦
      hv x (List.mem_of_mem_eraseIdx hx)
    exact deletionLTOfSet_trans s
      (deletionLTOfSet_of_sublist_ne s hmem' hsub' heq) hstep
termination_by v.length
decreasing_by
  have := List.length_eraseIdx_of_lt hi
  omega

/-- Lemma 3.1 (`LemmaSubwords`): if `u` is a proper subword of `v`, then `u <_Δ v`. -/
theorem deletionLT_of_sublist_ne [Fintype α] {u v : List α}
    (hsub : u.Sublist v) (hne : u ≠ v) : deletionLT u v := by
  rw [deletionLT_iff_ofSet]
  exact deletionLTOfSet_of_sublist_ne Finset.univ (fun _ _ ↦ Finset.mem_univ _) hsub hne

/-- Any subword `u` of `v` satisfies `u ≤_Δ v`. -/
theorem deletionLE_of_sublist [Fintype α] {u v : List α} (hsub : u.Sublist v) :
    deletionLE u v := by
  by_cases h : u = v
  · exact (deletionLE_iff_lt_or_eq u v).mpr (Or.inr h)
  · exact deletionLE_of_lt (deletionLT_of_sublist_ne hsub h)

end Subwords

/-! ### Lemma 3.2: Delta-tau dichotomy -/

section DeltaDichotomy

variable {α : Type*} [LinearOrder α]

/-- Set-restricted delta-tau dichotomy at `m = s.max' hs`. -/
theorem deletionLTOfSet_iff_overlineDelta_tauStep {s : Finset α} (hs : s.Nonempty) (u v : List α) :
    deletionLTOfSet s u v ↔
      deletionLTOfSet s (overlineDelta (s.max' hs) u) (overlineDelta (s.max' hs) v) ∨
        (overlineDelta (s.max' hs) u = overlineDelta (s.max' hs) v ∧
          deletionLTOfSet (s.erase (s.max' hs))
            (tauStep (s.max' hs) u) (tauStep (s.max' hs) v)) := by
  let m := s.max' hs; let s' := s.erase m
  have hdu := (List.dropLast_append_getLast (deletionSeq_ne_nil m u)).symm
  have hdv := (List.dropLast_append_getLast (deletionSeq_ne_nil m v)).symm
  rw [← tauStep_eq_getLast_deletionSeq] at hdu hdv
  have hd_ov_u := deletionSeq_overlineDelta m u
  have hd_ov_v := deletionSeq_overlineDelta m v
  have h_ov_eq : overlineDelta m u = overlineDelta m v ↔
      (deletionSeq m u).dropLast = (deletionSeq m v).dropLast := by
    refine ⟨fun h ↦ ?_, fun h ↦ deletionSeq_injective m (by rw [hd_ov_u, hd_ov_v, h])⟩
    have h' := congrArg (deletionSeq m) h
    rw [hd_ov_u, hd_ov_v] at h'
    exact List.append_cancel_right h'
  rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex hs, hdu, hdv,
    hd_ov_u, hd_ov_v, h_ov_eq]
  simp only [List.shortlex_def, List.length_append, List.length_singleton,
    Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  constructor
  · rintro (hlen | ⟨hlen, hlex⟩)
    · exact Or.inl (Or.inl hlen)
    · rcases (list_lex_concat_concat hlen).mp hlex with h | ⟨heq, htau⟩
      · exact Or.inl (Or.inr ⟨hlen, (list_lex_concat_concat hlen).mpr (Or.inl h)⟩)
      · exact Or.inr ⟨heq, htau⟩
  · rintro ((hlen | ⟨hlen, hlex⟩) | ⟨heq, htau⟩)
    · exact Or.inl hlen
    · rcases list_lex_append_singleton_of_head hlen hlex with h | heq
      · exact Or.inr ⟨hlen, (list_lex_concat_concat hlen).mpr (Or.inl h)⟩
      · rw [heq] at hlex
        have hself := (list_lex_concat_concat rfl).mp hlex
        rcases hself with h | ⟨_, hnil⟩
        · exact absurd h (list_lex_irrefl (deletionLTOfSet_irrefl s') _)
        · exact absurd hnil (deletionLTOfSet_irrefl s' [])
    · exact Or.inr ⟨congrArg List.length heq,
        (list_lex_concat_concat (congrArg List.length heq)).mpr (Or.inr ⟨heq, htau⟩)⟩

/-- Lemma 3.2 (`Lemma delta dichotomy`, restricted tail):
`u <_Δ v ↔ δ_n(u) <_Δ δ_n(v) ∨ (δ_n(u) = δ_n(v) ∧ τ_n(u) <_Δ^{n-1} τ_n(v))`. -/
theorem deletionLT_iff_deltaPart_tauStep [Fintype α] [Nonempty α] (u v : List α) :
    let m := Finset.univ.max' Finset.univ_nonempty
    deletionLT u v ↔
      deletionLT (deltaPart m u) (deltaPart m v) ∨
        (deltaPart m u = deltaPart m v ∧
          deletionLTOfSet (Finset.univ.erase m) (tauStep m u) (tauStep m v)) := by
  intro m
  simp only [deletionLT_iff_ofSet]
  rw [deltaPart_max, deltaPart_max]
  exact deletionLTOfSet_iff_overlineDelta_tauStep Finset.univ_nonempty u v

/-- Dichotomy with full `<_Δ` on the tail `τ_n` (`m ∉ τ_n(u), τ_n(v)`). -/
theorem deletionLT_iff_deltaPart_tauStep_lt [Fintype α] [Nonempty α] (u v : List α) :
    let m := Finset.univ.max' Finset.univ_nonempty
    deletionLT u v ↔
      deletionLT (deltaPart m u) (deltaPart m v) ∨
        (deltaPart m u = deltaPart m v ∧ deletionLT (tauStep m u) (tauStep m v)) := by
  intro m
  have h := deletionLT_iff_deltaPart_tauStep u v
  dsimp only at h
  rw [h]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  rw [deletionLT_iff_ofSet,
    deletionLTOfSet_eq_of_notMem Finset.univ_nonempty rfl (notMem_tauStep m u) (notMem_tauStep m v)]

end DeltaDichotomy

/-! ### Lemmas 3.3 and 3.4: Right and left cancellation (reductive order) -/

section Cancellation

variable {α : Type*} [LinearOrder α]

/-- Lemma 3.3 (`Lemma append same gen comparison`) on `deletionLTOfSet`. -/
theorem deletionLTOfSet_append_singleton_iff (s : Finset α) {a : α} (ha : a ∈ s)
    (u v : List α) :
    deletionLTOfSet s (u ++ [a]) (v ++ [a]) ↔ deletionLTOfSet s u v := by
  have hs : s.Nonempty := ⟨a, ha⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = s.max' hs := ⟨_, rfl⟩
  have hm_mem : m ∈ s := hm_def ▸ Finset.max'_mem s hs
  by_cases ham : a = m
  · rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex hs, ← hm_def, ham,
      deletionSeq_append_singleton_eq, deletionSeq_append_singleton_eq]
    simp only [List.shortlex_def, List.length_append, List.length_singleton,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    refine or_congr_right (and_congr_right fun hlen ↦ ?_)
    rw [list_lex_concat_concat hlen]
    exact ⟨fun | .inl h => h | .inr ⟨_, h⟩ => absurd h (deletionLTOfSet_irrefl _ _), Or.inl⟩
  · have ha' : a ∈ s.erase m := Finset.mem_erase.mpr ⟨ham, ha⟩
    rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex hs, ← hm_def,
      deletionSeq_append_of_ne ham, deletionSeq_append_of_ne ham]
    have hdu := (dropLast_append_getLast! (deletionSeq_ne_nil m u)).symm
    have hdv := (dropLast_append_getLast! (deletionSeq_ne_nil m v)).symm
    have hlen_u : (deletionSeq m u).length = (deletionSeq m u).dropLast.length + 1 := by
      conv_lhs => rw [hdu]
      rw [List.length_append, List.length_singleton]
    have hlen_v : (deletionSeq m v).length = (deletionSeq m v).dropLast.length + 1 := by
      conv_lhs => rw [hdv]
      rw [List.length_append, List.length_singleton]
    simp only [List.shortlex_def, List.length_append, List.length_singleton]
    rw [hlen_u, hlen_v, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    refine or_congr_right (and_congr_right fun hlen ↦ ?_)
    conv_rhs => rw [hdu, hdv]
    rw [list_lex_concat_concat hlen, list_lex_concat_concat hlen,
      deletionLTOfSet_append_singleton_iff (s.erase m) ha']
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- Lemma 3.3 (`Lemma append same gen comparison`): `ua <_Δ va ↔ u <_Δ v`. -/
theorem deletionLT_append_singleton_iff [Fintype α] (u v : List α) (a : α) :
    deletionLT (u ++ [a]) (v ++ [a]) ↔ deletionLT u v := by
  rw [deletionLT_iff_ofSet, deletionLT_iff_ofSet]
  exact deletionLTOfSet_append_singleton_iff Finset.univ (Finset.mem_univ a) u v

/-- Right suffix cancellation: `u ++ w <_Δ v ++ w ↔ u <_Δ v`. -/
@[simp]
theorem deletionLT_append_right_iff [Fintype α] (u v w : List α) :
    deletionLT (u ++ w) (v ++ w) ↔ deletionLT u v := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [← List.append_assoc, ← List.append_assoc, deletionLT_append_singleton_iff, ih]

/-- Lemma 3.4 (`Lemma prepend same gen comparison`) on `deletionLTOfSet`. -/
theorem deletionLTOfSet_cons_iff (s : Finset α) {a : α} (ha : a ∈ s) (u v : List α) :
    deletionLTOfSet s (a :: u) (a :: v) ↔ deletionLTOfSet s u v := by
  have hs : s.Nonempty := ⟨a, ha⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = s.max' hs := ⟨_, rfl⟩
  have hm_mem : m ∈ s := hm_def ▸ Finset.max'_mem s hs
  rw [deletionLTOfSet_iff_shortlex hs, deletionLTOfSet_iff_shortlex hs, ← hm_def]
  by_cases ham : a = m
  · rw [ham, deletionSeq_cons_self, deletionSeq_cons_self,
      list_shortlex_cons_cons_nil (deletionLTOfSet_irrefl (s.erase m) [])]
  · have ha' : a ∈ s.erase m := Finset.mem_erase.mpr ⟨ham, ha⟩
    rcases hdu : deletionSeq m u with _ | ⟨bu, bsu⟩
    · exact absurd hdu (deletionSeq_ne_nil m u)
    · rcases hdv : deletionSeq m v with _ | ⟨bv, bsv⟩
      · exact absurd hdv (deletionSeq_ne_nil m v)
      · rw [deletionSeq_cons_of_ne ham, deletionSeq_cons_of_ne ham, hdu, hdv,
          List.head!_cons, List.tail_cons, List.head!_cons, List.tail_cons]
        simp only [List.shortlex_def, List.length_cons, Nat.add_lt_add_iff_right,
          Nat.add_right_cancel_iff]
        refine or_congr_right (and_congr_right fun _ ↦ ?_)
        rw [list_lex_cons_cons, list_lex_cons_cons,
          deletionLTOfSet_cons_iff (s.erase m) ha', List.cons_eq_cons]
        simp
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- Lemma 3.4 (`Lemma prepend same gen comparison`): `a :: u <_Δ a :: v ↔ u <_Δ v`. -/
@[simp]
theorem deletionLT_cons_iff [Fintype α] (a : α) (u v : List α) :
    deletionLT (a :: u) (a :: v) ↔ deletionLT u v := by
  rw [deletionLT_iff_ofSet, deletionLT_iff_ofSet]
  exact deletionLTOfSet_cons_iff Finset.univ (Finset.mem_univ a) u v

/-- Left prefix cancellation: `w ++ u <_Δ w ++ v ↔ u <_Δ v`. -/
@[simp]
theorem deletionLT_append_left_iff [Fintype α] (w u v : List α) :
    deletionLT (w ++ u) (w ++ v) ↔ deletionLT u v := by
  induction w with
  | nil => simp
  | cons a ws ih => rw [List.cons_append, List.cons_append, deletionLT_cons_iff, ih]

end Cancellation

/-! ### Lemma 3.5: Splitting words on the right -/

section SplitRight

variable {α : Type*} [LinearOrder α]

/-- Sharpened `deletionLTOfSet` version of Lemma 3.5 needing only `v <_Δ^s u ++ [a]` and
`u <_Δ^s v ++ [b]`. -/
theorem deletionLTOfSet_split_right_iff (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    {u v : List α} (hu : ∀ x ∈ u, x ∈ s) (hv : ∀ x ∈ v, x ∈ s)
    (hvu : deletionLTOfSet s v (u ++ [a])) (huv : deletionLTOfSet s u (v ++ [b])) :
    deletionLTOfSet s (u ++ [a]) (v ++ [b]) ↔ a < b ∨ (a = b ∧ deletionLTOfSet s u v) := by
  by_cases hab : a = b
  · subst hab
    rw [deletionLTOfSet_append_singleton_iff s ha]
    exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ by
      rcases h with hlt | ⟨_, h⟩
      · exact absurd hlt (lt_irrefl _)
      · exact h⟩
  · have hs : s.Nonempty := ⟨a, ha⟩
    obtain ⟨m, hm_def⟩ : ∃ m, m = s.max' hs := ⟨_, rfl⟩
    let s' := s.erase m
    have hm_mem : m ∈ s := hm_def ▸ Finset.max'_mem s hs
    have hle_m : ∀ x ∈ s, x ≤ m := fun x hx ↦ hm_def ▸ Finset.le_max' s x hx
    have huvb_mem : ∀ x ∈ v ++ [b], x ∈ s := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · exact hv x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hb
    suffices deletionLTOfSet s (u ++ [a]) (v ++ [b]) ↔ a < b by
      refine this.trans ⟨fun h ↦ Or.inl h, fun h ↦ by
        rcases h with h | ⟨heq, _⟩
        · exact h
        · exact absurd heq hab⟩
    by_cases hbm : b = m
    · have h_ab : a < m := lt_of_le_of_ne (hle_m a ha) (hbm ▸ hab)
      have ham : a ≠ m := h_ab.ne
      suffices deletionLTOfSet s (u ++ [a]) (v ++ [b]) by simpa [hbm, h_ab]
      have hov_u : overlineDelta m (u ++ [a]) = overlineDelta m u :=
        overlineDelta_append_of_notMem m u (by simp [Ne.symm ham])
      have hov_v : overlineDelta m (v ++ [b]) = v ++ [b] := by
        rw [hbm, overlineDelta_append_self, overlineDelta_nil]
      have huv' := (deletionLTOfSet_iff_overlineDelta_tauStep hs u (v ++ [b])).mp huv
      rw [← hm_def] at huv'
      rcases huv' with hlt | ⟨heq, _⟩
      · rw [deletionLTOfSet_iff_overlineDelta_tauStep hs, ← hm_def]
        exact Or.inl (by rwa [hov_u, hov_v, ← hov_v])
      · rw [hov_v] at heq
        have hsub : (v ++ [b]).Sublist u := by
          rw [← overlineDelta_append_tauStep m u, heq]; exact List.sublist_append_left _ _
        by_cases hequ : v ++ [b] = u
        · exact absurd (hequ ▸ huv) (deletionLTOfSet_irrefl s u)
        · exact absurd (deletionLTOfSet_trans s huv (deletionLTOfSet_of_sublist_ne s hu hsub hequ))
            (deletionLTOfSet_irrefl s u)
    · by_cases ham : a = m
      · have h_ba : b < m := lt_of_le_of_ne (hle_m b hb) (ham ▸ Ne.symm hab)
        have hbm' : b ≠ m := h_ba.ne
        suffices ¬ deletionLTOfSet s (u ++ [a]) (v ++ [b]) by
          exact ⟨fun h ↦ absurd h this, fun hlt ↦ absurd hlt (ham ▸ h_ba).not_gt⟩
        intro hbad
        have hov_v : overlineDelta m (v ++ [b]) = overlineDelta m v :=
          overlineDelta_append_of_notMem m v (by simp [Ne.symm hbm'])
        have hov_u : overlineDelta m (u ++ [a]) = u ++ [a] := by
          rw [ham, overlineDelta_append_self, overlineDelta_nil]
        have hvu' := (deletionLTOfSet_iff_overlineDelta_tauStep hs v (u ++ [a])).mp hvu
        rw [← hm_def] at hvu'
        rcases hvu' with hlt | ⟨heq, _⟩
        · have hov_lt :=
            (deletionLTOfSet_iff_overlineDelta_tauStep hs (u ++ [a]) (v ++ [b])).mp hbad
          rw [← hm_def] at hov_lt
          rcases hov_lt with h1 | ⟨h1, _⟩
          · rw [hov_u, hov_v] at h1; rw [hov_u] at hlt; exact deletionLTOfSet_asymm s hlt h1
          · rw [hov_u, hov_v] at h1
            rw [hov_u, ← h1] at hlt
            exact deletionLTOfSet_irrefl s _ hlt
        · rw [hov_u] at heq
          have hsub : (u ++ [a]).Sublist v := by
            rw [← overlineDelta_append_tauStep m v, ← heq]; exact List.sublist_append_left _ _
          by_cases heqv : u ++ [a] = v
          · exact absurd (heqv ▸ hvu) (deletionLTOfSet_irrefl s v)
          · exact absurd
              (deletionLTOfSet_trans s hvu (deletionLTOfSet_of_sublist_ne s hv hsub heqv))
              (deletionLTOfSet_irrefl s v)
      · have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨ham, ha⟩
        have hb' : b ∈ s' := Finset.mem_erase.mpr ⟨hbm, hb⟩
        have hu' : ∀ x ∈ tauStep m u, x ∈ s' := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun e ↦ notMem_tauStep m u (e ▸ hx), hu x (mem_of_mem_tauStep hx)⟩
        have hv' : ∀ x ∈ tauStep m v, x ∈ s' := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun e ↦ notMem_tauStep m v (e ▸ hx), hv x (mem_of_mem_tauStep hx)⟩
        have hov_ua : overlineDelta m (u ++ [a]) = overlineDelta m u :=
          overlineDelta_append_of_notMem m u (by simp [Ne.symm ham])
        have hov_vb : overlineDelta m (v ++ [b]) = overlineDelta m v :=
          overlineDelta_append_of_notMem m v (by simp [Ne.symm hbm])
        have htau_ua : tauStep m (u ++ [a]) = tauStep m u ++ [a] :=
          tauStep_append_of_notMem m u (by simp [Ne.symm ham])
        have htau_vb : tauStep m (v ++ [b]) = tauStep m v ++ [b] :=
          tauStep_append_of_notMem m v (by simp [Ne.symm hbm])
        have hvu0 := (deletionLTOfSet_iff_overlineDelta_tauStep hs v (u ++ [a])).mp hvu
        have huv0 := (deletionLTOfSet_iff_overlineDelta_tauStep hs u (v ++ [b])).mp huv
        rw [← hm_def] at hvu0 huv0
        have h_ov_eq : overlineDelta m u = overlineDelta m v := by
          rcases hvu0 with h1 | ⟨h1, _⟩
          · rw [hov_ua] at h1
            rcases huv0 with h2 | ⟨h2, _⟩
            · rw [hov_vb] at h2
              exact absurd (deletionLTOfSet_trans s h1 h2) (deletionLTOfSet_irrefl s _)
            · rw [hov_vb] at h2; rw [h2] at h1; exact absurd h1 (deletionLTOfSet_irrefl s _)
          · rw [hov_ua] at h1; exact h1.symm
        have hvu' : deletionLTOfSet s' (tauStep m v) (tauStep m u ++ [a]) := by
          rcases hvu0 with h1 | ⟨_, h1⟩
          · rw [hov_ua, h_ov_eq] at h1; exact absurd h1 (deletionLTOfSet_irrefl s _)
          · rwa [htau_ua] at h1
        have huv' : deletionLTOfSet s' (tauStep m u) (tauStep m v ++ [b]) := by
          rcases huv0 with h1 | ⟨_, h1⟩
          · rw [hov_vb, h_ov_eq] at h1; exact absurd h1 (deletionLTOfSet_irrefl s _)
          · rwa [htau_vb] at h1
        rw [deletionLTOfSet_iff_overlineDelta_tauStep hs, ← hm_def, hov_ua, hov_vb, h_ov_eq,
          htau_ua, htau_vb]
        simp only [deletionLTOfSet_irrefl, false_or, true_and]
        refine (deletionLTOfSet_split_right_iff s' ha' hb' hu' hv' hvu' huv').trans
          ⟨fun h ↦ ?_, Or.inl⟩
        rcases h with h | ⟨heq, _⟩
        · exact h
        · exact absurd heq hab
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- Lemma 3.5 (`Lemma split word on right`): under the paper's four inequalities,
`u ++ [a] <_Δ v ++ [b] ↔ a < b ∨ (a = b ∧ u <_Δ v)`. -/
theorem deletionLT_split_right_iff [Fintype α] (u v : List α) (a b : α)
    (_hua : deletionLT u (u ++ [a])) (hva : deletionLT v (u ++ [a]))
    (hub : deletionLT u (v ++ [b])) (_hvb : deletionLT v (v ++ [b])) :
    deletionLT (u ++ [a]) (v ++ [b]) ↔ a < b ∨ (a = b ∧ deletionLT u v) := by
  rw [deletionLT_iff_ofSet, deletionLT_iff_ofSet]
  exact deletionLTOfSet_split_right_iff Finset.univ (Finset.mem_univ a) (Finset.mem_univ b)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    ((deletionLT_iff_ofSet _ _).mp hva) ((deletionLT_iff_ofSet _ _).mp hub)

/-- Form of Lemma 3.5 with `(i)` written `deletionLT [a] [b]`. -/
theorem deletionLT_split_right_iff' [Fintype α] (u v : List α) (a b : α)
    (hva : deletionLT v (u ++ [a])) (hub : deletionLT u (v ++ [b])) :
    deletionLT (u ++ [a]) (v ++ [b]) ↔ deletionLT [a] [b] ∨ (a = b ∧ deletionLT u v) := by
  rw [deletionLT_singleton_iff, deletionLT_iff_ofSet, deletionLT_iff_ofSet]
  exact deletionLTOfSet_split_right_iff Finset.univ (Finset.mem_univ a) (Finset.mem_univ b)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    ((deletionLT_iff_ofSet _ _).mp hva) ((deletionLT_iff_ofSet _ _).mp hub)

end SplitRight

/-! ### Definition 3.6, Example 3.7, and Lemma 3.8: Reverse delta vector & left splitting -/

section SplitLeft

variable {α : Type*} [LinearOrder α]

/-- Reverse-delta vector (`α(w)` of Definition 3.6 prose / Example 3.7): counts of `k` in
`δ_k(w^{-1})` for `k` ordered from largest to smallest in `s : Finset α`. -/
def alphaVecOfSet (s : Finset α) (w : List α) : List ℕ :=
  (s.sort (· ≥ ·)).map (fun k ↦ (deltaPart k w.reverse).count k)

/-- Reverse-delta vector (`α(w)` of Definition 3.6 literal `λ_k` formula):
`[λ_k(δ_k(w^{-1}))]` for `k` ordered from largest to smallest in `s : Finset α`. -/
def alphaLambdaVecOfSet (s : Finset α) (w : List α) : List ℕ :=
  (s.sort (· ≥ ·)).map (fun k ↦ lambdaCount k (deltaPart k w.reverse))

/-- Reverse-delta vector on a finite alphabet (`α(w)` counting appearances, matching prose and
Example 3.7). -/
def alphaVec [Fintype α] (w : List α) : List ℕ := alphaVecOfSet Finset.univ w

/-- Literal Definition 3.6 reverse-delta vector `[λ_k(δ_k(w^{-1}))]` (`= count + 1`). -/
def alphaLambdaVec [Fintype α] (w : List α) : List ℕ := alphaLambdaVecOfSet Finset.univ w

theorem alphaVecOfSet_def (s : Finset α) (w : List α) :
    alphaVecOfSet s w = (s.sort (· ≥ ·)).map (fun k ↦ (deltaPart k w.reverse).count k) := by
  simp [alphaVecOfSet]

theorem alphaLambdaVecOfSet_def (s : Finset α) (w : List α) :
    alphaLambdaVecOfSet s w =
      (s.sort (· ≥ ·)).map (fun k ↦ lambdaCount k (deltaPart k w.reverse)) := by
  simp [alphaLambdaVecOfSet]

theorem alphaVec_def [Fintype α] (w : List α) :
    alphaVec w = (Finset.univ.sort (· ≥ ·)).map (fun k ↦ (deltaPart k w.reverse).count k) := by
  simp [alphaVec, alphaVecOfSet]

theorem alphaLambdaVec_def [Fintype α] (w : List α) :
    alphaLambdaVec w =
      (Finset.univ.sort (· ≥ ·)).map (fun k ↦ lambdaCount k (deltaPart k w.reverse)) := by
  simp [alphaLambdaVec, alphaLambdaVecOfSet]

theorem alphaLambdaVecOfSet_eq_map_succ (s : Finset α) (w : List α) :
    alphaLambdaVecOfSet s w = (alphaVecOfSet s w).map (· + 1) := by
  simp [alphaLambdaVecOfSet, alphaVecOfSet, lambdaCount_eq]

theorem alphaLambdaVec_eq_map_succ [Fintype α] (w : List α) :
    alphaLambdaVec w = (alphaVec w).map (· + 1) :=
  alphaLambdaVecOfSet_eq_map_succ Finset.univ w

private theorem list_lex_map_succ_iff :
    ∀ (a b : List ℕ), List.Lex (· < ·) (a.map (· + 1)) (b.map (· + 1)) ↔ List.Lex (· < ·) a b
  | [], [] => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | [], _ :: _ => ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | _ :: _, [] => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | x :: xs, y :: ys => by
    rw [List.map_cons, List.map_cons, list_lex_cons_cons, list_lex_cons_cons,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, list_lex_map_succ_iff xs ys]

theorem list_lex_alphaLambdaVecOfSet_iff (s : Finset α) (u v : List α) :
    List.Lex (· < ·) (alphaLambdaVecOfSet s u) (alphaLambdaVecOfSet s v) ↔
      List.Lex (· < ·) (alphaVecOfSet s u) (alphaVecOfSet s v) := by
  rw [alphaLambdaVecOfSet_eq_map_succ, alphaLambdaVecOfSet_eq_map_succ, list_lex_map_succ_iff]

theorem list_lex_alphaLambdaVec_iff [Fintype α] (u v : List α) :
    List.Lex (· < ·) (alphaLambdaVec u) (alphaLambdaVec v) ↔
      List.Lex (· < ·) (alphaVec u) (alphaVec v) :=
  list_lex_alphaLambdaVecOfSet_iff Finset.univ u v

/-- Example 3.7: on `Fin 3` (`a_i ↦ i - 1`), `alphaVec` yields `[2, 1, 1]` and `[2, 0, 2]`,
whereas the literal `λ_k` formula `alphaLambdaVec` yields `[3, 2, 2]` and `[3, 1, 3]`. -/
theorem example_reverseDeltaVector :
    let u : List (Fin 3) := [0, 1, 0, 2, 2, 0, 1]
    let v : List (Fin 3) := [0, 0, 2, 2, 0, 1]
    alphaVec u = [2, 1, 1] ∧ alphaVec v = [2, 0, 2] ∧
      alphaLambdaVec u = [3, 2, 2] ∧ alphaLambdaVec v = [3, 1, 3] ∧
      alphaLambdaVec u ≠ [2, 1, 1] ∧ alphaLambdaVec v ≠ [2, 0, 2] := by
  have h0 : ({0} : Finset (Fin 3)).sort (· ≥ ·) = [0] := Finset.sort_singleton _ _
  have h10 : (insert (1 : Fin 3) ({0} : Finset (Fin 3))).sort (· ≥ ·) = [1, 0] := by
    rw [Finset.sort_insert (· ≥ ·) (fun b hb ↦ by
        rw [Finset.mem_singleton] at hb; subst hb; decide) (by decide), h0]
  have h210 :
      (insert (2 : Fin 3) (insert (1 : Fin 3) ({0} : Finset (Fin 3)))).sort (· ≥ ·) =
        [2, 1, 0] := by
    rw [Finset.sort_insert (· ≥ ·) (fun b hb ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> decide) (by decide), h10]
  have huniv :
      (Finset.univ : Finset (Fin 3)) =
        insert (2 : Fin 3) (insert (1 : Fin 3) ({0} : Finset (Fin 3))) := by decide
  have hsort : (Finset.univ : Finset (Fin 3)).sort (· ≥ ·) = [2, 1, 0] := huniv ▸ h210
  have hurev : ([0, 1, 0, 2, 2, 0, 1] : List (Fin 3)).reverse = [1, 0, 2, 2, 0, 1, 0] := by
    decide
  have hvrev : ([0, 0, 2, 2, 0, 1] : List (Fin 3)).reverse = [1, 0, 2, 2, 0, 0] := by decide
  have hrem : ∀ (k x : Fin 3) (xs : List (Fin 3)),
      ¬ (∀ y ∈ x :: xs, y ≤ k) → deltaRemainder k (x :: xs) = deltaRemainder k xs := by
    intro k x xs h
    rw [deltaRemainder_cons]; simp only [h, ↓reduceIte]
  have hu2 : deltaPart (2 : Fin 3) [1, 0, 2, 2, 0, 1, 0] = [1, 0, 2, 2] := by
    rw [deltaPart_of_forall_le (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_of_mem (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_self_of_notMem (by decide)]
  have hu1 : deltaPart (1 : Fin 3) [1, 0, 2, 2, 0, 1, 0] = [0, 1] := by
    rw [deltaPart_def, hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      deltaRemainder_of_forall_le (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_self_of_notMem (by decide)]
  have hu0 : deltaPart (0 : Fin 3) [1, 0, 2, 2, 0, 1, 0] = [0] := by
    rw [deltaPart_def, hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      deltaRemainder_of_forall_le (by decide),
      overlineDelta_cons_self_of_notMem (by decide)]
  have hv2 : deltaPart (2 : Fin 3) [1, 0, 2, 2, 0, 0] = [1, 0, 2, 2] := by
    rw [deltaPart_of_forall_le (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_of_mem (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_self_of_notMem (by decide)]
  have hv1 : deltaPart (1 : Fin 3) [1, 0, 2, 2, 0, 0] = [] := by
    rw [deltaPart_def, hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      deltaRemainder_of_forall_le (by decide), overlineDelta_of_notMem (by decide)]
  have hv0 : deltaPart (0 : Fin 3) [1, 0, 2, 2, 0, 0] = [0, 0] := by
    rw [deltaPart_def, hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      hrem _ _ _ (by decide), hrem _ _ _ (by decide),
      deltaRemainder_of_forall_le (by decide),
      overlineDelta_cons_of_mem (by decide), overlineDelta_cons_self_of_notMem (by decide)]
  simp only [alphaVec_def, alphaLambdaVec_def, hsort, List.map_cons, List.map_nil, hurev, hvrev,
    hu2, hu1, hu0, hv2, hv1, hv0, lambdaCount_eq]
  decide

private theorem head_deletionSeq_eq_reverse_tauStep (a : α) :
    ∀ w : List α, (deletionSeq a w).head! = (tauStep a w.reverse).reverse
  | [] => by simp
  | x :: xs => by
    by_cases hx : x = a
    · subst hx; simp [tauStep_append_self]
    · rw [List.reverse_cons, tauStep_append_of_notMem a xs.reverse (by simp [Ne.symm hx]),
        List.reverse_append, deletionSeq_cons_of_ne hx]
      simp [head_deletionSeq_eq_reverse_tauStep a xs]

private theorem notMem_head_deletionSeq (a : α) (w : List α) : a ∉ (deletionSeq a w).head! :=
  notMem_of_mem_deletionSeq (List.head!_mem_self (deletionSeq_ne_nil a w))

private theorem mem_head_deletionSeq {a : α} {w : List α} {x : α}
    (hx : x ∈ (deletionSeq a w).head!) : x ∈ w :=
  mem_of_mem_deletionSeq (List.head!_mem_self (deletionSeq_ne_nil a w)) hx

private theorem count_deltaPart_max {m : α} {w : List α} (hm : ∀ x ∈ w, x ≤ m) :
    (deltaPart m w.reverse).count m = w.count m := by
  have hmem : ∀ x ∈ w.reverse, x ≤ m := fun x hx ↦ hm x (List.mem_reverse.mp hx)
  rw [deltaPart_of_forall_le hmem, ← Nat.add_right_cancel_iff (n := 1), ← lambdaCount_eq,
    lambdaCount_overlineDelta, lambdaCount_eq, List.count_reverse]

private theorem deltaPart_lt_tauStep {k m : α} (hkm : k < m) (w : List α) :
    deltaPart k w = deltaPart k (tauStep m w) := by
  rw [deltaPart_def, deltaPart_def, deltaRemainder_tauStep_of_lt hkm]

private theorem alphaVecOfSet_cons {s : Finset α} (hs : s.Nonempty) (w : List α) :
    alphaVecOfSet s w = (deltaPart (s.max' hs) w.reverse).count (s.max' hs) ::
      alphaVecOfSet (s.erase (s.max' hs)) (deletionSeq (s.max' hs) w).head! := by
  let m := s.max' hs
  have hsort : s.sort (· ≥ ·) = m :: (s.erase m).sort (· ≥ ·) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.max'_mem s hs)]
    exact Finset.sort_insert (· ≥ ·)
      (fun b hb ↦ Finset.le_max' s b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase m s)
  rw [alphaVecOfSet_def, hsort, List.map_cons, alphaVecOfSet_def,
    head_deletionSeq_eq_reverse_tauStep, List.reverse_reverse]
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  rw [Finset.mem_sort] at hk
  exact congrArg (·.count k)
    (deltaPart_lt_tauStep (Finset.lt_max'_of_mem_erase_max' s hs hk) w.reverse)

private theorem list_lex_zero_left : ∀ l : List ℕ, ∀ n : ℕ,
    l.length = n → ¬ List.Lex (· < ·) l (List.replicate n 0)
  | [], 0, _, h => by cases h
  | [], _ + 1, hlen, _ => by simp at hlen
  | _ :: _, 0, hlen, _ => by simp at hlen
  | x :: xs, n + 1, hlen, h => by
    rw [List.replicate_succ, list_lex_cons_cons] at h
    rcases h with hlt | ⟨_, htl⟩
    · exact absurd hlt (Nat.not_lt_zero _)
    · exact list_lex_zero_left xs n (by simpa using hlen) htl

private theorem alphaVecOfSet_head_max {s : Finset α} (hs : s.Nonempty)
    {v : List α} (hv : ∀ x ∈ v, x ∈ s) :
    alphaVecOfSet s (s.max' hs :: v) =
      (v.count (s.max' hs) + 1) ::
        List.replicate ((s.erase (s.max' hs)).sort (· ≥ ·)).length 0 := by
  let m := s.max' hs
  have hmv : ∀ x ∈ m :: v, x ≤ m := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact Finset.le_max' s x (hv x hx)
  rw [alphaVecOfSet_cons hs, count_deltaPart_max hmv, List.count_cons_self,
    deletionSeq_cons_self, List.head!_cons]
  congr 1
  simp only [alphaVecOfSet, List.reverse_nil, deltaPart_nil, List.count_nil]
  rw [List.map_eq_replicate_iff]
  simp

private theorem list_lex_cons_zero_of_lt {a b : ℕ} {l : List ℕ} {n : ℕ} (hlt : a < b) :
    List.Lex (· < ·) (a :: l) (b :: List.replicate n 0) :=
  .rel hlt

private theorem not_list_lex_cons_zero_of_eq {a : ℕ} {l : List ℕ} {n : ℕ}
    (hlen : l.length = n) :
    ¬ List.Lex (· < ·) (a :: l) (a :: List.replicate n 0) := by
  rw [list_lex_cons_cons]
  rintro (hlt | ⟨_, htl⟩)
  · exact lt_irrefl _ hlt
  · exact list_lex_zero_left l n hlen htl

private theorem length_alphaVecOfSet (s : Finset α) (w : List α) :
    (alphaVecOfSet s w).length = (s.sort (· ≥ ·)).length := by
  simp [alphaVecOfSet]

private theorem shortlex_length_le {β : Type*} {r : β → β → Prop} {a b : List β}
    (h : List.Shortlex r a b) : a.length ≤ b.length := by
  rcases List.shortlex_def.mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private theorem tfae_of_all_true {p₁ p₂ p₃ p₄ : Prop}
    (h₁ : p₁) (h₂ : p₂) (h₃ : p₃) (h₄ : p₄) : [p₁, p₂, p₃, p₄].TFAE := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    exact ⟨fun _ ↦ by assumption, fun _ ↦ by assumption⟩

private theorem tfae_of_all_false {p₁ p₂ p₃ p₄ : Prop}
    (h₁ : ¬ p₁) (h₂ : ¬ p₂) (h₃ : ¬ p₃) (h₄ : ¬ p₄) : [p₁, p₂, p₃, p₄].TFAE := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    exact ⟨fun h ↦ absurd h (by assumption), fun h ↦ absurd h (by assumption)⟩

private theorem count_deltaPart_cons_of_lt {k m : α} (hkm : k < m) (a : α) (w : List α)
    (ham : a ≠ m) :
    deltaPart k (a :: w).reverse = deltaPart k (a :: (deletionSeq m w).head!).reverse := by
  rw [deltaPart_lt_tauStep hkm, deltaPart_lt_tauStep hkm, List.reverse_cons, List.reverse_cons,
    tauStep_append_of_notMem m _ (by simp [Ne.symm ham]),
    tauStep_append_of_notMem m _ (by simp [Ne.symm ham]),
    head_deletionSeq_eq_reverse_tauStep, List.reverse_reverse, tauStep_tauStep]

/-- Inductive `deletionLTOfSet` version of Lemma 3.8 allowing `≤_Δ^s` in the cross-bounds
`v ≤_Δ^s a :: u` and `u ≤_Δ^s b :: v` so the induction step closes even when
`(deletionSeq m v).head! = a :: (deletionSeq m u).head!`. -/
theorem deletionLTOfSet_split_left_tfae (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) {u v : List α} (hu : ∀ x ∈ u, x ∈ s) (hv : ∀ x ∈ v, x ∈ s)
    (hvau : deletionLTOfSet s v (a :: u) ∨ v = a :: u)
    (hubv : deletionLTOfSet s u (b :: v) ∨ u = b :: v) :
    [ deletionLTOfSet s (a :: u) (b :: v),
      lambdaCount b (deltaPart b (a :: u).reverse) + 1 =
        lambdaCount b (deltaPart b (b :: v).reverse),
      List.Lex (· < ·) (alphaLambdaVecOfSet s (a :: u)) (alphaLambdaVecOfSet s (b :: v)),
      List.Lex (· < ·) (alphaVecOfSet s (a :: u)) (alphaVecOfSet s (b :: v)) ].TFAE := by
  have hs : s.Nonempty := ⟨b, hb⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = s.max' hs := ⟨_, rfl⟩
  let s' := s.erase m
  have hm_mem : m ∈ s := hm_def ▸ Finset.max'_mem s hs
  have hle_m : ∀ x ∈ s, x ≤ m := fun x hx ↦ hm_def ▸ Finset.le_max' s x hx
  have hau_mem : ∀ x ∈ a :: u, x ∈ s := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hu x hx
  have hbv_mem : ∀ x ∈ b :: v, x ∈ s := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hv x hx
  by_cases hbm : b = m
  · have ham : a < m := hbm ▸ hab
    have han : a ≠ m := ham.ne
    have hcount_vau : v.count m ≤ u.count m := by
      rcases hvau with hlt | heq
      · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
        have hlen := shortlex_length_le hlt
        rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne han] at hlen
        omega
      · simp [heq, List.count_cons_of_ne han]
    have hcount_ubv : u.count m ≤ v.count m + 1 := by
      rcases hubv with hlt | heq
      · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
        have hlen := shortlex_length_le hlt
        rw [length_deletionSeq, length_deletionSeq, hbm, List.count_cons_self] at hlen
        omega
      · simp [heq, hbm, List.count_cons_self]
    have hcases : u.count m = v.count m ∨ u.count m = v.count m + 1 := by omega
    have h_lam_au : lambdaCount m (deltaPart m (a :: u).reverse) = u.count m + 1 := by
      rw [lambdaCount_eq, count_deltaPart_max (fun x hx ↦ hle_m x (hau_mem x hx)),
        List.count_cons_of_ne han]
    have h_lam_bv : lambdaCount m (deltaPart m (m :: v).reverse) = v.count m + 2 := by
      rw [lambdaCount_eq, count_deltaPart_max (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hle_m x (hv x hx)),
        List.count_cons_self]
    have h_vec_au : alphaVecOfSet s (a :: u) =
        u.count m :: alphaVecOfSet s' (deletionSeq m (a :: u)).head! := by
      rw [alphaVecOfSet_cons hs, ← hm_def,
        count_deltaPart_max (fun x hx ↦ hle_m x (hau_mem x hx)),
        List.count_cons_of_ne han]
    have h_vec_bv : alphaVecOfSet s (m :: v) =
        (v.count m + 1) :: List.replicate (s'.sort (· ≥ ·)).length 0 := by
      have htmp := alphaVecOfSet_head_max hs hv
      rwa [← hm_def] at htmp
    rcases hcases with h_eq | h_succ
    · have hc1 : deletionLTOfSet s (a :: u) (b :: v) := by
        rw [deletionLTOfSet_iff_shortlex hs, ← hm_def]
        refine List.Shortlex.of_length_lt ?_
        rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne han,
          hbm, List.count_cons_self, h_eq]
        exact Nat.lt_succ_self _
      have hc2 : lambdaCount b (deltaPart b (a :: u).reverse) + 1 =
          lambdaCount b (deltaPart b (b :: v).reverse) := by
        rw [hbm, h_lam_au, h_lam_bv, h_eq]
      have hc4 : List.Lex (· < ·) (alphaVecOfSet s (a :: u)) (alphaVecOfSet s (b :: v)) := by
        rw [hbm, h_vec_au, h_vec_bv, h_eq]
        exact list_lex_cons_zero_of_lt (Nat.lt_succ_self _)
      have hc3 : List.Lex (· < ·) (alphaLambdaVecOfSet s (a :: u))
          (alphaLambdaVecOfSet s (b :: v)) :=
        (list_lex_alphaLambdaVecOfSet_iff s _ _).mpr hc4
      exact tfae_of_all_true hc1 hc2 hc3 hc4
    · have hn1 : ¬ deletionLTOfSet s (a :: u) (b :: v) := by
        rw [deletionLTOfSet_iff_shortlex hs, ← hm_def]
        intro hbad
        rcases List.shortlex_def.mp hbad with hlt | ⟨_, hlex⟩
        · rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne han,
            hbm, List.count_cons_self, h_succ] at hlt
          exact lt_irrefl _ hlt
        · rcases hdu : deletionSeq m u with _ | ⟨bu, bsu⟩
          · exact absurd hdu (deletionSeq_ne_nil m u)
          · rw [deletionSeq_cons_of_ne han, hbm, deletionSeq_cons_self, hdu, List.head!_cons,
              List.tail_cons] at hlex
            cases hlex with
            | rel hr => exact not_deletionLTOfSet_nil_right s' (a :: bu) hr
      have hn2 : lambdaCount b (deltaPart b (a :: u).reverse) + 1 ≠
          lambdaCount b (deltaPart b (b :: v).reverse) := by
        rw [hbm, h_lam_au, h_lam_bv, h_succ]; omega
      have hn4 : ¬ List.Lex (· < ·) (alphaVecOfSet s (a :: u)) (alphaVecOfSet s (b :: v)) := by
        rw [hbm, h_vec_au, h_vec_bv, h_succ]
        exact not_list_lex_cons_zero_of_eq (length_alphaVecOfSet s' _)
      have hn3 : ¬ List.Lex (· < ·) (alphaLambdaVecOfSet s (a :: u))
          (alphaLambdaVecOfSet s (b :: v)) :=
        fun h ↦ hn4 ((list_lex_alphaLambdaVecOfSet_iff s _ _).mp h)
      exact tfae_of_all_false hn1 hn2 hn3 hn4
  · have ham : a ≠ m := (lt_of_lt_of_le hab (hle_m b hb)).ne
    have h_count_eq : u.count m = v.count m := by
      have h1 : v.count m ≤ u.count m := by
        rcases hvau with hlt | heq
        · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
          have hlen := shortlex_length_le hlt
          rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne ham] at hlen
          omega
        · simp [heq, List.count_cons_of_ne ham]
      have h2 : u.count m ≤ v.count m := by
        rcases hubv with hlt | heq
        · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
          have hlen := shortlex_length_le hlt
          rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne hbm] at hlen
          omega
        · simp [heq, List.count_cons_of_ne hbm]
      exact le_antisymm h2 h1
    let u' := (deletionSeq m u).head!
    let v' := (deletionSeq m v).head!
    have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨ham, ha⟩
    have hb' : b ∈ s' := Finset.mem_erase.mpr ⟨hbm, hb⟩
    have hu' : ∀ x ∈ u', x ∈ s' := fun x hx ↦ by
      change x ∈ (deletionSeq m u).head! at hx
      exact Finset.mem_erase.mpr ⟨fun e ↦ notMem_head_deletionSeq m u (e ▸ hx),
        hu x (mem_head_deletionSeq hx)⟩
    have hv' : ∀ x ∈ v', x ∈ s' := fun x hx ↦ by
      change x ∈ (deletionSeq m v).head! at hx
      exact Finset.mem_erase.mpr ⟨fun e ↦ notMem_head_deletionSeq m v (e ▸ hx),
        hv x (mem_head_deletionSeq hx)⟩
    have hhead_au : (deletionSeq m (a :: u)).head! = a :: u' := by
      rw [deletionSeq_cons_of_ne ham, List.head!_cons]
    have hhead_bv : (deletionSeq m (b :: v)).head! = b :: v' := by
      rw [deletionSeq_cons_of_ne hbm, List.head!_cons]
    have hvau' : deletionLTOfSet s' v' (a :: u') ∨ v' = a :: u' := by
      rcases hvau with hlt | heq
      · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
        rcases List.shortlex_def.mp hlt with hlen | ⟨_, hlex⟩
        · rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne ham,
            h_count_eq] at hlen
          exact absurd hlen (lt_irrefl _)
        · rcases hdv : deletionSeq m v with _ | ⟨bv, bsv⟩
          · exact absurd hdv (deletionSeq_ne_nil m v)
          · rcases hdu : deletionSeq m u with _ | ⟨bu, bsu⟩
            · exact absurd hdu (deletionSeq_ne_nil m u)
            · have hbv_eq : v' = bv := by simp [v', hdv]
              have hbu_eq : u' = bu := by simp [u', hdu]
              rw [deletionSeq_cons_of_ne ham, hdu, List.head!_cons, List.tail_cons, hdv] at hlex
              rw [list_lex_cons_cons] at hlex
              rcases hlex with h | ⟨heq, _⟩
              · exact Or.inl (by rwa [hbv_eq, hbu_eq])
              · exact Or.inr (by rw [hbv_eq, hbu_eq, heq])
      · exact Or.inr (by simp [v', u', heq, deletionSeq_cons_of_ne ham])
    have hubv' : deletionLTOfSet s' u' (b :: v') ∨ u' = b :: v' := by
      rcases hubv with hlt | heq
      · rw [deletionLTOfSet_iff_shortlex hs, ← hm_def] at hlt
        rcases List.shortlex_def.mp hlt with hlen | ⟨_, hlex⟩
        · rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne hbm,
            h_count_eq] at hlen
          exact absurd hlen (lt_irrefl _)
        · rcases hdu : deletionSeq m u with _ | ⟨bu, bsu⟩
          · exact absurd hdu (deletionSeq_ne_nil m u)
          · rcases hdv : deletionSeq m v with _ | ⟨bv, bsv⟩
            · exact absurd hdv (deletionSeq_ne_nil m v)
            · have hbu_eq : u' = bu := by simp [u', hdu]
              have hbv_eq : v' = bv := by simp [v', hdv]
              rw [deletionSeq_cons_of_ne hbm, hdv, List.head!_cons, List.tail_cons, hdu] at hlex
              rw [list_lex_cons_cons] at hlex
              rcases hlex with h | ⟨heq, _⟩
              · exact Or.inl (by rwa [hbu_eq, hbv_eq])
              · exact Or.inr (by rw [hbu_eq, hbv_eq, heq])
      · exact Or.inr (by simp [u', v', heq, deletionSeq_cons_of_ne hbm])
    have ih := deletionLTOfSet_split_left_tfae s' ha' hb' hab hu' hv' hvau' hubv'
    have h1_iff :
        deletionLTOfSet s (a :: u) (b :: v) ↔ deletionLTOfSet s' (a :: u') (b :: v') := by
      rw [deletionLTOfSet_iff_shortlex hs, ← hm_def]
      have hlen_eq : (deletionSeq m (a :: u)).length = (deletionSeq m (b :: v)).length := by
        rw [length_deletionSeq, length_deletionSeq, List.count_cons_of_ne ham,
          List.count_cons_of_ne hbm, h_count_eq]
      rw [List.shortlex_def, hlen_eq]
      simp only [lt_self_iff_false, false_or, true_and]
      rcases hdu : deletionSeq m u with _ | ⟨bu, bsu⟩
      · exact absurd hdu (deletionSeq_ne_nil m u)
      · rcases hdv : deletionSeq m v with _ | ⟨bv, bsv⟩
        · exact absurd hdv (deletionSeq_ne_nil m v)
        · have hbu_eq : u' = bu := by simp [u', hdu]
          have hbv_eq : v' = bv := by simp [v', hdv]
          rw [deletionSeq_cons_of_ne ham, deletionSeq_cons_of_ne hbm, hdu, hdv,
            List.head!_cons, List.tail_cons, List.head!_cons, List.tail_cons, list_lex_cons_cons]
          refine ⟨by rintro (h | ⟨heq, _⟩)
                     · rwa [hbu_eq, hbv_eq]
                     · exact absurd (List.cons.inj heq).1 hab.ne,
            fun h ↦ Or.inl (by rwa [← hbu_eq, ← hbv_eq])⟩
    have hbm_lt : b < m := lt_of_le_of_ne (hle_m b hb) hbm
    have h2_iff : (lambdaCount b (deltaPart b (a :: u).reverse) + 1 =
          lambdaCount b (deltaPart b (b :: v).reverse)) ↔
        (lambdaCount b (deltaPart b (a :: u').reverse) + 1 =
          lambdaCount b (deltaPart b (b :: v').reverse)) := by
      rw [count_deltaPart_cons_of_lt hbm_lt a u ham, count_deltaPart_cons_of_lt hbm_lt b v hbm]
    have h4_iff : List.Lex (· < ·) (alphaVecOfSet s (a :: u)) (alphaVecOfSet s (b :: v)) ↔
        List.Lex (· < ·) (alphaVecOfSet s' (a :: u')) (alphaVecOfSet s' (b :: v')) := by
      rw [alphaVecOfSet_cons hs, alphaVecOfSet_cons hs, ← hm_def, hhead_au, hhead_bv,
        count_deltaPart_max (fun x hx ↦ hle_m x (hau_mem x hx)),
        count_deltaPart_max (fun x hx ↦ hle_m x (hbv_mem x hx)),
        List.count_cons_of_ne ham, List.count_cons_of_ne hbm, h_count_eq, list_lex_cons_cons]
      refine ⟨?_, fun htl ↦ Or.inr ⟨rfl, htl⟩⟩
      rintro (hlt | ⟨_, htl⟩)
      · exact absurd hlt (lt_irrefl _)
      · exact htl
    have h3_iff :
        List.Lex (· < ·) (alphaLambdaVecOfSet s (a :: u)) (alphaLambdaVecOfSet s (b :: v)) ↔
        List.Lex (· < ·) (alphaLambdaVecOfSet s' (a :: u'))
          (alphaLambdaVecOfSet s' (b :: v')) := by
      rw [list_lex_alphaLambdaVecOfSet_iff, list_lex_alphaLambdaVecOfSet_iff]; exact h4_iff
    have hcongr : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Prop},
        (a₁ ↔ b₁) → (a₂ ↔ b₂) → (a₃ ↔ b₃) → (a₄ ↔ b₄) →
        [b₁, b₂, b₃, b₄].TFAE → [a₁, a₂, a₃, a₄].TFAE := by
      intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ h1 h2 h3 h4 h
      by_cases hb1 : b₁
      · exact tfae_of_all_true (h1.mpr hb1) (h2.mpr ((h.out 1 2).mp hb1))
          (h3.mpr ((h.out 1 3).mp hb1)) (h4.mpr ((h.out 1 4).mp hb1))
      · exact tfae_of_all_false (fun ha1 ↦ hb1 (h1.mp ha1))
          (fun ha2 ↦ hb1 ((h.out 1 2).mpr (h2.mp ha2)))
          (fun ha3 ↦ hb1 ((h.out 1 3).mpr (h3.mp ha3)))
          (fun ha4 ↦ hb1 ((h.out 1 4).mpr (h4.mp ha4)))
    exact hcongr h1_iff h2_iff h3_iff h4_iff ih
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- Lemma 3.8 (`lemma split words on the left`): under `a < b` and the four inequalities
`u <_Δ a :: u`, `v <_Δ a :: u`, `u <_Δ b :: v`, `v <_Δ b :: v`, the conditions
`(i)` `a :: u <_Δ b :: v`,
`(ii)` `λ_b(δ_b((a :: u)^{-1})) + 1 = λ_b(δ_b((b :: v)^{-1}))`,
`(iii)` `α_λ(a :: u) <_Lex α_λ(b :: v)` (literal Definition 3.6 formula), and
`(iv)` `α(a :: u) <_Lex α(b :: v)` (appearance-count convention)
are pairwise equivalent. -/
theorem deletionLT_split_left_tfae [Fintype α] (u v : List α) (a b : α) (hab : a < b)
    (_hau : deletionLT u (a :: u)) (hvau : deletionLT v (a :: u))
    (hubv : deletionLT u (b :: v)) (_hbv : deletionLT v (b :: v)) :
    [ deletionLT (a :: u) (b :: v),
      lambdaCount b (deltaPart b (a :: u).reverse) + 1 =
        lambdaCount b (deltaPart b (b :: v).reverse),
      List.Lex (· < ·) (alphaLambdaVec (a :: u)) (alphaLambdaVec (b :: v)),
      List.Lex (· < ·) (alphaVec (a :: u)) (alphaVec (b :: v)) ].TFAE := by
  simpa [deletionLT_iff_ofSet, alphaVec, alphaLambdaVec] using
    deletionLTOfSet_split_left_tfae Finset.univ (Finset.mem_univ a) (Finset.mem_univ b) hab
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (Or.inl ((deletionLT_iff_ofSet _ _).mp hvau))
      (Or.inl ((deletionLT_iff_ofSet _ _).mp hubv))

/-- Equivalence `(i) ↔ (ii)` of Lemma 3.8. -/
theorem deletionLT_split_left_iff_lambda [Fintype α] (u v : List α) (a b : α) (hab : a < b)
    (hau : deletionLT u (a :: u)) (hvau : deletionLT v (a :: u))
    (hubv : deletionLT u (b :: v)) (hbv : deletionLT v (b :: v)) :
    deletionLT (a :: u) (b :: v) ↔
      lambdaCount b (deltaPart b (a :: u).reverse) + 1 =
        lambdaCount b (deltaPart b (b :: v).reverse) :=
  (deletionLT_split_left_tfae u v a b hab hau hvau hubv hbv).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Lemma 3.8 (counting convention `alphaVec`). -/
theorem deletionLT_split_left_iff_alphaVec [Fintype α] (u v : List α) (a b : α) (hab : a < b)
    (hau : deletionLT u (a :: u)) (hvau : deletionLT v (a :: u))
    (hubv : deletionLT u (b :: v)) (hbv : deletionLT v (b :: v)) :
    deletionLT (a :: u) (b :: v) ↔
      List.Lex (· < ·) (alphaVec (a :: u)) (alphaVec (b :: v)) :=
  (deletionLT_split_left_tfae u v a b hab hau hvau hubv hbv).out 1 4

end SplitLeft

end Papers.arxiv_2407_07881
