module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11914.Runs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.InsertIdx

/-!
# Enumeration of `t`-Stack-Sortable Permutations for `s_{1\dot{2}}` and `s_{2\dot{1}}`

Formalizes the universal `(n - 1)`-stack-sortability bound, the insertion-commutation and
relative-order preservation lemmas, and the exact enumerations of `t`-stack-sortable permutations
under `s_{1\dot{2}}` and `s_{2\dot{1}}` for *Stack-Sorting with Dotted-Pattern-Avoiding Stacks*
(`arXiv:2411.11914v2`), proved under standard Lean axioms.

## Main declarations

- **Universal `(n - 1)`-stack-sortability under `s_{1\dot{2}}`**:
  `iterate_oneDotTwoStackSort_pred`, `isMapTStackSortable_oneDotTwo_pred`.
- **Insertion commutation and relative-order invariance**:
  `oneDotTwoStackSort_insPerm_zero`, `oneDotTwoStackSort_insPerm_succ`,
  `oneDotTwoStackSort_insPerm_exists`, `iterate_oneDotTwoStackSort_insPerm_exists`,
  `filter_ne_zero_toWord_oneDotTwoStackSort_insPerm`,
  `isOrderIsomorphic_oneDotTwoStackSort_insPerm`.
- **Enumeration for `s_{1\dot{2}}`**:
  `card_insPerm_zero_at_zero_iterate`, `card_tStackSortable_oneDotTwo`.
- **Enumeration for `s_{2\dot{1}}`**:
  `not_isMapTStackSortable_twoDotOne`, `card_tStackSortable_twoDotOne`.

## Source correspondence

Corresponds to `tstacksortable.tex` (`arXiv:2411.11914v2`):
- Lemma 3.2 (`tstacksortable.tex:18-24`): `iterate_oneDotTwoStackSort_pred`,
  `isMapTStackSortable_oneDotTwo_pred`.
- Lemma 3.3 (`tstacksortable.tex:29-35`): `oneDotTwoStackSort_insPerm_zero`,
  `oneDotTwoStackSort_insPerm_succ`, `oneDotTwoStackSort_insPerm_exists`,
  `iterate_oneDotTwoStackSort_insPerm_exists`,
  `filter_ne_zero_toWord_oneDotTwoStackSort_insPerm`,
  `isOrderIsomorphic_oneDotTwoStackSort_insPerm`.
- Theorem 3.4 (`tstacksortable.tex:39-59`): `card_insPerm_zero_at_zero_iterate`,
  `card_tStackSortable_oneDotTwo`.
- Theorem 3.6 (`tstacksortable.tex:78-84`): `not_isMapTStackSortable_twoDotOne`,
  `card_tStackSortable_twoDotOne`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Universal `(n - 1)`-stack-sortability under `s_{1\dot{2}}` -/

section OneDotTwoPred

/-- Every permutation on `Fin n` is sorted to the identity in at most `n - 1` iterations of
`s_{1\dot{2}}`. -/
theorem iterate_oneDotTwoStackSort_pred {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort^[n - 1] ω = 1 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    cases m with
    | zero =>
      apply Equiv.Perm.ext
      intro x
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    | succ k =>
      change oneDotTwoStackSort^[k + 1] ω = 1
      rw [Function.iterate_succ_apply]
      obtain ⟨σ, hσ⟩ := exists_extendLast_of_apply_last (oneDotTwoStackSort_apply_last ω)
      rw [hσ, iterate_oneDotTwoStackSort_extendLast]
      have hih : oneDotTwoStackSort^[k] σ = 1 := ih σ
      rw [hih, extendLast_one]

/-- Every permutation on `Fin n` is `(n - 1)`-stack-sortable under `s_{1\dot{2}}`. -/
theorem isMapTStackSortable_oneDotTwo_pred {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsMapTStackSortable oneDotTwoStackSort (n - 1) ω := by
  rw [isMapTStackSortable_iff]
  exact iterate_oneDotTwoStackSort_pred ω

private lemma iterate_oneDotTwoStackSort_of_pred_le {n t : ℕ} (hnt : n - 1 ≤ t)
    (ω : Equiv.Perm (Fin n)) : oneDotTwoStackSort^[t] ω = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnt
  rw [add_comm, Function.iterate_add_apply, iterate_oneDotTwoStackSort_pred,
    iterate_oneDotTwoStackSort_one]

end OneDotTwoPred

/-! ### 2. Insertion commutation and relative-order invariance -/

section InsertionCommutation

private lemma head_dropWhile_false {α : Type*} (p : α → Bool) {l : List α} {q : α} {qs : List α}
    (h : l.dropWhile p = q :: qs) : p q = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.dropWhile_cons] at h
    cases hpa : p a
    · simp only [hpa] at h; cases h; exact hpa
    · simp only [hpa] at h; exact ih h

private lemma takeWhile_append_of_true {α : Type*} (p : α → Bool)
    {l : List α} (t : List α) (hl : ∀ y ∈ l, p y = true) :
    (l ++ t).takeWhile p = l ++ t.takeWhile p := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp [hl b List.mem_cons_self, ih (fun y hy ↦ hl y (List.mem_cons_of_mem b hy))]

private lemma dropWhile_append_of_true {α : Type*} (p : α → Bool)
    {l : List α} (t : List α) (hl : ∀ y ∈ l, p y = true) :
    (l ++ t).dropWhile p = t.dropWhile p := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp [hl b List.mem_cons_self, ih (fun y hy ↦ hl y (List.mem_cons_of_mem b hy))]

private lemma takeWhile_append_cons_of_true_false {α : Type*} (p : α → Bool)
    {l : List α} {a : α} (t : List α) (hl : ∀ y ∈ l, p y = true) (ha : p a = false) :
    (l ++ a :: t).takeWhile p = l := by
  rw [takeWhile_append_of_true p (a :: t) hl, List.takeWhile_cons, ha]
  simp

private lemma dropWhile_append_cons_of_true_false {α : Type*} (p : α → Bool)
    {l : List α} {a : α} (t : List α) (hl : ∀ y ∈ l, p y = true) (ha : p a = false) :
    (l ++ a :: t).dropWhile p = a :: t := by
  rw [dropWhile_append_of_true p (a :: t) hl, List.dropWhile_cons, ha]
  simp

private lemma peakRuns_rev_flatten_insert_after {α : Type*} [LinearOrder α]
    (u v : List α) (x z : α) (hz : ∀ a ∈ u ++ x :: v, z ≤ a) :
    ∃ L R : List α,
      ((peakRuns (u ++ x :: v)).map List.reverse).flatten = L ++ x :: R ∧
      ((peakRuns (u ++ x :: z :: v)).map List.reverse).flatten = L ++ z :: x :: R := by
  match u with
  | [] =>
    have hzx : decide (z ≤ x) = true := decide_eq_true (hz x List.mem_cons_self)
    refine ⟨(v.takeWhile (· ≤ x)).reverse,
      ((peakRuns (v.dropWhile (· ≤ x))).map List.reverse).flatten, ?_, ?_⟩
    · simp only [List.nil_append, peakRuns_cons, List.map_cons, List.flatten_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp only [List.nil_append, peakRuns_cons, List.takeWhile_cons, List.dropWhile_cons, hzx,
        ↓reduceIte, List.map_cons, List.flatten_cons, List.reverse_cons, List.append_assoc,
        List.cons_append]
  | p :: us =>
    have hzp : decide (z ≤ p) = true := decide_eq_true (hz p List.mem_cons_self)
    let r0 := us.takeWhile (· ≤ p)
    let u' := us.dropWhile (· ≤ p)
    have hus : us = r0 ++ u' :=
      (List.takeWhile_append_dropWhile (p := fun y ↦ decide (y ≤ p)) (l := us)).symm
    have hr0 : ∀ y ∈ r0, decide (y ≤ p) = true := fun y hy ↦
      @List.mem_takeWhile_imp _ (fun y ↦ decide (y ≤ p)) us y hy
    cases hu' : u' with
    | nil =>
      have hr0_eq : r0 = us := by simpa [hu'] using hus.symm
      by_cases hxp : x ≤ p
      · have hxpt : decide (x ≤ p) = true := decide_eq_true hxp
        have hus_true : ∀ y ∈ us, decide (y ≤ p) = true := fun y hy ↦ hr0 y (hr0_eq ▸ hy)
        have htw1 : (us ++ x :: v).takeWhile (· ≤ p) = us ++ x :: v.takeWhile (· ≤ p) := by
          rw [takeWhile_append_of_true _ _ hus_true, List.takeWhile_cons, hxpt]
          simp
        have hdw1 : (us ++ x :: v).dropWhile (· ≤ p) = v.dropWhile (· ≤ p) := by
          rw [dropWhile_append_of_true _ _ hus_true, List.dropWhile_cons, hxpt]
          simp
        have htw2 : (us ++ x :: z :: v).takeWhile (· ≤ p) =
            us ++ x :: z :: v.takeWhile (· ≤ p) := by
          rw [takeWhile_append_of_true _ _ hus_true, List.takeWhile_cons, hxpt,
            List.takeWhile_cons, hzp]
          simp
        have hdw2 : (us ++ x :: z :: v).dropWhile (· ≤ p) = v.dropWhile (· ≤ p) := by
          rw [dropWhile_append_of_true _ _ hus_true, List.dropWhile_cons, hxpt,
            List.dropWhile_cons, hzp]
          simp
        refine ⟨(v.takeWhile (· ≤ p)).reverse,
          us.reverse ++ p :: ((peakRuns (v.dropWhile (· ≤ p))).map List.reverse).flatten, ?_, ?_⟩
        · simp only [List.cons_append, peakRuns_cons, htw1, hdw1, List.map_cons,
            List.flatten_cons, List.reverse_cons, List.reverse_append, List.append_assoc,
            List.nil_append]
        · simp only [List.cons_append, peakRuns_cons, htw2, hdw2, List.map_cons,
            List.flatten_cons, List.reverse_cons, List.reverse_append, List.append_assoc,
            List.nil_append]
      · have hxpf : decide (x ≤ p) = false := decide_eq_false hxp
        have hus_true : ∀ y ∈ us, decide (y ≤ p) = true := fun y hy ↦ hr0 y (hr0_eq ▸ hy)
        have htw1 : (us ++ x :: v).takeWhile (· ≤ p) = us :=
          takeWhile_append_cons_of_true_false _ v hus_true hxpf
        have hdw1 : (us ++ x :: v).dropWhile (· ≤ p) = x :: v :=
          dropWhile_append_cons_of_true_false _ v hus_true hxpf
        have htw2 : (us ++ x :: z :: v).takeWhile (· ≤ p) = us :=
          takeWhile_append_cons_of_true_false _ (z :: v) hus_true hxpf
        have hdw2 : (us ++ x :: z :: v).dropWhile (· ≤ p) = x :: z :: v :=
          dropWhile_append_cons_of_true_false _ (z :: v) hus_true hxpf
        have hz' : ∀ a ∈ ([] : List α) ++ x :: v, z ≤ a := fun a ha ↦
          hz a (List.mem_cons_of_mem p (List.mem_append_right us ha))
        obtain ⟨L', R', h1, h2⟩ := peakRuns_rev_flatten_insert_after [] v x z hz'
        refine ⟨(p :: us).reverse ++ L', R', ?_, ?_⟩
        · rw [List.cons_append, peakRuns_cons, htw1, hdw1, List.map_cons, List.flatten_cons,
            ← List.nil_append (x :: v), h1, List.append_assoc]
        · rw [List.cons_append, peakRuns_cons, htw2, hdw2, List.map_cons, List.flatten_cons,
            ← List.nil_append (x :: z :: v), h2, List.append_assoc]
    | cons q qs =>
      have hqf : decide (q ≤ p) = false := head_dropWhile_false (fun y ↦ decide (y ≤ p)) hu'
      have hus' : us = r0 ++ q :: qs := hu' ▸ hus
      have htw1 : (us ++ x :: v).takeWhile (· ≤ p) = r0 := by
        rw [hus', List.append_assoc, List.cons_append]
        exact takeWhile_append_cons_of_true_false _ (qs ++ x :: v) hr0 hqf
      have hdw1 : (us ++ x :: v).dropWhile (· ≤ p) = (q :: qs) ++ x :: v := by
        rw [hus', List.append_assoc, List.cons_append]
        exact dropWhile_append_cons_of_true_false _ (qs ++ x :: v) hr0 hqf
      have htw2 : (us ++ x :: z :: v).takeWhile (· ≤ p) = r0 := by
        rw [hus', List.append_assoc, List.cons_append]
        exact takeWhile_append_cons_of_true_false _ (qs ++ x :: z :: v) hr0 hqf
      have hdw2 : (us ++ x :: z :: v).dropWhile (· ≤ p) = (q :: qs) ++ x :: z :: v := by
        rw [hus', List.append_assoc, List.cons_append]
        exact dropWhile_append_cons_of_true_false _ (qs ++ x :: z :: v) hr0 hqf
      have hz' : ∀ a ∈ (q :: qs) ++ x :: v, z ≤ a := fun a ha ↦ by
        apply hz a
        rw [List.cons_append, hus', List.append_assoc]
        exact List.mem_cons_of_mem p (List.mem_append_right r0 ha)
      obtain ⟨L', R', h1, h2⟩ := peakRuns_rev_flatten_insert_after (q :: qs) v x z hz'
      refine ⟨(p :: r0).reverse ++ L', R', ?_, ?_⟩
      · rw [List.cons_append, peakRuns_cons, htw1, hdw1, List.map_cons, List.flatten_cons, h1,
          List.append_assoc]
      · rw [List.cons_append, peakRuns_cons, htw2, hdw2, List.map_cons, List.flatten_cons, h2,
          List.append_assoc]
termination_by u.length
decreasing_by
  · simp
  · have hlen : (q :: qs).length ≤ us.length := by
      rw [← hu']
      exact List.length_dropWhile_le _ _
    simp only [List.length_cons] at hlen ⊢
    omega

private lemma insertIdx_eq_take_append_cons_drop {α : Type*} (l : List α) (k : ℕ) (a : α)
    (hk : k ≤ l.length) : l.insertIdx k a = l.take k ++ a :: l.drop k := by
  induction l generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons b bs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
      simp [List.insertIdx_succ_cons, ih k' hk]

private lemma insertIdx_append_length {α : Type*} (L R : List α) (a : α) :
    (L ++ R).insertIdx L.length a = L ++ a :: R := by
  rw [insertIdx_eq_take_append_cons_drop _ _ _ (by simp)]
  simp

private lemma peakRuns_rev_flatten_map_succ {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ((peakRuns (ω.toWord.map Fin.succ)).map List.reverse).flatten =
      (oneDotTwoStackSort ω).toWord.map Fin.succ := by
  rw [peakRuns_map_strictMono Fin.strictMono_succ, toWord_oneDotTwoStackSort, List.map_flatten,
    List.map_map, List.map_map]
  congr 1
  ext r
  simp [Function.comp_def, List.map_reverse]

/-- Inserting `0` at index `0` commutes with `s_{1\dot{2}}`. -/
theorem oneDotTwoStackSort_insPerm_zero {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort (insPerm 0 ω) = insPerm 0 (oneDotTwoStackSort ω) := by
  apply Equiv.Perm.toWord_injective
  have htw : (ω.toWord.map Fin.succ).takeWhile (· ≤ (0 : Fin (n + 1))) = [] := by
    cases h : ω.toWord.map Fin.succ with
    | nil => simp
    | cons a as =>
      have ha : a ∈ ω.toWord.map Fin.succ := h ▸ List.mem_cons_self
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      simp
  have hdw : (ω.toWord.map Fin.succ).dropWhile (· ≤ (0 : Fin (n + 1))) =
      ω.toWord.map Fin.succ := by
    cases h : ω.toWord.map Fin.succ with
    | nil => simp
    | cons a as =>
      have ha : a ∈ ω.toWord.map Fin.succ := h ▸ List.mem_cons_self
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      simp
  rw [toWord_oneDotTwoStackSort, toWord_insPerm, toWord_insPerm]
  simp only [Fin.val_zero, List.insertIdx_zero, peakRuns_cons, htw, hdw, List.map_cons,
    List.flatten_cons, List.reverse_singleton, List.singleton_append]
  rw [peakRuns_rev_flatten_map_succ]

/-- Inserting `0` at index `k.succ` moves `0` under `s_{1\dot{2}}` to index
`((s_{1\dot{2}} ω).symm (ω k)).castSucc`. -/
theorem oneDotTwoStackSort_insPerm_succ {n : ℕ} (k : Fin n) (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort (insPerm k.succ ω) =
      insPerm ((oneDotTwoStackSort ω).symm (ω k)).castSucc (oneDotTwoStackSort ω) := by
  apply Equiv.Perm.toWord_injective
  let w := ω.toWord.map Fin.succ
  have hlen : w.length = n := by simp [w]
  have hk_lt : k.val < w.length := by rw [hlen]; exact k.isLt
  have hgetk : w[k.val]'hk_lt = (ω k).succ := by
    simp [w, Equiv.Perm.getElem_toWord]
  let u := w.take k.val
  let v := w.drop (k.val + 1)
  have hw_split : w = u ++ (ω k).succ :: v := by
    have h1 := (List.take_append_drop k.val w).symm
    rw [List.drop_eq_getElem_cons hk_lt, hgetk] at h1
    exact h1
  have hins : (insPerm k.succ ω).toWord = u ++ (ω k).succ :: 0 :: v := by
    rw [toWord_insPerm]
    change w.insertIdx (k.val + 1) 0 = u ++ (ω k).succ :: 0 :: v
    rw [insertIdx_eq_take_append_cons_drop w (k.val + 1) 0 (by omega)]
    rw [List.take_succ_eq_append_getElem hk_lt, hgetk, List.append_assoc, List.singleton_append]
  obtain ⟨L, R, h1, h2⟩ := peakRuns_rev_flatten_insert_after u v (ω k).succ 0
    (fun a _ ↦ Fin.zero_le a)
  rw [← hw_split, peakRuns_rev_flatten_map_succ] at h1
  have hnodup : ((oneDotTwoStackSort ω).toWord.map Fin.succ).Nodup :=
    (oneDotTwoStackSort ω).nodup_toWord.map (Fin.succ_injective n)
  let j : Fin n := (oneDotTwoStackSort ω).symm (ω k)
  have hj_lt : j.val < ((oneDotTwoStackSort ω).toWord.map Fin.succ).length := by simp
  have hL_lt : L.length < ((oneDotTwoStackSort ω).toWord.map Fin.succ).length := by
    rw [h1]; simp
  have hgetL : ((oneDotTwoStackSort ω).toWord.map Fin.succ)[L.length]'hL_lt = (ω k).succ := by
    simp_rw [h1]
    simp
  have hgetj : ((oneDotTwoStackSort ω).toWord.map Fin.succ)[j.val]'hj_lt = (ω k).succ := by
    rw [List.getElem_map, Equiv.Perm.getElem_toWord]
    simp [j]
  have hL_eq_j : L.length = j.val :=
    (List.Nodup.getElem_inj_iff hnodup).mp (hgetL.trans hgetj.symm)
  rw [toWord_oneDotTwoStackSort, hins, h2, toWord_insPerm]
  rw [← insertIdx_append_length L ((ω k).succ :: R) 0, ← h1, hL_eq_j]
  rfl

/-- Applying `s_{1\dot{2}}` to `insPerm i ω` yields `insPerm j (s_{1\dot{2}} ω)` for some `j`. -/
theorem oneDotTwoStackSort_insPerm_exists {n : ℕ} (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    ∃ j : Fin (n + 1), oneDotTwoStackSort (insPerm i ω) = insPerm j (oneDotTwoStackSort ω) := by
  refine Fin.cases ?_ ?_ i
  · exact ⟨0, oneDotTwoStackSort_insPerm_zero ω⟩
  · intro k
    exact ⟨((oneDotTwoStackSort ω).symm (ω k)).castSucc, oneDotTwoStackSort_insPerm_succ k ω⟩

/-- Iterating `s_{1\dot{2}}` on `insPerm i ω` yields `insPerm j (s_{1\dot{2}}^[t] ω)` for some
`j`. -/
theorem iterate_oneDotTwoStackSort_insPerm_exists {n : ℕ} (t : ℕ) (i : Fin (n + 1))
    (ω : Equiv.Perm (Fin n)) :
    ∃ j : Fin (n + 1),
      oneDotTwoStackSort^[t] (insPerm i ω) = insPerm j (oneDotTwoStackSort^[t] ω) := by
  induction t generalizing i ω with
  | zero => exact ⟨i, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨j₁, hj₁⟩ := oneDotTwoStackSort_insPerm_exists i ω
    rw [hj₁]
    exact ih j₁ (oneDotTwoStackSort ω)

private lemma filter_ne_zero_toWord_insPerm {n : ℕ} (j : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (insPerm j σ).toWord.filter (· ≠ 0) = incWord σ := by
  rw [toWord_insPerm, incWord_def]
  have hle : j.val ≤ (σ.toWord.map Fin.succ).length := by
    simp [Nat.le_of_lt_succ j.isLt]
  rw [insertIdx_eq_take_append_cons_drop _ _ _ hle, List.filter_append, List.filter_cons]
  have h0 : decide ((0 : Fin (n + 1)) ≠ 0) = false := decide_eq_false (not_not.mpr rfl)
  rw [h0]
  have htake : ((σ.toWord.map Fin.succ).take j.val).filter (· ≠ 0) =
      (σ.toWord.map Fin.succ).take j.val := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
    exact decide_eq_true (Fin.succ_ne_zero u)
  have hdrop : ((σ.toWord.map Fin.succ).drop j.val).filter (· ≠ 0) =
      (σ.toWord.map Fin.succ).drop j.val := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hx)
    exact decide_eq_true (Fin.succ_ne_zero u)
  simp only [htake, hdrop, Bool.false_eq_true, ↓reduceIte, List.take_append_drop]

/-- Removing `0` from the word of `s_{1\dot{2}} (insPerm i ω)` yields the incremented word
`incWord (s_{1\dot{2}} ω)`. -/
theorem filter_ne_zero_toWord_oneDotTwoStackSort_insPerm {n : ℕ} (i : Fin (n + 1))
    (ω : Equiv.Perm (Fin n)) :
    (oneDotTwoStackSort (insPerm i ω)).toWord.filter (· ≠ 0) =
      incWord (oneDotTwoStackSort ω) := by
  obtain ⟨j, hj⟩ := oneDotTwoStackSort_insPerm_exists i ω
  rw [hj]
  exact filter_ne_zero_toWord_insPerm j (oneDotTwoStackSort ω)

/-- Deleting the minimum entry `0` from `s_{1\dot{2}} (insPerm i ω)` leaves a sequence order-
isomorphic to `s_{1\dot{2}} ω`. -/
theorem isOrderIsomorphic_oneDotTwoStackSort_insPerm {n : ℕ} (i : Fin (n + 1))
    (ω : Equiv.Perm (Fin n)) :
    let σ := oneDotTwoStackSort (insPerm i ω)
    IsOrderIsomorphic (fun j : Fin n ↦ σ ((σ.symm 0).succAbove j)) (oneDotTwoStackSort ω) := by
  intro σ
  obtain ⟨r, hr⟩ := oneDotTwoStackSort_insPerm_exists i ω
  have hσ : σ = insPerm r (oneDotTwoStackSort ω) := hr
  rw [isOrderIsomorphic_def]
  intro a b
  simp only [hσ, insPerm_symm_zero, insPerm_apply_succAbove, Fin.succ_lt_succ_iff]

end InsertionCommutation

/-! ### 3. Enumeration of `t`-stack-sortable permutations under `s_{1\dot{2}}` -/

section EnumOneDotTwo

private lemma iterate_oneDotTwoStackSort_insPerm_zero {n : ℕ} (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    oneDotTwoStackSort^[t] (insPerm 0 ω) = insPerm 0 (oneDotTwoStackSort^[t] ω) := by
  induction t generalizing ω with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, oneDotTwoStackSort_insPerm_zero, ih,
      Function.iterate_succ_apply]

private lemma insPerm_zero_one (n : ℕ) :
    insPerm (0 : Fin (n + 1)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ ?_ x
  · simp
  · intro j
    rw [insPerm_apply_succAbove]
    simp

private lemma isMapTStackSortable_oneDotTwo_insPerm_iff {n : ℕ} (t : ℕ)
    (i : Fin (n + 1)) (ω : Equiv.Perm (Fin n)) :
    IsMapTStackSortable oneDotTwoStackSort t (insPerm i ω) ↔
      (oneDotTwoStackSort^[t] (insPerm i ω)) 0 = 0 ∧
      IsMapTStackSortable oneDotTwoStackSort t ω := by
  rw [isMapTStackSortable_iff, isMapTStackSortable_iff]
  obtain ⟨j, hj⟩ := iterate_oneDotTwoStackSort_insPerm_exists t i ω
  constructor
  · intro h1
    refine ⟨by simp [h1], ?_⟩
    have heq : insEquiv n (j, oneDotTwoStackSort^[t] ω) = insEquiv n (0, 1) := by
      simp only [insEquiv_apply, ← hj, h1, insPerm_zero_one]
    exact congrArg Prod.snd ((insEquiv n).injective heq)
  · rintro ⟨h0, hω⟩
    have hj0 : insPerm j (oneDotTwoStackSort^[t] ω) 0 = 0 := hj ▸ h0
    have hjeq : j = 0 := by
      have := congrArg (insPerm j (oneDotTwoStackSort^[t] ω)).symm hj0
      simpa using this.symm
    rw [hj, hjeq, hω, insPerm_zero_one]

/-- Among the `n + 1` insertions `insPerm i ω` of `0` into `ω : Equiv.Perm (Fin n)`, exactly
`min (t + 1) (n + 1)` have `0` in position `0` after `t` iterations of `s_{1\dot{2}}`. -/
theorem card_insPerm_zero_at_zero_iterate {n : ℕ} (t : ℕ) (ω : Equiv.Perm (Fin n)) :
    (Finset.univ.filter
      (fun i : Fin (n + 1) ↦ (oneDotTwoStackSort^[t] (insPerm i ω)) 0 = 0)).card =
      min (t + 1) (n + 1) := by
  induction t generalizing n ω with
  | zero =>
    have hfilt :
        Finset.univ.filter
          (fun i : Fin (n + 1) ↦ (oneDotTwoStackSort^[0] (insPerm i ω)) 0 = 0) = {0} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Function.iterate_zero_apply]
      constructor
      · intro h0
        have := congrArg (insPerm i ω).symm h0
        simpa using this.symm
      · rintro rfl; simp
    rw [hfilt, Finset.card_singleton]
    omega
  | succ t ih =>
    cases n with
    | zero =>
      have hfilt :
          Finset.univ.filter
            (fun i : Fin 1 ↦ (oneDotTwoStackSort^[t + 1] (insPerm i ω)) 0 = 0) = Finset.univ := by
        ext i
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, iff_true]
        exact Fin.eq_zero _
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      omega
    | succ m =>
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have h0 : (oneDotTwoStackSort^[t + 1] (insPerm 0 ω)) 0 = 0 := by
        rw [iterate_oneDotTwoStackSort_insPerm_zero, insPerm_apply_self]
      simp only [h0, ↓reduceIte]
      obtain ⟨σ, hσ⟩ := exists_extendLast_of_apply_last (oneDotTwoStackSort_apply_last ω)
      let e : Equiv.Perm (Fin (m + 1)) := ω.trans (oneDotTwoStackSort ω).symm
      have hstep : ∀ k : Fin (m + 1),
          ((oneDotTwoStackSort^[t + 1] (insPerm k.succ ω)) 0 = 0) ↔
            ((oneDotTwoStackSort^[t] (insPerm (e k) σ)) 0 = 0) := by
        intro k
        rw [Function.iterate_succ_apply, oneDotTwoStackSort_insPerm_succ]
        change (oneDotTwoStackSort^[t] (insPerm (e k).castSucc (oneDotTwoStackSort ω))) 0 = 0 ↔ _
        rw [hσ, insPerm_castSucc_extendLast, iterate_oneDotTwoStackSort_extendLast]
        have hzero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [hzero, extendLast_castSucc, Fin.castSucc_inj]
      have hsum :
          (∑ k : Fin (m + 1),
              if (oneDotTwoStackSort^[t + 1] (insPerm k.succ ω)) 0 = 0 then 1 else 0) =
            ∑ r : Fin (m + 1),
              if (oneDotTwoStackSort^[t] (insPerm r σ)) 0 = 0 then 1 else 0 := by
        have hcongr :
            (∑ k : Fin (m + 1),
                if (oneDotTwoStackSort^[t + 1] (insPerm k.succ ω)) 0 = 0 then 1 else 0) =
              ∑ k : Fin (m + 1),
                if (oneDotTwoStackSort^[t] (insPerm (e k) σ)) 0 = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hstep k]
        rw [hcongr]
        exact Equiv.sum_comp e
          (fun r : Fin (m + 1) ↦ if (oneDotTwoStackSort^[t] (insPerm r σ)) 0 = 0 then 1 else 0)
      rw [hsum, ← Finset.card_filter, ih σ]
      omega

/-- The number of `t`-stack-sortable permutations in `Equiv.Perm (Fin n)` under `s_{1\dot{2}}` is
`n!` for `n ≤ t` and `t! * (t + 1) ^ (n - t)` for `t < n`. -/
theorem card_tStackSortable_oneDotTwo (n t : ℕ) :
    (Finset.univ.filter
      (IsMapTStackSortable oneDotTwoStackSort t : Equiv.Perm (Fin n) → Prop)).card =
      if n ≤ t then n.factorial else t.factorial * (t + 1) ^ (n - t) := by
  induction n with
  | zero =>
    have hfilt :
        Finset.univ.filter
          (IsMapTStackSortable oneDotTwoStackSort t : Equiv.Perm (Fin 0) → Prop) =
          Finset.univ := by
      ext ω
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true, isMapTStackSortable_iff]
      exact Subsingleton.elim _ _
    rw [hfilt]
    simp
  | succ m ih =>
    by_cases hmt : m + 1 ≤ t
    · have hfilt :
          Finset.univ.filter
            (IsMapTStackSortable oneDotTwoStackSort t : Equiv.Perm (Fin (m + 1)) → Prop) =
            Finset.univ := by
        ext ω
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, iff_true, isMapTStackSortable_iff]
        exact iterate_oneDotTwoStackSort_of_pred_le (by omega) ω
      rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp [hmt]
    · have htm : t ≤ m := by omega
      have hrec :
          (Finset.univ.filter
            (IsMapTStackSortable oneDotTwoStackSort t : Equiv.Perm (Fin (m + 1)) → Prop)).card =
            (Finset.univ.filter
              (IsMapTStackSortable oneDotTwoStackSort t : Equiv.Perm (Fin m) → Prop)).card *
              (t + 1) := by
        rw [Finset.card_filter]
        rw [← Equiv.sum_comp (insEquiv m)]
        simp only [insEquiv_apply]
        rw [Fintype.sum_prod_type_right]
        have hinner : ∀ ω : Equiv.Perm (Fin m),
            (∑ i : Fin (m + 1),
                if IsMapTStackSortable oneDotTwoStackSort t (insPerm i ω) then 1 else 0) =
              if IsMapTStackSortable oneDotTwoStackSort t ω then t + 1 else 0 := by
          intro ω
          by_cases hω : IsMapTStackSortable oneDotTwoStackSort t ω
          · simp only [hω, ↓reduceIte]
            have hcongr :
                (∑ i : Fin (m + 1),
                    if IsMapTStackSortable oneDotTwoStackSort t (insPerm i ω) then 1 else 0) =
                  ∑ i : Fin (m + 1),
                    if (oneDotTwoStackSort^[t] (insPerm i ω)) 0 = 0 then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [isMapTStackSortable_oneDotTwo_insPerm_iff, hω, and_true]
            rw [hcongr, ← Finset.card_filter, card_insPerm_zero_at_zero_iterate]
            omega
          · simp only [hω, ↓reduceIte]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hnot : ¬ IsMapTStackSortable oneDotTwoStackSort t (insPerm i ω) := by
              rw [isMapTStackSortable_oneDotTwo_insPerm_iff]
              exact fun h ↦ hω h.2
            simp only [hnot, ↓reduceIte]
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hrec, ih]
      simp only [hmt, ↓reduceIte]
      by_cases hmle : m ≤ t
      · have hmeq : m = t := by omega
        subst hmeq
        simp
      · simp only [hmle, ↓reduceIte]
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega

end EnumOneDotTwo

/-! ### 4. Enumeration of `t`-stack-sortable permutations under `s_{2\dot{1}}` -/

section EnumTwoDotOne

/-- For `n ≥ 2` and `t ≥ 1`, no permutation on `Fin n` is `t`-stack-sortable under
`s_{2\dot{1}}`. -/
theorem not_isMapTStackSortable_twoDotOne {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (ω : Equiv.Perm (Fin n)) : ¬ IsMapTStackSortable twoDotOneStackSort t ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [isMapTStackSortable_iff, Function.iterate_succ_apply']
  intro h1
  have hlast : twoDotOneStackSort (twoDotOneStackSort^[s] ω) (Fin.last m) = 0 :=
    twoDotOneStackSort_apply_last (twoDotOneStackSort^[s] ω)
  rw [h1] at hlast
  have hval := congrArg Fin.val hlast
  simp only [Equiv.Perm.coe_one, id_eq, Fin.val_last, Fin.val_zero] at hval
  omega

/-- For `n ≥ 1` and `t ≥ 1`, the number of `t`-stack-sortable permutations in `Equiv.Perm (Fin n)`
under `s_{2\dot{1}}` is `1` when `n = 1` and `0` otherwise. -/
theorem card_tStackSortable_twoDotOne (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (Finset.univ.filter
      (IsMapTStackSortable twoDotOneStackSort t : Equiv.Perm (Fin n) → Prop)).card =
      if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hfilt :
        Finset.univ.filter
          (IsMapTStackSortable twoDotOneStackSort t : Equiv.Perm (Fin 1) → Prop) =
          Finset.univ := by
      ext ω
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true, isMapTStackSortable_iff]
      exact Subsingleton.elim _ _
    rw [hfilt]
    simp
  · have hn2 : 2 ≤ n := by omega
    have hfilt :
        Finset.univ.filter
          (IsMapTStackSortable twoDotOneStackSort t : Equiv.Perm (Fin n) → Prop) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      exact not_isMapTStackSortable_twoDotOne hn2 ht ω
    rw [hfilt]
    simp [hn1]

end EnumTwoDotOne

end Papers.arxiv_2411_11914
