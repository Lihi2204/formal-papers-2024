module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.ProductInt

import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Two-Pointer Disjoint-Sum Permutations in `ℤ × H`

Helper lemmas for subinterval-sum list characterizations and shifted two-pointer permutations of
positive-first-coordinate finite subsets of `ℤ × H`, used by `KravitzProdInt`.

## Main declarations

- `list_sum_fst`, `list_sum_fst_pos`, `list_sum_fst_neg`, `list_drop_sum_fst_pos`,
  `list_take_succ_sum_fst_pos`, `list_take_sum_fst_le`, `list_take_succ_sum_fst_lt`,
  `list_drop_sum_fst_le`, `take_drop_append`: list-sum and slice helpers on `ℤ × H`.
- `isAddSubsetSequenceable_of_list`: list-based subinterval criterion for `IsAddSubsetSequenceable`.
- `exists_perm_disjoint_sums_shifted`: shifted two-pointer permutation theorem avoiding a target
  shift `c` with `c.1 = 0`.
-/

public section

namespace Papers.arxiv_2407_15785

universe u

section ListHelpers

lemma list_sum_fst {H : Type u} [AddCommGroup H] (l : List (ℤ × H)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma list_sum_fst_nonneg {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) ≤ x.1) : 0 ≤ l.sum.1 := by
  rw [list_sum_fst]
  exact List.sum_nonneg fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact hl y hy

lemma list_sum_fst_nonpos {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, x.1 ≤ (0 : ℤ)) : l.sum.1 ≤ 0 := by
  rw [list_sum_fst]
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    have hy : y.1 ≤ 0 := hl y List.mem_cons_self
    have hys := ih fun z hz ↦ hl z (List.mem_cons_of_mem y hz)
    omega

lemma list_sum_fst_pos {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hne : l ≠ []) (hl : ∀ x ∈ l, (0 : ℤ) < x.1) : 0 < l.sum.1 := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : 0 < x.1 := hl x List.mem_cons_self
  have hxs : 0 ≤ xs.sum.1 :=
    list_sum_fst_nonneg fun y hy ↦ (hl y (List.mem_cons_of_mem x hy)).le
  rw [List.sum_cons, Prod.fst_add]
  omega

lemma list_sum_fst_neg {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hne : l ≠ []) (hl : ∀ x ∈ l, x.1 < (0 : ℤ)) : l.sum.1 < 0 := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x.1 < 0 := hl x List.mem_cons_self
  have hxs : xs.sum.1 ≤ 0 :=
    list_sum_fst_nonpos fun y hy ↦ (hl y (List.mem_cons_of_mem x hy)).le
  rw [List.sum_cons, Prod.fst_add]
  omega

lemma list_drop_sum_fst_pos {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) < x.1) {i : ℕ} (hi : i < l.length) :
    0 < (l.drop i).sum.1 := by
  refine list_sum_fst_pos (List.ne_nil_of_length_pos (by simp; omega)) fun x hx ↦ ?_
  exact hl x (List.mem_of_mem_drop hx)

lemma list_take_succ_sum_fst_pos {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) < x.1) {j : ℕ} (hj : j < l.length) :
    0 < (l.take (j + 1)).sum.1 := by
  refine list_sum_fst_pos (List.ne_nil_of_length_pos ?_) fun x hx ↦ ?_
  · rw [List.length_take_of_le (by omega)]; omega
  · exact hl x (List.mem_of_mem_take hx)

lemma list_take_sum_fst_le {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) < x.1) (s : ℕ) : (l.take s).sum.1 ≤ l.sum.1 := by
  have h1 := congrArg (fun p : ℤ × H ↦ p.1) (congrArg List.sum (List.take_append_drop s l))
  rw [List.sum_append, Prod.fst_add] at h1
  have hd : 0 ≤ (l.drop s).sum.1 :=
    list_sum_fst_nonneg fun x hx ↦ (hl x (List.mem_of_mem_drop hx)).le
  omega

lemma list_take_succ_sum_fst_lt {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) < x.1) {j : ℕ} (hj : j + 1 < l.length) :
    (l.take (j + 1)).sum.1 < l.sum.1 := by
  have h1 := congrArg (fun p : ℤ × H ↦ p.1) (congrArg List.sum (List.take_append_drop (j + 1) l))
  rw [List.sum_append, Prod.fst_add] at h1
  have hd : 0 < (l.drop (j + 1)).sum.1 := list_drop_sum_fst_pos hl hj
  omega

lemma list_drop_sum_fst_le {H : Type u} [AddCommGroup H] {l : List (ℤ × H)}
    (hl : ∀ x ∈ l, (0 : ℤ) < x.1) (r : ℕ) : (l.drop r).sum.1 ≤ l.sum.1 := by
  have h1 := congrArg (fun p : ℤ × H ↦ p.1) (congrArg List.sum (List.take_append_drop r l))
  rw [List.sum_append, Prod.fst_add] at h1
  have ht : 0 ≤ (l.take r).sum.1 :=
    list_sum_fst_nonneg fun x hx ↦ (hl x (List.mem_of_mem_take hx)).le
  omega

lemma perm_toList_cons {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∈ A) {l : List α} (hl : l.Perm (A.erase a).toList) :
    (a :: l).Perm A.toList := by
  have hl_nd : l.Nodup := hl.nodup_iff.mpr (A.erase a).nodup_toList
  have ha_not : a ∉ l := fun h ↦ by simpa using hl.mem_iff.mp h
  refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨ha_not, hl_nd⟩) A.nodup_toList).mpr
    fun x ↦ ?_
  simp only [List.mem_cons, hl.mem_iff, Finset.mem_toList, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) (fun hx ↦ hx.2),
    fun hx ↦ by by_cases hax : x = a <;> simp_all⟩

lemma perm_toList_append_singleton {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∈ A) {l : List α} (hl : l.Perm (A.erase a).toList) :
    (l ++ [a]).Perm A.toList :=
  (List.perm_append_singleton a l).trans (perm_toList_cons ha hl)

lemma list_take_drop_eq_ofFn {α : Type*} (w : List α) {i j : ℕ} (hij : i ≤ j)
    (hj : j < w.length) :
    (w.take (j + 1)).drop i =
      List.ofFn (fun t : Fin (j + 1 - i) ↦ w[i + t.1]'(by omega)) := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · simp only [List.length_drop, List.length_take_of_le (by omega : j + 1 ≤ w.length),
      List.length_ofFn]
  · simp [List.getElem_drop, List.getElem_take]

lemma sum_Icc_getElem_eq_take_drop_sum {M : Type*} [AddCommMonoid M]
    (w : List M) (i j : Fin w.length) (hij : i ≤ j) :
    ∑ k ∈ Finset.Icc i j, w[k] = ((w.take (j.1 + 1)).drop i.1).sum := by
  rw [list_take_drop_eq_ofFn w hij j.2, List.sum_ofFn]
  refine Finset.sum_bij' (fun k hk ↦ ⟨k.1 - i.1, by
      have hk' := Finset.mem_Icc.mp hk
      have h1 : i.1 ≤ k.1 := hk'.1
      have h2 : k.1 ≤ j.1 := hk'.2
      omega⟩)
    (fun t _ ↦ ⟨i.1 + t.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro t _; simp only [Finset.mem_Icc, Fin.le_def]; omega
  · intro k hk
    have h1 : i.1 ≤ k.1 := (Finset.mem_Icc.mp hk).1
    exact Fin.ext (by dsimp only; omega)
  · intro t _; exact Fin.ext (by dsimp only; omega)
  · intro k hk
    have h1 : i.1 ≤ k.1 := (Finset.mem_Icc.mp hk).1
    simp [h1]

lemma isAddSubsetSequenceable_of_list {H : Type u} [AddCommGroup H]
    (S : Finset (ℤ × H)) (w : List (ℤ × H)) (hw_nd : w.Nodup)
    (hw_mem : ∀ x, x ∈ w ↔ x ∈ S)
    (hw_sub : ∀ i j : ℕ, i ≤ j → j < w.length → ¬(i = 0 ∧ j + 1 = w.length) →
      ((w.take (j + 1)).drop i).sum ≠ 0) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  let a : Fin w.length → ℤ × H := fun k ↦ w[k]
  have ha_inj : Function.Injective a := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hw_nd).mp h)
  have ha_rng : Set.range a = (S : Set (ℤ × H)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, a, ← hw_mem]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem k.2, fun hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨k, hk⟩, rfl⟩⟩
  refine ⟨w.length, a, ha_inj, ha_rng, ?_⟩
  refine (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero a).mpr fun i j hij hnot ↦ ?_
  change ∑ k ∈ Finset.Icc i j, w[k] ≠ 0
  rw [sum_Icc_getElem_eq_take_drop_sum w i j hij]
  exact hw_sub i.1 j.1 hij j.2 hnot

lemma take_drop_append {α : Type*} (u v : List α) {i j : ℕ} (_hij : i ≤ j)
    (_hj : j < (u ++ v).length) :
    ((u ++ v).take (j + 1)).drop i =
      if j < u.length then (u.take (j + 1)).drop i
      else if u.length ≤ i then (v.take (j + 1 - u.length)).drop (i - u.length)
      else u.drop i ++ v.take (j + 1 - u.length) := by
  split_ifs with hj_lt hi_ge
  · have h1 : j + 1 ≤ u.length := by omega
    rw [List.take_append_of_le_length h1]
  · have h1 : u.length ≤ j + 1 := by omega
    rw [List.take_append, List.take_of_length_le h1, List.drop_append,
      List.drop_eq_nil_of_le hi_ge, List.nil_append]
  · have h1 : u.length ≤ j + 1 := by omega
    have hi_lt : i ≤ u.length := by omega
    rw [List.take_append, List.take_of_length_le h1, List.drop_append_of_le_length hi_lt]

lemma list_map_neg_sum {M : Type*} [AddCommGroup M] (l : List M) :
    (l.map (-·)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; abel

end ListHelpers

section TwoPointerProd

private lemma exists_perm_suffix_sum_ne_prod {H : Type u} [AddCommGroup H]
    (l : List (ℤ × H)) (hl_nd : l.Nodup) (hl_pos : ∀ x ∈ l, (0 : ℤ) < x.1)
    {t : ℤ × H} (ht : t.1 < l.sum.1) :
    ∃ l' : List (ℤ × H), l'.Perm l ∧ ∀ i < l'.length, (l'.drop i).sum ≠ t := by
  by_cases hno : ∀ i < l.length, (l.drop i).sum ≠ t
  · exact ⟨l, List.Perm.refl l, hno⟩
  push Not at hno
  rcases hno with ⟨i, hi_lt, hi_eq⟩
  have hi0 : i ≠ 0 := by
    intro h0
    subst h0
    simp only [List.drop_zero] at hi_eq
    rw [hi_eq] at ht
    exact lt_irrefl _ ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  let pref := l.take k
  let a := l[k]
  let b := l[k + 1]
  let rest := l.drop (k + 2)
  have hl_eq : l = pref ++ a :: b :: rest := by
    have h1 : l.take k ++ l.drop k = l := List.take_append_drop k l
    have h2 : l.drop k = a :: l.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : l.drop (k + 1) = b :: rest := List.drop_eq_getElem_cons hi_lt
    rw [h2, h3] at h1
    exact h1.symm
  have hab : a ≠ b := by
    have hnd : (pref ++ a :: b :: rest).Nodup := hl_eq ▸ hl_nd
    have hnd2 : (a :: b :: rest).Nodup := hnd.of_append_right
    exact fun h ↦ (List.nodup_cons.mp hnd2).1 (h ▸ List.mem_cons_self)
  have ha_pos : 0 < a.1 := hl_pos a (List.getElem_mem (by omega))
  have hb_pos : 0 < b.1 := hl_pos b (List.getElem_mem hi_lt)
  have hpref_len : pref.length = k := List.length_take_of_le (by omega)
  let l' := pref ++ b :: a :: rest
  refine ⟨l', ?_, fun r hr ↦ ?_⟩
  · rw [hl_eq]
    exact List.Perm.append_left pref (List.Perm.swap a b rest)
  · have hbrest : b + rest.sum = t := by
      have h3 : l.drop (k + 1) = b :: rest := List.drop_eq_getElem_cons hi_lt
      simpa [h3] using hi_eq
    have hbrest_fst : b.1 + rest.sum.1 = t.1 := by
      have := congrArg Prod.fst hbrest
      simpa using this
    rcases lt_trichotomy r (k + 1) with hr_lt | rfl | hr_gt
    · have hr_le : r ≤ pref.length := by omega
      have hd1 : l'.drop r = pref.drop r ++ b :: a :: rest := List.drop_append_of_le_length hr_le
      have hpref_nn : 0 ≤ (pref.drop r).sum.1 :=
        list_sum_fst_nonneg fun x hx ↦
          (hl_pos x (hl_eq ▸ List.mem_append_left _ (List.mem_of_mem_drop hx))).le
      intro hEq
      have hfst := congrArg Prod.fst hEq
      rw [hd1, List.sum_append, List.sum_cons, List.sum_cons] at hfst
      simp only [Prod.fst_add] at hfst
      omega
    · have hpk : (pref ++ [b]).length = k + 1 := by simp [hpref_len]
      have hd : l'.drop (k + 1) = a :: rest := by
        have h : l' = (pref ++ [b]) ++ (a :: rest) := by simp [l']
        rw [h, List.drop_append, List.drop_eq_nil_of_le hpk.le, List.nil_append, hpk,
          Nat.sub_self, List.drop_zero]
      rw [hd, List.sum_cons, ← hbrest]
      intro hEq
      exact hab (add_right_cancel hEq)
    · have hpba : (pref ++ [b, a]).length = k + 2 := by simp [hpref_len]
      have hd : l'.drop r = rest.drop (r - (k + 2)) := by
        have h : l' = (pref ++ [b, a]) ++ rest := by simp [l']
        rw [h, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpba]
      have hrest_pos : ∀ x ∈ rest, (0 : ℤ) < x.1 := fun x hx ↦
        hl_pos x (hl_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hx)))
      have hdrop_le : (rest.drop (r - (k + 2))).sum.1 ≤ rest.sum.1 :=
        list_drop_sum_fst_le hrest_pos (r - (k + 2))
      intro hEq
      have hfst := congrArg Prod.fst hEq
      rw [hd] at hfst
      omega

private lemma exists_perm_prefix_sum_ne_prod {H : Type u} [AddCommGroup H]
    (l : List (ℤ × H)) (hl_nd : l.Nodup) (hl_pos : ∀ x ∈ l, (0 : ℤ) < x.1)
    {t : ℤ × H} (ht : t.1 < l.sum.1) :
    ∃ l' : List (ℤ × H), l'.Perm l ∧ ∀ j < l'.length, (l'.take (j + 1)).sum ≠ t := by
  have hrev_pos : ∀ x ∈ l.reverse, (0 : ℤ) < x.1 :=
    fun x hx ↦ hl_pos x (List.mem_reverse.mp hx)
  have hrev_sum : l.reverse.sum = l.sum := (List.reverse_perm l).sum_eq
  obtain ⟨r, hr_perm, hr_avoid⟩ := exists_perm_suffix_sum_ne_prod l.reverse
    (List.nodup_reverse.mpr hl_nd) hrev_pos (hrev_sum ▸ ht)
  refine ⟨r.reverse, ?_, fun j hj ↦ ?_⟩
  · exact (List.reverse_perm r).trans (hr_perm.trans (List.reverse_perm l))
  · rw [List.length_reverse] at hj
    rw [List.take_reverse, (List.reverse_perm _).sum_eq]
    exact hr_avoid (r.length - (j + 1)) (by omega)

private lemma exists_perm_split_avoiding_prod {H : Type u} [AddCommGroup H]
    (l : List (ℤ × H)) (hl_nd : l.Nodup) (hl_pos : ∀ x ∈ l, (0 : ℤ) < x.1)
    {t : ℤ × H} (ht_pos : 0 < t.1) (ht : t.1 < l.sum.1) :
    ∃ t_pref t_rest : List (ℤ × H), (t_pref ++ t_rest).Perm l ∧ 0 < t_pref.length ∧
      t.1 ≤ t_pref.sum.1 ∧ t_pref.sum ≠ t ∧
      (∀ j < t_pref.length - 1, (t_pref.take (j + 1)).sum.1 < t.1) := by
  classical
  obtain ⟨l', hl'_perm, hl'_avoid⟩ := exists_perm_prefix_sum_ne_prod l hl_nd hl_pos ht
  have hl'_sum : l'.sum = l.sum := hl'_perm.sum_eq
  have hl'_sum_fst : t.1 < l'.sum.1 := hl'_sum ▸ ht
  have hlen_pos : 0 < l'.length := by
    by_contra h0
    have hnil : l' = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [hnil, List.sum_nil, Prod.fst_zero] at hl'_sum_fst
    omega
  have hex : ∃ k : ℕ, k < l'.length ∧ t.1 ≤ (l'.take (k + 1)).sum.1 :=
    ⟨l'.length - 1, by omega, by
      rw [show l'.length - 1 + 1 = l'.length by omega, List.take_length]
      exact hl'_sum_fst.le⟩
  let k := Nat.find hex
  have hk_spec : k < l'.length ∧ t.1 ≤ (l'.take (k + 1)).sum.1 := Nat.find_spec hex
  refine ⟨l'.take (k + 1), l'.drop (k + 1), ?_, ?_, hk_spec.2, hl'_avoid k hk_spec.1,
    fun j hj ↦ ?_⟩
  · simpa [List.take_append_drop] using hl'_perm
  · rw [List.length_take_of_le (by omega)]; omega
  · rw [List.length_take_of_le (by omega)] at hj
    have hj_lt_k : j < k := by omega
    have hnot : ¬(j < l'.length ∧ t.1 ≤ (l'.take (j + 1)).sum.1) := Nat.find_min hex hj_lt_k
    rw [List.take_take, min_eq_left (by omega)]
    by_contra hge
    exact hnot ⟨by omega, by omega⟩

private lemma twoPointer_exists_prod {H : Type u} [AddCommGroup H]
    (B_sum d : ℤ × H) (hd : 0 < d.1) :
    ∀ n : ℕ, ∀ (u v : ℤ × H) (A B : Finset (ℤ × H)), A.card + B.card = n →
      (∀ a ∈ A, (0 : ℤ) < a.1) → (∀ b ∈ B, (0 : ℤ) < b.1) →
      u + ∑ a ∈ A, a = B_sum + d →
      v + ∑ b ∈ B, b = B_sum →
      u ≠ v → (A.Nonempty → u ≠ B_sum) → d ∉ A →
      ∃ lp lq : List (ℤ × H), lp.Perm A.toList ∧ lq.Perm B.toList ∧
        (∀ i < lp.length, ∀ j < lq.length,
          (lp.drop i).sum + u ≠ v + (lq.take (j + 1)).sum) ∧
        (u.1 ≤ v.1 → ∀ i < lp.length, (lp.drop i).sum + u ≠ v) ∧
        (v.1 < u.1 → ∀ j < lq.length, v + (lq.take (j + 1)).sum ≠ u) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v A B hcard hApos hBpos hA hB huv huB hdA
    have hA_fst : u.1 + (∑ a ∈ A, a).1 = B_sum.1 + d.1 := by
      have := congrArg Prod.fst hA; simpa using this
    have hB_fst : v.1 + (∑ b ∈ B, b).1 = B_sum.1 := by
      have := congrArg Prod.fst hB; simpa using this
    by_cases hAne : A = ∅
    · subst hAne
      simp only [Finset.sum_empty, add_zero, Prod.fst_zero] at hA hA_fst
      have hB_nn : 0 ≤ (∑ b ∈ B, b).1 := by
        rw [← Finset.sum_toList]
        exact list_sum_fst_nonneg fun b hb ↦ (hBpos b (Finset.mem_toList.mp hb)).le
      have hvu : v.1 < u.1 := by omega
      refine ⟨[], B.toList, by simp, List.Perm.refl _, fun i hi ↦ by simp at hi,
        fun huv' ↦ by omega, fun _ j hj ↦ ?_⟩
      have htake_le : (B.toList.take (j + 1)).sum.1 ≤ B.toList.sum.1 :=
        list_take_sum_fst_le (fun b hb ↦ hBpos b (Finset.mem_toList.mp hb)) (j + 1)
      rw [Finset.sum_toList] at htake_le
      intro hEq
      have hfst := congrArg Prod.fst hEq
      rw [Prod.fst_add] at hfst
      omega
    have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
    by_cases hBne : B = ∅
    · subst hBne
      simp only [Finset.sum_empty, add_zero, Prod.fst_zero] at hB hB_fst
      subst hB
      rcases le_or_gt u.1 v.1 with huv_le | hvu_lt
      · rcases eq_or_lt_of_le huv_le with huv_eq | huv_lt
        · refine ⟨A.toList, [], List.Perm.refl _, by simp, fun _ _ _ hj ↦ by simp at hj,
            fun _ i hi ↦ ?_, fun hvu' ↦ by omega⟩
          have hd_pos : 0 < (A.toList.drop i).sum.1 :=
            list_drop_sum_fst_pos (fun a ha ↦ hApos a (Finset.mem_toList.mp ha)) hi
          intro hEq
          have hfst := congrArg Prod.fst hEq
          rw [Prod.fst_add] at hfst
          omega
        · have htarget : (v - u).1 < A.toList.sum.1 := by
            rw [Finset.sum_toList]
            simp only [Prod.fst_sub]
            omega
          obtain ⟨lp, hlp_perm, hlp_avoid⟩ := exists_perm_suffix_sum_ne_prod A.toList
            A.nodup_toList (fun a ha ↦ hApos a (Finset.mem_toList.mp ha)) htarget
          refine ⟨lp, [], hlp_perm, by simp, fun _ _ _ hj ↦ by simp at hj,
            fun _ i hi ↦ ?_, fun hvu' ↦ by omega⟩
          have hne := hlp_avoid i hi
          intro hEq
          exact hne (eq_sub_iff_add_eq.mpr hEq)
      · refine ⟨A.toList, [], List.Perm.refl _, by simp, fun _ _ _ hj ↦ by simp at hj,
          fun huv' ↦ by omega, fun _ j hj ↦ by simp at hj⟩
    have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBne
    rcases le_or_gt u.1 v.1 with huv_le | hvu_lt
    · have hsumB_pos : 0 < (∑ b ∈ B, b).1 := by
        rw [← Finset.sum_toList]
        exact list_sum_fst_pos (by
          intro h
          exact hBne (Finset.toList_eq_nil.mp h)) (fun b hb ↦ hBpos b (Finset.mem_toList.mp hb))
      have hv_lt_B : v.1 < B_sum.1 := by omega
      have hchoose : ∃ a ∈ A, u + a ≠ v ∧ ((A.erase a).Nonempty → u + a ≠ B_sum) := by
        by_cases hAc1 : A.card = 1
        · obtain ⟨a, hAeq⟩ := Finset.card_eq_one.mp hAc1
          subst hAeq
          refine ⟨a, Finset.mem_singleton_self a, ?_, fun hne ↦ by simp at hne⟩
          simp only [Finset.sum_singleton] at hA_fst
          intro hEq
          have hfst := congrArg Prod.fst hEq
          rw [Prod.fst_add] at hfst
          omega
        by_cases hAc2 : A.card = 2
        · obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.mp hAc2
          subst hAeq
          have hsumA : ∑ a ∈ ({a₁, a₂} : Finset (ℤ × H)), a = a₁ + a₂ := Finset.sum_pair ha12
          rw [hsumA] at hA
          by_cases h1 : u + a₁ ≠ v ∧ u + a₁ ≠ B_sum
          · exact ⟨a₁, Finset.mem_insert_self _ _, h1.1, fun _ ↦ h1.2⟩
          · refine ⟨a₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, fun _ ↦ ?_⟩
            · intro h2v
              rcases not_and_or.mp h1 with h1v | h1B
              · have h1v' : u + a₁ = v := not_ne_iff.mp h1v
                exact ha12 (add_left_cancel (h1v'.trans h2v.symm))
              · have h1B' : u + a₁ = B_sum := not_ne_iff.mp h1B
                have ha2d : a₂ = d := by
                  have : u + a₁ + a₂ = B_sum + d := by rw [add_assoc, hA]
                  rw [h1B'] at this
                  exact add_left_cancel this
                exact hdA (ha2d ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · intro h2B
              rcases not_and_or.mp h1 with h1v | h1B
              · have h1v' : u + a₁ = v := not_ne_iff.mp h1v
                have ha1d : a₁ = d := by
                  have : u + a₂ + a₁ = B_sum + d := by
                    calc u + a₂ + a₁ = u + (a₁ + a₂) := by abel
                      _ = B_sum + d := hA
                  rw [h2B] at this
                  exact add_left_cancel this
                exact hdA (ha1d ▸ Finset.mem_insert_self _ _)
              · have h1B' : u + a₁ = B_sum := not_ne_iff.mp h1B
                exact ha12 (add_left_cancel (h1B'.trans h2B.symm))
        · have hAc3 : 3 ≤ A.card := by
            have := hA_ne.card_pos
            omega
          let A' := (A.erase (v - u)).erase (B_sum - u)
          have hcard1 : A.card - 1 ≤ (A.erase (v - u)).card := Finset.pred_card_le_card_erase
          have hcard2 : (A.erase (v - u)).card - 1 ≤ A'.card := Finset.pred_card_le_card_erase
          have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hA'ne
          have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
          have hane1 : a ≠ v - u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          have hane2 : a ≠ B_sum - u := Finset.ne_of_mem_erase ha
          refine ⟨a, haA, fun h ↦ hane1 (eq_sub_of_add_eq' h),
            fun _ h ↦ hane2 (eq_sub_of_add_eq' h)⟩
      obtain ⟨a, haA, hauv, hauB⟩ := hchoose
      let A' := A.erase a
      have hcard' : A'.card + B.card < n := by
        have hlt : A'.card < A.card := Finset.card_erase_lt_of_mem haA
        omega
      have hA' : (u + a) + ∑ x ∈ A', x = B_sum + d := by
        have hsum := Finset.add_sum_erase A id haA
        simp only [id_eq] at hsum
        change a + ∑ x ∈ A', x = ∑ x ∈ A, x at hsum
        rw [add_assoc, hsum, hA]
      have hdA' : d ∉ A' := fun h ↦ hdA (Finset.mem_of_mem_erase h)
      obtain ⟨lp', lq, hlp'_perm, hlq_perm, hdisj, hl_avoid, hq_avoid⟩ :=
        ih (A'.card + B.card) hcard' (u + a) v A' B rfl
          (fun x hx ↦ hApos x (Finset.mem_of_mem_erase hx)) hBpos hA' hB hauv hauB hdA'
      have hA'pos : ∀ x ∈ lp', (0 : ℤ) < x.1 := fun x hx ↦
        hApos x (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlp'_perm.mem_iff.mp hx)))
      have hBpos' : ∀ y ∈ lq, (0 : ℤ) < y.1 := fun y hy ↦
        hBpos y (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hy))
      refine ⟨lp' ++ [a], lq, perm_toList_append_singleton haA hlp'_perm, hlq_perm,
        fun i hi j hj ↦ ?_, fun _ i hi ↦ ?_, fun hvu' ↦ by omega⟩
      · rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [List.drop_append_of_le_length hilt.le]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          have h := hdisj i hilt j hj
          intro hEq
          apply h
          rw [← hEq]
          abel
        · rw [List.drop_left]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          rcases le_or_gt (u + a).1 v.1 with hle | hgt
          · rw [Prod.fst_add] at hle
            have hp := list_take_succ_sum_fst_pos hBpos' hj
            intro hEq
            have hfst := congrArg Prod.fst hEq
            simp only [Prod.fst_add] at hfst
            omega
          · have hq := hq_avoid hgt j hj
            intro hEq
            apply hq
            calc v + (lq.take (j + 1)).sum = a + u := hEq.symm
              _ = u + a := add_comm a u
      · rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [List.drop_append_of_le_length hilt.le]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          rcases le_or_gt (u + a).1 v.1 with hle | hgt
          · have hl := hl_avoid hle i hilt
            intro hEq
            apply hl
            rw [← hEq]
            abel
          · rw [Prod.fst_add] at hgt
            have hp := list_drop_sum_fst_pos hA'pos hilt
            intro hEq
            have hfst := congrArg Prod.fst hEq
            simp only [Prod.fst_add] at hfst
            omega
        · rw [List.drop_left]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          intro hEq
          apply hauv
          rw [← hEq]
          abel
    · have hchoose : ∃ b ∈ B, v + b ≠ u := by
        by_cases hBc1 : B.card = 1
        · obtain ⟨b, hBeq⟩ := Finset.card_eq_one.mp hBc1
          subst hBeq
          simp only [Finset.sum_singleton] at hB
          exact ⟨b, Finset.mem_singleton_self b, fun h ↦ huB hA_ne (hB ▸ h).symm⟩
        · have hBc2 : 1 < B.card := by
            have := hB_ne.card_pos
            omega
          obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hBc2
          by_cases h1 : v + b₁ = u
          · exact ⟨b₂, hb₂, fun h2 ↦ hb12 (add_left_cancel (h1.trans h2.symm))⟩
          · exact ⟨b₁, hb₁, h1⟩
      obtain ⟨b, hbB, hbuv⟩ := hchoose
      let B' := B.erase b
      have hcard' : A.card + B'.card < n := by
        have hlt : B'.card < B.card := Finset.card_erase_lt_of_mem hbB
        omega
      have hB' : (v + b) + ∑ y ∈ B', y = B_sum := by
        have hsum := Finset.add_sum_erase B id hbB
        simp only [id_eq] at hsum
        change b + ∑ y ∈ B', y = ∑ y ∈ B, y at hsum
        rw [add_assoc, hsum, hB]
      obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj, hl_avoid, hq_avoid⟩ :=
        ih (A.card + B'.card) hcard' u (v + b) A B' rfl hApos
          (fun y hy ↦ hBpos y (Finset.mem_of_mem_erase hy)) hA hB' hbuv.symm huB hdA
      have hApos' : ∀ x ∈ lp, (0 : ℤ) < x.1 := fun x hx ↦
        hApos x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx))
      have hB'pos : ∀ y ∈ lq', (0 : ℤ) < y.1 := fun y hy ↦
        hBpos y (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hy)))
      refine ⟨lp, b :: lq', hlp_perm, perm_toList_cons hbB hlq'_perm,
        fun i hi j hj ↦ ?_, fun huv' ↦ by omega, fun _ j hj ↦ ?_⟩
      · cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          rcases lt_or_ge (v + b).1 u.1 with hlt | hge
          · rw [Prod.fst_add] at hlt
            have hp := list_drop_sum_fst_pos hApos' hi
            intro hEq
            have hfst := congrArg Prod.fst hEq
            simp only [Prod.fst_add] at hfst
            omega
          · exact hl_avoid hge i hi
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          have h := hdisj i hi j' hj
          intro hEq
          apply h
          rw [hEq]
          abel
      · cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          exact hbuv
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          rcases lt_or_ge (v + b).1 u.1 with hlt | hge
          · have hq := hq_avoid hlt j' hj
            intro hEq
            apply hq
            rw [← hEq]
            abel
          · rw [Prod.fst_add] at hge
            have hp := list_take_succ_sum_fst_pos hB'pos hj
            intro hEq
            have hfst := congrArg Prod.fst hEq
            simp only [Prod.fst_add] at hfst
            omega

theorem exists_perm_disjoint_sums_shifted {H : Type u} [AddCommGroup H]
    (c : ℤ × H) (hc : c.1 = 0) :
    ∀ n : ℕ, ∀ (P Q : Finset (ℤ × H)), P.card = n → P.Nonempty → Q.Nonempty →
      (∀ a ∈ P, (0 : ℤ) < a.1) → (∀ b ∈ Q, (0 : ℤ) < b.1) →
      (∑ b ∈ Q, b).1 < (∑ a ∈ P, a).1 →
      ∃ lp lq : List (ℤ × H), lp.Perm P.toList ∧ lq.Perm Q.toList ∧
        ∀ i < lp.length, ∀ j < lq.length, (lp.drop i).sum ≠ (lq.take (j + 1)).sum + c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Q hPcard hPne hQne hPpos hQpos hlt
    let Q_sum := ∑ b ∈ Q, b
    let B_sum := Q_sum + c
    let d := (∑ a ∈ P, a) - B_sum
    have hQsum_fst : Q_sum.1 = (∑ b ∈ Q, b).1 := rfl
    have hBsum_fst : B_sum.1 = Q_sum.1 := by simp [B_sum, hc]
    have hd_fst : d.1 = (∑ a ∈ P, a).1 - B_sum.1 := rfl
    have hd_pos : 0 < d.1 := by omega
    have hB_pos : 0 < B_sum.1 := by
      rw [hBsum_fst, hQsum_fst, ← Finset.sum_toList]
      exact list_sum_fst_pos (by
        intro h
        exact hQne.ne_empty (Finset.toList_eq_nil.mp h))
        (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb))
    by_cases hP1 : P.card = 1
    · obtain ⟨a, hPeq⟩ := Finset.card_eq_one.mp hP1
      subst hPeq
      refine ⟨[a], Q.toList, by simp, List.Perm.refl _, fun i hi j hj ↦ ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [List.drop_zero, List.sum_cons, List.sum_nil, add_zero]
      have htake_le : (Q.toList.take (j + 1)).sum.1 ≤ Q.toList.sum.1 :=
        list_take_sum_fst_le (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb)) (j + 1)
      rw [Finset.sum_toList] at htake_le
      simp only [Finset.sum_singleton] at hlt
      intro hEq
      have hfst := congrArg Prod.fst hEq
      rw [Prod.fst_add, hc, add_zero] at hfst
      omega
    by_cases hlt_d : ∃ a ∈ P, a.1 < d.1
    · obtain ⟨a, haP, had⟩ := hlt_d
      let P' := P.erase a
      have hP'sum : (∑ b ∈ Q, b).1 < (∑ x ∈ P', x).1 := by
        have hsum := Finset.add_sum_erase P id haP
        simp only [id_eq] at hsum
        change a + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
        have hfst := congrArg Prod.fst hsum
        rw [Prod.fst_add] at hfst
        omega
      have hP'ne : P'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, Prod.fst_zero] at hP'sum
        omega
      have hP'card : P'.card < n := by
        rw [← hPcard]
        exact Finset.card_erase_lt_of_mem haP
      obtain ⟨lp', lq, hlp'_perm, hlq_perm, hdisj⟩ :=
        ih P'.card hP'card P' Q rfl hP'ne hQne
          (fun x hx ↦ hPpos x (Finset.mem_of_mem_erase hx)) hQpos hP'sum
      refine ⟨a :: lp', lq, perm_toList_cons haP hlp'_perm, hlq_perm, fun i hi j hj ↦ ?_⟩
      cases i with
      | zero =>
        simp only [List.drop_zero, List.sum_cons]
        have hlp'_sum : lp'.sum = ∑ x ∈ P', x := by
          rw [hlp'_perm.sum_eq, Finset.sum_toList]
        have htake_le : (lq.take (j + 1)).sum.1 ≤ lq.sum.1 :=
          list_take_sum_fst_le
            (fun y hy ↦ hQpos y (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hy))) (j + 1)
        have hlq_sum : lq.sum = Q_sum := by rw [hlq_perm.sum_eq, Finset.sum_toList]
        have hsum := Finset.add_sum_erase P id haP
        simp only [id_eq] at hsum
        change a + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
        intro hEq
        have hfst := congrArg Prod.fst hEq
        rw [Prod.fst_add, Prod.fst_add, hlp'_sum, ← Prod.fst_add, hsum, hc, add_zero] at hfst
        have hlq_fst : lq.sum.1 = Q_sum.1 := congrArg Prod.fst hlq_sum
        omega
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simp only [List.drop_succ_cons]
        exact hdisj i' hi j hj
    · by_cases hdP : d ∈ P
      · let P' := P.erase d
        have hP'sum : ∑ x ∈ P', x = B_sum := by
          have hsum := Finset.add_sum_erase P id hdP
          simp only [id_eq] at hsum
          change d + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
          exact add_left_cancel (by
            calc d + ∑ x ∈ P', x = ∑ x ∈ P, x := hsum
              _ = d + B_sum := by simp [d])
        have hP'ne : P'.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hP'sum
          rw [← hP'sum, Prod.fst_zero] at hB_pos
          omega
        have hP'ge : ∀ x ∈ P', d.1 ≤ x.1 := fun x hx ↦ by
          by_contra hlt_x
          exact hlt_d ⟨x, Finset.mem_of_mem_erase hx, by omega⟩
        obtain ⟨a₁, ha₁⟩ := hP'ne
        have ha₁_ge : d.1 ≤ a₁.1 := hP'ge a₁ ha₁
        have hP'sum_fst : (∑ x ∈ P', x).1 = B_sum.1 := congrArg Prod.fst hP'sum
        have ha₁_le : a₁.1 ≤ (∑ x ∈ P', x).1 := by
          have hsum := Finset.add_sum_erase P' id ha₁
          simp only [id_eq] at hsum
          have hnn : 0 ≤ (∑ x ∈ P'.erase a₁, x).1 := by
            rw [← Finset.sum_toList]
            exact list_sum_fst_nonneg fun x hx ↦
              (hPpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                (Finset.mem_toList.mp hx)))).le
          have hfst := congrArg Prod.fst hsum
          rw [Prod.fst_add] at hfst
          omega
        have hd_le_B : d.1 ≤ B_sum.1 := by omega
        rcases eq_or_lt_of_le hd_le_B with hd_eq_B | hd_lt_B
        · have hP'c1 : P'.card = 1 := by
            by_contra hcne
            have hc2 : 1 < P'.card := by
              have := Finset.card_pos.mpr ⟨a₁, ha₁⟩
              omega
            obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hc2
            have h1 := hP'ge u₁ hu₁
            have h2 := hP'ge u₂ hu₂
            have hsum_ge : u₁.1 + u₂.1 ≤ (∑ x ∈ P', x).1 := by
              have hs1 := Finset.add_sum_erase P' id hu₁
              simp only [id_eq] at hs1
              have hu₂' : u₂ ∈ P'.erase u₁ := Finset.mem_erase.mpr ⟨hu12.symm, hu₂⟩
              have hs2 := Finset.add_sum_erase (P'.erase u₁) id hu₂'
              simp only [id_eq] at hs2
              have hnn : 0 ≤ (∑ x ∈ (P'.erase u₁).erase u₂, x).1 := by
                rw [← Finset.sum_toList]
                exact list_sum_fst_nonneg fun x hx ↦
                  (hPpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                    (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx))))).le
              have hf1 := congrArg Prod.fst hs1
              have hf2 := congrArg Prod.fst hs2
              simp only [Prod.fst_add] at hf1 hf2
              omega
            omega
          obtain ⟨b_el, hb_el⟩ := Finset.card_eq_one.mp hP'c1
          have hb_eq : b_el = B_sum := by
            rw [hb_el, Finset.sum_singleton] at hP'sum
            exact hP'sum
          subst hb_eq
          have hP_eq : P = {d, B_sum} := by
            ext x
            have hx_mem : x ∈ P' ↔ x = B_sum := by rw [hb_el, Finset.mem_singleton]
            simp only [P', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx_mem ⊢
            exact ⟨fun hx ↦ by
              by_cases hxd : x = d
              · exact Or.inl hxd
              · exact Or.inr (hx_mem.mp ⟨hxd, hx⟩),
              fun hx ↦ hx.elim (fun h ↦ h ▸ hdP) (fun h ↦ (hx_mem.mpr h).2)⟩
          have hdB_ne : d ≠ B_sum := by
            have hmem : B_sum ∈ P' := by rw [hb_el]; exact Finset.mem_singleton_self _
            exact (Finset.mem_erase.mp hmem).1.symm
          have hP_perm : [B_sum, d].Perm P.toList := by
            rw [hP_eq]
            refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x ↦ ?_
            · simp [hdB_ne.symm]
            · simp [or_comm]
          refine ⟨[B_sum, d], Q.toList, hP_perm, List.Perm.refl _, fun i hi j hj ↦ ?_⟩
          simp only [List.length_cons, List.length_nil] at hi
          interval_cases i
          · simp only [List.drop_zero, List.sum_cons, List.sum_nil, add_zero]
            have htake_le : (Q.toList.take (j + 1)).sum.1 ≤ Q.toList.sum.1 :=
              list_take_sum_fst_le (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb)) (j + 1)
            rw [Finset.sum_toList] at htake_le
            intro hEq
            have hfst := congrArg Prod.fst hEq
            simp only [Prod.fst_add, hc, add_zero] at hfst
            omega
          · simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.sum_nil, add_zero]
            by_cases hj_last : j + 1 < Q.toList.length
            · have htake_lt : (Q.toList.take (j + 1)).sum.1 < Q.toList.sum.1 :=
                list_take_succ_sum_fst_lt
                  (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb)) hj_last
              rw [Finset.sum_toList] at htake_lt
              intro hEq
              have hfst := congrArg Prod.fst hEq
              rw [Prod.fst_add, hc, add_zero] at hfst
              omega
            · have hj_eq : j + 1 = Q.toList.length := by omega
              rw [hj_eq, List.take_length, Finset.sum_toList]
              exact hdB_ne
        · have hQ_sum : (d - c).1 < Q.toList.sum.1 := by
            rw [Finset.sum_toList]
            simp only [Prod.fst_sub, hc, sub_zero]
            exact hBsum_fst ▸ hd_lt_B
          have hdc_pos : 0 < (d - c).1 := by
            simp only [Prod.fst_sub, hc, sub_zero]
            exact hd_pos
          obtain ⟨t_pref, t_rest, ht_perm, ht_len, ht_le, ht_ne, ht_less⟩ :=
            exists_perm_split_avoiding_prod Q.toList Q.nodup_toList
              (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb)) hdc_pos hQ_sum
          have ht_nd : (t_pref ++ t_rest).Nodup := ht_perm.nodup_iff.mpr Q.nodup_toList
          have ht_rest_nd : t_rest.Nodup := ht_nd.of_append_right
          have ht_rest_perm : t_rest.toFinset.toList.Perm t_rest :=
            (List.perm_ext_iff_of_nodup t_rest.toFinset.nodup_toList ht_rest_nd).mpr fun x ↦ by
              simp
          have ht_rest_sum : ∑ b ∈ t_rest.toFinset, b = t_rest.sum := by
            rw [← Finset.sum_toList, ht_rest_perm.sum_eq]
          have ht_both_sum : t_pref.sum + t_rest.sum = Q_sum := by
            rw [← List.sum_append, ht_perm.sum_eq, Finset.sum_toList]
          have ht_rest_pos : ∀ b ∈ t_rest.toFinset, (0 : ℤ) < b.1 := fun b hb ↦ by
            have hb1 : b ∈ t_rest := List.mem_toFinset.mp hb
            have hb2 : b ∈ t_pref ++ t_rest := List.mem_append_right _ hb1
            exact hQpos b (Finset.mem_toList.mp (ht_perm.mem_iff.mp hb2))
          have huv_ne : d ≠ t_pref.sum + c := fun h ↦ ht_ne (sub_eq_iff_eq_add.mpr h).symm
          have huB_ne : P'.Nonempty → d ≠ B_sum := fun _ h ↦ by
            have hfst := congrArg Prod.fst h
            omega
          have hd_le_pref : d.1 ≤ (t_pref.sum + c).1 := by
            simp only [Prod.fst_add, Prod.fst_sub, hc, sub_zero, add_zero] at ht_le ⊢
            exact ht_le
          obtain ⟨lp', lq', hlp'_perm, hlq'_perm, hdisj, hl_avoid, _⟩ :=
            twoPointer_exists_prod B_sum d hd_pos (P'.card + t_rest.toFinset.card) d
              (t_pref.sum + c) P' t_rest.toFinset rfl
              (fun x hx ↦ hPpos x (Finset.mem_of_mem_erase hx)) ht_rest_pos
              (by rw [hP'sum, add_comm])
              (by rw [ht_rest_sum, add_assoc, add_comm c, ← add_assoc, ht_both_sum])
              huv_ne huB_ne (Finset.notMem_erase d P)
          have hP'pos : ∀ x ∈ lp', (0 : ℤ) < x.1 := fun x hx ↦
            hPpos x (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlp'_perm.mem_iff.mp hx)))
          refine ⟨lp' ++ [d], t_pref ++ lq', perm_toList_append_singleton hdP hlp'_perm, ?_,
            fun i hi j hj ↦ ?_⟩
          · exact (List.Perm.append_left t_pref (hlq'_perm.trans ht_rest_perm)).trans ht_perm
          · rw [List.length_append, List.length_singleton] at hi
            rw [List.length_append] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
            · rw [List.drop_append_of_le_length hilt.le]
              simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
              have hp := list_drop_sum_fst_pos hP'pos hilt
              rcases lt_trichotomy j (t_pref.length - 1) with hj_lt | hj_eq | hj_gt
              · have hj_le : j + 1 ≤ t_pref.length := by omega
                rw [List.take_append_of_le_length hj_le]
                have hlt_d := ht_less j hj_lt
                simp only [Prod.fst_sub, hc, sub_zero] at hlt_d
                intro hEq
                have hfst := congrArg Prod.fst hEq
                simp only [Prod.fst_add, hc, add_zero] at hfst
                omega
              · have hj_le : j + 1 ≤ t_pref.length := by omega
                rw [List.take_append_of_le_length hj_le, show j + 1 = t_pref.length by omega,
                  List.take_length]
                exact hl_avoid hd_le_pref i hilt
              · have hle_j : t_pref.length ≤ j + 1 := by omega
                rw [List.take_append, List.take_of_length_le hle_j]
                rw [show lq'.take (j + 1 - t_pref.length) =
                  lq'.take ((j - t_pref.length) + 1) from by congr 1; omega, List.sum_append]
                have h := hdisj i hilt (j - t_pref.length) (by omega)
                intro hEq
                apply h
                rw [hEq]
                abel
            · rw [List.drop_left]
              simp only [List.sum_cons, List.sum_nil, add_zero]
              rcases lt_trichotomy j (t_pref.length - 1) with hj_lt | hj_eq | hj_gt
              · have hj_le : j + 1 ≤ t_pref.length := by omega
                rw [List.take_append_of_le_length hj_le]
                have hlt_d := ht_less j hj_lt
                simp only [Prod.fst_sub, hc, sub_zero] at hlt_d
                intro hEq
                have hfst := congrArg Prod.fst hEq
                simp only [Prod.fst_add, hc, add_zero] at hfst
                omega
              · have hj_le : j + 1 ≤ t_pref.length := by omega
                rw [List.take_append_of_le_length hj_le, show j + 1 = t_pref.length by omega,
                  List.take_length]
                exact huv_ne
              · have hle_j : t_pref.length ≤ j + 1 := by omega
                rw [List.take_append, List.take_of_length_le hle_j, List.sum_append]
                have hq'pos : 0 < (lq'.take (j + 1 - t_pref.length)).sum.1 := by
                  rw [show j + 1 - t_pref.length = (j - t_pref.length) + 1 by omega]
                  exact list_take_succ_sum_fst_pos (fun y hy ↦
                    ht_rest_pos y (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hy))) (by omega)
                intro hEq
                have hfst := congrArg Prod.fst hEq
                simp only [Prod.fst_add, Prod.fst_sub, hc, sub_zero, add_zero] at hfst ht_le
                omega
      · obtain ⟨b₀, hb₀Q⟩ := hQne
        let Q' := Q.erase b₀
        have hb₀_pos : 0 < b₀.1 := hQpos b₀ hb₀Q
        have hQ'sum : b₀ + ∑ b ∈ Q', b = Q_sum := by
          have hsum := Finset.add_sum_erase Q id hb₀Q
          simp only [id_eq] at hsum
          exact hsum
        have huv_ne : (0 : ℤ × H) ≠ b₀ + c := fun h ↦ by
          have hfst := congrArg Prod.fst h
          simp only [Prod.fst_zero, Prod.fst_add, hc, add_zero] at hfst
          omega
        have huB_ne : P.Nonempty → (0 : ℤ × H) ≠ B_sum := fun _ h ↦ by
          have hfst := congrArg Prod.fst h
          rw [Prod.fst_zero] at hfst
          omega
        have h0_le : (0 : ℤ × H).1 ≤ (b₀ + c).1 := by simp [hc, hb₀_pos.le]
        obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj, hl_avoid, _⟩ :=
          twoPointer_exists_prod B_sum d hd_pos (P.card + Q'.card) 0 (b₀ + c) P Q' rfl hPpos
            (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase hb)) (by simp [d, B_sum])
            (by rw [add_assoc, add_comm c, ← add_assoc, hQ'sum]) huv_ne huB_ne hdP
        refine ⟨lp, b₀ :: lq', hlp_perm, perm_toList_cons hb₀Q hlq'_perm, fun i hi j hj ↦ ?_⟩
        cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          simpa using hl_avoid h0_le i hi
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          have h := hdisj i hi j' hj
          intro hEq
          apply h
          rw [add_zero, hEq]
          abel

end TwoPointerProd

end Papers.arxiv_2407_15785
