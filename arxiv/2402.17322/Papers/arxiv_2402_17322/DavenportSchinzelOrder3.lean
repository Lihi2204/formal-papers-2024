module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Papers.arxiv_2402_17322.DavenportSchinzel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-3 Davenport–Schinzel Bound $\lambda_3(n) = O(n\,\alpha(n))$

This module proves the Hart–Sharir / Klazar / Nivasch inverse-Ackermann upper bound for order-3
Davenport–Schinzel sequences unconditionally under standard Lean axioms, using the canonical
Ackermann hierarchy `Nat.ackermann` and inverse Ackermann function `Nat.inverseAckermann` from
`CslibFrontier.Foundations.Data.Nat.InverseAckermann`:

- `length_flatten_le_three_mul_add_sq`: any `ababa`-free list of `m` duplicate-free blocks over an
  alphabet `A` has flattened length at most `3 * A.card + m ^ 2`.
- `length_flatten_le_of_le_blockThresh`: recursive superblock decomposition bound
  `|B.flatten| ≤ (2 * k + 3) * A.card + 8 * r * B.length` whenever `B.length ≤ blockThresh k r`.
- `dsMax_three_le_mul_inverseAckermann`: the headline bound
  `dsMax 3 n ≤ 30006 * n * Nat.inverseAckermann n` for every `n : ℕ`, used in the segment
  outer-face complexity bound (`O(n α(n))`) and Theorem 1 (`thm:enclosing_segments`) of
  `arXiv:2402.17322`.
-/

public section

namespace Papers.arxiv_2402_17322

open Finset List

/-! ### Base block bound for `ababa`-free block sequences -/

section Order3Base

private theorem sum_fin_getElem {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L[i.1]'i.2)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), f ((a :: t)[i.1]'i.2)) = (List.map f (a :: t)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    simp

private theorem sublist_of_two_mem_nodup {α : Type*} {b : List α} {a c : α}
    (ha : a ∈ b) (hc : c ∈ b) (hne : a ≠ c) :
    [a, c] <+ b ∨ [c, a] <+ b := by
  induction b with
  | nil => cases ha
  | cons x t ih =>
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hc with rfl | hct
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons_cons a (List.singleton_sublist.mpr hct))
    · rcases List.mem_cons.mp hc with rfl | hct
      · exact Or.inr (List.Sublist.cons_cons c (List.singleton_sublist.mpr hat))
      · rcases ih hat hct with h1 | h2
        · exact Or.inl (h1.trans (List.sublist_cons_self x t))
        · exact Or.inr (h2.trans (List.sublist_cons_self x t))

private theorem sublist_flatten_of_four_blocks {α : Type*} (B : List (List α))
    {i₁ i₂ i₃ i₄ : ℕ} (h1 : i₁ < B.length) (h2 : i₂ < B.length)
    (h3 : i₃ < B.length) (h4 : i₄ < B.length)
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄)
    {u₁ u₂ u₃ u₄ : List α}
    (hu₁ : u₁ <+ B[i₁]'h1) (hu₂ : u₂ <+ B[i₂]'h2)
    (hu₃ : u₃ <+ B[i₃]'h3) (hu₄ : u₄ <+ B[i₄]'h4) :
    u₁ ++ u₂ ++ u₃ ++ u₄ <+ B.flatten := by
  have hsub_single : ∀ {L : List (List α)} {r : ℕ} (hr : r < L.length) {u : List α},
      u <+ L[r]'hr → u <+ L.flatten := by
    intro L r hr u hu
    have hsplit : L = L.take r ++ L[r]'hr :: L.drop (r + 1) := by
      have hd : L.drop r = L[r]'hr :: L.drop (r + 1) := List.drop_eq_getElem_cons hr
      rw [← hd, List.take_append_drop]
    have hflat : L.flatten = (L.take r).flatten ++ L[r]'hr ++ (L.drop (r + 1)).flatten := by
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    rw [hflat]
    exact (hu.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  have hBsplit : B = B.take (i₁ + 1) ++ ((B.drop (i₁ + 1)).take (i₂ - i₁) ++
      ((B.drop (i₂ + 1)).take (i₃ - i₂) ++ B.drop (i₃ + 1))) := by
    have hs3 : (B.drop (i₂ + 1)).take (i₃ - i₂) ++ B.drop (i₃ + 1) = B.drop (i₂ + 1) := by
      have hd : B.drop (i₃ + 1) = (B.drop (i₂ + 1)).drop (i₃ - i₂) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    have hs2 : (B.drop (i₁ + 1)).take (i₂ - i₁) ++ B.drop (i₂ + 1) = B.drop (i₁ + 1) := by
      have hd : B.drop (i₂ + 1) = (B.drop (i₁ + 1)).drop (i₂ - i₁) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    rw [hs3, hs2, List.take_append_drop]
  have hs1 : u₁ <+ (B.take (i₁ + 1)).flatten := by
    refine hsub_single (r := i₁) (by simp; omega) ?_
    simpa [List.getElem_take] using hu₁
  have hs2 : u₂ <+ ((B.drop (i₁ + 1)).take (i₂ - i₁)).flatten := by
    refine hsub_single (r := i₂ - (i₁ + 1)) (by simp; omega) ?_
    have heq : ((B.drop (i₁ + 1)).take (i₂ - i₁))[i₂ - (i₁ + 1)]'(by simp; omega) = B[i₂]'h2 := by
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    rwa [heq]
  have hs3 : u₃ <+ ((B.drop (i₂ + 1)).take (i₃ - i₂)).flatten := by
    refine hsub_single (r := i₃ - (i₂ + 1)) (by simp; omega) ?_
    have heq : ((B.drop (i₂ + 1)).take (i₃ - i₂))[i₃ - (i₂ + 1)]'(by simp; omega) = B[i₃]'h3 := by
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    rwa [heq]
  have hs4 : u₄ <+ (B.drop (i₃ + 1)).flatten := by
    refine hsub_single (r := i₄ - (i₃ + 1)) (by simp; omega) ?_
    have heq : (B.drop (i₃ + 1))[i₄ - (i₃ + 1)]'(by simp; omega) = B[i₄]'h4 := by
      simp only [List.getElem_drop]; congr 1; omega
    rwa [heq]
  have hflat : B.flatten = (B.take (i₁ + 1)).flatten ++
      (((B.drop (i₁ + 1)).take (i₂ - i₁)).flatten ++
      (((B.drop (i₂ + 1)).take (i₃ - i₂)).flatten ++ (B.drop (i₃ + 1)).flatten)) := by
    conv_lhs => rw [hBsplit]
    simp [List.flatten_append]
  rw [hflat, List.append_assoc, List.append_assoc]
  exact hs1.append (hs2.append (hs3.append hs4))

/-- Any `ababa`-free list of `m` duplicate-free blocks over a finite alphabet `A` has flattened
length at most `3 * A.card + m ^ 2`. -/
theorem length_flatten_le_three_mul_add_sq {α : Type*}
    (B : List (List α)) (A : Finset α)
    (hnd : ∀ b ∈ B, b.Nodup)
    (hsub : ∀ x ∈ B.flatten, x ∈ A)
    (halt : AvoidsAlt 5 B.flatten) :
    B.flatten.length ≤ 3 * A.card + B.length ^ 2 := by
  classical
  let m := B.length
  let occ (a : α) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ a ∈ B[i.1]'i.2
  have hlen_sum : B.flatten.length = ∑ a ∈ A, (occ a).card := by
    have h1 : B.flatten.length = ∑ i : Fin m, (B[i.1]'i.2).length := by
      rw [List.length_flatten, ← sum_fin_getElem B List.length]
    have h2 : ∀ i : Fin m, (B[i.1]'i.2).length = (A.filter fun a ↦ a ∈ B[i.1]'i.2).card := by
      intro i
      have hbi_nd : (B[i.1]'i.2).Nodup := hnd _ (List.getElem_mem _)
      rw [← List.toFinset_card_of_nodup hbi_nd]
      congr 1
      ext a
      simp only [List.mem_toFinset, Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨hsub a (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩), ha⟩,
        fun h ↦ h.2⟩
    rw [h1]
    simp_rw [h2, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_filter]
  let isMid (a : α) (i : Fin m) : Prop :=
    a ∈ B[i.1]'i.2 ∧ (∃ j : Fin m, j.1 < i.1 ∧ a ∈ B[j.1]'j.2) ∧
      (∃ k : Fin m, i.1 < k.1 ∧ a ∈ B[k.1]'k.2)
  let midSet (a : α) : Finset (Fin m) := Finset.univ.filter (isMid a)
  have hocc_le_mid : ∀ a ∈ A, (occ a).card ≤ 2 + (midSet a).card := by
    intro a _
    by_cases hne : (occ a).Nonempty
    · let iMin := (occ a).min' hne
      let iMax := (occ a).max' hne
      have hsub_occ : occ a ⊆ {iMin, iMax} ∪ midSet a := by
        intro i hi
        by_cases h1 : i = iMin
        · exact Finset.mem_union_left _ (by simp [h1])
        · by_cases h2 : i = iMax
          · exact Finset.mem_union_left _ (by simp [h2])
          · refine Finset.mem_union_right _ ?_
            have hlt1 : iMin.1 < i.1 :=
              lt_of_le_of_ne (Finset.min'_le (occ a) i hi) (fun heq ↦ h1 (Fin.ext heq.symm))
            have hlt2 : i.1 < iMax.1 :=
              lt_of_le_of_ne (Finset.le_max' (occ a) i hi) (fun heq ↦ h2 (Fin.ext heq))
            have hmin_mem : a ∈ B[iMin.1]'iMin.2 :=
              (Finset.mem_filter.mp (Finset.min'_mem (occ a) hne)).2
            have hmax_mem : a ∈ B[iMax.1]'iMax.2 :=
              (Finset.mem_filter.mp (Finset.max'_mem (occ a) hne)).2
            have hi_mem : a ∈ B[i.1]'i.2 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hi_mem, ⟨iMin, hlt1, hmin_mem⟩, ⟨iMax, hlt2, hmax_mem⟩⟩
      have hc := (Finset.card_le_card hsub_occ).trans (Finset.card_union_le _ _)
      have hc2 : ({iMin, iMax} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  -- No two distinct symbols share two middle blocks `j < k`.
  have hno_shared : ∀ a b : α, a ≠ b → ∀ j k : Fin m, j.1 < k.1 →
      j ∈ midSet a → k ∈ midSet a → j ∈ midSet b → k ∈ midSet b → False := by
    intro a b hab j k hjk hja hka hjb hkb
    simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and, isMid] at hja hka hjb hkb
    rcases sublist_of_two_mem_nodup hja.1 hjb.1 hab with h_ab | h_ba
    · obtain ⟨jb, hjb_lt, hjb_mem⟩ := hjb.2.1
      obtain ⟨kb, hkb_gt, hkb_mem⟩ := hkb.2.2
      have h5 := sublist_flatten_of_four_blocks B jb.2 j.2 k.2 kb.2 hjb_lt hjk hkb_gt
        (List.singleton_sublist.mpr hjb_mem) h_ab
        (List.singleton_sublist.mpr hka.1) (List.singleton_sublist.mpr hkb_mem)
      exact avoidsAlt_iff.mp halt b a hab.symm
        (by simpa [alternatingWord_succ, alternatingWord_zero] using h5)
    · obtain ⟨ja, hja_lt, hja_mem⟩ := hja.2.1
      obtain ⟨ka, hka_gt, hka_mem⟩ := hka.2.2
      have h5 := sublist_flatten_of_four_blocks B ja.2 j.2 k.2 ka.2 hja_lt hjk hka_gt
        (List.singleton_sublist.mpr hja_mem) h_ba
        (List.singleton_sublist.mpr hkb.1) (List.singleton_sublist.mpr hka_mem)
      exact avoidsAlt_iff.mp halt a b hab
        (by simpa [alternatingWord_succ, alternatingWord_zero] using h5)
  -- For each `a ∈ A`, map every `k ∈ midSet a` beyond its minimum to `(min, k) ∈ Fin m × Fin m`.
  let extraMid (a : α) : Finset (Fin m) :=
    if h : (midSet a).Nonempty then (midSet a).erase ((midSet a).min' h) else ∅
  have hmid_le_extra : ∀ a : α, (midSet a).card ≤ 1 + (extraMid a).card := by
    intro a
    dsimp [extraMid]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.min'_mem _ h)]
      have hpos : 0 < (midSet a).card := Finset.card_pos.mpr h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      omega
  let P : Finset (α × Fin m) := A.sigma extraMid |>.map
    ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by cases x; cases y; simpa using h⟩
  have hP_card : P.card = ∑ a ∈ A, (extraMid a).card := by
    rw [Finset.card_map, Finset.card_sigma]
  let toPair : α × Fin m → Fin m × Fin m := fun p ↦
    if h : (midSet p.1).Nonempty then ((midSet p.1).min' h, p.2) else (p.2, p.2)
  have hinj : Set.InjOn toPair (P : Set (α × Fin m)) := by
    intro ⟨a₁, k₁⟩ h1 ⟨a₂, k₂⟩ h2 heq
    simp only [Finset.mem_coe, P, Finset.mem_map, Finset.mem_sigma, Sigma.exists] at h1 h2
    obtain ⟨a₁', k₁', ⟨_, hk1⟩, heq1⟩ := h1
    obtain ⟨a₂', k₂', ⟨_, hk2⟩, heq2⟩ := h2
    have h1' : a₁ = a₁' ∧ k₁ = k₁' := Prod.mk.inj heq1.symm
    have h2' : a₂ = a₂' ∧ k₂ = k₂' := Prod.mk.inj heq2.symm
    rcases h1' with ⟨rfl, rfl⟩
    rcases h2' with ⟨rfl, rfl⟩
    have hne1 : (midSet a₁).Nonempty := by
      by_contra h
      simp [extraMid, h] at hk1
    have hne2 : (midSet a₂).Nonempty := by
      by_contra h
      simp [extraMid, h] at hk2
    simp only [extraMid, hne1, hne2, ↓reduceDIte, Finset.mem_erase] at hk1 hk2
    simp only [toPair, hne1, hne2, ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨hmin_eq, hk_eq⟩ := heq
    subst hk_eq
    have ha_eq : a₁ = a₂ := by
      by_contra hne_a
      have hlt : ((midSet a₁).min' hne1).1 < k₁.1 :=
        lt_of_le_of_ne (Finset.min'_le (midSet a₁) k₁ hk1.2)
          (fun h ↦ hk1.1 (Fin.ext h.symm))
      have hmin1_mem : (midSet a₁).min' hne1 ∈ midSet a₁ := Finset.min'_mem _ hne1
      have hmin2_mem : (midSet a₁).min' hne1 ∈ midSet a₂ := hmin_eq ▸ Finset.min'_mem _ hne2
      exact hno_shared a₁ a₂ hne_a ((midSet a₁).min' hne1) k₁ hlt
        hmin1_mem hk1.2 hmin2_mem hk2.2
    subst ha_eq
    rfl
  have hP_le : P.card ≤ m ^ 2 := by
    calc P.card
        = (P.image toPair).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin m × Fin m) := Finset.card_le_univ _
      _ = m ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, sq]
  rw [hlen_sum]
  calc ∑ a ∈ A, (occ a).card
      ≤ ∑ a ∈ A, (3 + (extraMid a).card) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have h1 := hocc_le_mid a ha
        have h2 := hmid_le_extra a
        omega
    _ = ∑ _a ∈ A, 3 + ∑ a ∈ A, (extraMid a).card := Finset.sum_add_distrib
    _ = 3 * A.card + P.card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, hP_card]
    _ ≤ 3 * A.card + m ^ 2 := Nat.add_le_add_left hP_le _

end Order3Base

/-! ### Superblock decomposition and Ackermann-level recursion -/

section SuperblockRecursion

private def splitChunks {α : Type*} (s : ℕ) (hs : 0 < s) (L : List α) : List (List α) :=
  if L.isEmpty then []
  else L.take s :: splitChunks s hs (L.drop s)
termination_by L.length
decreasing_by
  simp only [List.isEmpty_iff] at *
  have _hpos : 0 < L.length := List.length_pos_iff.mpr ‹_›
  simp only [List.length_drop]
  omega

private theorem splitChunks_drop_lt {α : Type*} {s : ℕ} (hs : 0 < s) {L : List α}
    (h : ¬ L.isEmpty = true) : (L.drop s).length < L.length := by
  simp only [List.isEmpty_iff] at h
  have hpos : 0 < L.length := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

private theorem flatten_splitChunks {α : Type*} (s : ℕ) (hs : 0 < s) (L : List α) :
    (splitChunks s hs L).flatten = L := by
  unfold splitChunks
  split_ifs with h
  · simp [List.isEmpty_iff.mp h]
  · rw [List.flatten_cons, flatten_splitChunks s hs (L.drop s), List.take_append_drop]
termination_by L.length
decreasing_by exact splitChunks_drop_lt hs h

private theorem length_mem_splitChunks_le {α : Type*} (s : ℕ) (hs : 0 < s) (L : List α) :
    ∀ C ∈ splitChunks s hs L, C.length ≤ s := by
  unfold splitChunks
  split_ifs with h
  · simp
  · intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact List.length_take_le s L
    · exact length_mem_splitChunks_le s hs (L.drop s) C hC'
termination_by L.length
decreasing_by exact splitChunks_drop_lt hs h

private theorem length_splitChunks_eq {α : Type*} (s : ℕ) (hs : 0 < s) (L : List α) :
    (splitChunks s hs L).length = (L.length + s - 1) / s := by
  unfold splitChunks
  split_ifs with h
  · have hnil : L = [] := List.isEmpty_iff.mp h
    subst hnil
    simp only [List.length_nil, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have _hpos : 0 < L.length := List.length_pos_iff.mpr (List.isEmpty_iff.not.mp h)
    rw [List.length_cons, length_splitChunks_eq s hs (L.drop s), List.length_drop]
    by_cases hle : L.length ≤ s
    · have hsub0 : L.length - s = 0 := Nat.sub_eq_zero_of_le hle
      rw [hsub0, zero_add, Nat.div_eq_of_lt (by omega)]
      have hdiv1 : (L.length + s - 1) / s = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      omega
    · have heq : L.length + s - 1 = (L.length - s + s - 1) + s := by omega
      rw [heq, Nat.add_div_right _ hs]
termination_by L.length
decreasing_by exact splitChunks_drop_lt hs h

private theorem isChain_mem_splitChunks {α : Type*} (s : ℕ) (hs : 0 < s) (L : List α)
    (hL : L.IsChain (· ≠ ·)) : ∀ c ∈ splitChunks s hs L, c.IsChain (· ≠ ·) := by
  unfold splitChunks
  split_ifs with h
  · simp
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hL.take s
    · exact isChain_mem_splitChunks s hs (L.drop s) (hL.drop s) c hc'
termination_by L.length
decreasing_by exact splitChunks_drop_lt hs h

private theorem flatten_flatten_eq_map_flatten {α : Type*} :
    ∀ L : List (List (List α)), L.flatten.flatten = (L.map List.flatten).flatten
  | [] => rfl
  | H :: Hs => by simp [List.flatten_cons, List.flatten_append, flatten_flatten_eq_map_flatten Hs]

/-- Superblock decomposition inequality for `ababa`-free lists of duplicate-free blocks. -/
private theorem superblock_decomp {α : Type*}
    (Gs : List (List (List α))) (A : Finset α)
    (hnd : ∀ b ∈ Gs.flatten, b.Nodup)
    (hsub : ∀ x ∈ Gs.flatten.flatten, x ∈ A)
    (halt : AvoidsAlt 5 Gs.flatten.flatten) :
    ∃ (Glob : Finset α) (Loc : Fin Gs.length → Finset α)
      (BHat : List (List α)) (GLoc : Fin Gs.length → List (List α)),
      Glob.card + ∑ j : Fin Gs.length, (Loc j).card ≤ A.card ∧
      BHat.length = Gs.length ∧
      (∀ b ∈ BHat, b.Nodup) ∧
      (∀ x ∈ BHat.flatten, x ∈ Glob) ∧
      AvoidsAlt 5 BHat.flatten ∧
      (∀ j : Fin Gs.length, (GLoc j).length = (Gs[j.1]'j.2).length) ∧
      (∀ j : Fin Gs.length, ∀ b ∈ GLoc j, b.Nodup) ∧
      (∀ j : Fin Gs.length, ∀ x ∈ (GLoc j).flatten, x ∈ Loc j) ∧
      (∀ j : Fin Gs.length, AvoidsAlt 5 (GLoc j).flatten) ∧
      Gs.flatten.flatten.length ≤
        BHat.flatten.length + (∑ j : Fin Gs.length, (GLoc j).flatten.length) +
        2 * Glob.card + 3 * Gs.flatten.length := by
  classical
  let g := Gs.length
  let G (j : Fin g) : List (List α) := Gs[j.1]'j.2
  let supOcc (a : α) : Finset (Fin g) :=
    Finset.univ.filter fun j : Fin g ↦ a ∈ (G j).flatten
  let Glob : Finset α := A.filter fun a ↦ 2 ≤ (supOcc a).card
  let Loc (j : Fin g) : Finset α := A.filter fun a ↦ supOcc a = {j}
  have hcards : Glob.card + ∑ j : Fin g, (Loc j).card ≤ A.card := by
    have hdisj_loc : Pairwise (fun j₁ j₂ : Fin g ↦ Disjoint (Loc j₁) (Loc j₂)) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Loc, Finset.mem_filter] at ha1 ha2
      have : ({j₁} : Finset (Fin g)) = {j₂} := ha1.2.symm.trans ha2.2
      exact hne (Finset.singleton_injective this)
    have hdisj_glob : Disjoint Glob (Finset.univ.biUnion Loc) := by
      rw [Finset.disjoint_left]
      intro a haG haL
      simp only [Glob, Finset.mem_filter] at haG
      obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp haL
      simp only [Loc, Finset.mem_filter] at haj
      rw [haj.2, Finset.card_singleton] at haG
      omega
    have hsubA : Glob ∪ Finset.univ.biUnion Loc ⊆ A := by
      intro a ha
      rcases Finset.mem_union.mp ha with hG | hL
      · exact (Finset.mem_filter.mp hG).1
      · obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp hL
        exact (Finset.mem_filter.mp haj).1
    have hcard_bi : (Finset.univ.biUnion Loc).card = ∑ j : Fin g, (Loc j).card :=
      Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj_loc hne
    calc Glob.card + ∑ j : Fin g, (Loc j).card
        = Glob.card + (Finset.univ.biUnion Loc).card := by rw [hcard_bi]
      _ = (Glob ∪ Finset.univ.biUnion Loc).card := (Finset.card_union_of_disjoint hdisj_glob).symm
      _ ≤ A.card := Finset.card_le_card hsubA
  have hflat_eq : Gs.flatten.flatten = (Gs.map List.flatten).flatten :=
    flatten_flatten_eq_map_flatten Gs
  have hsub_single_list : ∀ {L : List (List α)} {r : ℕ} (hr : r < L.length) {u : List α},
      u <+ L[r]'hr → u <+ L.flatten := by
    intro L r hr u hu
    have hsplit : L = L.take r ++ L[r]'hr :: L.drop (r + 1) := by
      rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
    have hfl : L.flatten = (L.take r).flatten ++ L[r]'hr ++ (L.drop (r + 1)).flatten := by
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    rw [hfl]
    exact (hu.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  have hsub_G_to_all : ∀ (j : Fin g) {u : List α}, u <+ (G j).flatten →
      u <+ Gs.flatten.flatten := by
    intro j u hu
    rw [hflat_eq]
    have hj' : j.1 < (Gs.map List.flatten).length := by simp [g]
    refine hsub_single_list hj' ?_
    simpa [G] using hu
  have hsub_two_G : ∀ {j₁ j₂ : Fin g}, j₁.1 < j₂.1 → ∀ {u₁ u₂ : List α},
      u₁ <+ (G j₁).flatten → u₂ <+ (G j₂).flatten → u₁ ++ u₂ <+ Gs.flatten.flatten := by
    intro j₁ j₂ h12 u₁ u₂ hu₁ hu₂
    rw [hflat_eq]
    let M := Gs.map List.flatten
    have hlenM : M.length = g := by simp [M, g]
    have hj1g : j₁.1 < g := j₁.2
    have hj2g : j₂.1 < g := j₂.2
    have hsplit : M = M.take (j₁.1 + 1) ++ M.drop (j₁.1 + 1) := (List.take_append_drop _ _).symm
    have h1 : u₁ <+ (M.take (j₁.1 + 1)).flatten := by
      have hj1 : j₁.1 < (M.take (j₁.1 + 1)).length := by
        rw [List.length_take, hlenM]; omega
      refine hsub_single_list hj1 ?_
      simpa [M, G] using hu₁
    have h2 : u₂ <+ (M.drop (j₁.1 + 1)).flatten := by
      have hj2 : j₂.1 - (j₁.1 + 1) < (M.drop (j₁.1 + 1)).length := by
        rw [List.length_drop, hlenM]; omega
      refine hsub_single_list hj2 ?_
      have heq : (M.drop (j₁.1 + 1))[j₂.1 - (j₁.1 + 1)]'hj2 = (G j₂).flatten := by
        simp only [List.getElem_drop, M, G, List.getElem_map]
        congr 2; omega
      rwa [heq]
    have hfl : M.flatten = (M.take (j₁.1 + 1)).flatten ++ (M.drop (j₁.1 + 1)).flatten := by
      conv_lhs => rw [hsplit]
      exact List.flatten_append
    rw [hfl]
    exact h1.append h2
  have hsub_three_G : ∀ {j₁ j₂ j₃ : Fin g}, j₁.1 < j₂.1 → j₂.1 < j₃.1 → ∀ {u₁ u₂ u₃ : List α},
      u₁ <+ (G j₁).flatten → u₂ <+ (G j₂).flatten → u₃ <+ (G j₃).flatten →
      u₁ ++ u₂ ++ u₃ <+ Gs.flatten.flatten := by
    intro j₁ j₂ j₃ h12 h23 u₁ u₂ u₃ hu₁ hu₂ hu₃
    rw [hflat_eq]
    let M := Gs.map List.flatten
    have hlenM : M.length = g := by simp [M, g]
    have hj1g : j₁.1 < g := j₁.2
    have hj2g : j₂.1 < g := j₂.2
    have hj3g : j₃.1 < g := j₃.2
    have hsplit : M = M.take (j₁.1 + 1) ++
        ((M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1) ++ M.drop (j₂.1 + 1)) := by
      have hs : (M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1) ++ M.drop (j₂.1 + 1) =
          M.drop (j₁.1 + 1) := by
        have hd : M.drop (j₂.1 + 1) = (M.drop (j₁.1 + 1)).drop (j₂.1 - j₁.1) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd, List.take_append_drop]
      rw [hs, List.take_append_drop]
    have h1 : u₁ <+ (M.take (j₁.1 + 1)).flatten := by
      have hj1 : j₁.1 < (M.take (j₁.1 + 1)).length := by
        rw [List.length_take, hlenM]; omega
      refine hsub_single_list hj1 ?_
      simpa [M, G] using hu₁
    have h2 : u₂ <+ ((M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1)).flatten := by
      have hj2 : j₂.1 - (j₁.1 + 1) < ((M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1)).length := by
        rw [List.length_take, List.length_drop, hlenM]; omega
      refine hsub_single_list hj2 ?_
      have heq : ((M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1))[j₂.1 - (j₁.1 + 1)]'hj2 =
          (G j₂).flatten := by
        simp only [List.getElem_take, List.getElem_drop, M, G, List.getElem_map]
        congr 2; omega
      rwa [heq]
    have h3 : u₃ <+ (M.drop (j₂.1 + 1)).flatten := by
      have hj3 : j₃.1 - (j₂.1 + 1) < (M.drop (j₂.1 + 1)).length := by
        rw [List.length_drop, hlenM]; omega
      refine hsub_single_list hj3 ?_
      have heq : (M.drop (j₂.1 + 1))[j₃.1 - (j₂.1 + 1)]'hj3 = (G j₃).flatten := by
        simp only [List.getElem_drop, M, G, List.getElem_map]
        congr 2; omega
      rwa [heq]
    have hfl : M.flatten = (M.take (j₁.1 + 1)).flatten ++
        (((M.drop (j₁.1 + 1)).take (j₂.1 - j₁.1)).flatten ++ (M.drop (j₂.1 + 1)).flatten) := by
      conv_lhs => rw [hsplit]
      simp [List.flatten_append]
    rw [hfl, List.append_assoc]
    exact h1.append (h2.append h3)
  -- Construct `BHat` (one deduplicated global block per superblock) and `GLoc`.
  let BHat : List (List α) :=
    Gs.map fun H ↦ (H.flatten.filter fun x ↦ decide (x ∈ Glob)).dedup
  let GLoc (j : Fin g) : List (List α) :=
    (G j).map fun b ↦ b.filter fun x ↦ decide (x ∈ Loc j)
  have hBHat_sub : BHat.flatten <+ Gs.flatten.flatten := by
    rw [hflat_eq]
    have haux : ∀ L : List (List (List α)),
        (L.map fun H ↦ (H.flatten.filter fun x ↦ decide (x ∈ Glob)).dedup).flatten <+
          (L.map List.flatten).flatten := by
      intro L
      induction L with
      | nil => simp
      | cons H Hs ih =>
        simp only [List.map_cons, List.flatten_cons]
        exact ((List.dedup_sublist _).trans List.filter_sublist).append ih
    exact haux Gs
  have hGLoc_sub : ∀ j : Fin g, (GLoc j).flatten <+ (G j).flatten := by
    intro j
    have haux : ∀ L : List (List α),
        (L.map fun b ↦ b.filter fun x ↦ decide (x ∈ Loc j)).flatten <+ L.flatten := by
      intro L
      induction L with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.flatten_cons]
        exact List.filter_sublist.append ih
    exact haux (G j)
  -- Partition `Glob` occurrences in superblock `j` into First, Last, Mid relative to `supOcc`.
  let FirstSym (j : Fin g) : Finset α :=
    Glob.filter fun a ↦ ∃ h : (supOcc a).Nonempty, (supOcc a).min' h = j
  let LastSym (j : Fin g) : Finset α :=
    Glob.filter fun a ↦ ∃ h : (supOcc a).Nonempty, (supOcc a).max' h = j
  let MidSym (j : Fin g) : Finset α :=
    Glob.filter fun a ↦ a ∈ (G j).flatten ∧
      ∃ h : (supOcc a).Nonempty, ((supOcc a).min' h).1 < j.1 ∧ j.1 < ((supOcc a).max' h).1
  let GFirst (j : Fin g) : List (List α) :=
    (G j).map fun b ↦ b.filter fun x ↦ decide (x ∈ FirstSym j)
  let GLast (j : Fin g) : List (List α) :=
    (G j).map fun b ↦ b.filter fun x ↦ decide (x ∈ LastSym j)
  let GMid (j : Fin g) : List (List α) :=
    (G j).map fun b ↦ b.filter fun x ↦ decide (x ∈ MidSym j)
  have hfilter_sub : ∀ (L : List (List α)) (P : α → Prop) [DecidablePred P],
      (L.map fun b ↦ b.filter fun x ↦ decide (P x)).flatten <+ L.flatten := by
    intro L P _
    induction L with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact List.filter_sublist.append ih
  have hG_nd : ∀ j : Fin g, ∀ b ∈ G j, b.Nodup := by
    intro j b hb
    exact hnd b (List.mem_flatten.mpr ⟨G j, List.getElem_mem _, hb⟩)
  -- Bound `GFirst j` via `AvoidsAlt 4`.
  have hFirst_le :
      ∀ j : Fin g, (GFirst j).flatten.length ≤ 2 * (FirstSym j).card + (G j).length := by
    intro j
    have h4 : AvoidsAlt 4 (GFirst j).flatten := by
      rw [avoidsAlt_iff]
      intro a b hab hsub4
      have ha_mem : a ∈ (GFirst j).flatten :=
        hsub4.subset (by simp [alternatingWord_succ])
      obtain ⟨b₀, hb₀, hab₀⟩ := List.mem_flatten.mp ha_mem
      obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hb₀
      have haF : a ∈ FirstSym j := of_decide_eq_true (List.mem_filter.mp hab₀).2
      simp only [FirstSym, Finset.mem_filter, Glob] at haF
      obtain ⟨⟨_, hcard2⟩, hne, hmin_eq⟩ := haF
      let jMax := (supOcc a).max' hne
      have hlt : j.1 < jMax.1 := by
        have hle : j ≤ jMax := hmin_eq ▸ Finset.min'_le _ _ (Finset.max'_mem _ hne)
        have hne_j : j ≠ jMax := by
          intro heq
          have hsub1 : supOcc a ⊆ {j} := by
            intro r hr
            have h1 : j ≤ r := hmin_eq ▸ Finset.min'_le _ r hr
            have h2 : r ≤ j := heq ▸ Finset.le_max' _ r hr
            exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
          have := Finset.card_le_card hsub1
          simp at this
          omega
        exact lt_of_le_of_ne hle (fun h ↦ hne_j (Fin.ext h))
      have ha_jMax : a ∈ (G jMax).flatten :=
        (Finset.mem_filter.mp (Finset.max'_mem (supOcc a) hne)).2
      have h5 : alternatingWord a b 5 <+ Gs.flatten.flatten := by
        have heq : alternatingWord a b 5 = alternatingWord a b 4 ++ [a] := by
          simp [alternatingWord_succ, alternatingWord_zero]
        rw [heq]
        exact hsub_two_G hlt (hsub4.trans (hfilter_sub (G j) _))
          (List.singleton_sublist.mpr ha_jMax)
      exact avoidsAlt_iff.mp halt a b hab h5
    have hndF : ∀ b ∈ GFirst j, b.Nodup := by
      intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      exact (hG_nd j b₀ hb₀).filter _
    have hsubF : ∀ x ∈ (GFirst j).flatten, x ∈ FirstSym j := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
      obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hxb).2
    simpa [GFirst] using length_flatten_le_of_avoidsAlt_four (GFirst j) (FirstSym j) hndF hsubF h4
  -- Bound `GLast j` via `AvoidsAlt 4`.
  have hLast_le : ∀ j : Fin g, (GLast j).flatten.length ≤ 2 * (LastSym j).card + (G j).length := by
    intro j
    have h4 : AvoidsAlt 4 (GLast j).flatten := by
      rw [avoidsAlt_iff]
      intro a b hab hsub4
      have hb_mem : b ∈ (GLast j).flatten :=
        hsub4.subset (by simp [alternatingWord_succ])
      obtain ⟨b₀, hb₀, hbb₀⟩ := List.mem_flatten.mp hb_mem
      obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hb₀
      have hbL : b ∈ LastSym j := of_decide_eq_true (List.mem_filter.mp hbb₀).2
      simp only [LastSym, Finset.mem_filter, Glob] at hbL
      obtain ⟨⟨_, hcard2⟩, hne, hmax_eq⟩ := hbL
      let jMin := (supOcc b).min' hne
      have hlt : jMin.1 < j.1 := by
        have hle : jMin ≤ j := hmax_eq ▸ Finset.le_max' _ _ (Finset.min'_mem _ hne)
        have hne_j : jMin ≠ j := by
          intro heq
          have hsub1 : supOcc b ⊆ {j} := by
            intro r hr
            have h1 : j ≤ r := heq ▸ Finset.min'_le _ r hr
            have h2 : r ≤ j := hmax_eq ▸ Finset.le_max' _ r hr
            exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
          have := Finset.card_le_card hsub1
          simp at this
          omega
        exact lt_of_le_of_ne hle (fun h ↦ hne_j (Fin.ext h))
      have hb_jMin : b ∈ (G jMin).flatten :=
        (Finset.mem_filter.mp (Finset.min'_mem (supOcc b) hne)).2
      have h5 : alternatingWord b a 5 <+ Gs.flatten.flatten := by
        have heq : alternatingWord b a 5 = [b] ++ alternatingWord a b 4 := by
          simp [alternatingWord_succ, alternatingWord_zero]
        rw [heq]
        exact hsub_two_G hlt (List.singleton_sublist.mpr hb_jMin)
          (hsub4.trans (hfilter_sub (G j) _))
      exact avoidsAlt_iff.mp halt b a hab.symm h5
    have hndL : ∀ b ∈ GLast j, b.Nodup := by
      intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      exact (hG_nd j b₀ hb₀).filter _
    have hsubL : ∀ x ∈ (GLast j).flatten, x ∈ LastSym j := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
      obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hxb).2
    simpa [GLast] using length_flatten_le_of_avoidsAlt_four (GLast j) (LastSym j) hndL hsubL h4
  -- Bound `GMid j` via `AvoidsAlt 3`.
  have hMid_le : ∀ j : Fin g, (GMid j).flatten.length ≤ (MidSym j).card + (G j).length := by
    intro j
    have h3 : AvoidsAlt 3 (GMid j).flatten := by
      rw [avoidsAlt_iff]
      intro a b hab hsub3
      have hb_mem : b ∈ (GMid j).flatten :=
        hsub3.subset (by simp [alternatingWord_succ])
      obtain ⟨b₀, hb₀, hbb₀⟩ := List.mem_flatten.mp hb_mem
      obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hb₀
      have hbM : b ∈ MidSym j := of_decide_eq_true (List.mem_filter.mp hbb₀).2
      simp only [MidSym, Finset.mem_filter] at hbM
      obtain ⟨_, _, hne, hlt1, hlt2⟩ := hbM
      let jMin := (supOcc b).min' hne
      let jMax := (supOcc b).max' hne
      have hb_min : b ∈ (G jMin).flatten :=
        (Finset.mem_filter.mp (Finset.min'_mem (supOcc b) hne)).2
      have hb_max : b ∈ (G jMax).flatten :=
        (Finset.mem_filter.mp (Finset.max'_mem (supOcc b) hne)).2
      have h5 : alternatingWord b a 5 <+ Gs.flatten.flatten := by
        have heq : alternatingWord b a 5 = [b] ++ alternatingWord a b 3 ++ [b] := by
          simp [alternatingWord_succ, alternatingWord_zero]
        rw [heq]
        exact hsub_three_G hlt1 hlt2 (List.singleton_sublist.mpr hb_min)
          (hsub3.trans (hfilter_sub (G j) _)) (List.singleton_sublist.mpr hb_max)
      exact avoidsAlt_iff.mp halt b a hab.symm h5
    have hndM : ∀ b ∈ GMid j, b.Nodup := by
      intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      exact (hG_nd j b₀ hb₀).filter _
    have hsubM : ∀ x ∈ (GMid j).flatten, x ∈ MidSym j := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
      obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hxb).2
    simpa [GMid] using length_flatten_le_of_avoidsAlt_three (GMid j) (MidSym j) hndM hsubM h3
  -- Each element of `(G j).flatten` belongs to `Loc j ∪ FirstSym j ∪ LastSym j ∪ MidSym j`.
  have hG_part : ∀ j : Fin g, (G j).flatten.length ≤
      (GLoc j).flatten.length + (GFirst j).flatten.length +
        (GLast j).flatten.length + (GMid j).flatten.length := by
    intro j
    have hblock : ∀ b ∈ G j, b.length ≤
        (b.filter fun x ↦ decide (x ∈ Loc j)).length +
        (b.filter fun x ↦ decide (x ∈ FirstSym j)).length +
        (b.filter fun x ↦ decide (x ∈ LastSym j)).length +
        (b.filter fun x ↦ decide (x ∈ MidSym j)).length := by
      intro b hb
      have hcov : ∀ x ∈ b, x ∈ Loc j ∨ x ∈ FirstSym j ∨ x ∈ LastSym j ∨ x ∈ MidSym j := by
        intro x hxb
        have hxGj : x ∈ (G j).flatten := List.mem_flatten.mpr ⟨b, hb, hxb⟩
        have hxA : x ∈ A := hsub x (hsub_G_to_all j (List.singleton_sublist.mpr hxGj) |>.subset
          List.mem_cons_self)
        have hjOcc : j ∈ supOcc x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxGj⟩
        have hne : (supOcc x).Nonempty := ⟨j, hjOcc⟩
        by_cases hcard : (supOcc x).card ≤ 1
        · left
          refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
          have hcard1 : (supOcc x).card = 1 := le_antisymm hcard (Finset.card_pos.mpr hne)
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
          rw [hr] at hjOcc
          have : j = r := Finset.mem_singleton.mp hjOcc
          subst this
          exact hr
        · right
          have hxG : x ∈ Glob := Finset.mem_filter.mpr ⟨hxA, by omega⟩
          by_cases h1 : (supOcc x).min' hne = j
          · exact Or.inl (Finset.mem_filter.mpr ⟨hxG, hne, h1⟩)
          · by_cases h2 : (supOcc x).max' hne = j
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hxG, hne, h2⟩))
            · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hxG, hxGj, hne, ?_, ?_⟩))
              · exact lt_of_le_of_ne (Finset.min'_le _ j hjOcc) (fun h ↦ h1 (Fin.ext h))
              · exact lt_of_le_of_ne (Finset.le_max' _ j hjOcc) (fun h ↦ h2 (Fin.ext h.symm))
      clear hb
      have hfilt_le : ∀ (P : α → Prop) [DecidablePred P] (x : α) (t : List α),
          (t.filter fun y ↦ decide (P y)).length ≤
            ((x :: t).filter fun y ↦ decide (P y)).length := by
        intro P _ x t
        simp only [List.filter_cons]
        split_ifs <;> simp
      induction b with
      | nil => simp
      | cons x t ih =>
        have ih' := ih (fun y hy ↦ hcov y (List.mem_cons_of_mem x hy))
        have hx := hcov x List.mem_cons_self
        have hl1 := hfilt_le (· ∈ Loc j) x t
        have hl2 := hfilt_le (· ∈ FirstSym j) x t
        have hl3 := hfilt_le (· ∈ LastSym j) x t
        have hl4 := hfilt_le (· ∈ MidSym j) x t
        rw [List.length_cons]
        rcases hx with h1 | h2 | h3 | h4
        · have heq : ((x :: t).filter fun y ↦ decide (y ∈ Loc j)).length =
              (t.filter fun y ↦ decide (y ∈ Loc j)).length + 1 := by simp [h1]
          omega
        · have heq : ((x :: t).filter fun y ↦ decide (y ∈ FirstSym j)).length =
              (t.filter fun y ↦ decide (y ∈ FirstSym j)).length + 1 := by simp [h2]
          omega
        · have heq : ((x :: t).filter fun y ↦ decide (y ∈ LastSym j)).length =
              (t.filter fun y ↦ decide (y ∈ LastSym j)).length + 1 := by simp [h3]
          omega
        · have heq : ((x :: t).filter fun y ↦ decide (y ∈ MidSym j)).length =
              (t.filter fun y ↦ decide (y ∈ MidSym j)).length + 1 := by simp [h4]
          omega
    have hlist : ∀ L : List (List α), (∀ b ∈ L, b.length ≤
        (b.filter fun x ↦ decide (x ∈ Loc j)).length +
        (b.filter fun x ↦ decide (x ∈ FirstSym j)).length +
        (b.filter fun x ↦ decide (x ∈ LastSym j)).length +
        (b.filter fun x ↦ decide (x ∈ MidSym j)).length) →
        L.flatten.length ≤
        (L.map fun b ↦ b.filter fun x ↦ decide (x ∈ Loc j)).flatten.length +
        (L.map fun b ↦ b.filter fun x ↦ decide (x ∈ FirstSym j)).flatten.length +
        (L.map fun b ↦ b.filter fun x ↦ decide (x ∈ LastSym j)).flatten.length +
        (L.map fun b ↦ b.filter fun x ↦ decide (x ∈ MidSym j)).flatten.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append]
        have hb := hL b List.mem_cons_self
        have hbs := ih (fun c hc ↦ hL c (List.mem_cons_of_mem b hc))
        omega
    exact hlist (G j) hblock
  -- Exact sum identities for `FirstSym`, `LastSym`, `MidSym`, and `BHat.flatten.length`.
  have hsum_first : ∑ j : Fin g, (FirstSym j).card = Glob.card := by
    simp_rw [FirstSym, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ Glob, ∑ j : Fin g,
            (if ∃ h : (supOcc a).Nonempty, (supOcc a).min' h = j then 1 else 0)
        = ∑ _a ∈ Glob, 1 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hcard2 : 2 ≤ (supOcc a).card := (Finset.mem_filter.mp ha).2
          have hne : (supOcc a).Nonempty := Finset.card_pos.mp (by omega)
          rw [Finset.sum_eq_single ((supOcc a).min' hne)]
          · simp [hne]
          · intro j _ hne_j
            simp only [ite_eq_right_iff]
            rintro ⟨_, heq⟩
            exact absurd heq.symm hne_j
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = Glob.card := by simp
  have hsum_last : ∑ j : Fin g, (LastSym j).card = Glob.card := by
    simp_rw [LastSym, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ Glob, ∑ j : Fin g,
            (if ∃ h : (supOcc a).Nonempty, (supOcc a).max' h = j then 1 else 0)
        = ∑ _a ∈ Glob, 1 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hcard2 : 2 ≤ (supOcc a).card := (Finset.mem_filter.mp ha).2
          have hne : (supOcc a).Nonempty := Finset.card_pos.mp (by omega)
          rw [Finset.sum_eq_single ((supOcc a).max' hne)]
          · simp [hne]
          · intro j _ hne_j
            simp only [ite_eq_right_iff]
            rintro ⟨_, heq⟩
            exact absurd heq.symm hne_j
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = Glob.card := by simp
  have hBHat_len :
      BHat.flatten.length = ∑ j : Fin g, (Glob.filter fun a ↦ a ∈ (G j).flatten).card := by
    rw [List.length_flatten, List.map_map, ← sum_fin_getElem Gs
      (List.length ∘ fun H ↦ (H.flatten.filter fun x ↦ decide (x ∈ Glob)).dedup)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((G j).flatten.filter fun x ↦ decide (x ∈ Glob)).dedup.length = _
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    congr 1
    ext a
    simp only [List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq,
      Finset.mem_filter]
    exact and_comm
  have hsum_mid_add :
      (∑ j : Fin g, (MidSym j).card) + 2 * Glob.card ≤ BHat.flatten.length := by
    rw [hBHat_len]
    have hsplit_j : ∀ j : Fin g,
        (FirstSym j).card + (LastSym j).card + (MidSym j).card ≤
          (Glob.filter fun a ↦ a ∈ (G j).flatten).card := by
      intro j
      have hsub1 : FirstSym j ⊆ Glob.filter fun a ↦ a ∈ (G j).flatten := by
        intro a ha
        simp only [FirstSym, Finset.mem_filter] at ha
        obtain ⟨haG, hne, hmin⟩ := ha
        refine Finset.mem_filter.mpr ⟨haG, ?_⟩
        have := Finset.min'_mem (supOcc a) hne
        rw [hmin] at this
        exact (Finset.mem_filter.mp this).2
      have hsub2 : LastSym j ⊆ Glob.filter fun a ↦ a ∈ (G j).flatten := by
        intro a ha
        simp only [LastSym, Finset.mem_filter] at ha
        obtain ⟨haG, hne, hmax⟩ := ha
        refine Finset.mem_filter.mpr ⟨haG, ?_⟩
        have := Finset.max'_mem (supOcc a) hne
        rw [hmax] at this
        exact (Finset.mem_filter.mp this).2
      have hsub3 : MidSym j ⊆ Glob.filter fun a ↦ a ∈ (G j).flatten := by
        intro a ha
        simp only [MidSym, Finset.mem_filter] at ha
        exact Finset.mem_filter.mpr ⟨ha.1, ha.2.1⟩
      have hd12 : Disjoint (FirstSym j) (LastSym j) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [FirstSym, LastSym, Finset.mem_filter, Glob] at ha1 ha2
        obtain ⟨⟨_, hcard2⟩, hne, hmin⟩ := ha1
        obtain ⟨_, _, hmax⟩ := ha2
        have hsub_s : supOcc a ⊆ {j} := by
          intro r hr
          have h1 : j ≤ r := hmin ▸ Finset.min'_le _ r hr
          have h2 : r ≤ j := hmax ▸ Finset.le_max' _ r hr
          exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
        have := Finset.card_le_card hsub_s
        simp at this
        omega
      have hd13 : Disjoint (FirstSym j) (MidSym j) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha3
        simp only [FirstSym, MidSym, Finset.mem_filter] at ha1 ha3
        obtain ⟨_, hne, hmin⟩ := ha1
        obtain ⟨_, _, _, hlt, _⟩ := ha3
        rw [hmin] at hlt
        omega
      have hd23 : Disjoint (LastSym j) (MidSym j) := by
        rw [Finset.disjoint_left]
        intro a ha2 ha3
        simp only [LastSym, MidSym, Finset.mem_filter] at ha2 ha3
        obtain ⟨_, hne, hmax⟩ := ha2
        obtain ⟨_, _, _, _, hlt⟩ := ha3
        rw [hmax] at hlt
        omega
      calc (FirstSym j).card + (LastSym j).card + (MidSym j).card
          = (FirstSym j ∪ LastSym j).card + (MidSym j).card := by
            rw [Finset.card_union_of_disjoint hd12]
        _ = (FirstSym j ∪ LastSym j ∪ MidSym j).card := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
        _ ≤ (Glob.filter fun a ↦ a ∈ (G j).flatten).card :=
            Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsplit_j j
    simp only [Finset.sum_add_distrib] at hsum
    rw [hsum_first, hsum_last] at hsum
    omega
  have hsum_Gs_len : ∑ j : Fin g, (G j).length = Gs.flatten.length := by
    rw [List.length_flatten, ← sum_fin_getElem Gs List.length]
  have hsum_Gs_flat_len : ∑ j : Fin g, (G j).flatten.length = Gs.flatten.flatten.length := by
    rw [hflat_eq, List.length_flatten, List.map_map,
      ← sum_fin_getElem Gs (List.length ∘ List.flatten)]
    rfl
  have htotal : Gs.flatten.flatten.length ≤
      BHat.flatten.length + (∑ j : Fin g, (GLoc j).flatten.length) +
        2 * Glob.card + 3 * Gs.flatten.length := by
    have hstep1 : ∑ j : Fin g, (G j).flatten.length ≤
        ∑ j : Fin g, ((GLoc j).flatten.length + (GFirst j).flatten.length +
          (GLast j).flatten.length + (GMid j).flatten.length) :=
      Finset.sum_le_sum fun j _ ↦ hG_part j
    simp only [Finset.sum_add_distrib] at hstep1
    have hF_sum : ∑ j : Fin g, (GFirst j).flatten.length ≤
        2 * Glob.card + Gs.flatten.length := by
      calc ∑ j : Fin g, (GFirst j).flatten.length
          ≤ ∑ j : Fin g, (2 * (FirstSym j).card + (G j).length) :=
            Finset.sum_le_sum fun j _ ↦ hFirst_le j
        _ = 2 * (∑ j : Fin g, (FirstSym j).card) + ∑ j : Fin g, (G j).length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * Glob.card + Gs.flatten.length := by rw [hsum_first, hsum_Gs_len]
    have hL_sum : ∑ j : Fin g, (GLast j).flatten.length ≤
        2 * Glob.card + Gs.flatten.length := by
      calc ∑ j : Fin g, (GLast j).flatten.length
          ≤ ∑ j : Fin g, (2 * (LastSym j).card + (G j).length) :=
            Finset.sum_le_sum fun j _ ↦ hLast_le j
        _ = 2 * (∑ j : Fin g, (LastSym j).card) + ∑ j : Fin g, (G j).length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * Glob.card + Gs.flatten.length := by rw [hsum_last, hsum_Gs_len]
    have hM_sum : ∑ j : Fin g, (GMid j).flatten.length ≤
        (∑ j : Fin g, (MidSym j).card) + Gs.flatten.length := by
      calc ∑ j : Fin g, (GMid j).flatten.length
          ≤ ∑ j : Fin g, ((MidSym j).card + (G j).length) :=
            Finset.sum_le_sum fun j _ ↦ hMid_le j
        _ = (∑ j : Fin g, (MidSym j).card) + Gs.flatten.length := by
            rw [Finset.sum_add_distrib, hsum_Gs_len]
    rw [← hsum_Gs_flat_len]
    omega
  refine ⟨Glob, Loc, BHat, GLoc, hcards, by simp [BHat], ?_, ?_, halt.of_sublist hBHat_sub,
    fun j ↦ by simp [GLoc, G], ?_, ?_, fun j ↦ halt.of_sublist ((hGLoc_sub j).trans (hsub_G_to_all j
      (List.Sublist.refl _))), htotal⟩
  · intro b hb
    obtain ⟨H, _, rfl⟩ := List.mem_map.mp hb
    exact List.nodup_dedup _
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    obtain ⟨H, _, rfl⟩ := List.mem_map.mp hb
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hxb)).2
  · intro j b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact (hG_nd j b₀ hb₀).filter _
  · intro j x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
    exact of_decide_eq_true (List.mem_filter.mp hxb).2

/-- Ackermann-scale block-count threshold for the recursive superblock decomposition:
`blockThresh 0 r = 8 * r`, `blockThresh (k + 1) 0 = 0`, `blockThresh (k + 1) 1 = 8`, and
`blockThresh (k + 1) (r + 2) = s * blockThresh k (s / 8)` with `s = blockThresh (k + 1) (r + 1)`. -/
def blockThresh : ℕ → ℕ → ℕ
  | 0, r => 8 * r
  | _ + 1, 0 => 0
  | _ + 1, 1 => 8
  | k + 1, r + 2 =>
    let s := blockThresh (k + 1) (r + 1)
    s * blockThresh k (s / 8)

private theorem blockThresh_dvd_eight : ∀ k r : ℕ, 8 ∣ blockThresh k r
  | 0, r => ⟨r, by simp [blockThresh]⟩
  | _ + 1, 0 => ⟨0, by simp [blockThresh]⟩
  | _ + 1, 1 => ⟨1, by simp [blockThresh]⟩
  | k + 1, r + 2 => by
    have hs := blockThresh_dvd_eight (k + 1) (r + 1)
    simp only [blockThresh]
    exact dvd_mul_of_dvd_left hs _

private theorem eight_le_blockThresh : ∀ (k : ℕ) {r : ℕ}, 1 ≤ r → 8 ≤ blockThresh k r
  | 0, r, hr => by simp only [blockThresh]; omega
  | _ + 1, 0, hr => by omega
  | _ + 1, 1, _ => by simp [blockThresh]
  | k + 1, r + 2, _ => by
    have hs : 8 ≤ blockThresh (k + 1) (r + 1) := eight_le_blockThresh (k + 1) (by omega)
    have ht : 8 ≤ blockThresh k (blockThresh (k + 1) (r + 1) / 8) :=
      eight_le_blockThresh k (by omega)
    simp only [blockThresh]
    nlinarith

/-- Recursive superblock length bound: if an `ababa`-free list `B` of `m` duplicate-free blocks
over `A` satisfies `m ≤ blockThresh k r` (`1 ≤ r`), then
`B.flatten.length ≤ (2 * k + 3) * A.card + 8 * r * m`. -/
theorem length_flatten_le_of_le_blockThresh {α : Type*} :
    ∀ (k r : ℕ), 1 ≤ r →
      ∀ (B : List (List α)) (A : Finset α),
        (∀ b ∈ B, b.Nodup) →
        (∀ x ∈ B.flatten, x ∈ A) →
        AvoidsAlt 5 B.flatten →
        B.length ≤ blockThresh k r →
        B.flatten.length ≤ (2 * k + 3) * A.card + 8 * r * B.length
  | 0, r, _, B, A, hnd, hsub, halt, hlen => by
    have hbase := length_flatten_le_three_mul_add_sq B A hnd hsub halt
    simp only [blockThresh] at hlen
    have hsq : B.length ^ 2 ≤ 8 * r * B.length := by
      rw [sq]
      exact Nat.mul_le_mul_right B.length hlen
    omega
  | k + 1, 0, hr, _, _, _, _, _, _ => by omega
  | k + 1, 1, _, B, A, hnd, hsub, halt, hlen => by
    have hbase := length_flatten_le_three_mul_add_sq B A hnd hsub halt
    simp only [blockThresh] at hlen
    have hsq : B.length ^ 2 ≤ 8 * B.length := by
      rw [sq]
      exact Nat.mul_le_mul_right B.length hlen
    nlinarith
  | k + 1, r + 2, _, B, A, hnd, hsub, halt, hlen => by
    let s := blockThresh (k + 1) (r + 1)
    by_cases hsmall : B.length ≤ s
    · have ih := length_flatten_le_of_le_blockThresh (k + 1) (r + 1) (by omega)
        B A hnd hsub halt hsmall
      nlinarith
    · have hs8 : 8 ≤ s := eight_le_blockThresh (k + 1) (by omega)
      have hs_pos : 0 < s := by omega
      let Gs := splitChunks s hs_pos B
      have hGs_flat : Gs.flatten = B := flatten_splitChunks s hs_pos B
      have hGs_len : Gs.length = (B.length + s - 1) / s := length_splitChunks_eq s hs_pos B
      have hGs_chunk_le : ∀ j : Fin Gs.length, (Gs[j.1]'j.2).length ≤ s := fun j ↦
        length_mem_splitChunks_le s hs_pos B _ (List.getElem_mem _)
      have hGs_len_le : Gs.length ≤ blockThresh k (s / 8) := by
        rw [hGs_len]
        have hlen' : B.length ≤ s * blockThresh k (s / 8) := by
          simpa [blockThresh, s] using hlen
        exact (Nat.div_le_iff_le_mul_add_pred hs_pos).mpr (by omega)
      have hsg_le : s * Gs.length ≤ 2 * B.length := by
        have h1 : (B.length + s - 1) / s * s ≤ B.length + s - 1 :=
          Nat.div_mul_le_self (B.length + s - 1) s
        rw [hGs_len, Nat.mul_comm]
        omega
      obtain ⟨Glob, Loc, BHat, GLoc, hcards, hBHat_len, hBHat_nd, hBHat_sub, hBHat_alt,
        hGLoc_len, hGLoc_nd, hGLoc_sub, hGLoc_alt, hdecomp⟩ :=
        superblock_decomp Gs A (hGs_flat ▸ hnd) (hGs_flat ▸ hsub) (hGs_flat ▸ halt)
      rw [hGs_flat] at hdecomp
      have hBHat_bound := length_flatten_le_of_le_blockThresh k (s / 8) (by omega)
        BHat Glob hBHat_nd hBHat_sub hBHat_alt (hBHat_len ▸ hGs_len_le)
      have h8div : 8 * (s / 8) = s := Nat.mul_div_cancel' (blockThresh_dvd_eight (k + 1) (r + 1))
      rw [h8div, hBHat_len] at hBHat_bound
      have hGLoc_bound : ∀ j : Fin Gs.length,
          (GLoc j).flatten.length ≤
            (2 * (k + 1) + 3) * (Loc j).card + 8 * (r + 1) * (Gs[j.1]'j.2).length := by
        intro j
        have h := length_flatten_le_of_le_blockThresh (k + 1) (r + 1) (by omega)
          (GLoc j) (Loc j) (hGLoc_nd j) (hGLoc_sub j) (hGLoc_alt j)
          ((hGLoc_len j).trans_le (hGs_chunk_le j))
        rwa [hGLoc_len j] at h
      have hsum_GLoc : ∑ j : Fin Gs.length, (GLoc j).flatten.length ≤
          (2 * (k + 1) + 3) * (∑ j : Fin Gs.length, (Loc j).card) +
            8 * (r + 1) * B.length := by
        have hsum_lens : ∑ j : Fin Gs.length, (Gs[j.1]'j.2).length = B.length := by
          rw [← hGs_flat, List.length_flatten, ← sum_fin_getElem Gs List.length]
        calc ∑ j : Fin Gs.length, (GLoc j).flatten.length
            ≤ ∑ j : Fin Gs.length,
                ((2 * (k + 1) + 3) * (Loc j).card + 8 * (r + 1) * (Gs[j.1]'j.2).length) :=
              Finset.sum_le_sum fun j _ ↦ hGLoc_bound j
          _ = (2 * (k + 1) + 3) * (∑ j : Fin Gs.length, (Loc j).card) +
                8 * (r + 1) * (∑ j : Fin Gs.length, (Gs[j.1]'j.2).length) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (2 * (k + 1) + 3) * (∑ j : Fin Gs.length, (Loc j).card) +
                8 * (r + 1) * B.length := by rw [hsum_lens]
      nlinarith

end SuperblockRecursion

/-! ### Comparison with `Nat.ackermann` / `Nat.inverseAckermann` and headline bound -/

section AckermannLink

private def blockDiv (k r : ℕ) : ℕ := blockThresh k r / 8

private theorem blockThresh_eq_eight_mul (k r : ℕ) : blockThresh k r = 8 * blockDiv k r :=
  (Nat.mul_div_cancel' (blockThresh_dvd_eight k r)).symm

private theorem blockDiv_zero (r : ℕ) : blockDiv 0 r = r := by
  simp [blockDiv, blockThresh]

private theorem blockDiv_succ_one (k : ℕ) : blockDiv (k + 1) 1 = 1 := by
  simp [blockDiv, blockThresh]

private theorem blockDiv_succ_step (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    blockDiv (k + 1) (r + 1) = 8 * blockDiv (k + 1) r * blockDiv k (blockDiv (k + 1) r) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : blockThresh (k + 1) (r' + 2) =
      blockThresh (k + 1) (r' + 1) * blockThresh k (blockDiv (k + 1) (r' + 1)) := by
    simp [blockThresh, blockDiv]
  have h2 : blockThresh (k + 1) (r' + 1) = 8 * blockDiv (k + 1) (r' + 1) :=
    blockThresh_eq_eight_mul (k + 1) (r' + 1)
  have h3 : blockThresh k (blockDiv (k + 1) (r' + 1)) =
      8 * blockDiv k (blockDiv (k + 1) (r' + 1)) :=
    blockThresh_eq_eight_mul k _
  have h4 : blockThresh (k + 1) (r' + 2) =
      8 * (8 * blockDiv (k + 1) (r' + 1) * blockDiv k (blockDiv (k + 1) (r' + 1))) := by
    rw [h1, h2, h3]; ring
  rw [blockDiv, show r' + 1 + 1 = r' + 2 by omega, h4, Nat.mul_div_right _ (by omega)]

private theorem one_le_blockDiv (k : ℕ) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ blockDiv k r := by
  have h := eight_le_blockThresh k hr
  rw [blockThresh_eq_eight_mul] at h
  omega

private theorem blockDiv_mono_right (k : ℕ) : Monotone (blockDiv k) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  cases k with
  | zero => simp [blockDiv_zero]
  | succ k =>
    cases r with
    | zero => simp [blockDiv, blockThresh]
    | succ r =>
      have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
      rw [blockDiv_succ_step k hr1]
      have h1 : 1 ≤ blockDiv k (blockDiv (k + 1) (r + 1)) :=
        one_le_blockDiv k (one_le_blockDiv (k + 1) hr1)
      nlinarith

private theorem two_mul_add_three_le_blockDiv_succ (k : ℕ) :
    ∀ j : ℕ, 2 * j + 3 ≤ blockDiv (k + 1) (j + 2)
  | 0 => by
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega, blockDiv_succ_step k (by omega), blockDiv_succ_one]
    have h1 : 1 ≤ blockDiv k 1 := one_le_blockDiv k (by omega)
    omega
  | j + 1 => by
    have ih := two_mul_add_three_le_blockDiv_succ k j
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, blockDiv_succ_step k (by omega)]
    have h1 : 1 ≤ blockDiv k (blockDiv (k + 1) (j + 2)) :=
      one_le_blockDiv k (by omega)
    nlinarith

private theorem ackermann_add_two_le_blockDiv_succ :
    ∀ (k j : ℕ), Nat.ackermann k j + 2 ≤ blockDiv (k + 1) (2 * j + 3)
  | 0, j => by
    have h : 2 * j + 3 ≤ blockDiv 1 (j + 2) := two_mul_add_three_le_blockDiv_succ 0 j
    have hm : blockDiv 1 (j + 2) ≤ blockDiv 1 (2 * j + 3) :=
      blockDiv_mono_right 1 (by omega)
    rw [Nat.ackermann_zero]
    change j + 1 + 2 ≤ blockDiv 1 (2 * j + 3)
    omega
  | k + 1, j => by
    let step : ℕ → ℕ := fun y ↦ 8 * y * blockDiv (k + 1) y
    have hiter_eq : ∀ (n r : ℕ), 1 ≤ r →
        blockDiv (k + 2) (r + n) = step^[n] (blockDiv (k + 2) r) := by
      intro n
      induction n with
      | zero => intro r _; simp
      | succ n ih =>
        intro r hr
        rw [show r + (n + 1) = (r + n) + 1 by omega, blockDiv_succ_step (k + 1) (by omega),
          ih r hr, Function.iterate_succ_apply']
    have hstep_pres : ∀ x y : ℕ, 2 * x + 3 ≤ y →
        2 * Nat.ackermann k x + 3 ≤ step y := by
      intro x y hxy
      have hih := ackermann_add_two_le_blockDiv_succ k x
      have hmono : blockDiv (k + 1) (2 * x + 3) ≤ blockDiv (k + 1) y :=
        blockDiv_mono_right (k + 1) hxy
      dsimp [step]
      nlinarith
    have hiter_pres : ∀ (n x y : ℕ), 2 * x + 3 ≤ y →
        2 * (Nat.ackermann k)^[n] x + 3 ≤ step^[n] y := by
      intro n
      induction n with
      | zero => intro x y hxy; simpa using hxy
      | succ n ih =>
        intro x y hxy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep_pres _ _ (ih x y hxy)
    have hbase : 2 * j + 3 ≤ blockDiv (k + 2) (j + 2) :=
      two_mul_add_three_le_blockDiv_succ (k + 1) j
    have hrun := hiter_pres (j + 1) j (blockDiv (k + 2) (j + 2)) hbase
    rw [← hiter_eq (j + 1) (j + 2) (by omega), show (j + 2) + (j + 1) = 2 * j + 3 by omega,
      ← Nat.ackermann_succ] at hrun
    change Nat.ackermann (k + 1) j + 2 ≤ blockDiv (k + 2) (2 * j + 3)
    omega

private theorem lt_ackermann_inverseAckermann_succ (m : ℕ) :
    m < Nat.ackermann (Nat.inverseAckermann m + 1) 1 := by
  have hlog := Nat.log_add_one_lt_ackermann_inverseAckermann m
  have hge1 := Nat.one_le_inverseAckermann m
  by_cases hk1 : Nat.inverseAckermann m = 1
  · rw [hk1, Nat.ackermann_one] at hlog
    rw [hk1, show 1 + 1 = 2 by omega, Nat.ackermann_two]
    have hmlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have hpow : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hk2 : 2 ≤ Nat.inverseAckermann m := by omega
    have hmlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    set a := Nat.ackermann (Nat.inverseAckermann m) 1
    have hpow1 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : 2 ^ a ≤ Nat.ackermann 2 a := by
      rw [Nat.ackermann_two]
      have hp : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hsucc : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hsucc]
      have hge : 2 ^ a + 1 ≤ 2 * 2 ^ a * (a + 1) := by nlinarith
      omega
    have hstep : Nat.ackermann 2 a ≤ Nat.ackermann (Nat.inverseAckermann m) a :=
      Nat.ackermann_monotone_left a hk2
    have hsucc_eq : Nat.ackermann (Nat.inverseAckermann m + 1) 1 =
        Nat.ackermann (Nat.inverseAckermann m) a := by
      rw [Nat.ackermann_succ]
      rfl
    omega

private theorem inverseAckermann_sq_le_succ (n : ℕ) :
    Nat.inverseAckermann (n ^ 2) ≤ Nat.inverseAckermann n + 1 := by
  have hge1 := Nat.one_le_inverseAckermann n
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have hlog := Nat.log_add_one_lt_ackermann_inverseAckermann n
  have hlog_sq : Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hsq_lt : n ^ 2 < 2 ^ (2 * Nat.log 2 n + 2) := by
        calc n ^ 2
            = n * n := sq n
          _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' hlt hlt
          _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hlt_log := Nat.log_lt_of_lt_pow (by positivity) hsq_lt
      omega
  have hack : 2 * Nat.ackermann (Nat.inverseAckermann n) 1 + 1 ≤
      Nat.ackermann (Nat.inverseAckermann n + 1) 1 := by
    rw [Nat.ackermann_succ]
    change 2 * Nat.ackermann (Nat.inverseAckermann n) 1 + 1 ≤
      Nat.ackermann (Nat.inverseAckermann n) (Nat.ackermann (Nat.inverseAckermann n) 1)
    rw [← Nat.ackermann_one]
    exact Nat.ackermann_monotone_left _ hge1
  omega

/-- **Hart–Sharir / Nivasch order-3 Davenport–Schinzel bound**: for every `n : ℕ`,
$$\lambda_3(n) \le 30006 \, n \, \alpha(n),$$
where $\alpha(n) = \mathrm{Nat.inverseAckermann}\ n$. -/
theorem dsMax_three_le_mul_inverseAckermann (n : ℕ) :
    dsMax 3 n ≤ 30006 * n * Nat.inverseAckermann n := by
  obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness 3 n
  rw [← hlen]
  by_cases hn0 : n = 0
  · subst hn0
    cases w with
    | nil => simp
    | cons a _ => exact Fin.elim0 a
  · have hn1 : 1 ≤ n := by omega
    have hα1 : 1 ≤ Nat.inverseAckermann n := Nat.one_le_inverseAckermann n
    let K : ℕ := 10002
    have hK_pos : 0 < K := by omega
    let m : ℕ := w.length / K
    let pref := w.take (m * K)
    have hpref_len : pref.length = m * K := by
      rw [List.length_take]
      exact min_eq_left (Nat.div_mul_le_self w.length K)
    let rawChunks := splitChunks K hK_pos pref
    have hraw_flat : rawChunks.flatten = pref := flatten_splitChunks K hK_pos pref
    have hraw_len : rawChunks.length = m := by
      rw [length_splitChunks_eq K hK_pos pref, hpref_len]
      cases m with
      | zero => simp [K]
      | succ m' =>
        have : (m' + 1) * K + K - 1 = K * (m' + 1) + (K - 1) := by
          rw [Nat.mul_comm]; omega
        rw [this, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hraw_each_len : ∀ c ∈ rawChunks, c.length = K := by
      have haux : ∀ (t : ℕ) (L : List (Fin n)), L.length = t * K →
          ∀ c ∈ splitChunks K hK_pos L, c.length = K := by
        intro t
        induction t with
        | zero =>
          intro L hL c hc
          have hnil : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
          subst hnil
          unfold splitChunks at hc
          simp at hc
        | succ t ih =>
          intro L hL c hc
          unfold splitChunks at hc
          have hne : L.isEmpty = false := by
            rw [List.isEmpty_eq_false_iff]
            intro hnil; subst hnil; simp [K] at hL
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · rw [List.length_take]
            exact min_eq_left (by omega)
          · exact ih (L.drop K) (by rw [List.length_drop, hL]; omega) c hc'
      exact haux m pref hpref_len
    let B : List (List (Fin n)) := rawChunks.map List.dedup
    have hB_len : B.length = m := by simp [B, hraw_len]
    have hB_nd : ∀ b ∈ B, b.Nodup := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact List.nodup_dedup c
    have hB_sub_w : B.flatten <+ w := by
      have h1 : B.flatten <+ rawChunks.flatten := by
        have haux : ∀ L : List (List (Fin n)), (L.map List.dedup).flatten <+ L.flatten := by
          intro L
          induction L with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.flatten_cons]
            exact (List.dedup_sublist c).append ih
        exact haux rawChunks
      exact h1.trans (hraw_flat.symm ▸ List.take_sublist _ _)
    have hB_alt : AvoidsAlt 5 B.flatten := hw.avoidsAlt.of_sublist hB_sub_w
    -- Every deduplicated chunk of length `K = 10002` has at least `50` distinct symbols.
    have hB_each_ge : ∀ b ∈ B, 50 ≤ b.length := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      have hc_len : c.length = K := hraw_each_len c hc
      have hc_sub_pref : c <+ pref := by
        rw [← hraw_flat]
        obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hc
        rw [hsplit, List.flatten_append, List.flatten_cons]
        exact (List.sublist_append_left c L₂.flatten).trans (List.sublist_append_right _ _)
      have hc_ds : IsDSSequence 3 c := isDSSequence_iff.mpr
        ⟨isChain_mem_splitChunks K hK_pos pref (hw.isChain.take (m * K)) c hc,
          hw.avoidsAlt.of_sublist (hc_sub_pref.trans (List.take_sublist _ _))⟩
      have hquad := length_le_of_isDSSequence_subset hc_ds (A := c.toFinset)
        (fun x hx ↦ List.mem_toFinset.mpr hx)
      have hcard_eq : c.toFinset.card = c.dedup.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup c)]
        congr 1
        ext x
        simp
      rw [hc_len, hcard_eq] at hquad
      by_contra hlt
      have hle49 : c.dedup.length ≤ 49 := by omega
      have hsq : c.dedup.length ^ 2 ≤ 49 ^ 2 := Nat.pow_le_pow_left hle49 2
      omega
    have hB_flat_ge : 50 * m ≤ B.flatten.length := by
      have haux : ∀ L : List (List (Fin n)), (∀ b ∈ L, 50 ≤ b.length) →
          50 * L.length ≤ L.flatten.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons b bs ih =>
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          have h1 := hL b List.mem_cons_self
          have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem b hx))
          omega
      simpa [hB_len] using haux B hB_each_ge
    -- Apply `length_flatten_le_of_le_blockThresh` at `k = Nat.inverseAckermann m + 2`, `r = 5`.
    have hm_le_thresh : m ≤ blockThresh (Nat.inverseAckermann m + 2) 5 := by
      have h1 := lt_ackermann_inverseAckermann_succ m
      have h2 : Nat.ackermann (Nat.inverseAckermann m + 1) 1 + 2 ≤
          blockDiv (Nat.inverseAckermann m + 2) 5 :=
        ackermann_add_two_le_blockDiv_succ (Nat.inverseAckermann m + 1) 1
      have h3 := blockThresh_eq_eight_mul (Nat.inverseAckermann m + 2) 5
      omega
    have hB_flat_le := length_flatten_le_of_le_blockThresh (Nat.inverseAckermann m + 2) 5
      (by omega) B Finset.univ hB_nd (fun _ _ ↦ Finset.mem_univ _) hB_alt
      (hB_len.symm ▸ hm_le_thresh)
    rw [Finset.card_univ, Fintype.card_fin, hB_len] at hB_flat_le
    -- Relate `Nat.inverseAckermann m` to `Nat.inverseAckermann n`.
    have hm_le_sq : m ≤ n ^ 2 := by
      have hw_quad : w.length ≤ 4 * n ^ 2 + 1 := by
        simpa [Fintype.card_fin] using length_le_of_isDSSequence hw
      have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
      exact (Nat.div_le_iff_le_mul_add_pred hK_pos).mpr (by dsimp only [K]; nlinarith)
    have hα_m : Nat.inverseAckermann m ≤ Nat.inverseAckermann n + 1 :=
      (Nat.inverseAckermann_mono hm_le_sq).trans (inverseAckermann_sq_le_succ n)
    have h10m : 10 * m ≤ (2 * Nat.inverseAckermann n + 9) * n := by
      nlinarith
    have hm_bound : m ≤ 2 * n * Nat.inverseAckermann n := by
      nlinarith
    have hw_lt : w.length < (m + 1) * K := by
      have := Nat.lt_div_mul_add (a := w.length) hK_pos
      have : m * K + K = (m + 1) * K := by ring
      omega
    dsimp only [K] at hw_lt
    nlinarith

end AckermannLink

end Papers.arxiv_2402_17322
