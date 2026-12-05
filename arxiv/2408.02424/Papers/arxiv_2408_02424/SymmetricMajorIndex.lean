module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import Papers.arxiv_2408_02424.SymmetricInversions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Major Index and MacMahon Equidistribution

This module formalizes MacMahon's major-index generating function and equidistribution theorem
from Section 2 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`) on
canonical shared carriers (`Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`,
`Equiv.Perm.majorIndex`, `QAnalogue.qInt`, `QAnalogue.qFactorial`):

- Carlitz's maximum-value insertion shift (`insertMaxAt`, `carlitzShift`) proving
  `sum_perm_pow_majorIndex`: $\sum_{\sigma \in S_n} q^{\mathrm{maj}(\sigma)} = [n]_q!$.
- MacMahon's equidistribution theorem `sum_perm_pow_symmInv_eq_majorIndex`:
  $\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = \sum_{\sigma \in S_n} q^{\mathrm{maj}(\sigma)}$.
- Cleared-denominator MacMahon product `one_sub_pow_mul_sum_perm_pow_symmInv`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 161–176):
- Descent set, descent count, and major index (lines 161–167): `Equiv.Perm.descentSet`,
  `Equiv.Perm.descentCount`, `Equiv.Perm.majorIndex`.
- MacMahon equidistribution `\label{Im}` (lines 171–176): `sum_perm_pow_majorIndex`,
  `sum_perm_pow_symmInv_eq_majorIndex`, `one_sub_pow_mul_sum_perm_pow_symmInv`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

section MacMahonMajorIndex

private def insertMaxAt {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  (permInsertLast τ⁻¹ p)⁻¹

private lemma insertMaxAt_at_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    insertMaxAt τ p p = Fin.last n := by
  apply (permInsertLast τ⁻¹ p).symm_apply_eq.mpr
  exact (permInsertLast_at_last τ⁻¹ p).symm

private lemma insertMaxAt_at_succAbove {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin n) :
    insertMaxAt τ p (p.succAbove i) = (τ i).castSucc := by
  apply (permInsertLast τ⁻¹ p).symm_apply_eq.mpr
  rw [permInsertLast_at_castSucc]
  simp

private def insertMaxAtEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) :=
  (Equiv.prodCongr (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.refl _)).trans
    ((permInsertLastEquiv n).trans (Equiv.inv (Equiv.Perm (Fin (n + 1)))))

private lemma insertMaxAtEquiv_apply (n : ℕ) (tp : Equiv.Perm (Fin n) × Fin (n + 1)) :
    insertMaxAtEquiv n tp = insertMaxAt tp.1 tp.2 := by
  simp [insertMaxAtEquiv, insertMaxAt, permInsertLastEquiv_apply]

/-- Carlitz's insertion step shift for `majorIndex` on `Fin (m + 2)`. -/
private def carlitzShift {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 2)) : ℕ :=
  if hlast : p = Fin.last (m + 1) then 0
  else if hp0 : p = 0 then 1 + τ.descentCount
  else
    let a : Fin m := ⟨p.1 - 1, by
      have hp_lt : p.1 < m + 1 :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
      have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
      omega⟩
    if a.castSucc ∈ τ.descentSet then 1 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)
    else a.1 + 2 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)

private lemma carlitzShift_lt {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 2)) :
    carlitzShift τ p < m + 2 := by
  have hd_le : τ.descentCount ≤ m := by
    simpa using τ.descentCount_le_pred
  unfold carlitzShift
  by_cases hlast : p = Fin.last (m + 1)
  · simp only [hlast, ↓reduceDIte]; omega
  · by_cases hp0 : p = 0
    · rw [dite_eq_right_of_eq_false (eq_false hlast), dite_eq_left_of_eq_true (eq_true hp0)]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hlast), dite_eq_right_of_eq_false (eq_false hp0)]
      have hp_lt : p.1 < m + 1 :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
      have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
      let a : Fin m := ⟨p.1 - 1, by omega⟩
      by_cases hdes : a.castSucc ∈ τ.descentSet
      · change (if a.castSucc ∈ τ.descentSet then
            1 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)
          else a.1 + 2 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)) < m + 2
        simp only [hdes, ↓reduceIte]
        have hsub : #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) ≤
            τ.descentCount := by
          rw [Equiv.Perm.descentCount_def]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · change (if a.castSucc ∈ τ.descentSet then
            1 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)
          else a.1 + 2 + #(τ.descentSet.filter fun k ↦ a.castSucc < k)) < m + 2
        simp only [hdes, ↓reduceIte]
        have hsub : #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) ≤
            m - (a.1 + 1) := by
          have hss : (τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) ⊆
              (Finset.univ.filter fun j : Fin m ↦ a < j).map Fin.castSuccEmb := by
            intro k hk
            rw [Finset.mem_filter] at hk
            have hlt_m : k.1 < m := by
              have := ((τ.mem_descentSet_iff k).mp hk.1).1
              omega
            refine Finset.mem_map.mpr ⟨⟨k.1, hlt_m⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact hk.2
          refine (Finset.card_le_card hss).trans ?_
          rw [Finset.card_map]
          have himg : (Finset.univ.filter fun j : Fin m ↦ a < j).map Fin.valEmbedding ⊆
              Finset.Ico (a.1 + 1) m := by
            intro t ht
            rw [Finset.mem_map] at ht
            rcases ht with ⟨j, hj, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
          have hc := Finset.card_le_card himg
          rw [Finset.card_map, Nat.card_Ico] at hc
          exact hc
        have ha_lt : a.1 < m := a.isLt
        omega

private lemma majorIndex_insertMaxAt {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 2)) :
    (insertMaxAt τ p).majorIndex = τ.majorIndex + carlitzShift τ p := by
  have hmaj_τ : τ.majorIndex =
      ∑ k : Fin m, if k.castSucc ∈ τ.descentSet then k.1 + 1 else 0 := by
    rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.Perm.castSucc_mem_descentSet_iff]
  have hmaj_σ : (insertMaxAt τ p).majorIndex =
      ∑ j : Fin (m + 1), if j.castSucc ∈ (insertMaxAt τ p).descentSet then j.1 + 1 else 0 := by
    rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.Perm.castSucc_mem_descentSet_iff]
  have hdes_lt : ∀ (j : Fin (m + 1)) (h1 : j.1 + 1 < p.1),
      j.castSucc ∈ (insertMaxAt τ p).descentSet ↔
        (⟨j.1, by omega⟩ : Fin m).castSucc ∈ τ.descentSet := by
    intro j h1
    rw [Equiv.Perm.castSucc_mem_descentSet_iff]
    have hjc : j.castSucc < p := by simp [Fin.lt_def]; omega
    have hjs : j.succ < p := by simp [Fin.lt_def]; omega
    have ha : p.succAbove (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
      Fin.succAbove_of_castSucc_lt p _ hjc
    have hb : p.succAbove (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ :=
      Fin.succAbove_of_castSucc_lt p _ hjs
    rw [← ha, ← hb, insertMaxAt_at_succAbove, insertMaxAt_at_succAbove]
    rw [Fin.castSucc_lt_castSucc_iff, Equiv.Perm.castSucc_mem_descentSet_iff]
    have hs1 : (⟨j.1, by omega⟩ : Fin m).castSucc = ⟨j.1, by omega⟩ := rfl
    have hs2 : (⟨j.1, by omega⟩ : Fin m).succ = ⟨j.1 + 1, by omega⟩ := rfl
    rw [hs1, hs2]
  have hdes_pred : ∀ (j : Fin (m + 1)), j.1 + 1 = p.1 →
      j.castSucc ∉ (insertMaxAt τ p).descentSet := by
    intro j h2
    rw [Equiv.Perm.castSucc_mem_descentSet_iff, not_lt]
    have hjs : j.succ = p := Fin.ext h2
    rw [hjs, insertMaxAt_at_self]
    exact Fin.le_last _
  have hdes_eq : ∀ (j : Fin (m + 1)), j.1 = p.1 →
      j.castSucc ∈ (insertMaxAt τ p).descentSet := by
    intro j h3
    rw [Equiv.Perm.castSucc_mem_descentSet_iff]
    have hjc : j.castSucc = p := Fin.ext h3
    rw [hjc, insertMaxAt_at_self]
    have hne : j.succ ≠ p := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rcases Fin.exists_succAbove_eq hne with ⟨r, hr⟩
    rw [← hr, insertMaxAt_at_succAbove]
    exact Fin.castSucc_lt_last _
  have hdes_gt : ∀ (j : Fin (m + 1)) (hpj : p.1 < j.1),
      j.castSucc ∈ (insertMaxAt τ p).descentSet ↔
        (⟨j.1 - 1, by omega⟩ : Fin m).castSucc ∈ τ.descentSet := by
    intro j hpj
    rw [Equiv.Perm.castSucc_mem_descentSet_iff]
    have hjc : p ≤ (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [Fin.le_def]; dsimp; omega
    have hjs : p ≤ (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [Fin.le_def]; dsimp; omega
    have ha : p.succAbove (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
      rw [Fin.succAbove_of_le_castSucc p _ hjc]; ext; simp; omega
    have hb : p.succAbove (⟨j.1, by omega⟩ : Fin (m + 1)) = j.succ := by
      rw [Fin.succAbove_of_le_castSucc p _ hjs]
    rw [← ha, ← hb, insertMaxAt_at_succAbove, insertMaxAt_at_succAbove]
    rw [Fin.castSucc_lt_castSucc_iff, Equiv.Perm.castSucc_mem_descentSet_iff]
    have hs1 : (⟨j.1 - 1, by omega⟩ : Fin m).castSucc = ⟨j.1 - 1, by omega⟩ := rfl
    have hs2 : (⟨j.1 - 1, by omega⟩ : Fin m).succ = ⟨j.1, by omega⟩ := by
      ext; simp; omega
    rw [hs1, hs2]
  rw [hmaj_σ, hmaj_τ]
  by_cases hlast : p = Fin.last (m + 1)
  · subst hlast
    simp only [carlitzShift, ↓reduceDIte, add_zero]
    rw [Fin.sum_univ_castSucc]
    have hlast_zero :
        (if (Fin.last m).castSucc ∈ (insertMaxAt τ (Fin.last (m + 1))).descentSet
          then (Fin.last m).1 + 1 else 0) = 0 := by
      have h : (Fin.last m).castSucc ∉ (insertMaxAt τ (Fin.last (m + 1))).descentSet :=
        hdes_pred (Fin.last m) (by simp [Fin.val_last])
      simp [h]
    rw [hlast_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 + 1 < (Fin.last (m + 1) : Fin (m + 2)).1 := by simp [Fin.val_last]
    have hiff := hdes_lt k.castSucc hk
    have hkeq : (⟨k.castSucc.1, by omega⟩ : Fin m) = k := Fin.ext rfl
    rw [hkeq] at hiff
    simp only [hiff, Fin.val_castSucc]
  · by_cases hp0 : p = 0
    · subst hp0
      have hsh : carlitzShift τ 0 = 1 + τ.descentCount := by
        simp [carlitzShift, hlast]
      rw [hsh, Fin.sum_univ_succ]
      have h0 : (0 : Fin (m + 1)).castSucc ∈ (insertMaxAt τ 0).descentSet :=
        hdes_eq 0 rfl
      simp only [h0, ↓reduceIte, Fin.val_zero, zero_add]
      have hsucc : ∀ k : Fin m,
          (if k.succ.castSucc ∈ (insertMaxAt τ 0).descentSet then k.succ.1 + 1 else 0) =
            (if k.castSucc ∈ τ.descentSet then k.1 + 1 else 0) +
              (if k.castSucc ∈ τ.descentSet then 1 else 0) := by
        intro k
        have hiff := hdes_gt k.succ (by simp)
        have hkeq : (⟨k.succ.1 - 1, by simp⟩ : Fin m) = k := Fin.ext (by simp)
        rw [hkeq] at hiff
        simp only [hiff, Fin.val_succ]
        split_ifs <;> omega
      simp_rw [hsucc, Finset.sum_add_distrib]
      have hdc : ∑ k : Fin m, (if k.castSucc ∈ τ.descentSet then 1 else 0) = τ.descentCount := by
        rw [Equiv.Perm.descentCount_succ_eq_card_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Equiv.Perm.castSucc_mem_descentSet_iff]
      rw [hdc]
      ring
    · have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero (fun h ↦ hp0 (Fin.ext h))
      have hp_lt : p.1 < m + 1 :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (fun h ↦ hlast (Fin.ext (by simp [h])))
      let a : Fin m := ⟨p.1 - 1, by omega⟩
      have hsh : carlitzShift τ p =
          if a.castSucc ∈ τ.descentSet then
            1 + #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k)
          else
            a.1 + 2 + #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) := by
        simp only [carlitzShift, hlast, hp0, ↓reduceDIte]
        rfl
      rw [hsh]
      let f_σ : Fin (m + 1) → ℕ :=
        fun j ↦ if j.castSucc ∈ (insertMaxAt τ p).descentSet then j.1 + 1 else 0
      let f_τ : Fin m → ℕ := fun k ↦ if k.castSucc ∈ τ.descentSet then k.1 + 1 else 0
      have hsplit_σ : ∑ j : Fin (m + 1), f_σ j =
          (∑ k : Fin m with k.1 < a.1, f_σ k.castSucc) +
            f_σ a.castSucc + f_σ a.succ +
            (∑ k : Fin m with a.1 < k.1, f_σ k.succ) := by
        let A : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < a.1
        let B : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ a.1 + 1 < j.1
        have hpart : (Finset.univ : Finset (Fin (m + 1))) =
            insert a.castSucc (insert a.succ (A ∪ B)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, true_iff, A, B]
          have : a.castSucc = j ↔ j.1 = a.1 :=
            ⟨fun h ↦ congrArg Fin.val h.symm, fun h ↦ Fin.ext h.symm⟩
          have : a.succ = j ↔ j.1 = a.1 + 1 :=
            ⟨fun h ↦ congrArg Fin.val h.symm, fun h ↦ Fin.ext h.symm⟩
          omega
        have hA : ∑ j ∈ A, f_σ j = ∑ k : Fin m with k.1 < a.1, f_σ k.castSucc := by
          refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by simp only [Finset.mem_filter, A] at hj; omega⟩)
            (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k hk ↦ ⟨k.castSucc, ?_, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hj ⊢; exact hj
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Fin.val_castSucc] at hk ⊢
            exact hk
        have hB : ∑ j ∈ B, f_σ j = ∑ k : Fin m with a.1 < k.1, f_σ k.succ := by
          refine Finset.sum_bij
            (fun j hj ↦ ⟨j.1 - 1, by simp only [Finset.mem_filter, B] at hj; omega⟩)
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ⟨k.succ, ?_, Fin.ext (by simp)⟩)
            (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hj ⊢; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hj₁ hj₂
            ext; have hv := congrArg Fin.val h; dsimp at hv; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Fin.val_succ] at hk ⊢
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hj
            congr 1; ext; simp; omega
        have hdisj : Disjoint A B := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
        have hnot1 : a.castSucc ∉ insert a.succ (A ∪ B) := by
          simp [A, B, Fin.ext_iff]
        have hnot2 : a.succ ∉ A ∪ B := by simp [A, B]
        conv_lhs =>
          rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_union hdisj,
            hA, hB]
        ring
      have hsplit_τ : ∑ k : Fin m, f_τ k =
          (∑ k : Fin m with k.1 < a.1, f_τ k) + f_τ a +
            (∑ k : Fin m with a.1 < k.1, f_τ k) := by
        let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.1 < a.1
        let B : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ a.1 < k.1
        have hpart : (Finset.univ : Finset (Fin m)) = insert a (A ∪ B) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, true_iff, A, B]
          have : a = k ↔ k.1 = a.1 := ⟨fun h ↦ congrArg Fin.val h.symm, fun h ↦ Fin.ext h.symm⟩
          omega
        have hdisj : Disjoint A B := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
        have hnot : a ∉ A ∪ B := by simp [A, B]
        conv_lhs => rw [hpart, Finset.sum_insert hnot, Finset.sum_union hdisj]
        ring
      have hlt_eq : ∑ k : Fin m with k.1 < a.1, f_σ k.castSucc =
          ∑ k : Fin m with k.1 < a.1, f_τ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have ha_val : a.1 = p.1 - 1 := rfl
        have hk' : k.castSucc.1 + 1 < p.1 := by simp only [Fin.val_castSucc]; omega
        have hiff := hdes_lt k.castSucc hk'
        have hkeq : (⟨k.castSucc.1, by omega⟩ : Fin m) = k := Fin.ext rfl
        rw [hkeq] at hiff
        simp only [f_σ, f_τ, hiff, Fin.val_castSucc]
      have ha1 : f_σ a.castSucc = 0 := by
        have ha_val : a.1 = p.1 - 1 := rfl
        have hno : a.castSucc.castSucc ∉ (insertMaxAt τ p).descentSet :=
          hdes_pred a.castSucc (by simp only [Fin.val_castSucc]; omega)
        simp only [f_σ, hno, ↓reduceIte]
      have ha2 : f_σ a.succ = a.1 + 2 := by
        have ha_val : a.1 = p.1 - 1 := rfl
        have hyes : a.succ.castSucc ∈ (insertMaxAt τ p).descentSet :=
          hdes_eq a.succ (by simp only [Fin.val_succ]; omega)
        simp only [f_σ, hyes, ↓reduceIte, Fin.val_succ]
      have hgt_eq : ∑ k : Fin m with a.1 < k.1, f_σ k.succ =
          (∑ k : Fin m with a.1 < k.1, f_τ k) +
            #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) := by
        have heach : ∀ k ∈ Finset.univ.filter (fun k : Fin m ↦ a.1 < k.1),
            f_σ k.succ = f_τ k + (if k.castSucc ∈ τ.descentSet then 1 else 0) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have ha_val : a.1 = p.1 - 1 := rfl
          have hiff := hdes_gt k.succ (by simp only [Fin.val_succ]; omega)
          have hkeq : (⟨k.succ.1 - 1, by omega⟩ : Fin m) = k := Fin.ext (by simp)
          rw [hkeq] at hiff
          change (if k.succ.castSucc ∈ (insertMaxAt τ p).descentSet then k.1 + 2 else 0) =
            (if k.castSucc ∈ τ.descentSet then k.1 + 1 else 0) +
              (if k.castSucc ∈ τ.descentSet then 1 else 0)
          simp only [hiff]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_bij (fun k _ ↦ k.castSucc) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective m h) (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.2, Fin.castSucc_lt_castSucc_iff.mpr hk.1⟩
        · simp only [Finset.mem_filter] at hk
          have hklt : k.1 < m := Nat.lt_of_succ_lt_succ ((τ.mem_descentSet_iff k).mp hk.1).1
          exact ⟨⟨k.1, hklt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, hk.1⟩,
            Fin.ext rfl⟩
      rw [← (show (∑ k : Fin m, if k.castSucc ∈ τ.descentSet then k.1 + 1 else 0) =
          ∑ k : Fin m, f_τ k from rfl)]
      rw [← (show (∑ j : Fin (m + 1),
          if j.castSucc ∈ (insertMaxAt τ p).descentSet then j.1 + 1 else 0) =
          ∑ j : Fin (m + 1), f_σ j from rfl)]
      rw [hsplit_σ, hsplit_τ, hlt_eq, ha1, ha2, hgt_eq]
      by_cases hades : a.castSucc ∈ τ.descentSet
      · simp only [f_τ, hades, ↓reduceIte]; ring
      · simp only [f_τ, hades, ↓reduceIte]; ring

private lemma carlitzShift_injective {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    Function.Injective (carlitzShift τ) := by
  have hd_le : τ.descentCount ≤ m := by
    simpa using τ.descentCount_le_pred
  have hassist : ∀ a : Fin m,
      #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) +
        #(τ.ascentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) = m - 1 - a.1 := by
    intro a
    have hdisj := Equiv.Perm.disjoint_descentSet_ascentSet τ
    have hdisj' : Disjoint (τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k)
        (τ.ascentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1
    rw [← Finset.card_union_of_disjoint hdisj', ← Finset.filter_union,
      Equiv.Perm.descentSet_union_ascentSet_succ]
    have hfilt : ((Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m)).filter
        (fun k : Fin (m + 1) ↦ a.castSucc < k) =
        (Finset.univ.filter fun j : Fin m ↦ a < j).map Fin.castSuccEmb := by
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.castSucc_ne_last,
          Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro h
          refine ⟨j, Fin.castSucc_lt_castSucc_iff.mp h.2, rfl⟩
        · rintro ⟨r, hr, hrj⟩
          rw [Fin.castSucc_injective m hrj] at hr
          exact ⟨⟨not_false, trivial⟩, Fin.castSucc_lt_castSucc_iff.mpr hr⟩
    rw [hfilt, Finset.card_map]
    have himg : (Finset.univ.filter fun j : Fin m ↦ a < j).map Fin.valEmbedding =
        Finset.Ico (a.1 + 1) m := by
      ext t
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, j.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨t, h2⟩, Fin.lt_def.mpr h1, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ico]; omega
  have hstrict_filter : ∀ (S : Finset (Fin (m + 1))) {a₁ a₂ : Fin m},
      a₁.castSucc ∈ S → a₂.castSucc ∈ S → a₁ < a₂ →
        #(S.filter fun k ↦ a₂.castSucc < k) < #(S.filter fun k ↦ a₁.castSucc < k) := by
    intro S a₁ a₂ h1 h2 hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) hk.2⟩
    · have hmem : a₂.castSucc ∈ S.filter (fun k ↦ a₁.castSucc < k) :=
        Finset.mem_filter.mpr ⟨h2, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
      rw [← heq] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hinj_ge_one : ∀ {p : Fin (m + 2)}, p ≠ Fin.last (m + 1) → 1 ≤ carlitzShift τ p := by
    intro p hlast
    unfold carlitzShift
    simp only [hlast, ↓reduceDIte]
    split_ifs <;> omega
  have hinj_des : ∀ {p : Fin (m + 2)} (hlast : p ≠ Fin.last (m + 1)) (hp0 : p ≠ 0),
      (⟨p.1 - 1, by
        have hp_lt : p.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
        have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
        omega⟩ : Fin m).castSucc ∈ τ.descentSet →
        carlitzShift τ p ≤ τ.descentCount := by
    intro p hlast hp0 hmem
    have hp_lt : p.1 < m + 1 :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
    have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
    let a : Fin m := ⟨p.1 - 1, by omega⟩
    have hsh : carlitzShift τ p =
        1 + #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) := by
      simp only [carlitzShift, hlast, hp0, ↓reduceDIte, hmem, ↓reduceIte]; rfl
    rw [hsh]
    have hs : (τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) ⊆
        τ.descentSet.erase a.castSucc := by
      intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨ne_of_gt hk.2, hk.1⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hmem, ← Equiv.Perm.descentCount_def] at hc
    have hpos : 1 ≤ τ.descentCount :=
      Equiv.Perm.descentCount_def τ ▸ Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hinj_asc : ∀ {p : Fin (m + 2)} (hlast : p ≠ Fin.last (m + 1)) (hp0 : p ≠ 0),
      (⟨p.1 - 1, by
        have hp_lt : p.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
        have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
        omega⟩ : Fin m).castSucc ∉ τ.descentSet →
        τ.descentCount + 1 < carlitzShift τ p := by
    intro p hlast hp0 hnot
    have hp_lt : p.1 < m + 1 :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) fun h ↦ hlast (Fin.ext (by simp [h]))
    have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
    let a : Fin m := ⟨p.1 - 1, by omega⟩
    have hass := hassist a
    have hmem_asc : a.castSucc ∈ τ.ascentSet := by
      have ha_lt : a.castSucc.1 + 1 < m + 1 := by
        have := a.isLt
        simp only [Fin.val_castSucc]
        omega
      exact (τ.mem_descentSet_or_ascentSet_iff a.castSucc).mpr ha_lt |>.resolve_left hnot
    have hcard_asc : #(τ.ascentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) + 1 ≤
        τ.ascentCount := by
      have hs : insert a.castSucc (τ.ascentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) ⊆
          τ.ascentSet := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hmem_asc
        · exact (Finset.mem_filter.mp hk).1
      rw [← Finset.card_insert_of_notMem (a := a.castSucc)
        (s := τ.ascentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k)
        (by simp)]
      exact (Finset.card_le_card hs).trans_eq τ.ascentCount_def.symm
    have hda := Equiv.Perm.descentCount_add_ascentCount τ
    simp only [Nat.add_sub_cancel] at hda
    have hsh : carlitzShift τ p =
        a.1 + 2 + #(τ.descentSet.filter fun k : Fin (m + 1) ↦ a.castSucc < k) := by
      simp only [carlitzShift, hlast, hp0, ↓reduceDIte, hnot, ↓reduceIte]; rfl
    rw [hsh]
    omega
  have hlt_absurd : ∀ {p₁ p₂ : Fin (m + 2)},
      p₁ < p₂ → carlitzShift τ p₁ = carlitzShift τ p₂ → False := by
    intro p₁ p₂ hlt heq
    have hp1_not_last : p₁ ≠ Fin.last (m + 1) := fun h ↦ by
      rw [h] at hlt; exact not_lt_of_ge (Fin.le_last p₂) hlt
    by_cases hp2_last : p₂ = Fin.last (m + 1)
    · have h1 := hinj_ge_one hp1_not_last
      have h2 : carlitzShift τ p₂ = 0 := by simp [carlitzShift, hp2_last]
      omega
    · by_cases hp1_0 : p₁ = 0
      · have hp2_0 : p₂ ≠ 0 := fun h ↦ by rw [hp1_0, h] at hlt; exact lt_irrefl _ hlt
        have h1 : carlitzShift τ p₁ = 1 + τ.descentCount := by
          simp [carlitzShift, hp1_0]
        have hp2_lt : p₂.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p₂.isLt) fun h ↦ hp2_last (Fin.ext (by simp [h]))
        have hp2_pos : 0 < p₂.1 := Nat.pos_of_ne_zero fun h ↦ hp2_0 (Fin.ext h)
        by_cases hdes : (⟨p₂.1 - 1, by omega⟩ : Fin m).castSucc ∈ τ.descentSet
        · have := hinj_des hp2_last hp2_0 hdes; omega
        · have := hinj_asc hp2_last hp2_0 hdes; omega
      · have hp2_0 : p₂ ≠ 0 := fun h ↦ by rw [h] at hlt; exact Fin.not_lt_zero p₁ hlt
        have hp1_lt : p₁.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p₁.isLt) fun h ↦ hp1_not_last (Fin.ext (by simp [h]))
        have hp1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero fun h ↦ hp1_0 (Fin.ext h)
        have hp2_lt : p₂.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p₂.isLt) fun h ↦ hp2_last (Fin.ext (by simp [h]))
        have hp2_pos : 0 < p₂.1 := Nat.pos_of_ne_zero fun h ↦ hp2_0 (Fin.ext h)
        let a₁ : Fin m := ⟨p₁.1 - 1, by omega⟩
        let a₂ : Fin m := ⟨p₂.1 - 1, by omega⟩
        have ha_lt : a₁ < a₂ := by simp [Fin.lt_def, a₁, a₂]; have : p₁.1 < p₂.1 := hlt; omega
        by_cases hd1 : a₁.castSucc ∈ τ.descentSet <;> by_cases hd2 : a₂.castSucc ∈ τ.descentSet
        · have hs1 : carlitzShift τ p₁ = 1 + #(τ.descentSet.filter fun k ↦ a₁.castSucc < k) := by
            simp only [carlitzShift, hp1_not_last, hp1_0, ↓reduceDIte, a₁, hd1, ↓reduceIte]
          have hs2 : carlitzShift τ p₂ = 1 + #(τ.descentSet.filter fun k ↦ a₂.castSucc < k) := by
            simp only [carlitzShift, hp2_last, hp2_0, ↓reduceDIte, a₂, hd2, ↓reduceIte]
          have hflt := hstrict_filter τ.descentSet hd1 hd2 ha_lt
          omega
        · have h1 := hinj_des hp1_not_last hp1_0 hd1
          have h2 := hinj_asc hp2_last hp2_0 hd2
          omega
        · have h1 := hinj_asc hp1_not_last hp1_0 hd1
          have h2 := hinj_des hp2_last hp2_0 hd2
          omega
        · have ha1_lt : a₁.castSucc.1 + 1 < m + 1 := by
            have := a₁.isLt; simp only [Fin.val_castSucc]; omega
          have ha2_lt : a₂.castSucc.1 + 1 < m + 1 := by
            have := a₂.isLt; simp only [Fin.val_castSucc]; omega
          have hma1 : a₁.castSucc ∈ τ.ascentSet :=
            (τ.mem_descentSet_or_ascentSet_iff a₁.castSucc).mpr ha1_lt |>.resolve_left hd1
          have hma2 : a₂.castSucc ∈ τ.ascentSet :=
            (τ.mem_descentSet_or_ascentSet_iff a₂.castSucc).mpr ha2_lt |>.resolve_left hd2
          have hflt := hstrict_filter τ.ascentSet hma1 hma2 ha_lt
          have hass1 := hassist a₁
          have hass2 := hassist a₂
          have hs1 : carlitzShift τ p₁ =
              a₁.1 + 2 + #(τ.descentSet.filter fun k ↦ a₁.castSucc < k) := by
            simp only [carlitzShift, hp1_not_last, hp1_0, ↓reduceDIte, a₁, hd1, ↓reduceIte]
          have hs2 : carlitzShift τ p₂ =
              a₂.1 + 2 + #(τ.descentSet.filter fun k ↦ a₂.castSucc < k) := by
            simp only [carlitzShift, hp2_last, hp2_0, ↓reduceDIte, a₂, hd2, ↓reduceIte]
          omega
  intro p₁ p₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt_absurd hlt heq
  · exact hlt_absurd hlt heq.symm

/-- MacMahon's major-index generating function:
$\sum_{\sigma \in S_n} q^{\mathrm{maj}(\sigma)} = [n]_q!$. -/
theorem sum_perm_pow_majorIndex {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ σ : Equiv.Perm (Fin n), q ^ σ.majorIndex) = QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [← Equiv.sum_comp (insertMaxAtEquiv (m + 1))]
      have hexp : ∀ tp : Equiv.Perm (Fin (m + 1)) × Fin (m + 2),
          q ^ (insertMaxAtEquiv (m + 1) tp).majorIndex =
            q ^ tp.1.majorIndex * q ^ carlitzShift tp.1 tp.2 := by
        rintro ⟨τ, p⟩
        rw [insertMaxAtEquiv_apply, majorIndex_insertMaxAt, pow_add]
      simp_rw [hexp, Fintype.sum_prod_type]
      have hfactor : ∀ τ : Equiv.Perm (Fin (m + 1)),
          ∑ p : Fin (m + 2), q ^ carlitzShift τ p = QAnalogue.qInt q (m + 2) := by
        intro τ
        let f : Fin (m + 2) → Fin (m + 2) := fun p ↦ ⟨carlitzShift τ p, carlitzShift_lt τ p⟩
        have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun p₁ p₂ h ↦ carlitzShift_injective τ (congrArg Fin.val h), rfl⟩
        change (∑ p : Fin (m + 2), (fun x : Fin (m + 2) ↦ q ^ x.1) (Equiv.ofBijective f hbij p)) =
          QAnalogue.qInt q (m + 2)
        rw [(Equiv.ofBijective f hbij).sum_comp (fun x : Fin (m + 2) ↦ q ^ x.1)]
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ q ^ t) (m + 2), ← QAnalogue.qInt_def]
      have hsum : ∑ τ : Equiv.Perm (Fin (m + 1)), ∑ p : Fin (m + 2),
            q ^ τ.majorIndex * q ^ carlitzShift τ p =
          (∑ τ : Equiv.Perm (Fin (m + 1)), q ^ τ.majorIndex) * QAnalogue.qInt q (m + 2) := by
        simp_rw [← Finset.mul_sum, hfactor, ← Finset.sum_mul]
      rw [hsum, ih, ← QAnalogue.qFactorial_succ]

/-- MacMahon's equidistribution theorem: `symmInv` and `Equiv.Perm.majorIndex` have identical
distributions `[n]_q!` over `Equiv.Perm (Fin n)`. -/
theorem sum_perm_pow_symmInv_eq_majorIndex {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ σ : Equiv.Perm (Fin n), q ^ symmInv σ) = ∑ σ : Equiv.Perm (Fin n), q ^ σ.majorIndex := by
  rw [sum_perm_pow_symmInv, sum_perm_pow_majorIndex]

/-- Cleared-denominator MacMahon product identity:
$(1 - q)^n \sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = \prod_{i = 1}^n (1 - q^i)$. -/
theorem one_sub_pow_mul_sum_perm_pow_symmInv {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    (1 - q) ^ n * (∑ σ : Equiv.Perm (Fin n), q ^ symmInv σ) =
      ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) := by
  rw [sum_perm_pow_symmInv, QAnalogue.qFactorial_eq_prod_Icc,
    show (1 - q) ^ n = ∏ _i ∈ Finset.Icc 1 n, (1 - q) by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ QAnalogue.one_sub_mul_qInt q i

end MacMahonMajorIndex

end Papers.arxiv_2408_02424
