module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.JFraction
public import Papers.arxiv_2406_16401.BianeInverse

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Biane's Bijection and the Multivariate $J$-Fraction

This module proves the left-inverse identity
`ofWeightedMotzkinPath (toWeightedMotzkinPath σ) = σ`, packages Biane's weight-preserving bijection
$\Psi : \mathfrak{S}_n \simeq \mathcal{W}_n$ and its merged-horizontal variant, formalizes the
Guay-Paquet–Petersen surjective map $\Phi : \mathfrak{S}_n \to \mathcal{M}_n$, and deduces the
four-variable $J$-fraction expansion (Theorem 1.1 / Equation (1.6) of *Bijective Enumeration and
Sign-Imbalance for Permutation Depth and Excedances* by Sen-Peng Eu, Tung-Shan Fu, and Yuan-Hsun Lo,
`arXiv:2406.16401v1`), as well as the Guay-Paquet–Petersen specialization for permutation depth
(Equation (1.4)).

## Main declarations

* `ofWeightedMotzkinPath_toWeightedMotzkinPath`: left-inverse identity
  `ofWeightedMotzkinPath (toWeightedMotzkinPath σ) = σ`.
* `bianeBijection`, `bianeCombinedBijection`: the bundled equivalence
  `Perm (Fin n) ≃ WeightedMotzkinPath n` and the merged-horizontal equivalence
  `Perm (Fin n) ≃ CombinedWeightedMotzkinPath n`, together with statistic-transfer lemmas.
* `guayPaquetPetersenMap`, `surjective_guayPaquetPetersenMap`,
  `sum_height_guayPaquetPetersenMap_eq_depth`: the surjective projection
  $\Phi : \mathfrak{S}_n \to \mathcal{M}_n$ sending $\sigma$ to the underlying uncolored Motzkin
  path with area equal to $\mathrm{depth}(\sigma)$.
* `permWeightSeries`, `sum_perm_weight_eq_motzkinWeightSum`,
  `sum_perm_weight_eq_coeff_jacobiFraction`, `permWeightSeries_eq_jacobiFraction`: coefficient
  and formal power series identities for the four-statistic $J$-fraction.
* `permDepthSeries`, `sum_perm_pow_depth_eq_coeff_jacobiFraction`,
  `permDepthSeries_eq_jacobiFraction`: coefficient and formal power series identities for
  permutation depth.
* `bianeBijection_s3_witness`: non-degenerate witness on the 3-cycle `(0 1 2)` in `Perm (Fin 3)`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex`
  (`arXiv:2406.16401v1`, Section 1):
  - Lines 138–146, Equation (1.4): `guayPaquetPetersenMap`, `surjective_guayPaquetPetersenMap`,
    `sum_height_guayPaquetPetersenMap_eq_depth`, `sum_perm_pow_depth_eq_coeff_jacobiFraction`,
    `permDepthSeries_eq_jacobiFraction`.
  - Theorem 1.1, Equation (1.6), lines 175–182:
    `bianeBijection`, `sum_perm_weight_eq_motzkinWeightSum`,
    `sum_perm_weight_eq_coeff_jacobiFraction`, `permWeightSeries_eq_jacobiFraction`.
  - Remarks, lines 186–188: `bianeCombinedBijection`, `weight_bianeCombinedBijection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16401

open scoped PowerSeries
open Combinatorics
open Equiv (Perm)

/-! ### Left inverse and Biane's bijection -/

section BianeBijection

private lemma listInsertAt_pairwise_of_filter {n : ℕ} (σ : Perm (Fin n))
    (l : List (Fin n)) (i : Fin n) (hpw : l.Pairwise (fun j₁ j₂ ↦ σ j₁ < σ j₂))
    (hi_not : i ∉ l) :
    let r := (l.filter fun j ↦ decide (σ i < σ j)).length
    (listInsertAt l (l.length - r) i).Pairwise (fun j₁ j₂ ↦ σ j₁ < σ j₂) := by
  intro r
  have hr : r ≤ l.length := List.length_filter_le _ _
  have hsplit : l = l.take (l.length - r) ++ l.drop (l.length - r) :=
    (List.take_append_drop _ l).symm
  have hpw_parts := List.pairwise_append.mp (hsplit ▸ hpw)
  have h_drop_gt : ∀ j ∈ l.drop (l.length - r), σ i < σ j := by
    intro j hj
    by_contra hle
    have hne : σ j ≠ σ i := fun heq ↦ hi_not ((σ.injective heq) ▸ List.mem_of_mem_drop hj)
    have hlt_j : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) hne
    have h_take_lt : ∀ j' ∈ l.take (l.length - r), σ j' < σ i :=
      fun j' hj' ↦ lt_trans (hpw_parts.2.2 j' hj' j hj) hlt_j
    have hflt : l.filter (fun x ↦ decide (σ i < σ x)) =
        (l.drop (l.length - r)).filter (fun x ↦ decide (σ i < σ x)) := by
      conv_lhs => rw [hsplit]
      rw [List.filter_append,
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_lt_of_gt (h_take_lt x hx)],
        List.nil_append]
    have hlen_lt :
        ((l.drop (l.length - r)).filter (fun x ↦ decide (σ i < σ x))).length <
          (l.drop (l.length - r)).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨j, hj, by simp [not_lt_of_gt hlt_j]⟩
    rw [← hflt, List.length_drop] at hlen_lt
    change r < l.length - (l.length - r) at hlen_lt
    omega
  have h_take_lt : ∀ j ∈ l.take (l.length - r), σ j < σ i := by
    intro j hj
    by_contra hge
    have hne : σ j ≠ σ i := fun heq ↦ hi_not ((σ.injective heq) ▸ List.mem_of_mem_take hj)
    have hgt_j : σ i < σ j := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    have hflt : l.filter (fun x ↦ decide (σ i < σ x)) =
        (l.take (l.length - r)).filter (fun x ↦ decide (σ i < σ x)) ++
          l.drop (l.length - r) := by
      conv_lhs => rw [hsplit]
      rw [List.filter_append,
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (h_drop_gt x hx)]
    have h1 : 1 ≤ ((l.take (l.length - r)).filter (fun x ↦ decide (σ i < σ x))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hj, decide_eq_true hgt_j⟩)
    have hlen : r = ((l.take (l.length - r)).filter (fun x ↦ decide (σ i < σ x))).length +
        (l.drop (l.length - r)).length := by
      change (l.filter (fun x ↦ decide (σ i < σ x))).length = _
      rw [hflt, List.length_append]
    rw [List.length_drop] at hlen
    omega
  rw [listInsertAt_def, List.pairwise_append, List.pairwise_cons]
  exact ⟨hpw_parts.1, ⟨h_drop_gt, hpw_parts.2.1⟩, fun j₁ hj₁ j₂ hj₂ ↦ by
    simp only [List.mem_cons] at hj₂
    rcases hj₂ with rfl | hj₂'
    · exact h_take_lt j₁ hj₁
    · exact hpw_parts.2.2 j₁ hj₁ j₂ hj₂'⟩

private lemma bianeRun_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (bianeRun (toWeightedMotzkinPath σ) k hk).openPos.Pairwise
        (fun j₁ j₂ ↦ σ j₁ < σ j₂) ∧
      (∀ j : Fin n, j ∈ (bianeRun (toWeightedMotzkinPath σ) k hk).openPos ↔
        j.val < k ∧ k ≤ (σ j).val) ∧
      (∀ v : Fin n, v ∈ (bianeRun (toWeightedMotzkinPath σ) k hk).openVal ↔
        v.val < k ∧ k ≤ (σ⁻¹ v).val) ∧
      (∀ j : Fin n, (bianeRun (toWeightedMotzkinPath σ) k hk).assigned j =
        if j.val < k ∧ (σ j).val < k then some (σ j) else none) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j ↦ by simp, fun v ↦ by simp, fun j ↦ by simp⟩
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hlt : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hlt⟩
    let μ := toWeightedMotzkinPath σ
    obtain ⟨ih_pw, ih_pos, ih_val, ih_ass⟩ :
        (bianeRun μ k hk').openPos.Pairwise (fun j₁ j₂ ↦ σ j₁ < σ j₂) ∧
          (∀ j : Fin n, j ∈ (bianeRun μ k hk').openPos ↔ j.val < k ∧ k ≤ (σ j).val) ∧
          (∀ v : Fin n, v ∈ (bianeRun μ k hk').openVal ↔ v.val < k ∧ k ≤ (σ⁻¹ v).val) ∧
          (∀ j : Fin n, (bianeRun μ k hk').assigned j =
            if j.val < k ∧ (σ j).val < k then some (σ j) else none) := ih hk'
    have hinv := bianeRun_inv μ k hk'
    have hhead_when_inv_lt : σ⁻¹ i < i →
        (bianeRun μ k hk').openPos.headD i = σ⁻¹ i := by
      intro hinv_lt
      have hmem : σ⁻¹ i ∈ (bianeRun μ k hk').openPos :=
        (ih_pos (σ⁻¹ i)).mpr ⟨hinv_lt, by simpa using le_rfl⟩
      have hmin : ∀ j ∈ (bianeRun μ k hk').openPos, i ≤ σ j := by
        intro j hj
        exact ((ih_pos j).mp hj).2
      cases hlist : (bianeRun μ k hk').openPos with
      | nil => rw [hlist] at hmem; simp at hmem
      | cons a t =>
        rw [List.headD_cons]
        rw [hlist, List.mem_cons] at hmem
        rcases hmem with rfl | hmem_t
        · rfl
        · exfalso
          have hpw' := hlist ▸ ih_pw
          have hlt_a := (List.pairwise_cons.mp hpw').1 (σ⁻¹ i) hmem_t
          have hlt_a' : σ a < i := by simpa using hlt_a
          exact not_lt_of_ge (hmin a (by simp [hlist])) hlt_a'
    have hnth_when_lt : σ i < i →
        nthVal (bianeRun μ k hk').openVal (rightInv σ i) i = σ i := by
      intro hlt_i
      have hmem : σ i ∈ (bianeRun μ k hk').openVal :=
        (ih_val (σ i)).mpr ⟨hlt_i, by simpa using le_rfl⟩
      have hr_lt : rightInv σ i < (bianeRun μ k hk').openVal.card := by
        rw [hinv.val_card, height_toWeightedMotzkinPath]
        change rightInv σ i < bianeHeight σ i.castSucc
        rw [bianeHeight_castSucc]
        exact rightInv_lt_crossingCount hlt_i
      have hcard_eq : ((bianeRun μ k hk').openVal.filter fun v ↦ v < σ i).card = rightInv σ i := by
        rw [rightInv_def]
        refine Finset.card_bij (fun v _ ↦ σ⁻¹ v) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          obtain ⟨hvk, hinv_ge⟩ := (ih_val v).mp hv.1
          have hne : σ⁻¹ v ≠ i := fun heq ↦ by
            have : σ i = v := by rw [← heq]; simp
            exact lt_irrefl _ (this ▸ hv.2)
          refine ⟨Finset.mem_univ _, ?_, by simpa using hv.2⟩
          exact Fin.lt_def.mpr (lt_of_le_of_ne hinv_ge (fun hval ↦ hne (Fin.ext hval.symm)))
        · intro v₁ _ v₂ _ h; exact σ⁻¹.injective h
        · intro m hm
          rw [Finset.mem_filter] at hm
          refine ⟨σ m, Finset.mem_filter.mpr ⟨(ih_val (σ m)).mpr ⟨?_, ?_⟩, hm.2.2⟩, by simp⟩
          · exact lt_trans hm.2.2 hlt_i
          · have hlt_m : k < m.val := Fin.lt_def.mp hm.2.1
            simp [Nat.le_of_lt hlt_m]
      set L := (bianeRun μ k hk').openVal.sort (· ≤ ·)
      have hlen : L.length = (bianeRun μ k hk').openVal.card := Finset.length_sort _
      have hr' : rightInv σ i < L.length := hlen ▸ hr_lt
      have hsorted : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      have hmem_L : σ i ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hmem
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem_L
      have h1 : ((bianeRun μ k hk').openVal.filter fun v ↦ v < L[rightInv σ i]).card =
          rightInv σ i := by
        have h1' := card_filter_lt_nthVal (dflt := i) hr_lt
        rwa [nthVal_eq_getElem hr'] at h1'
      have hidx_eq_r : idx = rightInv σ i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_idx | hgt_idx
        · have hlt_v : σ i < L[rightInv σ i] := by
            rw [← hidx_eq]; exact List.Pairwise.rel_get_of_lt hsorted hlt_idx
          have hsub : ((bianeRun μ k hk').openVal.filter fun v ↦ v < σ i) ⊂
              ((bianeRun μ k hk').openVal.filter fun v ↦ v < L[rightInv σ i]) := by
            refine Finset.ssubset_iff_of_subset
              (fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
                lt_trans (Finset.mem_filter.mp hv).2 hlt_v⟩) |>.mpr
              ⟨σ i, Finset.mem_filter.mpr ⟨hmem, hlt_v⟩, by simp⟩
          have hclt := Finset.card_lt_card hsub
          rw [hcard_eq, h1] at hclt; omega
        · have hgt_v : L[rightInv σ i] < σ i := by
            rw [← hidx_eq]; exact List.Pairwise.rel_get_of_lt hsorted hgt_idx
          have hmem_r : L[rightInv σ i] ∈ (bianeRun μ k hk').openVal := by
            change ((bianeRun μ k hk').openVal.sort (· ≤ ·))[rightInv σ i] ∈ _
            rw [← nthVal_eq_getElem (dflt := i) hr']; exact nthVal_mem hr_lt
          have hsub : ((bianeRun μ k hk').openVal.filter fun v ↦ v < L[rightInv σ i]) ⊂
              ((bianeRun μ k hk').openVal.filter fun v ↦ v < σ i) := by
            refine Finset.ssubset_iff_of_subset
              (fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
                lt_trans (Finset.mem_filter.mp hv).2 hgt_v⟩) |>.mpr
              ⟨L[rightInv σ i], Finset.mem_filter.mpr ⟨hmem_r, hgt_v⟩, by simp⟩
          have hclt := Finset.card_lt_card hsub
          rw [h1, hcard_eq] at hclt; omega
      rw [nthVal_eq_getElem hr']
      subst hidx_eq_r
      exact hidx_eq
    have hrun : bianeRun μ (k + 1) hk =
        bianeStepRun i (μ.step i) (μ.label i).val (bianeRun μ k hk') :=
      bianeRun_succ μ k hk
    have hlbl_val : (μ.label i).val =
        match bianeStep σ i with
        | .up => leftInv σ i | .down => rightInv σ i
        | .horiz1 => leftInv σ i | .horiz2 => rightInv σ i | .horiz3 => 0 :=
      val_label_toWeightedMotzkinPath σ i
    rw [hlbl_val] at hrun
    rcases lt_trichotomy i (σ i) with h1 | h1 | h1 <;>
      rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
    · have hsb : bianeStep σ i = .up := (bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩
      have hs : μ.step i = .up := (step_toWeightedMotzkinPath σ i).trans hsb
      rw [hs, hsb, bianeStepRun_up] at hrun; dsimp only at hrun
      have hflt_eq : ((bianeRun μ k hk').openPos.filter fun j ↦ decide (σ i < σ j)).length =
          leftInv σ i := by
        rw [leftInv_def, ← List.toFinset_card_of_nodup (hinv.pos_nodup.filter _)]
        congr 1; ext j
        rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, ih_pos]
        simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
        refine ⟨fun ⟨⟨h1', _⟩, h2'⟩ ↦ ⟨Fin.lt_def.mpr h1', h2'⟩,
          fun ⟨h1', h2'⟩ ↦ ⟨⟨Fin.lt_def.mp h1', (lt_trans h1 h2').le⟩, h2'⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun, ← hflt_eq]
        exact listInsertAt_pairwise_of_filter σ _ i ih_pw
          (fun hm ↦ Nat.lt_irrefl k ((ih_pos i).mp hm).1)
      · intro j
        rw [hrun]
        simp only [mem_listInsertAt, ih_pos]
        constructor
        · rintro (rfl | ⟨hjk, hkσ⟩)
          · exact ⟨Nat.lt_succ_self k, Nat.succ_le_of_lt (Fin.lt_def.mp h1)⟩
          · refine ⟨Nat.lt_succ_of_lt hjk, ?_⟩
            have hne : σ j ≠ i := fun heq ↦ by
              have : j = σ⁻¹ i := σ.injective (by rw [heq]; simp)
              have : k < j.val := Fin.lt_def.mp (this ▸ h2)
              omega
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hjk1, hk1σ⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hji (Fin.ext hval)), Nat.le_of_succ_le hk1σ⟩
      · intro v
        rw [hrun]
        simp only [Finset.mem_insert, ih_val]
        constructor
        · rintro (rfl | ⟨hvk, hkσ⟩)
          · exact ⟨Nat.lt_succ_self k, Nat.succ_le_of_lt (Fin.lt_def.mp h2)⟩
          · refine ⟨Nat.lt_succ_of_lt hvk, ?_⟩
            have hne : σ⁻¹ v ≠ i := fun heq ↦ by
              have : v = σ i := by rw [← heq]; simp
              have : k < v.val := Fin.lt_def.mp (this ▸ h1)
              omega
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hvk1, hk1σ⟩
          by_cases hvi : v = i
          · exact Or.inl hvi
          · exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1)
              (fun hval ↦ hvi (Fin.ext hval)), Nat.le_of_succ_le hk1σ⟩
      · intro j
        rw [hrun]
        simp only [ih_ass]
        by_cases hji : j = i
        · subst hji
          have h1' : ¬ (σ i).val < k + 1 := not_lt.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp h1))
          simp [i, h1']
        · refine if_congr ⟨fun ⟨hjk, hσk⟩ ↦ ⟨Nat.lt_succ_of_lt hjk, Nat.lt_succ_of_lt hσk⟩,
            fun ⟨hjk1, hσk1⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hji (Fin.ext hval)), ?_⟩⟩ rfl rfl
          have hne : σ j ≠ i := fun heq ↦ by
            have : j = σ⁻¹ i := σ.injective (by rw [heq]; simp)
            have : k < j.val := Fin.lt_def.mp (this ▸ h2)
            have hjk : j.val ≤ k := Nat.lt_succ_iff.mp hjk1
            omega
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hσk1) (fun hval ↦ hne (Fin.ext hval))
    · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · have hsb : bianeStep σ i = .horiz1 := (bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2⟩
      have hs : μ.step i = .horiz1 := (step_toWeightedMotzkinPath σ i).trans hsb
      rw [hs, hsb, bianeStepRun_horiz1] at hrun; dsimp only at hrun
      have hhead : (bianeRun μ k hk').openPos.headD i = σ⁻¹ i := hhead_when_inv_lt h2
      have htail_iff : ∀ j : Fin n,
          j ∈ (bianeRun μ k hk').openPos.tail ↔ j.val < k ∧ k + 1 ≤ (σ j).val := by
        intro j
        cases hlist : (bianeRun μ k hk').openPos with
        | nil =>
          have := (ih_pos (σ⁻¹ i)).mpr ⟨h2, by simpa using le_rfl⟩; rw [hlist] at this; simp at this
        | cons a t =>
          rw [hlist, List.headD_cons] at hhead; subst hhead
          have hnd := hlist ▸ hinv.pos_nodup; rw [List.nodup_cons] at hnd
          rw [List.tail_cons]
          constructor
          · intro hj
            have hj_ih := (ih_pos j).mp (by simp [hlist, hj])
            refine ⟨hj_ih.1, ?_⟩
            have hne : σ j ≠ i := fun heq ↦ by
              have hjeq : j = σ⁻¹ i := σ.injective (by simp [heq])
              exact hnd.1 (hjeq ▸ hj)
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hj_ih.2 (fun hval ↦ hne (Fin.ext hval.symm)))
          · rintro ⟨hjk, hk1σ⟩
            have hj_mem := (ih_pos j).mpr ⟨hjk, Nat.le_of_succ_le hk1σ⟩
            rw [hlist, List.mem_cons] at hj_mem
            rcases hj_mem with rfl | hj
            · have : (σ (σ⁻¹ i)).val = k := by simp [i]
              omega
            · exact hj
      have hflt_eq : ((bianeRun μ k hk').openPos.tail.filter fun j ↦ decide (σ i < σ j)).length =
          leftInv σ i := by
        rw [leftInv_def, ← List.toFinset_card_of_nodup (hinv.pos_nodup.tail.filter _)]
        congr 1; ext j
        rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, htail_iff]
        simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
        refine ⟨fun ⟨⟨h1', _⟩, h2'⟩ ↦ ⟨Fin.lt_def.mpr h1', h2'⟩,
          fun ⟨h1', h2'⟩ ↦ ⟨⟨Fin.lt_def.mp h1', Nat.succ_le_of_lt (lt_trans h1 h2')⟩, h2'⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun, ← hflt_eq]
        exact listInsertAt_pairwise_of_filter σ _ i ih_pw.tail
          (fun hm ↦ Nat.lt_irrefl k ((htail_iff i).mp hm).1)
      · intro j
        rw [hrun]
        simp only [mem_listInsertAt, htail_iff]
        constructor
        · rintro (rfl | ⟨hjk, hk1σ⟩)
          · exact ⟨Nat.lt_succ_self k, Nat.succ_le_of_lt (Fin.lt_def.mp h1)⟩
          · exact ⟨Nat.lt_succ_of_lt hjk, hk1σ⟩
        · rintro ⟨hjk1, hk1σ⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hji (Fin.ext hval)), hk1σ⟩
      · intro v
        rw [hrun]
        simp only [ih_val]
        constructor
        · rintro ⟨hvk, hkσ⟩
          refine ⟨Nat.lt_succ_of_lt hvk, ?_⟩
          have hne : σ⁻¹ v ≠ i := fun heq ↦ by
            have : v = σ i := by rw [← heq]; simp
            have : k < v.val := Fin.lt_def.mp (this ▸ h1)
            omega
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hvk1, hk1σ⟩
          have hne : v ≠ i := fun heq ↦ by
            subst heq; have : (σ⁻¹ i).val < k := Fin.lt_def.mp h2; omega
          exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) (fun hval ↦ hne (Fin.ext hval)),
            Nat.le_of_succ_le hk1σ⟩
      · intro j
        rw [hrun]
        simp only [Function.update_apply, hhead, ih_ass]
        by_cases hj_inv : j = σ⁻¹ i
        · subst hj_inv
          have h2' : (σ.symm i).val ≤ k := Nat.le_of_lt (Fin.lt_def.mp h2)
          have hik1 : i.val < k + 1 := Nat.lt_succ_self k
          simp [h2', hik1]
        · rw [ite_eq_right hj_inv]
          by_cases hji : j = i
          · subst hji
            have h1' : ¬ (σ i).val < k + 1 := not_lt.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp h1))
            simp [i, h1']
          · refine if_congr ⟨fun ⟨hjk, hσk⟩ ↦ ⟨Nat.lt_succ_of_lt hjk, Nat.lt_succ_of_lt hσk⟩,
              fun ⟨hjk1, hσk1⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
                (fun hval ↦ hji (Fin.ext hval)), ?_⟩⟩ rfl rfl
            have hne : σ j ≠ i := fun heq ↦ hj_inv (σ.injective (by rw [heq]; simp))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hσk1) (fun hval ↦ hne (Fin.ext hval))
    · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
    · have hsb : bianeStep σ i = .horiz3 := (bianeStep_eq_horiz3_iff σ i).mpr h1.symm
      have hs : μ.step i = .horiz3 := (step_toWeightedMotzkinPath σ i).trans hsb
      rw [hs, hsb, bianeStepRun_horiz3] at hrun
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact ih_pw
      · intro j
        rw [hrun]
        simp only [ih_pos]
        constructor
        · rintro ⟨hjk, hkσ⟩
          refine ⟨Nat.lt_succ_of_lt hjk, ?_⟩
          have hne : σ j ≠ i := fun heq ↦ by
            have : j = i := σ.injective (heq.trans h1); subst this; exact Nat.lt_irrefl k hjk
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hjk1, hk1σ⟩
          have hne : j ≠ i := fun heq ↦ by
            subst heq; have : (σ i).val = k := congrArg Fin.val h1.symm; omega
          exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1) (fun hval ↦ hne (Fin.ext hval)),
            Nat.le_of_succ_le hk1σ⟩
      · intro v
        rw [hrun]
        simp only [ih_val]
        constructor
        · rintro ⟨hvk, hkσ⟩
          refine ⟨Nat.lt_succ_of_lt hvk, ?_⟩
          have hne : σ⁻¹ v ≠ i := fun heq ↦ by
            have : v = i := by
              calc v = σ (σ⁻¹ v) := by simp
                _ = σ i := by rw [heq]
                _ = i := h1.symm
            subst this; exact Nat.lt_irrefl k hvk
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hvk1, hk1σ⟩
          have hne : v ≠ i := fun heq ↦ by
            subst heq; have : (σ⁻¹ i).val = k := congrArg Fin.val h2.symm; omega
          exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) (fun hval ↦ hne (Fin.ext hval)),
            Nat.le_of_succ_le hk1σ⟩
      · intro j
        rw [hrun]
        simp only [Function.update_apply, ih_ass]
        by_cases hji : j = i
        · subst hji
          have hik1 : i.val < k + 1 := Nat.lt_succ_self k
          simp [← h1, hik1]
        · rw [ite_eq_right hji]
          refine if_congr ⟨fun ⟨hjk, hσk⟩ ↦ ⟨Nat.lt_succ_of_lt hjk, Nat.lt_succ_of_lt hσk⟩,
            fun ⟨hjk1, hσk1⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hji (Fin.ext hval)), ?_⟩⟩ rfl rfl
          have hne : σ j ≠ i := fun heq ↦ hji (σ.injective (heq.trans h1))
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hσk1) (fun hval ↦ hne (Fin.ext hval))
    · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
    · have hsb : bianeStep σ i = .horiz2 := (bianeStep_eq_horiz2_iff σ i).mpr ⟨h1, h2⟩
      have hs : μ.step i = .horiz2 := (step_toWeightedMotzkinPath σ i).trans hsb
      rw [hs, hsb, bianeStepRun_horiz2] at hrun; dsimp only at hrun
      have hnth : nthVal (bianeRun μ k hk').openVal (rightInv σ i) i = σ i := hnth_when_lt h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact ih_pw
      · intro j
        rw [hrun]
        simp only [ih_pos]
        constructor
        · rintro ⟨hjk, hkσ⟩
          refine ⟨Nat.lt_succ_of_lt hjk, ?_⟩
          have hne : σ j ≠ i := fun heq ↦ by
            have : j = σ⁻¹ i := σ.injective (by rw [heq]; simp)
            have : k < j.val := Fin.lt_def.mp (this ▸ h2)
            omega
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hjk1, hk1σ⟩
          have hne : j ≠ i := fun heq ↦ by
            subst heq; have : (σ i).val < k := Fin.lt_def.mp h1; omega
          exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1) (fun hval ↦ hne (Fin.ext hval)),
            Nat.le_of_succ_le hk1σ⟩
      · intro v
        rw [hrun, hnth]
        simp only [Finset.mem_insert, Finset.mem_erase, ih_val]
        constructor
        · rintro (rfl | ⟨hne_v, hvk, hkσ⟩)
          · exact ⟨Nat.lt_succ_self k, Nat.succ_le_of_lt (Fin.lt_def.mp h2)⟩
          · refine ⟨Nat.lt_succ_of_lt hvk, ?_⟩
            have hne : σ⁻¹ v ≠ i := fun heq ↦ hne_v (by rw [← heq]; simp)
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hvk1, hk1σ⟩
          by_cases hvi : v = i
          · exact Or.inl hvi
          · refine Or.inr ⟨fun heq ↦ by
                subst heq; have : (σ⁻¹ (σ i)).val = k := by simp [i]
                omega,
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) (fun hval ↦ hvi (Fin.ext hval)),
              Nat.le_of_succ_le hk1σ⟩
      · intro j
        rw [hrun, hnth]
        simp only [Function.update_apply, ih_ass]
        by_cases hji : j = i
        · subst hji
          have h1' : (σ i).val < k + 1 := Nat.lt_succ_of_lt (Fin.lt_def.mp h1)
          have hik1 : i.val < k + 1 := Nat.lt_succ_self k
          simp [hik1, h1']
        · rw [ite_eq_right hji]
          refine if_congr ⟨fun ⟨hjk, hσk⟩ ↦ ⟨Nat.lt_succ_of_lt hjk, Nat.lt_succ_of_lt hσk⟩,
            fun ⟨hjk1, hσk1⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hji (Fin.ext hval)), ?_⟩⟩ rfl rfl
          have hne : σ j ≠ i := fun heq ↦ by
            have : j = σ⁻¹ i := σ.injective (by rw [heq]; simp)
            have : k < j.val := Fin.lt_def.mp (this ▸ h2)
            have hjk : j.val ≤ k := Nat.lt_succ_iff.mp hjk1
            omega
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hσk1) (fun hval ↦ hne (Fin.ext hval))
    · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · have hsb : bianeStep σ i = .down := (bianeStep_eq_down_iff σ i).mpr ⟨h1, h2⟩
      have hs : μ.step i = .down := (step_toWeightedMotzkinPath σ i).trans hsb
      rw [hs, hsb, bianeStepRun_down] at hrun; dsimp only at hrun
      have hhead : (bianeRun μ k hk').openPos.headD i = σ⁻¹ i := hhead_when_inv_lt h2
      have hnth : nthVal (bianeRun μ k hk').openVal (rightInv σ i) i = σ i := hnth_when_lt h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact ih_pw.tail
      · intro j
        rw [hrun]
        cases hlist : (bianeRun μ k hk').openPos with
        | nil =>
          have := (ih_pos (σ⁻¹ i)).mpr ⟨h2, by simpa using le_rfl⟩; rw [hlist] at this; simp at this
        | cons a t =>
          rw [hlist, List.headD_cons] at hhead; subst hhead
          have hnd := hlist ▸ hinv.pos_nodup; rw [List.nodup_cons] at hnd
          rw [List.tail_cons]
          constructor
          · intro hj
            have hj_ih := (ih_pos j).mp (by simp [hlist, hj])
            refine ⟨Nat.lt_succ_of_lt hj_ih.1, ?_⟩
            have hne : σ j ≠ i := fun heq ↦ by
              have hjeq : j = σ⁻¹ i := σ.injective (by simp [heq])
              exact hnd.1 (hjeq ▸ hj)
            exact Nat.succ_le_of_lt
              (lt_of_le_of_ne hj_ih.2 (fun hval ↦ hne (Fin.ext hval.symm)))
          · rintro ⟨hjk1, hk1σ⟩
            have hne_j : j ≠ i := fun heq ↦ by
              subst heq; have : (σ i).val < k := Fin.lt_def.mp h1; omega
            have hj_mem := (ih_pos j).mpr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
              (fun hval ↦ hne_j (Fin.ext hval)), Nat.le_of_succ_le hk1σ⟩
            rw [hlist, List.mem_cons] at hj_mem
            rcases hj_mem with rfl | hj
            · have : (σ (σ⁻¹ i)).val = k := by simp [i]
              omega
            · exact hj
      · intro v
        rw [hrun, hnth]
        simp only [Finset.mem_erase, ih_val]
        constructor
        · rintro ⟨hne_v, hvk, hkσ⟩
          refine ⟨Nat.lt_succ_of_lt hvk, ?_⟩
          have hne : σ⁻¹ v ≠ i := fun heq ↦ hne_v (by rw [← heq]; simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hkσ (fun hval ↦ hne (Fin.ext hval.symm)))
        · rintro ⟨hvk1, hk1σ⟩
          have hne_v : v ≠ i := fun heq ↦ by
            subst heq; have : (σ⁻¹ i).val < k := Fin.lt_def.mp h2; omega
          exact ⟨fun heq ↦ by
              subst heq; have : (σ⁻¹ (σ i)).val = k := by simp [i]
              omega,
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hvk1) (fun hval ↦ hne_v (Fin.ext hval)),
            Nat.le_of_succ_le hk1σ⟩
      · intro j
        rw [hrun, hhead, hnth]
        simp only [Function.update_apply, ih_ass]
        by_cases hji : j = i
        · subst hji
          have h1' : (σ i).val < k + 1 := Nat.lt_succ_of_lt (Fin.lt_def.mp h1)
          have hik1 : i.val < k + 1 := Nat.lt_succ_self k
          simp [hik1, h1']
        · rw [ite_eq_right hji]
          by_cases hj_inv : j = σ⁻¹ i
          · subst hj_inv
            have h2' : (σ.symm i).val ≤ k := Nat.le_of_lt (Fin.lt_def.mp h2)
            have hik1 : i.val < k + 1 := Nat.lt_succ_self k
            simp [h2', hik1]
          · rw [ite_eq_right hj_inv]
            refine if_congr ⟨fun ⟨hjk, hσk⟩ ↦ ⟨Nat.lt_succ_of_lt hjk, Nat.lt_succ_of_lt hσk⟩,
              fun ⟨hjk1, hσk1⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk1)
                (fun hval ↦ hji (Fin.ext hval)), ?_⟩⟩ rfl rfl
            have hne : σ j ≠ i := fun heq ↦ hj_inv (σ.injective (by rw [heq]; simp))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hσk1) (fun hval ↦ hne (Fin.ext hval))

/-- Left inverse of Biane's bijection: `ofWeightedMotzkinPath (toWeightedMotzkinPath σ) = σ`. -/
theorem ofWeightedMotzkinPath_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) :
    ofWeightedMotzkinPath (toWeightedMotzkinPath σ) = σ := by
  ext j
  have hass := (bianeRun_toWeightedMotzkinPath σ n le_rfl).2.2.2 j
  rw [assigned_bianeRun_last_eq_some, ite_eq_left ⟨j.isLt, (σ j).isLt⟩, Option.some.injEq] at hass
  rw [hass]

/-- **Biane's bijection** $\Psi : \mathfrak{S}_n \simeq \mathcal{W}_n$ between permutations of
`Fin n` and 3-colored weighted Motzkin paths of length `n`. -/
noncomputable def bianeBijection (n : ℕ) : Perm (Fin n) ≃ WeightedMotzkinPath n where
  toFun := toWeightedMotzkinPath
  invFun := ofWeightedMotzkinPath
  left_inv := ofWeightedMotzkinPath_toWeightedMotzkinPath
  right_inv := toWeightedMotzkinPath_ofWeightedMotzkinPath

@[simp, grind =] theorem bianeBijection_apply {n : ℕ} (σ : Perm (Fin n)) :
    bianeBijection n σ = toWeightedMotzkinPath σ := by rfl

@[simp, grind =] theorem bianeBijection_symm_apply {n : ℕ} (μ : WeightedMotzkinPath n) :
    (bianeBijection n).symm μ = ofWeightedMotzkinPath μ := by rfl

/-- Merged-horizontal variant of Biane's bijection combining $H_2^{(h)}$ and $H_3^{(h)}$ into
`horiz23` when `p = 1`. -/
noncomputable def bianeCombinedBijection (n : ℕ) :
    Perm (Fin n) ≃ CombinedWeightedMotzkinPath n :=
  (bianeBijection n).trans (weightedMotzkinPathEquivCombined n)

theorem bianeCombinedBijection_apply {n : ℕ} (σ : Perm (Fin n)) :
    bianeCombinedBijection n σ = weightedMotzkinPathEquivCombined n (toWeightedMotzkinPath σ) := by
  rfl

theorem bianeCombinedBijection_symm_apply {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    (bianeCombinedBijection n).symm ν =
      ofWeightedMotzkinPath ((weightedMotzkinPathEquivCombined n).symm ν) := by
  rfl

/-- The `q`-exponent of `bianeCombinedBijection n σ` equals `inversionCount σ`. -/
@[simp, grind =] theorem qWeight_bianeCombinedBijection {n : ℕ} (σ : Perm (Fin n)) :
    (bianeCombinedBijection n σ).qWeight = inversionCount σ := by
  simp [bianeCombinedBijection_apply]

/-- The `s`-exponent of `bianeCombinedBijection n σ` equals `σ.excedanceCount`. -/
@[simp, grind =] theorem sWeight_bianeCombinedBijection {n : ℕ} (σ : Perm (Fin n)) :
    (bianeCombinedBijection n σ).sWeight = σ.excedanceCount := by
  simp [bianeCombinedBijection_apply]

/-- The `t`-exponent of `bianeCombinedBijection n σ` equals `depth σ`. -/
@[simp, grind =] theorem tWeight_bianeCombinedBijection {n : ℕ} (σ : Perm (Fin n)) :
    (bianeCombinedBijection n σ).tWeight = depth σ := by
  simp [bianeCombinedBijection_apply]

/-- Inverse statistic transfer for `inversionCount` along `(bianeCombinedBijection n).symm`. -/
@[simp, grind =] theorem inversionCount_bianeCombinedBijection_symm {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    inversionCount ((bianeCombinedBijection n).symm ν) = ν.qWeight := by
  have h := qWeight_bianeCombinedBijection ((bianeCombinedBijection n).symm ν)
  rw [(bianeCombinedBijection n).apply_symm_apply] at h
  exact h.symm

/-- Inverse statistic transfer for `excedanceCount` along `(bianeCombinedBijection n).symm`. -/
@[simp, grind =] theorem excedanceCount_bianeCombinedBijection_symm {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    ((bianeCombinedBijection n).symm ν).excedanceCount = ν.sWeight := by
  have h := sWeight_bianeCombinedBijection ((bianeCombinedBijection n).symm ν)
  rw [(bianeCombinedBijection n).apply_symm_apply] at h
  exact h.symm

/-- Inverse statistic transfer for `depth` along `(bianeCombinedBijection n).symm`. -/
@[simp, grind =] theorem depth_bianeCombinedBijection_symm {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    depth ((bianeCombinedBijection n).symm ν) = ν.tWeight := by
  have h := tWeight_bianeCombinedBijection ((bianeCombinedBijection n).symm ν)
  rw [(bianeCombinedBijection n).apply_symm_apply] at h
  exact h.symm

/-- Trivariate weight preservation for the merged-horizontal bijection `bianeCombinedBijection`
at `p = 1`. -/
theorem weight_bianeCombinedBijection {R : Type*} [CommSemiring R] (q s t : R)
    {n : ℕ} (σ : Perm (Fin n)) :
    (bianeCombinedBijection n σ).weight q s t =
      q ^ inversionCount σ * s ^ σ.excedanceCount * t ^ depth σ := by
  rw [bianeCombinedBijection_apply,
    CombinedWeightedMotzkinPath.weight_weightedMotzkinPathEquivCombined,
    weight_toWeightedMotzkinPath, one_pow, mul_one]

/-- The **Guay-Paquet–Petersen map** $\Phi : \mathfrak{S}_n \to \mathcal{M}_n$, sending a
permutation $\sigma \in \mathfrak{S}_n$ to the underlying uncolored Motzkin path of
`toWeightedMotzkinPath σ`. -/
def guayPaquetPetersenMap {n : ℕ} (σ : Perm (Fin n)) : MotzkinPath n 0 0 :=
  (toWeightedMotzkinPath σ).toMotzkinPath

theorem guayPaquetPetersenMap_def {n : ℕ} (σ : Perm (Fin n)) :
    guayPaquetPetersenMap σ = (toWeightedMotzkinPath σ).toMotzkinPath := by rfl

/-- The Guay-Paquet–Petersen map $\Phi : \mathfrak{S}_n \to \mathcal{M}_n$ is surjective for
every $n \in \mathbb{N}$. -/
theorem surjective_guayPaquetPetersenMap (n : ℕ) :
    Function.Surjective (guayPaquetPetersenMap (n := n)) := by
  intro ω
  let f : (i : Fin n) → WeightedMotzkinPath.ColoredChoice (ω.step i) (ω.height i.castSucc) :=
    fun i ↦ match hst : ω.step i with
      | .up => ⟨⟨.up, ⟨0, Nat.succ_pos _⟩⟩, rfl⟩
      | .level => ⟨⟨.horiz3, ⟨0, Nat.one_pos⟩⟩, rfl⟩
      | .down =>
        have hy_pos : 0 < ω.height i.castSucc := by
          have hstep := ω.nextHeight?_height_castSucc i
          rw [hst] at hstep
          cases hy : ω.height i.castSucc with
          | zero => rw [hy] at hstep; simp at hstep
          | succ y' => exact Nat.succ_pos y'
        ⟨⟨.down, ⟨0, hy_pos⟩⟩, rfl⟩
  let μ : WeightedMotzkinPath n := (WeightedMotzkinPath.equivSigmaMotzkinPath n).symm ⟨ω, f⟩
  refine ⟨(bianeBijection n).symm μ, ?_⟩
  rw [guayPaquetPetersenMap_def, ← bianeBijection_apply, (bianeBijection n).apply_symm_apply]
  exact congrArg Sigma.fst ((WeightedMotzkinPath.equivSigmaMotzkinPath n).apply_symm_apply ⟨ω, f⟩)

/-- Under the Guay-Paquet–Petersen map $\Phi : \mathfrak{S}_n \to \mathcal{M}_n$, the area
(sum of starting step heights) of $\Phi(\sigma)$ equals $\mathrm{depth}(\sigma)$. -/
theorem sum_height_guayPaquetPetersenMap_eq_depth {n : ℕ} (σ : Perm (Fin n)) :
    (∑ i : Fin n, (guayPaquetPetersenMap σ).height i.castSucc) = depth σ := by
  rw [guayPaquetPetersenMap_def, ← tWeight_toWeightedMotzkinPath σ,
    WeightedMotzkinPath.tWeight_eq_area, WeightedMotzkinPath.area_def]
  exact Finset.sum_congr rfl fun i _ ↦ (toWeightedMotzkinPath σ).height_toMotzkinPath i.castSucc

end BianeBijection

/-! ### Four-statistic $J$-fraction and Guay-Paquet–Petersen specialization -/

section GeneratingFunction

/-- Ordinary generating series in `R⟦X⟧` of permutations weighted by `(inv, fix, exc, depth)`. -/
noncomputable def permWeightSeries {R : Type*} [CommSemiring R] (q p s t : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ σ : Perm (Fin n),
      q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ

theorem permWeightSeries_def {R : Type*} [CommSemiring R] (q p s t : R) :
    permWeightSeries q p s t =
      PowerSeries.mk fun n ↦
        ∑ σ : Perm (Fin n),
          q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ := by
  rfl

@[simp, grind =] theorem coeff_permWeightSeries {R : Type*} [CommSemiring R]
    (q p s t : R) (n : ℕ) :
    PowerSeries.coeff n (permWeightSeries q p s t) =
      ∑ σ : Perm (Fin n),
        q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ := by
  rw [permWeightSeries_def, PowerSeries.coeff_mk]

/-- Generating-sum transfer along Biane's bijection: over any commutative semiring `R`,
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)} p^{\mathrm{fix}(\sigma)}
s^{\mathrm{exc}(\sigma)} t^{\mathrm{depth}(\sigma)}$ equals the weighted Motzkin path sum
with $\gamma_h = ((1 + s)[h]_q + p q^h)(q t)^h$ and $\lambda_h = s [h]_q^2 (q t)^{2h - 1}$. -/
theorem sum_perm_weight_eq_motzkinWeightSum {R : Type*} [CommSemiring R]
    (q p s t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n),
        q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ) =
      motzkinWeightSum
        (fun h ↦ ((1 + s) * QAnalogue.qInt q h + p * q ^ h) * (q * t) ^ h)
        (fun h ↦ s * QAnalogue.qInt q h ^ 2 * (q * t) ^ (2 * h - 1)) n 0 0 := by
  simp_rw [← weight_toWeightedMotzkinPath q p s t]
  rw [Fintype.sum_equiv (bianeBijection n)
    (fun σ ↦ (toWeightedMotzkinPath σ).weight q p s t) (fun μ ↦ μ.weight q p s t) (fun _ ↦ rfl)]
  exact sum_weightedMotzkinPath_weight_eq_motzkinWeightSum q p s t n

/-- Over any commutative ring `R`, the four-statistic generating polynomial over $\mathfrak{S}_n$
equals the $n$-th coefficient of the formal Jacobi continued fraction $J_{\gamma, \lambda}(X)$
with $\gamma_h = ((1 + s)[h]_q + p q^h)(q t)^h$ and $\lambda_h = s [h]_q^2 (q t)^{2h - 1}$. -/
theorem sum_perm_weight_eq_coeff_jacobiFraction {R : Type*} [CommRing R]
    (q p s t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n),
        q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ) =
      PowerSeries.coeff n (PowerSeries.jacobiFraction
        (fun h ↦ ((1 + s) * QAnalogue.qInt q h + p * q ^ h) * (q * t) ^ h)
        (fun h ↦ s * QAnalogue.qInt q h ^ 2 * (q * t) ^ (2 * h - 1))) := by
  rw [sum_perm_weight_eq_motzkinWeightSum, coeff_jacobiFraction_eq_motzkinWeightSum]

/-- Formal power series $J$-fraction expansion of the four-statistic generating series over
$\mathfrak{S}_n$ in `R⟦X⟧`. -/
theorem permWeightSeries_eq_jacobiFraction {R : Type*} [CommRing R] (q p s t : R) :
    permWeightSeries q p s t =
      PowerSeries.jacobiFraction
        (fun h ↦ ((1 + s) * QAnalogue.qInt q h + p * q ^ h) * (q * t) ^ h)
        (fun h ↦ s * QAnalogue.qInt q h ^ 2 * (q * t) ^ (2 * h - 1)) := by
  ext n
  rw [coeff_permWeightSeries, sum_perm_weight_eq_coeff_jacobiFraction]

/-- Ordinary generating series in `R⟦X⟧` of permutations weighted by depth:
$\sum_{n \ge 0} \left(\sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{depth}(\sigma)}\right) X^n$. -/
noncomputable def permDepthSeries {R : Type*} [CommSemiring R] (t : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ σ : Perm (Fin n), t ^ depth σ

theorem permDepthSeries_def {R : Type*} [CommSemiring R] (t : R) :
    permDepthSeries t = PowerSeries.mk fun n ↦ ∑ σ : Perm (Fin n), t ^ depth σ := by rfl

@[simp, grind =] theorem coeff_permDepthSeries {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    PowerSeries.coeff n (permDepthSeries t) = ∑ σ : Perm (Fin n), t ^ depth σ := by
  rw [permDepthSeries_def, PowerSeries.coeff_mk]

/-- Guay-Paquet–Petersen continued fraction for permutation depth (coefficient form):
specializing to $q = p = s = 1$ gives $\sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{depth}(\sigma)}
= [X^n]\,J_{\gamma, \lambda}(X)$ with $\gamma_h = (2h + 1) t^h$ and $\lambda_h = h^2 t^{2h - 1}$.
-/
theorem sum_perm_pow_depth_eq_coeff_jacobiFraction {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), t ^ depth σ) =
      PowerSeries.coeff n (PowerSeries.jacobiFraction
        (fun h ↦ ((2 * h + 1 : ℕ) : R) * t ^ h)
        (fun h ↦ ((h ^ 2 : ℕ) : R) * t ^ (2 * h - 1))) := by
  have hq1 : ∀ y : ℕ, QAnalogue.qInt (1 : R) y = y := fun y ↦ by simp [QAnalogue.qInt_def]
  have h := sum_perm_weight_eq_coeff_jacobiFraction (1 : R) 1 1 t n
  simp only [one_pow, one_mul, mul_one, hq1] at h
  rw [h]
  congr 1
  refine PowerSeries.jacobiFraction_congr (fun y ↦ ?_) (fun y _ ↦ ?_)
  · push_cast; ring
  · push_cast; ring

/-- Guay-Paquet–Petersen continued fraction for permutation depth in `R⟦X⟧`:
$\sum_{n \ge 0} (\sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{depth}(\sigma)}) X^n =
J_{\gamma, \lambda}(X)$ with $\gamma_h = (2h + 1) t^h$ and $\lambda_h = h^2 t^{2h - 1}$. -/
theorem permDepthSeries_eq_jacobiFraction {R : Type*} [CommRing R] (t : R) :
    permDepthSeries t =
      PowerSeries.jacobiFraction
        (fun h ↦ ((2 * h + 1 : ℕ) : R) * t ^ h)
        (fun h ↦ ((h ^ 2 : ℕ) : R) * t ^ (2 * h - 1)) := by
  ext n
  rw [coeff_permDepthSeries, sum_perm_pow_depth_eq_coeff_jacobiFraction]

end GeneratingFunction

/-! ### Non-degenerate witness on $\mathfrak{S}_3$ -/

section Witnesses

/-- Non-degenerate witness on the 3-cycle $\sigma = (0\;1\;2) \in \mathfrak{S}_3$: verifying
$(\mathrm{inv}, \mathrm{fix}, \mathrm{exc}, \mathrm{depth}) = (2, 0, 2, 2)$, steps
$(U^{(1)}(0), H_1^{(1)}(0), D^{(1)}(0))$, and two-sided bijection round-trip. -/
theorem bianeBijection_s3_witness {R : Type*} [CommSemiring R] (q p s t : R) :
    let σ : Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    let μ := bianeBijection 3 σ
    inversionCount σ = 2 ∧ σ.fixedPointCount = 0 ∧ σ.excedanceCount = 2 ∧ depth σ = 2 ∧
      μ.step 0 = .up ∧ μ.step 1 = .horiz1 ∧ μ.step 2 = .down ∧
      μ.weight q p s t = q ^ 2 * s ^ 2 * t ^ 2 ∧
      (bianeBijection 3).symm μ = σ := by
  intro σ μ
  have hinv : inversionCount σ = 2 := by rw [inversionCount_eq_card_filter]; decide
  have hfix : σ.fixedPointCount = 0 := by decide
  have hexc : σ.excedanceCount = 2 := by decide
  have hdep : depth σ = 2 := by rw [depth_def]; decide
  have hs0 : μ.step 0 = .up := by
    rw [show μ = bianeBijection 3 σ from rfl, bianeBijection_apply, step_toWeightedMotzkinPath]
    decide
  have hs1 : μ.step 1 = .horiz1 := by
    rw [show μ = bianeBijection 3 σ from rfl, bianeBijection_apply, step_toWeightedMotzkinPath]
    decide
  have hs2 : μ.step 2 = .down := by
    rw [show μ = bianeBijection 3 σ from rfl, bianeBijection_apply, step_toWeightedMotzkinPath]
    decide
  refine ⟨hinv, hfix, hexc, hdep, hs0, hs1, hs2, ?_, (bianeBijection 3).symm_apply_apply σ⟩
  dsimp only [μ]
  rw [bianeBijection_apply, weight_toWeightedMotzkinPath, hinv, hfix, hexc, hdep, pow_zero, mul_one]

end Witnesses

end Papers.arxiv_2406_16401
