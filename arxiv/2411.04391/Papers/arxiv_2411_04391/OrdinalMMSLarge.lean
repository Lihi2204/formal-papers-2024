module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.OrdinalMMSBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Large Fit-in Space & Equal-Chores Shift (`arXiv:2411.04391`, Section 3)

This module proves the large fit-in space (`ft(k) > 4/11`) analysis of Section 3 of
Garg–Huang–Segal-Halevi (`arXiv:2411.04391`), establishing Claim `claim:equal-chores`
(`main.tex:360-376`) and the unified shift proof (`large_fit_in_suitable`) showing that reducing
the smallest chore `c_k*` of `A_k` to cost `ft(k)` yields a suitable reduced chore.

## Main results

* `Papers.arxiv_2411_04391.claim_equal_chores`: Claim `claim:equal-chores`
  (`main.tex:360-376`).
* `Papers.arxiv_2411_04391.large_fit_in_suitable`: `ft(k) > 4/11` implies `ft(k)` is a suitable
  reduced chore (`main.tex:341-383`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Large fit-in space (`ft(k) > 4/11`), Claim `claim:equal-chores`, and shift reduction -/

private theorem large_fit_in_two_chores {m : ℕ} {v : Fin m → ℝ}
    {B : Finset (Fin m)} (hB : B.Nonempty) (hall_le : ∀ c : Fin m, v c ≤ 1)
    (hgt : 1 < bundleCost v B) (hft_gt : 4 / 11 < fitInSpace v B hB) :
    ∃ a : Fin m, a ≠ lastChore v B hB ∧ B = {a, lastChore v B hB} ∧
      v a = 1 - fitInSpace v B hB ∧ fitInSpace v B hB < 1 / 2 ∧
      (1 / 2 : ℝ) < v a := by
  classical
  set cstar := lastChore v B hB
  set ft := fitInSpace v B hB
  have hft_lt : ft < v cstar := fitInSpace_lt_lastChore v hB hgt
  have hcost_er : bundleCost v (B.erase cstar) = 1 - ft := by
    have := fitInSpace_eq v B hB; linarith
  have hcard_lt2 : (B.erase cstar).card < 2 := by
    by_contra hge; push Not at hge
    have hle : ((B.erase cstar).card : ℝ) * (4 / 11) ≤ bundleCost v (B.erase cstar) := by
      rw [bundleCost_eq_sum]
      calc ((B.erase cstar).card : ℝ) * (4 / 11)
          = ∑ _u ∈ B.erase cstar, (4 / 11 : ℝ) := by simp
        _ ≤ ∑ u ∈ B.erase cstar, v u := Finset.sum_le_sum fun u hu ↦ by
            linarith [lastChore_le v hB (Finset.mem_erase.mp hu).2]
    have h2r : (2 : ℝ) ≤ ((B.erase cstar).card : ℝ) := by exact_mod_cast hge
    linarith
  have hcard_pos : 0 < (B.erase cstar).card := by
    by_contra h0; push Not at h0
    have hemp : B.erase cstar = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have hEq : B = {cstar} := by
      rw [← Finset.insert_erase (lastChore_mem v hB), hemp]; rfl
    rw [hEq, bundleCost_singleton] at hgt
    linarith [hall_le cstar]
  have hcard1 : (B.erase cstar).card = 1 := by omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
  have ha_er : a ∈ B.erase cstar := ha_eq ▸ Finset.mem_singleton_self a
  have hne : a ≠ cstar := (Finset.mem_erase.mp ha_er).1
  have hBeq : B = {a, cstar} := by
    rw [← Finset.insert_erase (lastChore_mem v hB), ha_eq, Finset.pair_comm]
  have hva : v a = 1 - ft := by
    rw [ha_eq, bundleCost_singleton] at hcost_er; exact hcost_er
  have hle_a : v cstar ≤ v a := lastChore_le v hB (Finset.mem_erase.mp ha_er).2
  exact ⟨a, hne, hBeq, hva, by linarith, by linarith⟩

private theorem sortedBundle_map_insert_ge_all {m : ℕ} (v : Fin m → ℝ)
    {C : Finset (Fin m)} {b : Fin m} (hb : b ∉ C) (hge : ∀ u ∈ C, v u ≤ v b) :
    (sortedBundle v (insert b C)).map v = v b :: (sortedBundle v C).map v := by
  classical
  have hpw_rhs : (v b :: (sortedBundle v C).map v).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, pairwise_cost_sortedBundle v C⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hge u ((mem_sortedBundle v C u).mp hu)
  have hperm : ((sortedBundle v (insert b C)).map v).Perm (v b :: (sortedBundle v C).map v) := by
    rw [List.perm_iff_count]
    intro w
    rw [List.count_cons, count_sortedBundle_map, count_sortedBundle_map, Finset.filter_insert]
    by_cases hvb : v b = w
    · have hnot : b ∉ C.filter fun c ↦ v c = w := fun h ↦ hb (Finset.mem_filter.mp h).1
      simp only [hvb, ↓reduceIte, Finset.card_insert_of_notMem hnot, beq_self_eq_true]
    · simp only [hvb, ↓reduceIte, beq_iff_eq, add_zero]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_cost_sortedBundle v (insert b C)) hpw_rhs

private theorem nthCost_insert_ge_all_zero {m : ℕ} (v : Fin m → ℝ)
    {C : Finset (Fin m)} {b : Fin m} (hb : b ∉ C) (hge : ∀ u ∈ C, v u ≤ v b) :
    nthCost v (insert b C) 0 = v b := by
  have hpos : 0 < (sortedBundle v (insert b C)).length := by
    rw [length_sortedBundle, Finset.card_insert_of_notMem hb]; omega
  rw [nthCost_eq_getElem v _ hpos]
  have hmap := sortedBundle_map_insert_ge_all v hb hge
  have := congrArg (fun l ↦ l[0]?) hmap
  simpa [hpos] using this

private theorem nthCost_insert_ge_all_succ {m : ℕ} (v : Fin m → ℝ)
    {C : Finset (Fin m)} {b : Fin m} (hb : b ∉ C) (hge : ∀ u ∈ C, v u ≤ v b) (p : ℕ) :
    nthCost v (insert b C) (p + 1) = nthCost v C p := by
  have hmap := sortedBundle_map_insert_ge_all v hb hge
  have hlen : (sortedBundle v (insert b C)).length = (sortedBundle v C).length + 1 := by
    rw [length_sortedBundle, length_sortedBundle, Finset.card_insert_of_notMem hb]
  by_cases hp : p < (sortedBundle v C).length
  · have hp' : p + 1 < (sortedBundle v (insert b C)).length := by omega
    rw [nthCost_eq_getElem v _ hp', nthCost_eq_getElem v C hp]
    have := congrArg (fun l ↦ l[p + 1]?) hmap
    simpa [hp, hp'] using this
  · have h1 : (insert b C).card ≤ p + 1 := by
      rw [← length_sortedBundle v, hlen, length_sortedBundle] at *; omega
    have h2 : C.card ≤ p := by rw [← length_sortedBundle v]; omega
    rw [nthCost_eq_zero_of_ge v _ h1, nthCost_eq_zero_of_ge v C h2]

private theorem isLexMax_erase_top_of_gt_half {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {S B : Finset (Fin m)} (hB : IsLexMax v 1 S B) {a : Fin m} (ha : a ∈ S)
    (ha_gt : (1 / 2 : ℝ) < v a) (ha_le1 : v a ≤ 1) (ha_max : ∀ u ∈ S, v u ≤ v a) :
    ∃ b ∈ B, v b = v a ∧
      IsLexMax v (1 - v a) (S.filter fun u ↦ v u ≤ 1 - v a) (B.erase b) := by
  classical
  have hsing : lexLe v {a} B := hB.lexLe (Finset.singleton_subset_iff.mpr ha)
    (by rw [bundleCost_singleton]; exact ha_le1)
  have hnth0_ge : v a ≤ nthCost v B 0 := by
    have h0 : nthCost v {a} 0 = v a := by
      have := nthCost_insert_ge_all_zero v (Finset.notMem_empty a) (by simp)
      simpa using this
    rcases lexLe_iff.mp hsing with heq | hlt
    · rw [← h0, heq.nthCost_eq 0]
    · obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
      cases q with
      | zero => rw [← h0]; exact le_of_lt hq_lt
      | succ q' => rw [← h0, hq_eq 0 (Nat.zero_lt_succ _)]
  have hB_pos : 0 < (sortedBundle v B).length := by
    by_contra h0; push Not at h0
    have hcard : B.card = 0 := by rw [← length_sortedBundle v]; omega
    have := nthCost_eq_zero_of_ge v B (by omega : B.card ≤ 0)
    linarith [hv.pos a]
  set b := (sortedBundle v B)[0]'hB_pos
  have hb_mem : b ∈ B := (mem_sortedBundle v B b).mp (List.getElem_mem hB_pos)
  have hvb_eq : v b = v a := by
    have h1 : nthCost v B 0 = v b := nthCost_eq_getElem v B hB_pos
    have h2 : v b ≤ v a := ha_max b (hB.subset hb_mem)
    linarith
  have hcost_er : bundleCost v (B.erase b) ≤ 1 - v a := by
    have hsplit := bundleCost_insert v (Finset.notMem_erase b B)
    rw [Finset.insert_erase hb_mem] at hsplit
    linarith [hB.cost_le]
  have hsub_er : B.erase b ⊆ S.filter fun u ↦ v u ≤ 1 - v a := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨hB.subset (Finset.mem_erase.mp hu).2, ?_⟩
    have h1 : v u ≤ bundleCost v (B.erase b) := by
      rw [← bundleCost_singleton v u]
      exact bundleCost_mono hv.nonneg (Finset.singleton_subset_iff.mpr hu)
    linarith
  refine ⟨b, hb_mem, hvb_eq, isLexMax_iff.mpr ⟨hsub_er, hcost_er, fun C hC hcC ↦ ?_⟩⟩
  have hb_notC : b ∉ C := fun hmem ↦ by
    have := (Finset.mem_filter.mp (hC hmem)).2
    linarith
  have hins_sub : insert b C ⊆ S := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | huC
    · exact hB.subset hb_mem
    · exact (Finset.mem_filter.mp (hC huC)).1
  have hins_cost : bundleCost v (insert b C) ≤ 1 := by
    rw [bundleCost_insert v hb_notC]; linarith
  have hle_ins : lexLe v (insert b C) B := hB.lexLe hins_sub hins_cost
  have hB_eq : B = insert b (B.erase b) := (Finset.insert_erase hb_mem).symm
  have hge_C : ∀ u ∈ C, v u ≤ v b := fun u hu ↦ by
    have := (Finset.mem_filter.mp (hC hu)).2; linarith
  have hge_er : ∀ u ∈ B.erase b, v u ≤ v b := fun u hu ↦ by
    have := (Finset.mem_filter.mp (hsub_er hu)).2; linarith
  have h0_C : nthCost v (insert b C) 0 = v b := nthCost_insert_ge_all_zero v hb_notC hge_C
  have h0_B : nthCost v B 0 = v b := by
    conv_lhs => rw [hB_eq]
    exact nthCost_insert_ge_all_zero v (Finset.notMem_erase b B) hge_er
  have hs_C : ∀ p, nthCost v (insert b C) (p + 1) = nthCost v C p :=
    nthCost_insert_ge_all_succ v hb_notC hge_C
  have hs_B : ∀ p, nthCost v B (p + 1) = nthCost v (B.erase b) p := fun p ↦ by
    conv_lhs => rw [hB_eq]
    exact nthCost_insert_ge_all_succ v (Finset.notMem_erase b B) hge_er p
  rcases lexLe_iff.mp hle_ins with heq | hlt
  · refine lexLe_of_lexEq (lexEq_iff.mpr fun p ↦ ?_)
    rw [← hs_C p, ← hs_B p, heq.nthCost_eq (p + 1)]
  · obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
    cases q with
    | zero => linarith
    | succ q' =>
        refine lexLe_of_lexLt (lexLt_iff.mpr ⟨q', fun p hp ↦ ?_, ?_⟩)
        · rw [← hs_C p, ← hs_B p]; exact hq_eq (p + 1) (Nat.succ_lt_succ hp)
        · rw [← hs_C q', ← hs_B q']; exact hq_lt

private theorem remainingBefore_eq_univ_sdiff {n m : ℕ} (A : BundleAllocation n m) (k : Fin n) :
    Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).biUnion A.bundle =
      remainingBefore A k := by
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter,
    not_exists, not_and, mem_remainingBefore]
  exact ⟨fun h j hj ↦ h j hj, fun h j hj ↦ h j hj⟩

private theorem remainingBefore_succ {n m : ℕ} (A : BundleAllocation n m) {r : ℕ} (hr : r < n) :
    Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < r + 1).biUnion A.bundle =
      remainingBefore A ⟨r, hr⟩ \ A.bundle ⟨r, hr⟩ := by
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter,
    not_exists, not_and, mem_remainingBefore]
  constructor
  · intro hall
    exact ⟨fun i hi ↦ hall i (Nat.lt_trans hi (Nat.lt_succ_self r)),
      hall ⟨r, hr⟩ (Nat.lt_succ_self r)⟩
  · rintro ⟨hall, hnot⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hall i hlt
    · have hij : i = ⟨r, hr⟩ := Fin.ext heq; subst hij; exact hnot

private theorem large_fit_in_top_structure {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) (hall_le : ∀ c : Fin m, v c ≤ 1) (hFFV : IsFirstFitValid A v 1)
    {k : Fin n} (hprev : ∀ j : Fin n, j < k → bundleCost v (A.bundle j) ≤ 1)
    (hk_gt : 1 < bundleCost v (A.bundle k)) (hk_ne : (A.bundle k).Nonempty)
    (hft_gt : 4 / 11 < fitInSpace v (A.bundle k) hk_ne) :
    let cstar := lastChore v (A.bundle k) hk_ne
    let ft := fitInSpace v (A.bundle k) hk_ne
    let v' := Function.update v cstar ft
    have hv'_nn : ∀ c, 0 ≤ v' c := fun c ↦ by
      dsimp only [v']; by_cases h : c = cstar
      · subst h; simp only [Function.update_self]; linarith
      · simp only [Function.update_of_ne h]; exact hv.nonneg c
    let P := ffdAlloc n hv'_nn zero_le_one
    (∀ j : Fin n, j ≤ k → nthCost v' (P.bundle j) 0 = nthCost v (A.bundle j) 0) ∧
    (∀ j : Fin n, j ≤ k → 1 - ft ≤ nthCost v (A.bundle j) 0) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → j₂ ≤ k →
      nthCost v (A.bundle j₂) 0 ≤ nthCost v (A.bundle j₁) 0) ∧
    nthCost v (A.bundle k) 0 = 1 - ft ∧
    (∀ j : Fin n, j ≤ k → ∃ p ∈ P.bundle j, v' p = nthCost v (A.bundle j) 0 ∧
      IsLexMax v' (1 - nthCost v (A.bundle j) 0)
        ((ffdRem v' 1 j.val).filter fun u ↦ v' u ≤ 1 - nthCost v (A.bundle j) 0)
        ((P.bundle j).erase p)) ∧
    (∀ j : Fin n, j < k → ∃ t ∈ A.bundle j, v t = nthCost v (A.bundle j) 0 ∧
      IsLexMax v (1 - nthCost v (A.bundle j) 0)
        ((remainingBefore A j).filter fun u ↦ v u ≤ 1 - nthCost v (A.bundle j) 0)
        ((A.bundle j).erase t)) ∧
    (∀ w : ℝ, 1 / 2 < w →
      (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
        fun c ↦ v' c = w).card =
      (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
        fun c ↦ v' c = w).card) := by
  classical
  intro cstar ft v' hv'_nn P
  obtain ⟨ak, hak_ne, hAk_eq, hvak, hft_half, hvak_half⟩ :=
    large_fit_in_two_chores hk_ne hall_le hk_gt hft_gt
  have hft_pos : 0 < ft := by linarith
  have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun c ↦ by
    dsimp only [v']; by_cases h : c = cstar
    · subst h; simpa using hft_pos
    · simp [h, hv.pos c]
  have hAk_top : nthCost v (A.bundle k) 0 = 1 - ft := by
    have hge : ∀ u ∈ ({cstar} : Finset (Fin m)), v u ≤ v ak := fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]
      exact lastChore_le v hk_ne (hAk_eq ▸ Finset.mem_insert_self ak {cstar})
    have h0 := nthCost_insert_ge_all_zero v (Finset.notMem_singleton.mpr hak_ne) hge
    rw [← hAk_eq] at h0; linarith
  have hrem_le_top : ∀ j : Fin n, j ≤ k → ∀ u ∈ remainingBefore A j,
      v u ≤ nthCost v (A.bundle j) 0 := by
    intro j _ u hu
    have hsing := (isFirstFitValid_iff hv zero_le_one).mp hFFV j {u}
      (Finset.singleton_subset_iff.mpr hu) (by rw [bundleCost_singleton]; exact hall_le u)
    have h0 : nthCost v {u} 0 = v u := by
      simpa using nthCost_insert_ge_all_zero v (Finset.notMem_empty u) (by simp)
    rcases lexLe_iff.mp hsing with heq | hlt
    · rw [← h0, heq.nthCost_eq 0]
    · obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
      cases q with
      | zero => rw [← h0]; exact le_of_lt hq_lt
      | succ _ => rw [← h0, hq_eq 0 (Nat.zero_lt_succ _)]
  have hak_rem : ∀ j : Fin n, j ≤ k → ak ∈ remainingBefore A j := fun j hj ↦ by
    rw [mem_remainingBefore]; intro i hi hmem
    have hik : i < k := lt_of_lt_of_le hi hj
    exact (ne_of_lt hik) (A.eq_of_mem_bundle hmem (hAk_eq ▸ Finset.mem_insert_self ak {cstar}))
  have hL_ge : ∀ j : Fin n, j ≤ k → 1 - ft ≤ nthCost v (A.bundle j) 0 := fun j hj ↦ by
    rw [← hvak]; exact hrem_le_top j hj ak (hak_rem j hj)
  have hL_le1 : ∀ j : Fin n, j ≤ k → nthCost v (A.bundle j) 0 ≤ 1 := fun j hj ↦ by
    have hpos : 0 < (sortedBundle v (A.bundle j)).length := by
      by_contra h0; push Not at h0
      have hc : (A.bundle j).card = 0 := by rw [← length_sortedBundle v]; omega
      linarith [hL_ge j hj, nthCost_eq_zero_of_ge v (A.bundle j) (p := 0) (by omega)]
    rw [nthCost_eq_getElem v _ hpos]; exact hall_le _
  have hL_anti : ∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → j₂ ≤ k →
      nthCost v (A.bundle j₂) 0 ≤ nthCost v (A.bundle j₁) 0 := by
    intro j₁ j₂ h12 h2k
    have hpos : 0 < (sortedBundle v (A.bundle j₂)).length := by
      by_contra h0; push Not at h0
      have hc : (A.bundle j₂).card = 0 := by rw [← length_sortedBundle v]; omega
      linarith [hL_ge j₂ h2k, nthCost_eq_zero_of_ge v (A.bundle j₂) (p := 0) (by omega)]
    set u := (sortedBundle v (A.bundle j₂))[0]'hpos
    have hu_mem : u ∈ A.bundle j₂ := (mem_sortedBundle v _ u).mp (List.getElem_mem hpos)
    have hu_rem : u ∈ remainingBefore A j₁ := by
      rw [mem_remainingBefore]; intro i hi hmem
      exact (ne_of_lt (lt_of_lt_of_le hi h12)) (A.eq_of_mem_bundle hmem hu_mem)
    rw [nthCost_eq_getElem v _ hpos]
    exact hrem_le_top j₁ (h12.trans h2k) u hu_rem
  -- Extract top chore + residual `IsLexMax` for each `A.bundle j` (`j < k`)
  have hA_er : ∀ j : Fin n, j < k → ∃ t ∈ A.bundle j, v t = nthCost v (A.bundle j) 0 ∧
      IsLexMax v (1 - nthCost v (A.bundle j) 0)
        ((remainingBefore A j).filter fun u ↦ v u ≤ 1 - nthCost v (A.bundle j) 0)
        ((A.bundle j).erase t) := by
    intro j hjk
    have hAj_lex : IsLexMax v 1 (remainingBefore A j) (A.bundle j) :=
      isLexMax_iff.mpr ⟨bundle_subset_remainingBefore A j, hprev j hjk,
        fun B' hB' hcB' ↦ (isFirstFitValid_iff hv zero_le_one).mp hFFV j B' hB' hcB'⟩
    have hpos : 0 < (sortedBundle v (A.bundle j)).length := by
      by_contra h0; push Not at h0
      have hc : (A.bundle j).card = 0 := by rw [← length_sortedBundle v]; omega
      linarith [hL_ge j (le_of_lt hjk), nthCost_eq_zero_of_ge v (A.bundle j) (p := 0) (by omega)]
    set t := (sortedBundle v (A.bundle j))[0]'hpos
    have ht_mem : t ∈ A.bundle j := (mem_sortedBundle v _ t).mp (List.getElem_mem hpos)
    have hvt : v t = nthCost v (A.bundle j) 0 := (nthCost_eq_getElem v _ hpos).symm
    have hmax_t : ∀ u ∈ remainingBefore A j, v u ≤ v t := fun u hu ↦ by
      rw [hvt]; exact hrem_le_top j (le_of_lt hjk) u hu
    obtain ⟨b, hb, hvb, hlex⟩ := isLexMax_erase_top_of_gt_half hv hAj_lex
      (bundle_subset_remainingBefore A j ht_mem) (by linarith [hL_ge j (le_of_lt hjk)])
      (by linarith [hL_le1 j (le_of_lt hjk)]) hmax_t
    exact ⟨b, hb, hvb.trans hvt, hvt ▸ hlex⟩
  -- Big-item (`w > 1/2`) cost-count invariant between `ffdRem v' 1 r` and `remainingBefore A r`!
  have hbig_inv : ∀ r : ℕ, r ≤ k.val →
      ∀ w : ℝ, 1 / 2 < w →
        ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card =
          ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < r).biUnion A.bundle).filter
            fun c ↦ v' c = w).card := by
    intro r
    induction r with
    | zero =>
        intro _ w _
        simp [ffdRem_zero]
    | succ r ih =>
        intro hr w hw
        have hr_lt : r < k.val := Nat.lt_of_succ_le hr
        set j : Fin n := ⟨r, hr_lt.trans k.isLt⟩
        have hjk : j < k := hr_lt
        have hih := ih (Nat.le_of_succ_le hr)
        have hrem_j := remainingBefore_eq_univ_sdiff A j
        -- Every `u ∈ ffdRem v' 1 r` has `v' u ≤ nthCost v (A.bundle j) 0`, and there exists `a`
        -- in `ffdRem v' 1 r` with `v' a = nthCost v (A.bundle j) 0 > 1/2`.
        have hL_gt_half : (1 / 2 : ℝ) < nthCost v (A.bundle j) 0 := by
          linarith [hL_ge j (le_of_lt hjk)]
        obtain ⟨tj, htj_mem, hvtj, hAj_er_lex⟩ := hA_er j hjk
        have htj_ne_cs : tj ≠ cstar := fun h ↦
          (ne_of_lt hjk) (A.eq_of_mem_bundle (by rwa [h] at htj_mem) (lastChore_mem v hk_ne))
        have hvtj' : v' tj = nthCost v (A.bundle j) 0 := by
          dsimp only [v']; rw [Function.update_of_ne htj_ne_cs, hvtj]
        have hcnt_top_pos : 0 < ((ffdRem v' 1 r).filter fun c ↦
            v' c = nthCost v (A.bundle j) 0).card := by
          rw [hih _ hL_gt_half, hrem_j]
          exact Finset.card_pos.mpr ⟨tj, Finset.mem_filter.mpr
            ⟨bundle_subset_remainingBefore A j htj_mem, hvtj'⟩⟩
        obtain ⟨aj, haj_f⟩ := Finset.card_pos.mp hcnt_top_pos
        obtain ⟨haj_rem, hvaj'⟩ := Finset.mem_filter.mp haj_f
        have hrem_max : ∀ u ∈ ffdRem v' 1 r, v' u ≤ v' aj := by
          intro u hu
          by_cases hu_half : 1 / 2 < v' u
          · have hpos_u : 0 < ((remainingBefore A j).filter fun c ↦ v' c = v' u).card := by
              rw [← hrem_j, ← hih (v' u) hu_half]
              exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
            obtain ⟨u', hu'_f⟩ := Finset.card_pos.mp hpos_u
            obtain ⟨hu'_rem, hvu'⟩ := Finset.mem_filter.mp hu'_f
            have hu'_ne : u' ≠ cstar := fun h ↦ by
              rw [h] at hvu'; dsimp only [v'] at hvu'; simp only [Function.update_self] at hvu'
              linarith
            have hvu_v : v u' = v' u := by
              dsimp only [v'] at hvu'; rwa [Function.update_of_ne hu'_ne] at hvu'
            rw [hvaj', ← hvu_v]; exact hrem_le_top j (le_of_lt hjk) u' hu'_rem
          · linarith
        obtain ⟨pj, hpj_mem, hvpj', hPj_er_lex⟩ := isLexMax_erase_top_of_gt_half hv'
          (isLexMax_ffdBundle hv' zero_le_one (ffdRem v' 1 r)) haj_rem (by linarith)
          (by rw [hvaj']; exact hL_le1 j (le_of_lt hjk)) hrem_max
        -- Both `P_j` and `A_j` contain ONLY ONE item `> 1/2` (of cost `L_j`)!
        have hP_big : ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w).card =
            if nthCost v (A.bundle j) 0 = w then 1 else 0 := by
          by_cases heq : nthCost v (A.bundle j) 0 = w
          · have hEq : ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w) = {pj} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hcP, hvc⟩
                by_contra hne
                have hc_er : c ∈ (ffdBundle v' 1 (ffdRem v' 1 r)).erase pj :=
                  Finset.mem_erase.mpr ⟨hne, hcP⟩
                have := (Finset.mem_filter.mp (hPj_er_lex.subset hc_er)).2
                linarith
              · rintro rfl; exact ⟨hpj_mem, by linarith⟩
            simp [heq, hEq]
          · have hEq : ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro c hc hvc
              by_cases hcp : c = pj
              · subst hcp; exact heq (by linarith)
              · have hc_er : c ∈ (ffdBundle v' 1 (ffdRem v' 1 r)).erase pj :=
                  Finset.mem_erase.mpr ⟨hcp, hc⟩
                have := (Finset.mem_filter.mp (hPj_er_lex.subset hc_er)).2
                linarith
            simp [heq, hEq]
        have hA_big : ((A.bundle j).filter fun c ↦ v' c = w).card =
            if nthCost v (A.bundle j) 0 = w then 1 else 0 := by
          by_cases heq : nthCost v (A.bundle j) 0 = w
          · have hEq : ((A.bundle j).filter fun c ↦ v' c = w) = {tj} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hcA, hvc⟩
                by_contra hne
                have hc_er : c ∈ (A.bundle j).erase tj := Finset.mem_erase.mpr ⟨hne, hcA⟩
                have hc_ne_cs : c ≠ cstar := fun h ↦
                  (ne_of_lt hjk) (A.eq_of_mem_bundle (by rwa [h] at hcA) (lastChore_mem v hk_ne))
                have hvc_v : v c = w := by
                  dsimp only [v'] at hvc; rwa [Function.update_of_ne hc_ne_cs] at hvc
                have := (Finset.mem_filter.mp (hAj_er_lex.subset hc_er)).2
                linarith
              · rintro rfl; exact ⟨htj_mem, by linarith⟩
            simp [heq, hEq]
          · have hEq : ((A.bundle j).filter fun c ↦ v' c = w) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro c hc hvc
              by_cases hct : c = tj
              · subst hct; exact heq (by linarith)
              · have hc_er : c ∈ (A.bundle j).erase tj := Finset.mem_erase.mpr ⟨hct, hc⟩
                have hc_ne_cs : c ≠ cstar := fun h ↦
                  (ne_of_lt hjk) (A.eq_of_mem_bundle (by rwa [h] at hc) (lastChore_mem v hk_ne))
                have hvc_v : v c = w := by
                  dsimp only [v'] at hvc; rwa [Function.update_of_ne hc_ne_cs] at hvc
                have := (Finset.mem_filter.mp (hAj_er_lex.subset hc_er)).2
                linarith
            simp [heq, hEq]
        rw [ffdRem_succ, filter_sdiff_eq,
          Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
            (ffdBundle_subset hv'_nn zero_le_one _)),
          remainingBefore_succ A (hr_lt.trans k.isLt), filter_sdiff_eq,
          Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
            (bundle_subset_remainingBefore A j)),
          hih w hw, hrem_j, hP_big, hA_big]
  -- Now deduce `P.bundle j` top chore & residual `IsLexMax` for EVERY `j ≤ k`!
  have hP_er : ∀ j : Fin n, j ≤ k → ∃ p ∈ P.bundle j, v' p = nthCost v (A.bundle j) 0 ∧
      IsLexMax v' (1 - nthCost v (A.bundle j) 0)
        ((ffdRem v' 1 j.val).filter fun u ↦ v' u ≤ 1 - nthCost v (A.bundle j) 0)
        ((P.bundle j).erase p) := by
    intro j hj
    have hL_gt_half : (1 / 2 : ℝ) < nthCost v (A.bundle j) 0 := by linarith [hL_ge j hj]
    have hrem_j := remainingBefore_eq_univ_sdiff A j
    have hcnt_pos : 0 < ((ffdRem v' 1 j.val).filter fun c ↦
        v' c = nthCost v (A.bundle j) 0).card := by
      rw [hbig_inv j.val hj _ hL_gt_half, hrem_j]
      rcases lt_or_eq_of_le hj with hjk | heq
      · obtain ⟨tj, htj_mem, hvtj, _⟩ := hA_er j hjk
        have hne : tj ≠ cstar := fun h ↦
          (ne_of_lt hjk) (A.eq_of_mem_bundle (by rwa [h] at htj_mem) (lastChore_mem v hk_ne))
        exact Finset.card_pos.mpr ⟨tj, Finset.mem_filter.mpr
          ⟨bundle_subset_remainingBefore A j htj_mem, by
            dsimp only [v']; rw [Function.update_of_ne hne, hvtj]⟩⟩
      · subst j
        exact Finset.card_pos.mpr ⟨ak, Finset.mem_filter.mpr ⟨hak_rem k le_rfl, by
          dsimp only [v']; rw [Function.update_of_ne hak_ne, hvak, hAk_top]⟩⟩
    obtain ⟨aj, haj_f⟩ := Finset.card_pos.mp hcnt_pos
    obtain ⟨haj_rem, hvaj'⟩ := Finset.mem_filter.mp haj_f
    have hrem_max : ∀ u ∈ ffdRem v' 1 j.val, v' u ≤ v' aj := by
      intro u hu
      by_cases hu_half : 1 / 2 < v' u
      · have hpos_u : 0 < ((remainingBefore A j).filter fun c ↦ v' c = v' u).card := by
          rw [← hrem_j, ← hbig_inv j.val hj (v' u) hu_half]
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
        obtain ⟨u', hu'_f⟩ := Finset.card_pos.mp hpos_u
        obtain ⟨hu'_rem, hvu'⟩ := Finset.mem_filter.mp hu'_f
        have hu'_ne : u' ≠ cstar := fun h ↦ by
          rw [h] at hvu'; dsimp only [v'] at hvu'; simp only [Function.update_self] at hvu'
          linarith
        have hvu_v : v u' = v' u := by
          dsimp only [v'] at hvu'; rwa [Function.update_of_ne hu'_ne] at hvu'
        rw [hvaj', ← hvu_v]; exact hrem_le_top j hj u' hu'_rem
      · linarith
    obtain ⟨pj, hpj, hvpj, hlex⟩ := isLexMax_erase_top_of_gt_half hv'
      (isLexMax_ffdBundle hv' zero_le_one (ffdRem v' 1 j.val)) haj_rem (by linarith)
      (by rw [hvaj']; exact hL_le1 j hj) hrem_max
    rw [← ffdAlloc_bundle_eq_ffdBundle hv'_nn zero_le_one j] at hpj hlex
    exact ⟨pj, hpj, hvpj.trans hvaj', hvaj' ▸ hlex⟩
  have hP_top : ∀ j : Fin n, j ≤ k → nthCost v' (P.bundle j) 0 = nthCost v (A.bundle j) 0 := by
    intro j hj
    obtain ⟨pj, hpj, hvpj, hlex⟩ := hP_er j hj
    have hEq : P.bundle j = insert pj ((P.bundle j).erase pj) := (Finset.insert_erase hpj).symm
    conv_lhs => rw [hEq]
    rw [nthCost_insert_ge_all_zero v' (Finset.notMem_erase pj _) fun u hu ↦ by
      have := (Finset.mem_filter.mp (hlex.subset hu)).2
      linarith [hL_ge j hj]]
    exact hvpj
  have hbig_union : ∀ w : ℝ, 1 / 2 < w →
      (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
        fun c ↦ v' c = w).card =
      (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
        fun c ↦ v' c = w).card := by
    intro w hw
    have hcard_disj : ∀ (B : BundleAllocation n m),
        (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion B.bundle).filter
          fun c ↦ v' c = w).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ k),
          ((B.bundle j).filter fun c ↦ v' c = w).card := fun B ↦ by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        hij (B.eq_of_mem_bundle (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1)
    rw [hcard_disj P, hcard_disj A]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
    have hP_one : ((P.bundle j).filter fun c ↦ v' c = w).card =
        if nthCost v (A.bundle j) 0 = w then 1 else 0 := by
      obtain ⟨pj, hpj, hvpj, hlex⟩ := hP_er j hjk
      by_cases heq : nthCost v (A.bundle j) 0 = w
      · have hS : ((P.bundle j).filter fun c ↦ v' c = w) = {pj} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hc, hvc⟩; by_contra hne
            have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hne, hc⟩))).2
            linarith [hL_ge j hjk]
          · rintro rfl; exact ⟨hpj, by linarith⟩
        simp [heq, hS]
      · have hS : ((P.bundle j).filter fun c ↦ v' c = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro c hc hvc
          by_cases hcp : c = pj
          · subst hcp; exact heq (by linarith)
          · have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hcp, hc⟩))).2
            linarith [hL_ge j hjk]
        simp [heq, hS]
    have hA_one : ((A.bundle j).filter fun c ↦ v' c = w).card =
        if nthCost v (A.bundle j) 0 = w then 1 else 0 := by
      rcases lt_or_eq_of_le hjk with hlt | heq
      · obtain ⟨tj, htj, hvtj, hlex⟩ := hA_er j hlt
        have htj_ne : tj ≠ cstar := fun h ↦
          (ne_of_lt hlt) (A.eq_of_mem_bundle (by rwa [h] at htj) (lastChore_mem v hk_ne))
        have hvtj' : v' tj = nthCost v (A.bundle j) 0 := by
          dsimp only [v']; rw [Function.update_of_ne htj_ne, hvtj]
        by_cases heq : nthCost v (A.bundle j) 0 = w
        · have hS : ((A.bundle j).filter fun c ↦ v' c = w) = {tj} := by
            ext c; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hc, hvc⟩; by_contra hne
              have hc_ne : c ≠ cstar := fun h ↦
                (ne_of_lt hlt) (A.eq_of_mem_bundle (by rwa [h] at hc) (lastChore_mem v hk_ne))
              have hvc_v : v c = w := by
                dsimp only [v'] at hvc; rwa [Function.update_of_ne hc_ne] at hvc
              have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hne, hc⟩))).2
              linarith [hL_ge j hjk]
            · rintro rfl; exact ⟨htj, by linarith⟩
          simp [heq, hS]
        · have hS : ((A.bundle j).filter fun c ↦ v' c = w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro c hc hvc
            by_cases hct : c = tj
            · subst hct; exact heq (by linarith)
            · have hc_ne : c ≠ cstar := fun h ↦
                (ne_of_lt hlt) (A.eq_of_mem_bundle (by rwa [h] at hc) (lastChore_mem v hk_ne))
              have hvc_v : v c = w := by
                dsimp only [v'] at hvc; rwa [Function.update_of_ne hc_ne] at hvc
              have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hct, hc⟩))).2
              linarith [hL_ge j hjk]
          simp [heq, hS]
      · -- `j = k`: `A.bundle k = {ak, cstar}`, `v' ak = 1 - ft > 1/2`, `v' cstar = ft < 1/2`
        subst j
        rw [hAk_top, hAk_eq]
        have hvak' : v' ak = 1 - ft := by
          dsimp only [v']; rw [Function.update_of_ne hak_ne, hvak]
        have hvcs' : v' cstar = ft := Function.update_self cstar ft v
        by_cases heq : 1 - ft = w
        · have hS : (({ak, cstar} : Finset (Fin m)).filter fun c ↦ v' c = w) = {ak} := by
            ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hvc⟩
              · rfl
              · linarith
            · rintro rfl; exact ⟨Or.inl rfl, by linarith⟩
          have hS' : (({ak, lastChore v (A.bundle k) hk_ne} : Finset (Fin m)).filter
              fun c ↦ v' c = w) = {ak} := hS
          rw [hS']; simp [heq]
        · have hS : (({ak, cstar} : Finset (Fin m)).filter fun c ↦ v' c = w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro c hc hvc
            rcases Finset.mem_insert.mp hc with rfl | hcs
            · exact heq (by linarith)
            · rw [Finset.mem_singleton.mp hcs] at hvc; linarith
          have hS' : (({ak, lastChore v (A.bundle k) hk_ne} : Finset (Fin m)).filter
              fun c ↦ v' c = w) = ∅ := hS
          rw [hS']; simp [heq]
    rw [hP_one, hA_one]
  exact ⟨hP_top, hL_ge, hL_anti, hAk_top, hP_er, hA_er, hbig_union⟩

/-- **Claim `claim:equal-chores` (`main.tex:360-376`)**: in the large fit-in space case
`ft(k) > 4/11`, let `v'` update the smallest chore `c_k*` of `A_k` to cost `ft(k)` and let
`P = FFD(M', v', 1)`. If `c_k*` is allocated to some earlier bin `P_i` (`i < k`), then the largest
chore cost in every bin `P_j` (`i ≤ j ≤ k`) equals `v(A_k[1]) = 1 - ft(k)`. -/
theorem claim_equal_chores {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) (hall_le : ∀ c : Fin m, v c ≤ 1) (hFFV : IsFirstFitValid A v 1)
    {k : Fin n} (hprev : ∀ j : Fin n, j < k → bundleCost v (A.bundle j) ≤ 1)
    (hk_gt : 1 < bundleCost v (A.bundle k)) (hk_ne : (A.bundle k).Nonempty)
    (hft_gt : 4 / 11 < fitInSpace v (A.bundle k) hk_ne)
    (hv'_nn : ∀ c, 0 ≤ Function.update v (lastChore v (A.bundle k) hk_ne)
      (fitInSpace v (A.bundle k) hk_ne) c)
    {i : Fin n} (hik : i < k)
    (hci : lastChore v (A.bundle k) hk_ne ∈ (ffdAlloc n hv'_nn zero_le_one).bundle i) :
    ∀ j : Fin n, i ≤ j → j ≤ k →
      nthCost (Function.update v (lastChore v (A.bundle k) hk_ne)
          (fitInSpace v (A.bundle k) hk_ne))
        ((ffdAlloc n hv'_nn zero_le_one).bundle j) 0 =
      nthCost v (A.bundle k) 0 := by
  classical
  set cstar := lastChore v (A.bundle k) hk_ne
  set ft := fitInSpace v (A.bundle k) hk_ne
  set v' := Function.update v cstar ft
  set P := ffdAlloc n hv'_nn zero_le_one
  obtain ⟨hP_top, hL_ge, hL_anti, hAk_top, hP_er, _, _⟩ :=
    large_fit_in_top_structure hv hall_le hFFV hprev hk_gt hk_ne hft_gt
  obtain ⟨_, _, _, _, hft_half, _⟩ := large_fit_in_two_chores hk_ne hall_le hk_gt hft_gt
  obtain ⟨pi, hpi_mem, hvpi, _⟩ := hP_er i (le_of_lt hik)
  have hpi_ne : pi ≠ cstar := fun h ↦ by
    rw [h] at hvpi
    have hcs : Function.update v cstar ft cstar = ft := Function.update_self cstar ft v
    change Function.update v cstar ft cstar = _ at hvpi
    linarith [hL_ge i (le_of_lt hik)]
  have hsub : ({pi, cstar} : Finset (Fin m)) ⊆ P.bundle i := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hcs
    · exact hpi_mem
    · rwa [Finset.mem_singleton.mp hcs]
  have hsum_le : v' pi + v' cstar ≤ 1 := by
    have h1 := bundleCost_mono hv'_nn hsub
    rw [bundleCost_insert v' (Finset.notMem_singleton.mpr hpi_ne), bundleCost_singleton] at h1
    linarith [ffdAlloc_cost_le hv'_nn zero_le_one i]
  have hvcs' : v' cstar = ft := Function.update_self cstar ft v
  have hLi_le : nthCost v (A.bundle i) 0 ≤ 1 - ft := by linarith
  intro j hij hjk
  rw [hP_top j hjk, hAk_top]
  linarith [hL_ge j hjk, hL_anti i j hij hjk]

theorem large_fit_in_suitable {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) (hall_le : ∀ c : Fin m, v c ≤ 1) (hFFV : IsFirstFitValid A v 1)
    {k : Fin n} (hprev : ∀ j : Fin n, j < k → bundleCost v (A.bundle j) ≤ 1)
    (hk_gt : 1 < bundleCost v (A.bundle k)) (hk_ne : (A.bundle k).Nonempty)
    (hft_gt : 4 / 11 < fitInSpace v (A.bundle k) hk_ne) :
    IsSuitableReducedChore A hv k hk_ne (fitInSpace v (A.bundle k) hk_ne) (by linarith) := by
  classical
  set cstar := lastChore v (A.bundle k) hk_ne
  set ft := fitInSpace v (A.bundle k) hk_ne
  have hft_pos : 0 < ft := by linarith
  have hft_lt_cs : ft < v cstar := fitInSpace_lt_lastChore v hk_ne hk_gt
  rw [isSuitableReducedChore_iff]
  refine ⟨hft_lt_cs, ?_⟩
  set v' := Function.update v cstar ft
  have hv'_nn : ∀ c, 0 ≤ v' c := fun c ↦ by
    dsimp only [v']; by_cases h : c = cstar
    · subst h; simp only [Function.update_self]; exact hft_pos.le
    · simp only [Function.update_of_ne h]; exact hv.nonneg c
  have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun c ↦ by
    dsimp only [v']; by_cases h : c = cstar
    · subst h; simpa using hft_pos
    · simp [h, hv.pos c]
  set P := ffdAlloc n hv'_nn zero_le_one
  obtain ⟨ak, hak_ne, hAk_eq, hvak, hft_half, hvak_half⟩ :=
    large_fit_in_two_chores hk_ne hall_le hk_gt hft_gt
  obtain ⟨_, hL_ge, hL_anti, hAk_top, hP_er, hA_er, hbig_union⟩ :=
    large_fit_in_top_structure hv hall_le hFFV hprev hk_gt hk_ne hft_gt
  rw [lexEq_iff_count_cost hv']
  intro w
  by_cases hw_half : 1 / 2 < w
  · exact hbig_union w hw_half
  · push Not at hw_half
    by_cases hw_ft : ft < w
    · -- Mid-range `ft < w ≤ 1/2`: ZERO items in `⋃_{j ≤ k} P_j` AND ZERO in `⋃_{j ≤ k} A_j`!
      have hP0 : (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
          fun c ↦ v' c = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc hvc
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
        have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
        obtain ⟨pj, _, hvpj, hlex⟩ := hP_er j hjk
        by_cases hcp : c = pj
        · subst hcp; linarith [hL_ge j hjk]
        · have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hcp, hcj⟩))).2
          linarith [hL_ge j hjk]
      have hA0 : (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
          fun c ↦ v' c = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc hvc
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
        have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
        rcases lt_or_eq_of_le hjk with hlt | rfl
        · obtain ⟨tj, _, hvtj, hlex⟩ := hA_er j hlt
          have hc_ne : c ≠ cstar := fun h ↦
            (ne_of_lt hlt) (A.eq_of_mem_bundle (by rwa [h] at hcj) (lastChore_mem v hk_ne))
          have hvc_v : v c = w := by
            dsimp only [v'] at hvc; rwa [Function.update_of_ne hc_ne] at hvc
          by_cases hct : c = tj
          · subst hct; linarith [hL_ge j hjk]
          · have := (Finset.mem_filter.mp (hlex.subset (Finset.mem_erase.mpr ⟨hct, hcj⟩))).2
            linarith [hL_ge j hjk]
        · rw [hAk_eq] at hcj
          rcases Finset.mem_insert.mp hcj with rfl | hcs
          · dsimp only [v'] at hvc; rw [Function.update_of_ne hak_ne] at hvc; linarith
          · rw [Finset.mem_singleton.mp hcs] at hvc
            simp only [v', cstar, Function.update_self] at hvc; linarith
      dsimp only [P] at hP0
      simp only [hP0, hA0]
    · -- Small range `w ≤ ft`: unified `i₀`-shift!
      push Not at hw_ft
      -- Choose `i₀` minimal among `j ≤ k` with `nthCost v (A.bundle j) 0 = 1 - ft`.
      set S_eq := Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ nthCost v (A.bundle j) 0 = 1 - ft
      have hk_in : k ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hAk_top⟩
      set i₀ : Fin n := S_eq.min' ⟨k, hk_in⟩
      have hi₀_mem : i₀ ∈ S_eq := Finset.min'_mem S_eq ⟨k, hk_in⟩
      have hi₀_le_k : i₀ ≤ k := (Finset.mem_filter.mp hi₀_mem).2.1
      have hi₀_L : nthCost v (A.bundle i₀) 0 = 1 - ft := (Finset.mem_filter.mp hi₀_mem).2.2
      have hlt_i₀_gt : ∀ j : Fin n, j < i₀ → 1 - ft < nthCost v (A.bundle j) 0 := by
        intro j hji₀
        have hge := hL_ge j ((le_of_lt hji₀).trans hi₀_le_k)
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact hlt
        · exfalso
          have hmem : j ∈ S_eq := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (le_of_lt hji₀).trans hi₀_le_k, heq.symm⟩
          exact not_lt_of_ge (Finset.min'_le S_eq j hmem) hji₀
      -- Phase 1 (`r ≤ i₀.val`): for all `x ≤ ft`,
      -- `count(ffdRem v' 1 r, v', x) = count(rem A r, v, x) + (if x = ft then 1 else 0)`.
      have hphase1 : ∀ r : ℕ, r ≤ i₀.val → ∀ x : ℝ, x ≤ ft →
          ((ffdRem v' 1 r).filter fun c ↦ v' c = x).card =
            ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < r).biUnion A.bundle).filter
              fun c ↦ v c = x).card + if x = ft then 1 else 0 := by
        intro r
        induction r with
        | zero =>
            intro _ x hx
            simp only [ffdRem_zero, Finset.filter_false_of_mem (fun _ _ ↦ Nat.not_lt_zero _),
              Finset.biUnion_empty, Finset.sdiff_empty]
            by_cases hxf : x = ft
            · subst hxf
              have hEq : (Finset.univ.filter fun c : Fin m ↦ v' c = ft) =
                  insert cstar (Finset.univ.filter fun c : Fin m ↦ v c = ft) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hcc : c = cstar
                · subst hcc; simp [v']
                · simp [v', hcc]
              have hnot : cstar ∉ Finset.univ.filter fun c : Fin m ↦ v c = ft := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
              rw [hEq, Finset.card_insert_of_notMem hnot]; simp
            · have hEq : (Finset.univ.filter fun c : Fin m ↦ v' c = x) =
                  (Finset.univ.filter fun c : Fin m ↦ v c = x) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hcc : c = cstar
                · subst hcc; simp only [v', Function.update_self]; constructor
                  · intro h; exact (hxf h.symm).elim
                  · intro h; linarith
                · simp [v', hcc]
              simp [hEq, hxf]
        | succ r ih =>
            intro hr x hx
            have hr_lt : r < i₀.val := Nat.lt_of_succ_le hr
            set j : Fin n := ⟨r, hr_lt.trans i₀.isLt⟩
            have hji₀ : j < i₀ := hr_lt
            have hjk : j < k := lt_of_lt_of_le hji₀ hi₀_le_k
            have hih := ih (Nat.le_of_succ_le hr)
            have hrem_j := remainingBefore_eq_univ_sdiff A j
            have hLj_gt : 1 - ft < nthCost v (A.bundle j) 0 := hlt_i₀_gt j hji₀
            have hcap_lt : 1 - nthCost v (A.bundle j) 0 < ft := by linarith
            obtain ⟨pj, hpj_mem, hvpj, hPj_er⟩ := hP_er j (le_of_lt hjk)
            obtain ⟨tj, htj_mem, hvtj, hAj_er⟩ := hA_er j hjk
            have hfilt_eq : ∀ y : ℝ,
                (((ffdRem v' 1 r).filter fun u ↦ v' u ≤ 1 - nthCost v (A.bundle j) 0).filter
                  fun c ↦ v' c = y).card =
                (((remainingBefore A j).filter fun u ↦ v u ≤ 1 - nthCost v (A.bundle j) 0).filter
                  fun c ↦ v c = y).card := by
              intro y
              by_cases hy : y ≤ 1 - nthCost v (A.bundle j) 0
              · have h1 : (((ffdRem v' 1 r).filter fun u ↦
                    v' u ≤ 1 - nthCost v (A.bundle j) 0).filter fun c ↦ v' c = y) =
                    (ffdRem v' 1 r).filter fun c ↦ v' c = y := by
                  ext c; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨hc, _⟩, e⟩ ↦ ⟨hc, e⟩, fun ⟨hc, e⟩ ↦ ⟨⟨hc, e.symm ▸ hy⟩, e⟩⟩
                have h2 : (((remainingBefore A j).filter fun u ↦
                    v u ≤ 1 - nthCost v (A.bundle j) 0).filter fun c ↦ v c = y) =
                    (remainingBefore A j).filter fun c ↦ v c = y := by
                  ext c; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨hc, _⟩, e⟩ ↦ ⟨hc, e⟩, fun ⟨hc, e⟩ ↦ ⟨⟨hc, e.symm ▸ hy⟩, e⟩⟩
                rw [h1, h2, hih y (le_of_lt (lt_of_le_of_lt hy hcap_lt)), hrem_j]
                have hne : y ≠ ft := ne_of_lt (lt_of_le_of_lt hy hcap_lt)
                simp [hne]
              · have h1 : (((ffdRem v' 1 r).filter fun u ↦
                    v' u ≤ 1 - nthCost v (A.bundle j) 0).filter fun c ↦ v' c = y) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro c hc e
                  exact hy (e ▸ (Finset.mem_filter.mp hc).2)
                have h2 : (((remainingBefore A j).filter fun u ↦
                    v u ≤ 1 - nthCost v (A.bundle j) 0).filter fun c ↦ v c = y) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro c hc e
                  exact hy (e ▸ (Finset.mem_filter.mp hc).2)
                simp [h1, h2]
            have her_cnt : ∀ y : ℝ, (((P.bundle j).erase pj).filter fun c ↦ v' c = y).card =
                (((A.bundle j).erase tj).filter fun c ↦ v c = y).card :=
              costCount_eq_of_isLexMax hv hfilt_eq hPj_er hAj_er
            have hP_eq_er : ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = x) =
                ((P.bundle j).erase pj).filter fun c ↦ v' c = x := by
              rw [← ffdAlloc_bundle_eq_ffdBundle hv'_nn zero_le_one j]
              ext c; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hc, hvc⟩; exact ⟨⟨fun h ↦ by subst h; linarith, hc⟩, hvc⟩
              · rintro ⟨⟨_, hc⟩, hvc⟩; exact ⟨hc, hvc⟩
            have hA_eq_er : ((A.bundle j).filter fun c ↦ v c = x) =
                ((A.bundle j).erase tj).filter fun c ↦ v c = x := by
              ext c; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hc, hvc⟩; exact ⟨⟨fun h ↦ by subst h; linarith, hc⟩, hvc⟩
              · rintro ⟨⟨_, hc⟩, hvc⟩; exact ⟨hc, hvc⟩
            have hsubA_card : ((A.bundle j).filter fun c ↦ v c = x).card ≤
                ((remainingBefore A j).filter fun c ↦ v c = x).card :=
              Finset.card_le_card
                (Finset.filter_subset_filter _ (bundle_subset_remainingBefore A j))
            rw [ffdRem_succ, filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (ffdBundle_subset hv'_nn zero_le_one _)),
              remainingBefore_succ A (hr_lt.trans i₀.isLt), filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (bundle_subset_remainingBefore A j)),
              hih x hx, hrem_j, hP_eq_er, hA_eq_er, her_cnt x]
            rw [hA_eq_er] at hsubA_card
            omega
      -- Transition at `j = i₀`: `P_{i₀} \ {p_{i₀}}` consumes one chore of cost `ft`, cancelling
      -- `+1`!
      have hphase2_base : ∀ x : ℝ, x ≤ ft →
          ((ffdRem v' 1 (i₀.val + 1)).filter fun c ↦ v' c = x).card =
            ((remainingBefore A i₀).filter fun c ↦ v c = x).card := by
        obtain ⟨pi₀, hpi₀_mem, hvpi₀, hPi₀_er⟩ := hP_er i₀ hi₀_le_k
        have hrem_i₀ := remainingBefore_eq_univ_sdiff A i₀
        have hft_avail : 0 < ((ffdRem v' 1 i₀.val).filter fun c ↦ v' c = ft).card := by
          rw [hphase1 i₀.val le_rfl ft le_rfl]; simp
        obtain ⟨q, hq_f⟩ := Finset.card_pos.mp hft_avail
        obtain ⟨hq_rem, hvq⟩ := Finset.mem_filter.mp hq_f
        have hPi₀_er' : IsLexMax v' ft ((ffdRem v' 1 i₀.val).filter fun u ↦ v' u ≤ ft)
            ((P.bundle i₀).erase pi₀) := by
          simpa only [hi₀_L, sub_sub_cancel] using hPi₀_er
        have hsing_le : lexLe v' {q} ((P.bundle i₀).erase pi₀) :=
          hPi₀_er'.lexLe (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨hq_rem, le_of_eq hvq⟩)) (by rw [bundleCost_singleton, hvq])
        have h0_ge : ft ≤ nthCost v' ((P.bundle i₀).erase pi₀) 0 := by
          have h0 : nthCost v' {q} 0 = ft := by
            rw [← hvq]; simpa using nthCost_insert_ge_all_zero v' (Finset.notMem_empty q) (by simp)
          rcases lexLe_iff.mp hsing_le with heq | hlt
          · rw [← h0, heq.nthCost_eq 0]
          · obtain ⟨p, hp_eq, hp_lt⟩ := lexLt_iff.mp hlt
            cases p with
            | zero => rw [← h0]; exact le_of_lt hp_lt
            | succ _ => rw [← h0, hp_eq 0 (Nat.zero_lt_succ _)]
        have hpos : 0 < (sortedBundle v' ((P.bundle i₀).erase pi₀)).length := by
          by_contra h0; push Not at h0
          have hc : ((P.bundle i₀).erase pi₀).card = 0 := by rw [← length_sortedBundle v']; omega
          linarith [nthCost_eq_zero_of_ge v' ((P.bundle i₀).erase pi₀) (p := 0) (by omega)]
        set q' := (sortedBundle v' ((P.bundle i₀).erase pi₀))[0]'hpos
        have hq'_mem : q' ∈ (P.bundle i₀).erase pi₀ :=
          (mem_sortedBundle v' _ q').mp (List.getElem_mem hpos)
        have hvq'_ge : ft ≤ v' q' := by rw [← nthCost_eq_getElem v' _ hpos]; exact h0_ge
        have hEr_eq_sing : (P.bundle i₀).erase pi₀ = {q'} := by
          ext c; simp only [Finset.mem_singleton]
          constructor
          · intro hc; by_contra hne
            have hsub : ({q', c} : Finset (Fin m)) ⊆ (P.bundle i₀).erase pi₀ := by
              intro u hu; rcases Finset.mem_insert.mp hu with rfl | hcs
              · exact hq'_mem
              · rwa [Finset.mem_singleton.mp hcs]
            have hle := bundleCost_mono hv'_nn hsub
            rw [bundleCost_insert v' (Finset.notMem_singleton.mpr (Ne.symm hne)),
              bundleCost_singleton] at hle
            linarith [hPi₀_er'.cost_le, hv'.pos c]
          · rintro rfl; exact hq'_mem
        have hvq'_eq : v' q' = ft := by
          have hle := hPi₀_er'.cost_le
          rw [hEr_eq_sing, bundleCost_singleton] at hle
          linarith
        intro x hx
        have hP_x : ((ffdBundle v' 1 (ffdRem v' 1 i₀.val)).filter fun c ↦ v' c = x).card =
            if x = ft then 1 else 0 := by
          rw [← ffdAlloc_bundle_eq_ffdBundle hv'_nn zero_le_one i₀]
          have h1 : ((P.bundle i₀).filter fun c ↦ v' c = x) =
              (((P.bundle i₀).erase pi₀).filter fun c ↦ v' c = x) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hc, hvc⟩; exact ⟨⟨fun h ↦ by subst h; linarith, hc⟩, hvc⟩
            · rintro ⟨⟨_, hc⟩, hvc⟩; exact ⟨hc, hvc⟩
          rw [h1, hEr_eq_sing]
          by_cases hxf : x = ft
          · subst hxf
            simp only [↓reduceIte, Finset.filter_singleton, hvq'_eq, Finset.card_singleton]
          · have hne : v' q' ≠ x := by rw [hvq'_eq]; exact Ne.symm hxf
            simp [hxf, hne]
        rw [ffdRem_succ, filter_sdiff_eq,
          Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
            (ffdBundle_subset hv'_nn zero_le_one _)),
          hphase1 i₀.val le_rfl x hx, hrem_i₀, hP_x]
        omega
      -- Phase 2 (`i₀.val ≤ r ≤ k.val`): shifted equality
      -- `count(ffdRem v' 1 (r + 1), v', x) = count(rem A r, v, x)` for all `x ≤ ft`!
      have hphase2 : ∀ d : ℕ, i₀.val + d ≤ k.val → ∀ x : ℝ, x ≤ ft →
          ((ffdRem v' 1 (i₀.val + d + 1)).filter fun c ↦ v' c = x).card =
            ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦
              j.val < i₀.val + d).biUnion A.bundle).filter fun c ↦ v c = x).card := by
        intro d
        induction d with
        | zero =>
            intro _ x hx
            simp only [Nat.add_zero]
            rw [remainingBefore_eq_univ_sdiff A i₀]
            exact hphase2_base x hx
        | succ d ih =>
            intro hd x hx
            set r := i₀.val + d
            have hr_lt : r < k.val := Nat.lt_of_succ_le hd
            set jA : Fin n := ⟨r, hr_lt.trans k.isLt⟩
            set jP : Fin n := ⟨r + 1, lt_of_le_of_lt hd k.isLt⟩
            have hjA_lt : jA < k := hr_lt
            have hjP_le : jP ≤ k := hd
            have hi₀_le_jA : i₀ ≤ jA := Nat.le_add_right i₀.val d
            have hi₀_le_jP : i₀ ≤ jP := le_trans hi₀_le_jA (Nat.le_succ r)
            have hL_jA : nthCost v (A.bundle jA) 0 = 1 - ft := by
              linarith [hL_ge jA (le_of_lt hjA_lt), hL_anti i₀ jA hi₀_le_jA (le_of_lt hjA_lt)]
            have hL_jP : nthCost v (A.bundle jP) 0 = 1 - ft := by
              linarith [hL_ge jP hjP_le, hL_anti i₀ jP hi₀_le_jP hjP_le]
            obtain ⟨pP, hpP_mem, hvpP, hP_lex0⟩ := hP_er jP hjP_le
            obtain ⟨tA, htA_mem, hvtA, hA_lex0⟩ := hA_er jA hjA_lt
            have hP_lex : IsLexMax v' ft ((ffdRem v' 1 (r + 1)).filter fun u ↦ v' u ≤ ft)
                ((P.bundle jP).erase pP) := by
              simpa only [hL_jP, sub_sub_cancel] using hP_lex0
            have hA_lex : IsLexMax v ft ((remainingBefore A jA).filter fun u ↦ v u ≤ ft)
                ((A.bundle jA).erase tA) := by
              simpa only [hL_jA, sub_sub_cancel] using hA_lex0
            have hih := ih (Nat.le_of_succ_le hd)
            have hrem_jA := remainingBefore_eq_univ_sdiff A jA
            have hfilt_eq : ∀ y : ℝ,
                (((ffdRem v' 1 (r + 1)).filter fun u ↦ v' u ≤ ft).filter
                  fun c ↦ v' c = y).card =
                (((remainingBefore A jA).filter fun u ↦ v u ≤ ft).filter
                  fun c ↦ v c = y).card := by
              intro y
              by_cases hy : y ≤ ft
              · have h1 : (((ffdRem v' 1 (r + 1)).filter fun u ↦ v' u ≤ ft).filter
                    fun c ↦ v' c = y) = (ffdRem v' 1 (r + 1)).filter fun c ↦ v' c = y := by
                  ext c; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨hc, _⟩, e⟩ ↦ ⟨hc, e⟩, fun ⟨hc, e⟩ ↦ ⟨⟨hc, e.symm ▸ hy⟩, e⟩⟩
                have h2 : (((remainingBefore A jA).filter fun u ↦ v u ≤ ft).filter
                    fun c ↦ v c = y) = (remainingBefore A jA).filter fun c ↦ v c = y := by
                  ext c; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨hc, _⟩, e⟩ ↦ ⟨hc, e⟩, fun ⟨hc, e⟩ ↦ ⟨⟨hc, e.symm ▸ hy⟩, e⟩⟩
                rw [h1, h2, hih y hy, hrem_jA]
              · have h1 : (((ffdRem v' 1 (r + 1)).filter fun u ↦ v' u ≤ ft).filter
                    fun c ↦ v' c = y) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro c hc e
                  exact hy (e ▸ (Finset.mem_filter.mp hc).2)
                have h2 : (((remainingBefore A jA).filter fun u ↦ v u ≤ ft).filter
                    fun c ↦ v c = y) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro c hc e
                  exact hy (e ▸ (Finset.mem_filter.mp hc).2)
                simp [h1, h2]
            have her_cnt : ∀ y : ℝ, (((P.bundle jP).erase pP).filter fun c ↦ v' c = y).card =
                (((A.bundle jA).erase tA).filter fun c ↦ v c = y).card :=
              costCount_eq_of_isLexMax hv hfilt_eq hP_lex hA_lex
            have hP_eq_er : ((ffdBundle v' 1 (ffdRem v' 1 (r + 1))).filter fun c ↦ v' c = x) =
                ((P.bundle jP).erase pP).filter fun c ↦ v' c = x := by
              rw [← ffdAlloc_bundle_eq_ffdBundle hv'_nn zero_le_one jP]
              ext c; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hc, hvc⟩; exact ⟨⟨fun h ↦ by subst h; linarith, hc⟩, hvc⟩
              · rintro ⟨⟨_, hc⟩, hvc⟩; exact ⟨hc, hvc⟩
            have hA_eq_er : ((A.bundle jA).filter fun c ↦ v c = x) =
                ((A.bundle jA).erase tA).filter fun c ↦ v c = x := by
              ext c; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hc, hvc⟩; exact ⟨⟨fun h ↦ by subst h; linarith, hc⟩, hvc⟩
              · rintro ⟨⟨_, hc⟩, hvc⟩; exact ⟨hc, hvc⟩
            have hidx : i₀.val + (d + 1) = r + 1 := by omega
            rw [hidx, ffdRem_succ, filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (ffdBundle_subset hv'_nn zero_le_one _)),
              remainingBefore_succ A (hr_lt.trans k.isLt), filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (bundle_subset_remainingBefore A jA)),
              hih x hx, hrem_jA, hP_eq_er, hA_eq_er, her_cnt x]
      -- At `d = k.val - i₀.val`: remainder after `k + 1` bins agrees at `w ≤ ft`!
      have hrem_final : ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card =
          ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w).card := by
        have h1 := hphase2 (k.val - i₀.val) (by omega) w hw_ft
        have hidx : i₀.val + (k.val - i₀.val) = k.val := by omega
        rw [hidx, remainingBefore_eq_univ_sdiff A k] at h1
        rw [h1]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hcR, hvc⟩
          have hc_notAk : c ∉ A.bundle k := fun hmem ↦ by
            rw [hAk_eq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hcs
            · linarith
            · rw [Finset.mem_singleton.mp hcs] at hvc; linarith
          have hc_ne : c ≠ cstar := fun h ↦ hc_notAk (h ▸ lastChore_mem v hk_ne)
          exact ⟨⟨hcR, hc_notAk⟩, by dsimp only [v']; rw [Function.update_of_ne hc_ne, hvc]⟩
        · rintro ⟨⟨hcR, hc_notAk⟩, hvc'⟩
          have hc_ne : c ≠ cstar := fun h ↦ hc_notAk (h ▸ lastChore_mem v hk_ne)
          dsimp only [v'] at hvc'; rw [Function.update_of_ne hc_ne] at hvc'
          exact ⟨hcR, hvc'⟩
      -- Subtract from `Finset.univ` (under `v'`) to obtain union count equality!
      have htot_P : (Finset.univ.filter fun c : Fin m ↦ v' c = w).card =
          (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
            fun c ↦ v' c = w).card +
          ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card := by
        have hdisj : Disjoint (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
            fun c ↦ v' c = w) ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w) := by
          refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
          rw [ffdRem_eq_sdiff_biUnion] at h2
          obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
          rw [ffdAlloc_bundle] at hcj
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
            (Finset.mem_biUnion.mpr ⟨j.val, Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), hcj⟩)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_biUnion, ffdRem_eq_sdiff_biUnion, Finset.mem_sdiff, Finset.mem_range,
          not_exists, not_and]
        constructor
        · intro hvc
          by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ P.bundle j
          · exact Or.inl ⟨hex, hvc⟩
          · exact Or.inr ⟨fun r hr hcr ↦ hex ⟨⟨r, lt_of_lt_of_le hr (Nat.succ_le_of_lt k.isLt)⟩,
              Nat.le_of_lt_succ hr, by rwa [ffdAlloc_bundle]⟩, hvc⟩
        · rintro (⟨_, hvc⟩ | ⟨_, hvc⟩) <;> exact hvc
      have htot_A : (Finset.univ.filter fun c : Fin m ↦ v' c = w).card =
          (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
            fun c ↦ v' c = w).card +
          ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w).card := by
        have hdisj : Disjoint (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
            fun c ↦ v' c = w) ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w) := by
          refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
          obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
          have h2' := Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1
          rcases lt_or_eq_of_le (Finset.mem_filter.mp hj).2 with hlt | rfl
          · exact (mem_remainingBefore.mp h2'.1) j hlt hcj
          · exact h2'.2 hcj
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_sdiff, mem_remainingBefore]
        constructor
        · intro hvc
          by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ A.bundle j
          · exact Or.inl ⟨hex, hvc⟩
          · exact Or.inr ⟨⟨fun j hj hcj ↦ hex ⟨j, le_of_lt hj, hcj⟩,
              fun hck ↦ hex ⟨k, le_rfl, hck⟩⟩, hvc⟩
        · rintro (⟨_, hvc⟩ | ⟨_, hvc⟩) <;> exact hvc
      dsimp only [P] at htot_P
      omega

end Papers.arxiv_2411_04391
