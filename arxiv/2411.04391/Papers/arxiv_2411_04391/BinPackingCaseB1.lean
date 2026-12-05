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

public import Papers.arxiv_2411_04391.BinPackingHelpers

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case B Helpers and Subcase `B0` (`arXiv:2411.04391`, §3)

This module provides shared Case B (`2/11 < v x ≤ 1/5`) transition-bin and `A`-bin step lemmas,
and eliminates subcase `B0` (`Kset = ∅`).

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.aBin_gt_step_bound` and `aBin_ge_step_bound`:
  universal `A`-bin count difference bound `|Z ∩ (> t)| - |Y ∩ (> t)| ≤ |K| + |Kbig| + 2|K3| + |N1|`
  for every `t ≤ 1/3`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.card_D_trans_le_one`, `card_D_trans_ge_le_one`,
  `card_Csm_trans_le_one`, `csm_trans_has_three_ge_of_D`: 4-item transition-bin uniqueness lemmas.
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB0`: elimination of Case B when `Kset = ∅`.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### Shared Case B structural and `A`-bin helpers -/

/-- For every `i : Fin ce.kA`, `∑_{z ∈ Zi i} v z - ∑_{y ∈ Yi i} v y < v x`. -/
theorem sum_Zi_sub_sum_Yi_lt (ce : MinBinPackingCE) (i : Fin ce.kA) :
    (∑ z ∈ ce.Zi i, ce.v z) - (∑ y ∈ ce.Yi i, ce.v y) < ce.v ce.x := by
  have hB : 1 - ce.v ce.x < ce.v (ce.aItem i) + ∑ y ∈ ce.Yi i, ce.v y := by
    have hgt := ce.B_cost_gt ⟨i.val, i.isLt.trans ce.kA_lt_n⟩
    rw [bundleCost_eq_sum] at hgt
    have hBi : ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ = insert (ce.aItem i) (ce.Yi i) := by
      ext u; simp only [Finset.mem_insert, ce.mem_Yi]
      constructor
      · intro hu; by_cases h : u = ce.aItem i
        · exact Or.inl h
        · exact Or.inr ⟨h, hu⟩
      · rintro (rfl | ⟨_, hu⟩)
        · exact ce.aItem_mem_B i
        · exact hu
    have hna : ce.aItem i ∉ ce.Yi i := by simp [ce.mem_Yi]
    rw [hBi, Finset.sum_insert hna] at hgt
    exact hgt
  have hO : ce.v (ce.aItem i) + ∑ z ∈ ce.Zi i, ce.v z ≤ 1 := by
    have hle := ce.hO_cost (ce.optIdxOfA i)
    rw [bundleCost_eq_sum] at hle
    have hOi : ce.O.bundle (ce.optIdxOfA i) = insert (ce.aItem i) (ce.Zi i) := by
      ext u; simp only [Finset.mem_insert, ce.mem_Zi]
      constructor
      · intro hu; by_cases h : u = ce.aItem i
        · exact Or.inl h
        · exact Or.inr ⟨h, hu⟩
      · rintro (rfl | ⟨_, hu⟩)
        · exact ce.aItem_mem_optOfA i
        · exact hu
    have hna : ce.aItem i ∉ ce.Zi i := by simp [ce.mem_Zi]
    rw [hOi, Finset.sum_insert hna] at hle
    exact hle
  linarith

/-- Sharp `A`-bin cost difference: `∑ Z - ∑ Y ≤ v x * (|K| + |K3| + |N1|) + (1/6) * |Kbig|`. -/
theorem sum_Z_sub_sum_Y_le_sharp (ce : MinBinPackingCE) :
    (∑ z ∈ ce.Zset, ce.v z) - (∑ y ∈ ce.Yset, ce.v y) ≤
    ce.v ce.x * ((ce.Kset.card : ℝ) + (ce.K3set.card : ℝ) + (ce.N1set.card : ℝ)) +
    (1 / 6 : ℝ) * (ce.KbigSet.card : ℝ) := by
  classical
  rw [ce.Zset_eq_biUnion, ce.Yset_eq_biUnion,
    Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij),
    Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij), ← Finset.sum_sub_distrib]
  have hper : ∀ i : Fin ce.kA,
      (∑ z ∈ ce.Zi i, ce.v z) - (∑ y ∈ ce.Yi i, ce.v y) ≤
      if i ∈ ce.KbigSet then (1 / 6 : ℝ) else ce.v ce.x := by
    intro i
    split_ifs with hKb
    · obtain ⟨hY1, _, y, hyY, hy3⟩ := ce.mem_KbigSet.mp hKb
      have hO : ce.v (ce.aItem i) + ∑ z ∈ ce.Zi i, ce.v z ≤ 1 := by
        have hle := ce.hO_cost (ce.optIdxOfA i); rw [bundleCost_eq_sum] at hle
        have hOi : ce.O.bundle (ce.optIdxOfA i) = insert (ce.aItem i) (ce.Zi i) := by
          ext u; simp only [Finset.mem_insert, ce.mem_Zi]
          exact ⟨fun hu ↦ if h : u = ce.aItem i then Or.inl h else Or.inr ⟨h, hu⟩,
            fun h ↦ h.elim (fun heq ↦ heq ▸ ce.aItem_mem_optOfA i) (fun ⟨_, hu⟩ ↦ hu)⟩
        rw [hOi, Finset.sum_insert (by simp [ce.mem_Zi])] at hle; exact hle
      have hYge : (1 / 3 : ℝ) < ∑ u ∈ ce.Yi i, ce.v u := by
        obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hY1
        have heq : y = y' := Finset.mem_singleton.mp (hy' ▸ hyY)
        rw [hy', ← heq, Finset.sum_singleton]; exact hy3
      linarith [ce.half_lt_v_aItem i]
    · exact (ce.sum_Zi_sub_sum_Yi_lt i).le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  have hsplit : ∑ i : Fin ce.kA, (if i ∈ ce.KbigSet then (1 / 6 : ℝ) else ce.v ce.x) =
      (1 / 6 : ℝ) * (ce.KbigSet.card : ℝ) +
      ce.v ce.x * ((ce.kA : ℝ) - (ce.KbigSet.card : ℝ)) := by
    have hrewrite : ∀ i : Fin ce.kA,
        (if i ∈ ce.KbigSet then (1 / 6 : ℝ) else ce.v ce.x) =
        ce.v ce.x + (if i ∈ ce.KbigSet then ((1 / 6 : ℝ) - ce.v ce.x) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_const_real, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    ring
  have hpart : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
      (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
  rw [hpart] at hsplit
  linarith

/-- For any `r ∈ Kset` and any `y ∈ Yi r`, every `z ∈ Zi r` satisfies `v z < v y`. -/
theorem mem_Zi_lt_of_Kset (ce : MinBinPackingCE) {r : Fin ce.kA} (hr : r ∈ ce.Kset)
    {y : Fin ce.m} (hy : y ∈ ce.Yi r) {z : Fin ce.m} (hz : z ∈ ce.Zi r) :
    ce.v z < ce.v y := by
  obtain ⟨hY1, hZ2, _⟩ := ce.mem_Kset.mp hr
  have hYeq : ce.Yi r = {y} := by
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hY1
    have heq : y = y' := Finset.mem_singleton.mp (hy' ▸ hy)
    rw [hy', heq]
  have hlt := ce.sum_Zi_sub_sum_Yi_lt r
  rw [hYeq, Finset.sum_singleton] at hlt
  have hrem : ((ce.Zi r).erase z).card = 1 := by
    have := Finset.card_erase_add_one hz; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
  rw [← Finset.insert_erase hz, Finset.sum_insert (Finset.notMem_erase _ _), hw,
    Finset.sum_singleton] at hlt
  linarith [ce.hx_min w]

/-- Universal `A`-bin count difference bound for strict thresholds `t ≤ 1/3`:
`|Z ∩ (> t)| - |Y ∩ (> t)| ≤ |K| + |Kbig| + 2|K3| + |N1|`. -/
theorem aBin_gt_step_bound (ce : MinBinPackingCE) {t : ℝ} (ht : t ≤ 1 / 3) :
    ((ce.Zset.filter fun z ↦ t < ce.v z).card : ℝ) -
    ((ce.Yset.filter fun y ↦ t < ce.v y).card : ℝ) ≤
    (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) + 2 * (ce.K3set.card : ℝ) + (ce.N1set.card : ℝ) := by
  classical
  have hZ : (ce.Zset.filter fun z ↦ t < ce.v z).card =
      ∑ i : Fin ce.kA, ((ce.Zi i).filter fun z ↦ t < ce.v z).card := by
    have hEq : ce.Zset.filter (fun z ↦ t < ce.v z) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Zi i).filter fun z ↦ t < ce.v z := by
      ext u; simp [ce.mem_Zset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hY : (ce.Yset.filter fun y ↦ t < ce.v y).card =
      ∑ i : Fin ce.kA, ((ce.Yi i).filter fun y ↦ t < ce.v y).card := by
    have hEq : ce.Yset.filter (fun y ↦ t < ce.v y) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Yi i).filter fun y ↦ t < ce.v y := by
      ext u; simp [ce.mem_Yset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hZ, hY]; push_cast; rw [← Finset.sum_sub_distrib]
  have hper : ∀ i : Fin ce.kA,
      (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) -
      (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) ≤
      (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
      (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
    intro i
    have hY1 := ce.one_le_card_Yi i; have hY2 := ce.card_Yi_le_two i
    have hZ1 := ce.one_le_card_Zi i; have hZ2 := ce.card_Zi_le_two i
    have hZle : ((ce.Zi i).filter fun z ↦ t < ce.v z).card ≤ (ce.Zi i).card :=
      Finset.card_filter_le _ _
    by_cases hN1 : (ce.Zi i).card = 1
    · have hi : i ∈ ce.N1set := ce.mem_N1set.mpr hN1
      have h1 : (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) ≤ 1 := by
        exact_mod_cast hZle.trans hN1.le
      have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) := Nat.cast_nonneg _
      have hr : (1 : ℝ) ≤ (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
          (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
        simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    · have hZc2 : (ce.Zi i).card = 2 := by omega
      by_cases hYc2 : (ce.Yi i).card = 2
      · have hi : i ∈ ce.K3set := ce.mem_K3set.mpr ⟨hYc2, hZc2⟩
        have h2 : (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) ≤ 2 := by
          exact_mod_cast hZle.trans hZc2.le
        have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) := Nat.cast_nonneg _
        have hr : (2 : ℝ) ≤
          (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
            (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
          simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      · have hYc1 : (ce.Yi i).card = 1 := by omega
        by_cases hbig : ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y
        · have hi : i ∈ ce.KbigSet := ce.mem_KbigSet.mpr ⟨hYc1, hZc2, hbig⟩
          obtain ⟨y, hyY, hy3⟩ := hbig
          have hYpos : 1 ≤ ((ce.Yi i).filter fun y ↦ t < ce.v y).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, lt_of_le_of_lt ht hy3⟩⟩
          have h1 : (1 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) := by
            exact_mod_cast hYpos
          have h2 : (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) ≤ 2 := by
            exact_mod_cast hZle.trans hZc2.le
          have hr : (1 : ℝ) ≤
            (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
              (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
            simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
          linarith
        · push Not at hbig
          have hi : i ∈ ce.Kset := ce.mem_Kset.mpr ⟨hYc1, hZc2, hbig⟩
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hYc1
          have hyY : y ∈ ce.Yi i := hy_eq ▸ Finset.mem_singleton_self y
          have hdiff : (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) -
              (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) ≤ 1 := by
            by_cases hyt : t < ce.v y
            · have hYpos : 1 ≤ ((ce.Yi i).filter fun y ↦ t < ce.v y).card :=
                Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hyt⟩⟩
              have h1 : (1 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) := by
                exact_mod_cast hYpos
              have h2 : (((ce.Zi i).filter fun z ↦ t < ce.v z).card : ℝ) ≤ 2 := by
                exact_mod_cast hZle.trans hZc2.le
              linarith
            · have hZ0 : ((ce.Zi i).filter fun z ↦ t < ce.v z).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro z hz; push Not; linarith [ce.mem_Zi_lt_of_Kset hi hyY hz]
              rw [hZ0, Nat.cast_zero]
              have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t < ce.v y).card : ℝ) :=
                Nat.cast_nonneg _
              linarith
          have hr : (1 : ℝ) ≤
            (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
              (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
            simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
          linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  simp only [Finset.sum_add_distrib, sum_ite_const_real, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hsum
  linarith

/-- Universal `A`-bin count difference bound for non-strict thresholds `t ≤ 1/3`:
`|Z ∩ (≥ t)| - |Y ∩ (≥ t)| ≤ |K| + |Kbig| + 2|K3| + |N1|`. -/
theorem aBin_ge_step_bound (ce : MinBinPackingCE) {t : ℝ} (ht : t ≤ 1 / 3) :
    ((ce.Zset.filter fun z ↦ t ≤ ce.v z).card : ℝ) -
    ((ce.Yset.filter fun y ↦ t ≤ ce.v y).card : ℝ) ≤
    (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) + 2 * (ce.K3set.card : ℝ) + (ce.N1set.card : ℝ) := by
  classical
  have hZ : (ce.Zset.filter fun z ↦ t ≤ ce.v z).card =
      ∑ i : Fin ce.kA, ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card := by
    have hEq : ce.Zset.filter (fun z ↦ t ≤ ce.v z) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Zi i).filter fun z ↦ t ≤ ce.v z := by
      ext u; simp [ce.mem_Zset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hY : (ce.Yset.filter fun y ↦ t ≤ ce.v y).card =
      ∑ i : Fin ce.kA, ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card := by
    have hEq : ce.Yset.filter (fun y ↦ t ≤ ce.v y) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦ (ce.Yi i).filter fun y ↦ t ≤ ce.v y := by
      ext u; simp [ce.mem_Yset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hZ, hY]; push_cast; rw [← Finset.sum_sub_distrib]
  have hper : ∀ i : Fin ce.kA,
      (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) -
      (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) ≤
      (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
      (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
    intro i
    have hY1 := ce.one_le_card_Yi i; have hY2 := ce.card_Yi_le_two i
    have hZ1 := ce.one_le_card_Zi i; have hZ2 := ce.card_Zi_le_two i
    have hZle : ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card ≤ (ce.Zi i).card :=
      Finset.card_filter_le _ _
    by_cases hN1 : (ce.Zi i).card = 1
    · have hi : i ∈ ce.N1set := ce.mem_N1set.mpr hN1
      have h1 : (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) ≤ 1 := by
        exact_mod_cast hZle.trans hN1.le
      have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) := Nat.cast_nonneg _
      have hr : (1 : ℝ) ≤ (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
          (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
        simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    · have hZc2 : (ce.Zi i).card = 2 := by omega
      by_cases hYc2 : (ce.Yi i).card = 2
      · have hi : i ∈ ce.K3set := ce.mem_K3set.mpr ⟨hYc2, hZc2⟩
        have h2 : (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) ≤ 2 := by
          exact_mod_cast hZle.trans hZc2.le
        have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) := Nat.cast_nonneg _
        have hr : (2 : ℝ) ≤
          (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
            (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
          simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      · have hYc1 : (ce.Yi i).card = 1 := by omega
        by_cases hbig : ∃ y ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v y
        · have hi : i ∈ ce.KbigSet := ce.mem_KbigSet.mpr ⟨hYc1, hZc2, hbig⟩
          obtain ⟨y, hyY, hy3⟩ := hbig
          have hYpos : 1 ≤ ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, le_of_lt (lt_of_le_of_lt ht hy3)⟩⟩
          have h1 : (1 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) := by
            exact_mod_cast hYpos
          have h2 : (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) ≤ 2 := by
            exact_mod_cast hZle.trans hZc2.le
          have hr : (1 : ℝ) ≤
            (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
              (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
            simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
          linarith
        · push Not at hbig
          have hi : i ∈ ce.Kset := ce.mem_Kset.mpr ⟨hYc1, hZc2, hbig⟩
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hYc1
          have hyY : y ∈ ce.Yi i := hy_eq ▸ Finset.mem_singleton_self y
          have hdiff : (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) -
              (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) ≤ 1 := by
            by_cases hyt : t ≤ ce.v y
            · have hYpos : 1 ≤ ((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card :=
                Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hyt⟩⟩
              have h1 : (1 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) := by
                exact_mod_cast hYpos
              have h2 : (((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card : ℝ) ≤ 2 := by
                exact_mod_cast hZle.trans hZc2.le
              linarith
            · have hZ0 : ((ce.Zi i).filter fun z ↦ t ≤ ce.v z).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro z hz; push Not; linarith [ce.mem_Zi_lt_of_Kset hi hyY hz]
              rw [hZ0, Nat.cast_zero]
              have h0 : (0 : ℝ) ≤ (((ce.Yi i).filter fun y ↦ t ≤ ce.v y).card : ℝ) :=
                Nat.cast_nonneg _
              linarith
          have hr : (1 : ℝ) ≤
            (if i ∈ ce.Kset then (1 : ℝ) else 0) + (if i ∈ ce.KbigSet then 1 else 0) +
              (if i ∈ ce.K3set then 2 else 0) + (if i ∈ ce.N1set then 1 else 0) := by
            simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
          linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  simp only [Finset.sum_add_distrib, sum_ite_const_real, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hsum
  linarith

/-- At most one non-`A` FFD bin has all items `≤ 1/4`, at least one item `> t`, and at least one
item `≤ t` (for `(1 - v x) / 4 ≤ t`). -/
theorem card_D_trans_le_one (ce : MinBinPackingCE) {t : ℝ}
    (ht_lo : (1 - ce.v ce.x) / 4 ≤ t) :
    (ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
      (∃ u ∈ ce.B j, t < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ t)).card ≤ 1 := by
  classical
  set P : Fin ce.n → Prop := fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧ (∃ u ∈ ce.B j, t < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ t)
  by_contra h2
  have hgt1 : 1 < (ce.nonAFfdIdx.filter P).card := by dsimp only [P]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨_, hall₁, _, ⟨e₁, he₁B, he₁_le⟩⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨_, hall₂, ⟨d₂, hd₂B, hd₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
  have hd₂_not : ∀ r : Fin ce.n, r ≤ j₁ → d₂ ∉ ce.B r := fun r hr hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hd₂B
  have hrej := ce.ffd_reject_of_later hd₂_not
  have hcard_le3 : ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card ≤ 3 := by
    by_contra h4
    have hge4 : (4 : ℝ) ≤ (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ _)
    have hdisj : Disjoint ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) {e₁} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]; rintro ⟨_, hle⟩; linarith
    have hsub : ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) ∪ {e₁} ⊆ ce.B j₁ :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.singleton_subset_iff.mpr he₁B)
    have hcost := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.B_cost_le j₁)
    rw [bundleCost_union ce.v hdisj, bundleCost_singleton] at hcost
    have hne_f : ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hgt_f : 4 * t < bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) := by
      rw [bundleCost_eq_sum]
      calc 4 * t ≤ (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) * t := by
            nlinarith [ce.cost_le_one ce.x]
        _ = ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, t := by simp
        _ < ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, ce.v d :=
            Finset.sum_lt_sum_of_nonempty hne_f fun d hd ↦
              lt_of_lt_of_le hd₂_gt (Finset.mem_filter.mp hd).2
    linarith [ce.hx_min e₁]
  have hcost_le : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) ≤ 3 / 4 := by
    rw [bundleCost_eq_sum]
    have h3r : (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) ≤ 3 := by
      exact_mod_cast hcard_le3
    calc ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, ce.v d
        ≤ ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hall₁ d (Finset.mem_filter.mp hd).1
      _ = (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) * (1 / 4 : ℝ) := by simp
      _ ≤ 3 / 4 := by linarith
  linarith [hall₂ d₂ hd₂B]

/-- Strict-below / non-strict-above variant of `card_D_trans_le_one` for `(1 - v x) / 4 < t`. -/
theorem card_D_trans_ge_le_one (ce : MinBinPackingCE) {t : ℝ}
    (ht_lo : (1 - ce.v ce.x) / 4 < t) :
    (ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
      (∃ u ∈ ce.B j, t ≤ ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u < t)).card ≤ 1 := by
  classical
  set P : Fin ce.n → Prop := fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧ (∃ u ∈ ce.B j, t ≤ ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u < t)
  by_contra h2
  have hgt1 : 1 < (ce.nonAFfdIdx.filter P).card := by dsimp only [P]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨_, hall₁, _, ⟨e₁, he₁B, he₁_lt⟩⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨_, hall₂, ⟨d₂, hd₂B, hd₂_ge⟩, _⟩ := Finset.mem_filter.mp hj₂
  have hd₂_not : ∀ r : Fin ce.n, r ≤ j₁ → d₂ ∉ ce.B r := fun r hr hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hd₂B
  have hrej := ce.ffd_reject_of_later hd₂_not
  have hcard_le3 : ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card ≤ 3 := by
    by_contra h4
    have hge4 : (4 : ℝ) ≤ (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ _)
    have hdisj : Disjoint ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) {e₁} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]; rintro ⟨_, hle⟩; linarith
    have hsub : ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) ∪ {e₁} ⊆ ce.B j₁ :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.singleton_subset_iff.mpr he₁B)
    have hcost := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.B_cost_le j₁)
    rw [bundleCost_union ce.v hdisj, bundleCost_singleton] at hcost
    have hge_f : 4 * t ≤ bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) := by
      rw [bundleCost_eq_sum]
      calc 4 * t ≤ (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) * t := by
            nlinarith [ce.cost_le_one ce.x]
        _ = ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, t := by simp
        _ ≤ ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, ce.v d :=
            Finset.sum_le_sum fun d hd ↦ hd₂_ge.trans (Finset.mem_filter.mp hd).2
    linarith [ce.hx_min e₁]
  have hcost_le : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) ≤ 3 / 4 := by
    rw [bundleCost_eq_sum]
    have h3r : (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) ≤ 3 := by
      exact_mod_cast hcard_le3
    calc ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, ce.v d
        ≤ ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hall₁ d (Finset.mem_filter.mp hd).1
      _ = (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) * (1 / 4 : ℝ) := by simp
      _ ≤ 3 / 4 := by linarith
  linarith [hall₂ d₂ hd₂B]

/-- At most one non-`A` FFD bin has all items `≤ 1/3`, at least one item `> 1/4`, and at most `2`
items `> 1/4`. -/
theorem card_Csm_trans_le_one (ce : MinBinPackingCE) :
    (ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
      ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2).card ≤ 1 := by
  classical
  set P : Fin ce.n → Prop := fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧ (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
    ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2
  by_contra h2
  have hgt1 : 1 < (ce.nonAFfdIdx.filter P).card := by dsimp only [P]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨_, hall₁, _, hle2⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
  have hc₂_not : ∀ r : Fin ce.n, r ≤ j₁ → c₂ ∉ ce.B r := fun r hr hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hc₂B
  have hrej := ce.ffd_reject_of_later hc₂_not
  have hsub : (ce.B j₁).filter (fun d ↦ ce.v c₂ ≤ ce.v d) ⊆
      (ce.B j₁).filter fun u ↦ (1 / 4 : ℝ) < ce.v u := fun d hd ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
      lt_of_lt_of_le hc₂_gt (Finset.mem_filter.mp hd).2⟩
  have hcard : ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card ≤ 2 :=
    (Finset.card_le_card hsub).trans hle2
  have hcost_le : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d) ≤ 2 / 3 := by
    rw [bundleCost_eq_sum]
    have h2r : (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, ce.v d
        ≤ ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hall₁ d (Finset.mem_filter.mp hd).1
      _ = (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) * (1 / 3 : ℝ) := by simp
      _ ≤ 2 / 3 := by linarith
  linarith [hall₂ c₂ hc₂B]

/-- If a non-`A` FFD bin `j₁` has all items `≤ 1/3` and some item `> 1/4`, and a non-`A` FFD bin
`j₂` has all items `≤ 1/4` and some item `d₂` (`v d₂ ≤ 1/4`), then `j₁ < j₂` and `B j₁` contains
at least `3` items `≥ v d₂`. -/
theorem csm_trans_has_three_ge_of_D (ce : MinBinPackingCE) {j₁ j₂ : Fin ce.n}
    (hall₁ : ∀ u ∈ ce.B j₁, ce.v u ≤ 1 / 3)
    {c₁ : Fin ce.m} (hc₁B : c₁ ∈ ce.B j₁) (hc₁_gt : (1 / 4 : ℝ) < ce.v c₁)
    (hall₂ : ∀ u ∈ ce.B j₂, ce.v u ≤ 1 / 4)
    {d₂ : Fin ce.m} (hd₂B : d₂ ∈ ce.B j₂) :
    j₁ < j₂ ∧ 3 ≤ ((ce.B j₁).filter fun u ↦ ce.v d₂ ≤ ce.v u).card := by
  have hne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith [hall₂ c₁ hc₁B]
  have hlt : j₁ < j₂ := by
    rcases lt_or_gt_of_ne hne with h | hgt
    · exact h
    · exfalso
      have hc₁_not : ∀ r : Fin ce.n, r ≤ j₂ → c₁ ∉ ce.B r := fun r hr hcr ↦
        Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hgt))) hcr hc₁B
      have hrej := ce.ffd_reject_of_later hc₁_not
      have hemp : (ce.B j₂).filter (fun d ↦ ce.v c₁ ≤ ce.v d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d hd; push Not; linarith [hall₂ d hd]
      rw [hemp, bundleCost_empty] at hrej
      linarith [hall₁ c₁ hc₁B]
  refine ⟨hlt, ?_⟩
  by_contra hle2
  have h2 : ((ce.B j₁).filter fun u ↦ ce.v d₂ ≤ ce.v u).card ≤ 2 := by omega
  have hd₂_not : ∀ r : Fin ce.n, r ≤ j₁ → d₂ ∉ ce.B r := fun r hr hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hd₂B
  have hrej := ce.ffd_reject_of_later hd₂_not
  have hcost_le : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d) ≤ 2 / 3 := by
    rw [bundleCost_eq_sum]
    have h2r : (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) ≤ 2 := by exact_mod_cast h2
    calc ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, ce.v d
        ≤ ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d, (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hall₁ d (Finset.mem_filter.mp hd).1
      _ = (((ce.B j₁).filter fun d ↦ ce.v d₂ ≤ ce.v d).card : ℝ) * (1 / 3 : ℝ) := by simp
      _ ≤ 2 / 3 := by linarith
  linarith [hall₂ d₂ hd₂B]

/-- Every `r ∈ Kset` has `v u ≤ v y` for every `y ∈ Yi r` and every non-`A` FFD item `u` with
`v u ≤ 1/3`. -/
theorem kset_y_ge_nonA (ce : MinBinPackingCE) {r : Fin ce.kA} (hr : r ∈ ce.Kset)
    {y : Fin ce.m} (hy : y ∈ ce.Yi r) {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx)
    {u : Fin ce.m} (huB : u ∈ ce.B j) (hu3 : ce.v u ≤ 1 / 3) :
    ce.v u ≤ ce.v y := by
  obtain ⟨hY1, hZ2, _⟩ := ce.mem_Kset.mp hr
  have hYeq : ce.Yi r = {y} := by
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hY1
    have heq : y = y' := Finset.mem_singleton.mp (hy' ▸ hy)
    rw [hy', heq]
  have ha_le : ce.v (ce.aItem r) ≤ 1 - 2 * ce.v ce.x := by
    obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2
    have hz1Z : z₁ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2Z : z₂ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA r) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA r
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (ce.mem_Zi.mp hz1Z).2
        · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hz2Z).2
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
    rw [bundleCost_insert _ (by simp [(ce.mem_Zi.mp hz1Z).1.symm, (ce.mem_Zi.mp hz2Z).1.symm]),
      bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
    linarith [ce.hx_min z₁, ce.hx_min z₂]
  by_contra hlt
  have hlt_j : (⟨r.val, r.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j :=
    Fin.mk_lt_mk.mpr (lt_of_lt_of_le r.isLt (ce.mem_nonAFfdIdx.mp hj))
  have hu_not : ∀ r' : Fin ce.n, r' ≤ ⟨r.val, r.isLt.trans ce.kA_lt_n⟩ → u ∉ ce.B r' :=
    fun r' hr' hmem ↦ Finset.disjoint_left.mp
      (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr' hlt_j))) hmem huB
  have hrej := ce.ffd_reject_of_later hu_not
  have hfilt_sub : (ce.B ⟨r.val, r.isLt.trans ce.kA_lt_n⟩).filter (fun d ↦ ce.v u ≤ ce.v d) ⊆
      {ce.aItem r} := by
    intro d hd
    obtain ⟨hdB, hdu⟩ := Finset.mem_filter.mp hd
    rw [Finset.mem_singleton]
    by_contra hda
    have hdy : d = y := Finset.mem_singleton.mp (hYeq ▸ ce.mem_Yi.mpr ⟨hda, hdB⟩)
    subst hdy; linarith
  have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
  rw [bundleCost_singleton] at hle
  linarith [ce.two_elevenths_lt_vx]

/-! ### Subcase `B0`: `Kset = ∅` -/

private theorem opt_B0_ok :
    optCheckAll 5 660 100 true
      ![270, 220, 180, 165, 135, 120] ![264, 220, 176, 165, 132, 132]
      ![42, 33, 28, 23, 21, 18]
      ![true, true, true, true, true, false] ![false, false, false, false, false, false] =
        true := by
  decide

private noncomputable def bB0 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 42
  else if (1 / 3 : ℝ) < ce.v u then 33
  else if (1 - x) / 3 < ce.v u then 28
  else if (1 / 4 : ℝ) < ce.v u then 23
  else if (1 - x) / 4 < ce.v u then 21
  else 18

private noncomputable def wB0 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  120 * ce.v u + bB0 ce u

private theorem caseB0_opt_bound (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5) :
    ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, wB0 ce u ≤ 220 := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro k _
  let tag : Fin ce.m → Fin 6 := fun u ↦
    if (1 - x) / 2 < ce.v u then 0
    else if (1 / 3 : ℝ) < ce.v u then 1
    else if (1 - x) / 3 < ce.v u then 2
    else if (1 / 4 : ℝ) < ce.v u then 3
    else if (1 - x) / 4 < ce.v u then 4
    else 5
  let wN : Fin 6 → ℕ := ![42, 33, 28, 23, 21, 18]
  have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 100 := by
    refine optCheckAll_sound opt_B0_ok (by omega) (ce.card_nonAOpt_le_five k)
      (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
      (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
      (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
      (fun _ _ ↦ rfl)
    · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
    · simp only [tag] at hs ⊢
      split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
  have hb_le : ∑ u ∈ ce.O.bundle k, bB0 ce u ≤ 100 := by
    calc ∑ u ∈ ce.O.bundle k, bB0 ce u
        = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [bB0, tag, wN]; split_ifs <;> norm_num
      _ ≤ 100 := by exact_mod_cast hbound
  have hv_le : ∑ u ∈ ce.O.bundle k, ce.v u ≤ 1 := by
    simpa only [bundleCost_eq_sum] using ce.hO_cost k
  simp only [wB0, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

private theorem caseB0_A_bound (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    (hK0 : ce.Kset = ∅) :
    (∑ z ∈ ce.Zset, wB0 ce z) - (∑ y ∈ ce.Yset, wB0 ce y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wB0 ce u - wB0 ce u) ≤
      (220 - 180) * (ce.kA : ℝ) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  simp only [sub_self, Finset.sum_const_zero, add_zero]
  have hb_step : ∀ u : Fin ce.m, bB0 ce u = 18 +
      (if (1 - x) / 4 < ce.v u then (3 : ℝ) else 0) +
      (if (1 / 4 : ℝ) < ce.v u then (2 : ℝ) else 0) +
      (if (1 - x) / 3 < ce.v u then (5 : ℝ) else 0) +
      (if (1 / 3 : ℝ) < ce.v u then (5 : ℝ) else 0) +
      (if (1 - x) / 2 < ce.v u then (9 : ℝ) else 0) := by
    intro u; dsimp only [bB0]
    have hx_eq : ce.v ce.x = x := rfl
    rw [hx_eq]
    by_cases h1 : (1 - x) / 2 < ce.v u
    · have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
      have h3 : (1 - x) / 3 < ce.v u := by linarith
      have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
      have h5 : (1 - x) / 4 < ce.v u := by linarith
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
    · by_cases h2 : (1 / 3 : ℝ) < ce.v u
      · have h3 : (1 - x) / 3 < ce.v u := by linarith
        have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
        have h5 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
      · by_cases h3 : (1 - x) / 3 < ce.v u
        · have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
          have h5 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
        · by_cases h4 : (1 / 4 : ℝ) < ce.v u
          · have h5 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
          · by_cases h5 : (1 - x) / 4 < ce.v u <;>
              simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;> norm_num
  have hsum_b : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, bB0 ce u =
      18 * (S.card : ℝ) +
      3 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
      2 * ((S.filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) +
      5 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
      5 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
      9 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
    intro S
    simp_rw [hb_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
    ring
  have hdom1 : ((ce.Zset.filter fun z ↦ (1 / 4 : ℝ) < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 / 4 : ℝ) < ce.v y).card : ℝ) := by
    exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl
  have hdom2 : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
    exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
  have hdom3 : ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) := by
    exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 3 : ℝ)) (by norm_num)
  have hdom4 : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
    exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
  have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
  have hY13 : (ce.KbigSet.card : ℝ) - (ce.N1set.card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
      ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
    exact_mod_cast ce.card_Y_gt_third_sub_Z_ge
  have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
      (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
  have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
      (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
  have hv_diff := ce.sum_Z_sub_sum_Y_le_sharp
  have hK0r : (ce.Kset.card : ℝ) = 0 := by simp [hK0]
  have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wB0 ce u =
      120 * (∑ u ∈ S, ce.v u) + ∑ u ∈ S, bB0 ce u := fun S ↦ by
    simp only [wB0, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hN1_nn : (0 : ℝ) ≤ (ce.N1set.card : ℝ) := Nat.cast_nonneg _
  have hK3_nn : (0 : ℝ) ≤ (ce.K3set.card : ℝ) := Nat.cast_nonneg _
  rw [hsum_w, hsum_w, hsum_b, hsum_b]
  nlinarith

theorem caseB0 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5) (hK0 : ce.Kset = ∅) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  let b : Fin ce.m → ℝ := bB0 ce
  let w : Fin ce.m → ℝ := wB0 ce
  have hOPT := ce.caseB0_opt_bound hx5
  have hA := ce.caseB0_A_bound hx5 hK0
  -- FFD transition bins: total deficit `≤ 39 < 120 * (2/11) + 18 < w x`!
  let S_hi_lo := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 ∧ (ce.B j).card = 2 ∧
    ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u ∧ ce.v u ≤ (1 - x) / 2
  let S_hi_c := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 ∧ (ce.B j).card = 2 ∧
    ∃ u ∈ ce.B j, ce.v u ≤ 1 / 3
  let S_b3 := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧ (ce.B j).card = 3
  let S_c := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
  let S_csm := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
    ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2 ∧ (ce.B j).card = 4
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hShi_le1 : (S_hi_lo ∪ S_hi_c).card ≤ 1 := by
    have hsub : S_hi_lo ∪ S_hi_c ⊆
        ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 := by
      intro j hj; rcases Finset.mem_union.mp hj with h | h <;>
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
    exact (Finset.card_le_card hsub).trans (ce.card_single_gt_le_one ((1 - x) / 2))
  have hShi_disj : Disjoint S_hi_lo S_hi_c := by
    refine Finset.disjoint_left.mpr fun j h1 h2 ↦ ?_
    obtain ⟨_, hcard1, hc2, ⟨u1, hu1B, hu1_3, hu1_le⟩⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, _, ⟨u2, hu2B, hu2_3⟩⟩ := Finset.mem_filter.mp h2
    obtain ⟨b0, hb_eq⟩ := Finset.card_eq_one.mp hcard1
    have hb_mem : b0 ∈ (ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u :=
      hb_eq ▸ Finset.mem_singleton_self b0
    have hb_gt := (Finset.mem_filter.mp hb_mem).2
    have hbB := (Finset.mem_filter.mp hb_mem).1
    have hbu1 : b0 ≠ u1 := fun h ↦ by subst h; linarith
    have hbu2 : b0 ≠ u2 := fun h ↦ by subst h; linarith
    have hu12 : u1 ≠ u2 := fun h ↦ by subst h; linarith
    have hsub : ({b0, u1, u2} : Finset (Fin ce.m)) ⊆ ce.B j := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hbB
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hu1B
        · exact Finset.mem_singleton.mp hc ▸ hu2B
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hbu1, hbu2]), Finset.card_pair hu12] at this; omega
  have hSb3_le1 : S_b3.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
      (ce.card_single_gt_le_one (1 / 3 : ℝ))
  have hSc_le1 : S_c.card ≤ 1 := ce.card_Cbg_trans_le_one
  have hScsm_le1 : S_csm.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1,
        (Finset.mem_filter.mp hj).2.2.1, (Finset.mem_filter.mp hj).2.2.2.1⟩).trans
      ce.card_Csm_trans_le_one
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hShic_Sb3 : ¬ (S_hi_c.Nonempty ∧ S_b3.Nonempty) := by
    rintro ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
    obtain ⟨hj₁_nA, hhi1, hc2, ⟨u2, hu2B, hu2_3⟩⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨b0, hb_eq⟩ := Finset.card_eq_one.mp hhi1
    have hb_mem : b0 ∈ (ce.B j₁).filter fun u ↦ (1 - x) / 2 < ce.v u :=
      hb_eq ▸ Finset.mem_singleton_self b0
    have hbB := (Finset.mem_filter.mp hb_mem).1; have hb_gt := (Finset.mem_filter.mp hb_mem).2
    have hbu2 : b0 ≠ u2 := fun h ↦ by subst h; linarith
    have hsub_bu : ({b0, u2} : Finset (Fin ce.m)) ⊆ ce.B j₁ := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hbB
      · exact Finset.mem_singleton.mp hc ▸ hu2B
    have hBeq : ce.B j₁ = {b0, u2} :=
      (Finset.eq_of_subset_of_card_le hsub_bu (by rw [Finset.card_pair hbu2]; omega)).symm
    have hj₁_1 : j₁ ∈ ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
      refine Finset.mem_filter.mpr ⟨hj₁_nA, ?_⟩
      rw [hBeq]
      have hEq : ({b0, u2} : Finset _).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) = {b0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · rfl
          · linarith
        · rintro rfl; exact ⟨Or.inl rfl, by linarith⟩
      rw [hEq, Finset.card_singleton]
    have hj₂_1 : j₂ ∈ ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj₂).1, (Finset.mem_filter.mp hj₂).2.1⟩
    have hne : j₁ ≠ j₂ := by
      rintro rfl; have := (Finset.mem_filter.mp hj₂).2.2; omega
    have h2c : 2 ≤ (ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1).card :=
      Finset.one_lt_card.mpr ⟨j₁, hj₁_1, j₂, hj₂_1, hne⟩
    have := ce.card_single_gt_le_one (1 / 3 : ℝ); omega
  have hSb3_has_Cbg : S_c.Nonempty → ∀ j ∈ S_b3,
      ∃ c ∈ ce.B j, (1 - x) / 3 < ce.v c ∧ ce.v c ≤ 1 / 3 := by
    rintro ⟨j₂, hj₂⟩ j hj
    obtain ⟨hj_nA, hB1, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
    obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
    have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
      hb₁_eq ▸ Finset.mem_singleton_self b₁
    have hb₁B := (Finset.mem_filter.mp hb₁_mem).1; have hb₁_gt := (Finset.mem_filter.mp hb₁_mem).2
    have hne : j ≠ j₂ := fun h ↦ by subst h; linarith [hall₂ b₁ hb₁B]
    have hlt : j < j₂ := by
      rcases lt_or_gt_of_ne hne with h | hgt
      · exact h
      · exfalso
        have hb₁_not : ∀ r : Fin ce.n, r ≤ j₂ → b₁ ∉ ce.B r := fun r hr hcr ↦
          Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hgt))) hcr hb₁B
        have hrej := ce.ffd_reject_of_later hb₁_not
        have hemp : (ce.B j₂).filter (fun d ↦ ce.v b₁ ≤ ce.v d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro d hd; push Not; linarith [hall₂ d hd]
        rw [hemp, bundleCost_empty] at hrej; linarith [ce.mem_nonAFfd_le_half hj_nA hb₁B]
    have hc₂_not : ∀ r : Fin ce.n, r ≤ j → c₂ ∉ ce.B r := fun r hr hcr ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hc₂B
    have hrej := ce.ffd_reject_of_later hc₂_not
    by_contra hno; push Not at hno
    have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v c₂ ≤ ce.v d) ⊆ {b₁} := by
      intro d hd; obtain ⟨hdB, hdc⟩ := Finset.mem_filter.mp hd
      by_cases hd3 : (1 / 3 : ℝ) < ce.v d
      · rw [← hb₁_eq]; exact Finset.mem_filter.mpr ⟨hdB, hd3⟩
      · linarith [hno d hdB (lt_of_lt_of_le hc₂_gt hdc)]
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle; linarith [ce.mem_nonAFfd_le_half hj_nA hb₁B, hall₂ c₂ hc₂B]
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi_lo then (9 : ℝ) else 0) + (if j ∈ S_hi_c then 14 else 0) +
    (if j ∈ S_b3 then (if S_c.Nonempty then 5 else 12) else 0) +
    (if j ∈ S_c then 15 else 0) +
    (if j ∈ S_csm then (if S_d.Nonempty then 1 else 7) else 0) +
    (if j ∈ S_d then 9 else 0)
  have hd_s1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi_lo then (9 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd_s2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi_c then (14 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd_s3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_b3 then (if S_c.Nonempty then (5 : ℝ) else 12) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd_s4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_c then (15 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd_s5 : ∀ j, (0 : ℝ) ≤ if j ∈ S_csm then (if S_d.Nonempty then (1 : ℝ) else 7) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd_s6 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (9 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hb_ge18 : ∀ u : Fin ce.m, 18 ≤ b u := fun u ↦ by dsimp only [b, bB0]; split_ifs <;> norm_num
  have hb_ge21 : ∀ u : Fin ce.m, (1 - x) / 4 < ce.v u → 21 ≤ b u := fun u hu ↦ by
    dsimp only [b, bB0]; split_ifs <;> linarith
  have hb_ge23 : ∀ u : Fin ce.m, (1 / 4 : ℝ) < ce.v u → 23 ≤ b u := fun u hu ↦ by
    dsimp only [b, bB0]; split_ifs <;> linarith
  have hb_ge28 : ∀ u : Fin ce.m, (1 - x) / 3 < ce.v u → 28 ≤ b u := fun u hu ↦ by
    dsimp only [b, bB0]; split_ifs <;> linarith
  have hb_ge33 : ∀ u : Fin ce.m, (1 / 3 : ℝ) < ce.v u → 33 ≤ b u := fun u hu ↦ by
    dsimp only [b, bB0]; split_ifs <;> linarith
  have hb_eq42 : ∀ u : Fin ce.m, (1 - x) / 2 < ce.v u → b u = 42 := fun u hu ↦ by
    dsimp only [b, bB0]; split_ifs <;> linarith
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hw_eq : ∑ u ∈ ce.B j, w u = 120 * (∑ u ∈ ce.B j, ce.v u) + ∑ u ∈ ce.B j, b u := by
      simp only [w, wB0, b, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h120 : (96 : ℝ) ≤ 120 * ∑ u ∈ ce.B j, ce.v u := by linarith
    have hd_nn : 0 ≤ d_bin j := by
      dsimp only [d_bin]; linarith [hd_s1 j, hd_s2 j, hd_s3 j, hd_s4 j, hd_s5 j, hd_s6 j]
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hb90 : 90 ≤ ∑ u ∈ ce.B j, b u := by
        calc (90 : ℝ) ≤ ((ce.B j).card : ℝ) * 18 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (18 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, b u := Finset.sum_le_sum fun u _ ↦ hb_ge18 u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
        · obtain ⟨u₀, hu₀B, hu₀_gt⟩ := hB
          have hcer : ((ce.B j).erase u₀).card = 3 := by
            have := Finset.card_erase_add_one hu₀B; omega
          have hb87 : 87 ≤ ∑ u ∈ ce.B j, b u := by
            rw [← Finset.insert_erase hu₀B, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hw0 : 33 ≤ b u₀ := hb_ge33 u₀ hu₀_gt
            have hrest : 54 ≤ ∑ u ∈ (ce.B j).erase u₀, b u := by
              calc (54 : ℝ) = ∑ _u ∈ (ce.B j).erase u₀, (18 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ u ∈ (ce.B j).erase u₀, b u := Finset.sum_le_sum fun u _ ↦ hb_ge18 u
            linarith
          linarith
        · push Not at hB
          by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
          · by_cases h3c : 3 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
            · have hb87 : 87 ≤ ∑ u ∈ ce.B j, b u := by
                have hstep : ∀ u : Fin ce.m, 18 + (if (1 / 4 : ℝ) < ce.v u then (5 : ℝ) else 0) ≤
                    b u := fun u ↦ by
                  split_ifs with h
                  · linarith [hb_ge23 u h]
                  · linarith [hb_ge18 u]
                have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real,
                  h4] at hsum
                have h3r : (3 : ℝ) ≤ (((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) := by
                  exact_mod_cast h3c
                push_cast at hsum; linarith
              linarith
            · have hj_csm : j ∈ S_csm := Finset.mem_filter.mpr ⟨hj, hB, hCsm, by omega, h4⟩
              by_cases hSd_ne : S_d.Nonempty
              · obtain ⟨j₂, hj₂⟩ := hSd_ne
                obtain ⟨_, hall₂, ⟨d₂, hd₂B, hd₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
                obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
                have h3ge := (ce.csm_trans_has_three_ge_of_D hB hc₁B hc₁_gt hall₂ hd₂B).2
                have h3D : 3 ≤ ((ce.B j).filter fun u ↦ (1 - x) / 4 < ce.v u).card :=
                  h3ge.trans (Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp hu).1,
                      lt_of_lt_of_le hd₂_gt (Finset.mem_filter.mp hu).2⟩)
                have hb83 : 83 ≤ ∑ u ∈ ce.B j, b u := by
                  have hstep : ∀ u : Fin ce.m, 18 + (if (1 - x) / 4 < ce.v u then (3 : ℝ) else 0) +
                      (if (1 / 4 : ℝ) < ce.v u then (2 : ℝ) else 0) ≤ b u := fun u ↦ by
                    split_ifs with hu1 hu2 hu3
                    · linarith [hb_ge23 u hu2]
                    · linarith [hb_ge21 u hu1]
                    · linarith [hb_ge23 u hu3]
                    · linarith [hb_ge18 u]
                  have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
                  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                    sum_ite_const_real] at hsum
                  have h1c : (1 : ℝ) ≤
                    (((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) := by
                    exact_mod_cast (Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨hc₁B, hc₁_gt⟩⟩)
                  have h3r : (3 : ℝ) ≤
                    (((ce.B j).filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) := by
                    exact_mod_cast h3D
                  rw [h4] at hsum; push_cast at hsum; linarith
                have hd1 : 1 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_csm, show S_d.Nonempty from ⟨j₂, hj₂⟩,
                    ↓reduceIte]
                  linarith [hd_s1 j, hd_s2 j, hd_s3 j, hd_s4 j, hd_s6 j]
                linarith
              · obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
                have hcer : ((ce.B j).erase c₁).card = 3 := by
                  have := Finset.card_erase_add_one hc₁B; omega
                have hb77 : 77 ≤ ∑ u ∈ ce.B j, b u := by
                  rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hw1 : 23 ≤ b c₁ := hb_ge23 c₁ hc₁_gt
                  have hrest : 54 ≤ ∑ u ∈ (ce.B j).erase c₁, b u := by
                    calc (54 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (18 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ u ∈ (ce.B j).erase c₁, b u := Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                  linarith
                have hd7 : 7 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_csm, hSd_ne, ↓reduceIte]
                  linarith [hd_s1 j, hd_s2 j, hd_s3 j, hd_s4 j, hd_s6 j]
                linarith
          · push Not at hCsm
            have hexD : ∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u := by
              by_contra hno; push Not at hno
              have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) := Finset.sum_le_sum hno
                  _ = 1 - x := by simp [h4]; ring
              linarith
            by_cases hexE : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4
            · have hj_d : j ∈ S_d := Finset.mem_filter.mpr ⟨hj, hCsm, hexD, hexE⟩
              obtain ⟨d₁, hd₁B, hd₁_gt⟩ := hexD
              have hcer : ((ce.B j).erase d₁).card = 3 := by
                have := Finset.card_erase_add_one hd₁B; omega
              have hb75 : 75 ≤ ∑ u ∈ ce.B j, b u := by
                rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : 21 ≤ b d₁ := hb_ge21 d₁ hd₁_gt
                have hrest : 54 ≤ ∑ u ∈ (ce.B j).erase d₁, b u := by
                  calc (54 : ℝ) = ∑ _u ∈ (ce.B j).erase d₁, (18 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase d₁, b u := Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                linarith
              have hd9 : 9 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]
                linarith [hd_s1 j, hd_s2 j, hd_s3 j, hd_s4 j, hd_s5 j]
              linarith
            · push Not at hexE
              have hb84 : 84 ≤ ∑ u ∈ ce.B j, b u := by
                calc (84 : ℝ) = ∑ _u ∈ ce.B j, (21 : ℝ) := by simp [h4]; ring
                  _ ≤ ∑ u ∈ ce.B j, b u := Finset.sum_le_sum fun u hu ↦ hb_ge21 u (hexE u hu)
              linarith
      · by_cases h3 : (ce.B j).card = 3
        · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
          · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
            · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
                ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
              have hb₁B := (Finset.mem_filter.mp hb₁).1; have hb₂B := (Finset.mem_filter.mp hb₂).1
              have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
              have hb84 : 84 ≤ ∑ u ∈ ce.B j, b u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : 33 ≤ b b₁ := hb_ge33 b₁ (Finset.mem_filter.mp hb₁).2
                have hw2 : 33 ≤ b b₂ := hb_ge33 b₂ (Finset.mem_filter.mp hb₂).2
                have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
                  have := Finset.card_erase_add_one hb₁B
                  have := Finset.card_erase_add_one hb₂_er; omega
                have hrest : 18 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, b u := by
                  calc (18 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase b₂, (18 : ℝ) := by simp [hcer2]
                    _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, b u :=
                        Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                linarith
              linarith
            · have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
                obtain ⟨u, huB, hu3⟩ := hB
                have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu3⟩⟩
                omega
              have hj_Sb3 : j ∈ S_b3 := Finset.mem_filter.mpr ⟨hj, hB1, h3⟩
              obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
              have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
                hb₁_eq ▸ Finset.mem_singleton_self b₁
              have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
              have hb₁_gt := (Finset.mem_filter.mp hb₁_mem).2
              have hcer : ((ce.B j).erase b₁).card = 2 := by
                have := Finset.card_erase_add_one hb₁B; omega
              by_cases hSc_ne : S_c.Nonempty
              · obtain ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩ := hSb3_has_Cbg hSc_ne j hj_Sb3
                have hne_bc : b₁ ≠ c₁ := fun h ↦ by subst h; linarith
                have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hne_bc.symm, hc₁B⟩
                have hb79 : 79 ≤ ∑ u ∈ ce.B j, b u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hw1 : 33 ≤ b b₁ := hb_ge33 b₁ hb₁_gt
                  have hw2 : 28 ≤ b c₁ := hb_ge28 c₁ hc₁_gt
                  have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
                    have := Finset.card_erase_add_one hc₁_er; omega
                  have hrest : 18 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, b u := by
                    calc (18 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase c₁, (18 : ℝ) := by simp [hcer2]
                      _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, b u :=
                          Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                  linarith
                have hd5 : 5 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_Sb3, hSc_ne, ↓reduceIte]
                  linarith [hd_s1 j, hd_s2 j, hd_s4 j, hd_s5 j, hd_s6 j]
                linarith
              · have hb72 : 72 ≤ ∑ u ∈ ce.B j, b u := by
                  by_cases hb1_hi : (1 - x) / 2 < ce.v b₁
                  · rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hw1 : b b₁ = 42 := hb_eq42 b₁ hb1_hi
                    have hrest : 36 ≤ ∑ u ∈ (ce.B j).erase b₁, b u := by
                      calc (36 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (18 : ℝ) := by simp [hcer]; ring
                        _ ≤ ∑ u ∈ (ce.B j).erase b₁, b u := Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                    linarith
                  · have hexD : ∃ u ∈ (ce.B j).erase b₁, (1 - x) / 4 < ce.v u := by
                      by_contra hno; push Not at hno
                      have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                        rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                        have hrest : ∑ u ∈ (ce.B j).erase b₁, ce.v u ≤ (1 - x) / 2 := by
                          calc ∑ u ∈ (ce.B j).erase b₁, ce.v u
                              ≤ ∑ _u ∈ (ce.B j).erase b₁, ((1 - x) / 4) := Finset.sum_le_sum hno
                            _ = (1 - x) / 2 := by simp [hcer]; ring
                        linarith
                      linarith
                    obtain ⟨d₁, hd₁_er, hd₁_gt⟩ := hexD
                    rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                      ← Finset.insert_erase hd₁_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hw1 : 33 ≤ b b₁ := hb_ge33 b₁ hb₁_gt
                    have hw2 : 21 ≤ b d₁ := hb_ge21 d₁ hd₁_gt
                    have hcer2 : (((ce.B j).erase b₁).erase d₁).card = 1 := by
                      have := Finset.card_erase_add_one hd₁_er; omega
                    have hrest : 18 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase d₁, b u := by
                      calc (18 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase d₁, (18 : ℝ) := by
                            simp [hcer2]
                        _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase d₁, b u :=
                            Finset.sum_le_sum fun u _ ↦ hb_ge18 u
                    linarith
                have hd12 : 12 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_Sb3, hSc_ne, ↓reduceIte]
                  linarith [hd_s1 j, hd_s2 j, hd_s4 j, hd_s5 j, hd_s6 j]
                linarith
          · push Not at hB
            have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
              by_contra hall; push Not at hall
              have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
                  _ = 1 - x := by simp [h3]; ring
              linarith
            by_cases hex_le : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
            · have hj_Sc : j ∈ S_c := Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_le⟩
              obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hex_Cbg
              have hcer : ((ce.B j).erase c₁).card = 2 := by
                have := Finset.card_erase_add_one hc₁B; omega
              obtain ⟨u₁, u₂, hu12, hEreq⟩ := Finset.card_eq_two.mp hcer
              have hsum3 : 1 - x < ce.v c₁ + ce.v u₁ + ce.v u₂ := by
                rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  hEreq, Finset.sum_pair hu12] at hcost_gt; linarith
              have hb69 : 69 ≤ ∑ u ∈ ce.B j, b u := by
                rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  hEreq, Finset.sum_pair hu12]
                have hwc : 28 ≤ b c₁ := hb_ge28 c₁ hc₁_gt
                by_cases h14 : (1 / 4 : ℝ) < ce.v u₁ ∨ (1 / 4 : ℝ) < ce.v u₂
                · rcases h14 with h1 | h2
                  · linarith [hb_ge23 u₁ h1, hb_ge18 u₂]
                  · linarith [hb_ge23 u₂ h2, hb_ge18 u₁]
                · push Not at h14
                  have hD1 : (1 - x) / 4 < ce.v u₁ := by linarith [hB c₁ hc₁B, h14.2]
                  have hD2 : (1 - x) / 4 < ce.v u₂ := by linarith [hB c₁ hc₁B, h14.1]
                  linarith [hb_ge21 u₁ hD1, hb_ge21 u₂ hD2]
              have hd15 : 15 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_Sc, ↓reduceIte]
                linarith [hd_s1 j, hd_s2 j, hd_s3 j, hd_s5 j, hd_s6 j]
              linarith
            · push Not at hex_le
              have hb84 : 84 ≤ ∑ u ∈ ce.B j, b u := by
                calc (84 : ℝ) = ∑ _u ∈ ce.B j, (28 : ℝ) := by simp [h3]; ring
                  _ ≤ ∑ u ∈ ce.B j, b u := Finset.sum_le_sum fun u hu ↦ hb_ge28 u (hex_le u hu)
              linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
          have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
          · have hb84 : 84 ≤ ∑ u ∈ ce.B j, b u := by
              rw [hBeq, Finset.sum_pair hu12]
              linarith [hb_eq42 u₁ hboth.1, hb_eq42 u₂ hboth.2]
            linarith
          · have hcard_hi : ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 := by
              rw [hBeq]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · have h2' : ¬ (1 - x) / 2 < ce.v u₂ := fun h2' ↦ hboth ⟨h1, h2'⟩
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₁} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · rfl
                    · exact (h2' hu).elim
                  · rintro rfl; exact ⟨Or.inl rfl, h1⟩
                rw [hEq, Finset.card_singleton]
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₂} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · exact (h1 hu).elim
                    · rfl
                  · rintro rfl; exact ⟨Or.inr rfl, h2'⟩
                rw [hEq, Finset.card_singleton]
            by_cases hlo : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u ∧ ce.v u ≤ (1 - x) / 2
            · have hj_lo : j ∈ S_hi_lo := Finset.mem_filter.mpr ⟨hj, hcard_hi, hc2, hlo⟩
              have hb75 : 75 ≤ ∑ u ∈ ce.B j, b u := by
                rw [hBeq, Finset.sum_pair hu12]
                obtain ⟨u, huB, hu3, hule⟩ := hlo; rw [hBeq] at huB
                rcases Finset.mem_insert.mp huB with rfl | huB
                · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                  linarith [hb_eq42 u₂ h2', hb_ge33 u hu3]
                · rw [Finset.mem_singleton.mp huB] at hu3 hule
                  have h1' : (1 - x) / 2 < ce.v u₁ := by linarith
                  linarith [hb_eq42 u₁ h1', hb_ge33 u₂ hu3]
              have hd9 : 9 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_lo, ↓reduceIte]
                linarith [hd_s2 j, hd_s3 j, hd_s4 j, hd_s5 j, hd_s6 j]
              linarith
            · have hc_ex : ∃ u ∈ ce.B j, ce.v u ≤ 1 / 3 := by
                push Not at hlo
                by_cases h1 : (1 - x) / 2 < ce.v u₁
                · refine ⟨u₂, hBeq ▸ by simp, ?_⟩
                  by_contra hgt3
                  exact hboth ⟨h1, hlo u₂ (hBeq ▸ by simp) (lt_of_not_ge hgt3)⟩
                · refine ⟨u₁, hBeq ▸ by simp, ?_⟩
                  by_contra hgt3
                  exact hboth ⟨hlo u₁ (hBeq ▸ by simp) (lt_of_not_ge hgt3), by linarith⟩
              have hj_c : j ∈ S_hi_c := Finset.mem_filter.mpr ⟨hj, hcard_hi, hc2, hc_ex⟩
              have hb70 : 70 ≤ ∑ u ∈ ce.B j, b u := by
                rw [hBeq, Finset.sum_pair hu12]
                have hgt1 : (1 - x) / 3 < ce.v u₁ := by linarith
                have hgt2 : (1 - x) / 3 < ce.v u₂ := by linarith
                by_cases h1 : (1 - x) / 2 < ce.v u₁
                · linarith [hb_eq42 u₁ h1, hb_ge28 u₂ hgt2]
                · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                  linarith [hb_eq42 u₂ h2', hb_ge28 u₁ hgt1]
              have hd14 : 14 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_c, ↓reduceIte]
                linarith [hd_s1 j, hd_s3 j, hd_s4 j, hd_s5 j, hd_s6 j]
              linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 39 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        9 * (S_hi_lo.card : ℝ) + 14 * (S_hi_c.card : ℝ) +
        (if S_c.Nonempty then (5 : ℝ) else 12) * (S_b3.card : ℝ) +
        15 * (S_c.card : ℝ) +
        (if S_d.Nonempty then (1 : ℝ) else 7) * (S_csm.card : ℝ) +
        9 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi_lo (Finset.filter_subset _ _), hf S_hi_c (Finset.filter_subset _ _),
        hf S_b3 (Finset.filter_subset _ _), hf S_c (Finset.filter_subset _ _),
        hf S_csm (Finset.filter_subset _ _), hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    rw [Finset.card_union_of_disjoint hShi_disj] at hShi_le1
    have hD_part : (if S_d.Nonempty then (1 : ℝ) else 7) * (S_csm.card : ℝ) +
        9 * (S_d.card : ℝ) ≤ 10 := by
      by_cases hSd_ne : S_d.Nonempty
      · have h1 : (S_csm.card : ℝ) ≤ 1 := by exact_mod_cast hScsm_le1
        have h2 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
        simp only [hSd_ne, ↓reduceIte]; linarith
      · have hSd0 : S_d.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSd_ne)
        have h1 : (S_csm.card : ℝ) ≤ 1 := by exact_mod_cast hScsm_le1
        simp only [hSd_ne, hSd0, Nat.cast_zero, ↓reduceIte]; linarith
    have hBC_part : 9 * (S_hi_lo.card : ℝ) + 14 * (S_hi_c.card : ℝ) +
        (if S_c.Nonempty then (5 : ℝ) else 12) * (S_b3.card : ℝ) + 15 * (S_c.card : ℝ) ≤ 29 := by
      by_cases hSc_ne : S_c.Nonempty
      · have hSc1 : S_c.card = 1 := by have := Finset.card_pos.mpr hSc_ne; omega
        by_cases hShic_ne : S_hi_c.Nonempty
        · have hSb3_0 : S_b3.card = 0 := by
            rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
            exact fun h ↦ hShic_Sb3 ⟨hShic_ne, h⟩
          have h1 : S_hi_c.card = 1 := by have := Finset.card_pos.mpr hShic_ne; omega
          have h0 : S_hi_lo.card = 0 := by omega
          simp only [hSc_ne, hSc1, hSb3_0, h1, h0, Nat.cast_zero, Nat.cast_one, ↓reduceIte]
          norm_num
        · have h0 : S_hi_c.card = 0 := Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hShic_ne)
          have h1 : (S_hi_lo.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S_hi_lo.card ≤ 1)
          have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
          simp only [hSc_ne, hSc1, h0, Nat.cast_zero, Nat.cast_one, ↓reduceIte]; linarith
      · have hSc0 : S_c.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
        by_cases hShic_ne : S_hi_c.Nonempty
        · have hSb3_0 : S_b3.card = 0 := by
            rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
            exact fun h ↦ hShic_Sb3 ⟨hShic_ne, h⟩
          have h1 : S_hi_c.card = 1 := by have := Finset.card_pos.mpr hShic_ne; omega
          have h0 : S_hi_lo.card = 0 := by omega
          simp only [hSc_ne, hSc0, hSb3_0, h1, h0, Nat.cast_zero, Nat.cast_one, ↓reduceIte]
          norm_num
        · have h0 : S_hi_c.card = 0 := Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hShic_ne)
          have h1 : (S_hi_lo.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S_hi_lo.card ≤ 1)
          have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
          simp only [hSc_ne, hSc0, h0, Nat.cast_zero, ↓reduceIte]; linarith
    linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 39 ≤ ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : (39 : ℝ) < w ce.x := by
    have hbx : b ce.x = 18 := by dsimp only [b, bB0]; split_ifs <;> linarith
    simp only [w, wB0, show bB0 ce ce.x = 18 from hbx]; linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 39) (by norm_num) (by norm_num)
    w w hOPT hFFD hA hwx

end MinBinPackingCE

end Papers.arxiv_2411_04391
