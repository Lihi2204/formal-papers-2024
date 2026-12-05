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

public import Papers.arxiv_2411_04391.BinPackingCaseB3

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case B Subcases `B3` and `B4a_hi` (`arXiv:2411.04391`, §3)

This module eliminates Case B (`2/11 < v x ≤ 1/5`, `Kset.Nonempty`) for:
* `caseB3`: `1 / 4 < v y* ≤ (1 - v x) / 3`,
* `caseB4a_hi_or_noT1_noBt2`: `(5 - 8 * v x) / 12 < v y* ≤ 1 / 3` when no `T1` bin and no `bt2`
  bin exist in non-`A` FFD (automatically holds when `v y* ≤ 1 / 2 - v x`).

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB3`: eliminates `1 / 4 < v y* ≤ (1 - v x) / 3`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB4a_hi_or_noT1_noBt2`: eliminates the
  no-`T1`, no-`bt2` subcase.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

private theorem opt_B4a_hi_ok :
    optCheckAll 5 660 220 true
      ![270, 240, 220, 195, 180, 165, 135, 120]
      ![264, 264, 220, 187, 176, 165, 132, 132]
      ![90, 83, 70, 65, 60, 54, 45, 41]
      ![true, true, true, true, true, true, true, false]
      ![false, false, false, false, false, false, false, false] = true := by
  decide

/-! ### Subcase `B4a_hi` & `B4b` with no `T1` and no `bt2` -/

private noncomputable def wFfd_B4a_hi (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if 2 * x < ce.v u then 83
  else if (1 / 3 : ℝ) < ce.v u then 70
  else if (1 - x) / 3 < ce.v u then 60
  else if (1 / 4 : ℝ) < ce.v u then 54
  else if (1 - x) / 4 < ce.v u then 45
  else 41

private theorem caseB4a_hi_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (5 - 8 * ce.v ce.x) / 12 < ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B4a_hi ce u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B4a_hi ce z) - (∑ y ∈ ce.Yset, wFfd_B4a_hi ce y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4a_hi ce u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ)) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro inBand w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 8 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0
      else if 2 * x < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if inBand u then 3
      else if (1 - x) / 3 < ce.v u then 4
      else if (1 / 4 : ℝ) < ce.v u then 5
      else if (1 - x) / 4 < ce.v u then 6
      else 7
    let wN : Fin 8 → ℕ := ![90, 83, 70, 65, 60, 54, 45, 41]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B4a_hi_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
        (fun _ _ ↦ rfl)
      · dsimp only [tag]; split_ifs with h0 h1 h2 h3 h4 h5 h6
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith [h3.1]
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith [ce.hx_min u]
      · dsimp only [tag] at hs ⊢
        split_ifs at hs ⊢ with h0 h1 h2 h3 h4 h5 h6
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith [h3.1]
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · simp at hs
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [w_opt, wFfd_B4a_hi, tag, wN, inBand]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : (1 - x) / 2 < ce.v u
          · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
            simp only [h0, hn, ↓reduceIte]; norm_num
          · by_cases h1 : 2 * x < ce.v u
            · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
                simp only [h0, h1, h2, hn, ↓reduceIte]; norm_num
              · by_cases h3 : ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
                · have h4 : (1 - x) / 3 < ce.v u := by linarith [h3.1]
                  simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
                · by_cases h4 : (1 - x) / 3 < ce.v u
                  · simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
                  · by_cases h5 : (1 / 4 : ℝ) < ce.v u
                    · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
                    · by_cases h6 : (1 - x) / 4 < ce.v u <;>
                        simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · have hw_step : ∀ u : Fin ce.m, wFfd_B4a_hi ce u = 41 +
        (if (1 - x) / 4 < ce.v u then (4 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < ce.v u then (9 : ℝ) else 0) +
        (if (1 - x) / 3 < ce.v u then (6 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if 2 * x < ce.v u then (13 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (7 : ℝ) else 0) := by
      intro u; dsimp only [wFfd_B4a_hi]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : 2 * x < ce.v u := by linarith
        have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h3 : (1 - x) / 3 < ce.v u := by linarith
        have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
        have h5 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
      · by_cases h1 : 2 * x < ce.v u
        · have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
          have h3 : (1 - x) / 3 < ce.v u := by linarith
          have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
          have h5 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
        · by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · have h3 : (1 - x) / 3 < ce.v u := by linarith
            have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
            have h5 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
          · by_cases h3 : (1 - x) / 3 < ce.v u
            · have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
              have h5 : (1 - x) / 4 < ce.v u := by linarith
              simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
            · by_cases h4 : (1 / 4 : ℝ) < ce.v u
              · have h5 : (1 - x) / 4 < ce.v u := by linarith
                simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
              · by_cases h5 : (1 - x) / 4 < ce.v u <;>
                  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte] <;> norm_num
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B4a_hi ce u =
        41 * (S.card : ℝ) +
        4 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
        9 * ((S.filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) +
        6 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        13 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        7 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
    have hdom14 : ((ce.Zset.filter fun z ↦ (1 / 4 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 4 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl
    have hdom_cbg : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
    have hY13 : (ce.KbigSet.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
      exact_mod_cast ce.card_Y_gt_third_sub_Z_ge
    have hdom2x : ((ce.Zset.filter fun z ↦ 2 * x < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ 2 * x < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := 2 * x) (by linarith)
    have hdomHi : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
        (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4a_hi ce u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B4a_hi ce u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B4a_hi ce u - w_opt u = if inBand u then (-5 : ℝ) else 0 := fun u ↦ by
          dsimp only [w_opt]; split_ifs <;> ring
        simp_rw [hrew, sum_ite_const_real]
      rw [Finset.sum_congr rfl hper_k, ← Finset.mul_sum]
    have hKr : (ce.Kset.card : ℝ) ≤ 3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) +
        3 * (ce.N1set.card : ℝ) +
        ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      exact_mod_cast hK_bound
    have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
        (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
    have hK3_nn : (0 : ℝ) ≤ (ce.K3set.card : ℝ) := Nat.cast_nonneg _
    have hN1_nn : (0 : ℝ) ≤ (ce.N1set.card : ℝ) := Nat.cast_nonneg _
    rw [hsum_w, hsum_w, hopt_diff]; linarith

private theorem wFfd_B4a_hi_ge41 (ce : MinBinPackingCE) (u : Fin ce.m) :
    41 ≤ wFfd_B4a_hi ce u := by
  dsimp only [wFfd_B4a_hi]; split_ifs <;> norm_num

private theorem wFfd_B4a_hi_ge45 (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 4 < ce.v u) : 45 ≤ wFfd_B4a_hi ce u := by
  dsimp only [wFfd_B4a_hi]; split_ifs <;> norm_num

private theorem wFfd_B4a_hi_ge54 (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu : (1 / 4 : ℝ) < ce.v u) : 54 ≤ wFfd_B4a_hi ce u := by
  dsimp only [wFfd_B4a_hi]; split_ifs <;> norm_num

private theorem wFfd_B4a_hi_ge60 (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 3 < ce.v u) : 60 ≤ wFfd_B4a_hi ce u := by
  dsimp only [wFfd_B4a_hi]; split_ifs <;> norm_num

private theorem wFfd_B4a_hi_ge83 (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu : 2 * ce.v ce.x < ce.v u) : 83 ≤ wFfd_B4a_hi ce u := by
  dsimp only [wFfd_B4a_hi]; split_ifs <;> norm_num

private theorem wFfd_B4a_hi_eq90 (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 2 < ce.v u) : wFfd_B4a_hi ce u = 90 := by
  dsimp only [wFfd_B4a_hi]; simp only [hu, ↓reduceIte]

private theorem wFfd_B4a_hi_x (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5) :
    wFfd_B4a_hi ce ce.x = 41 := by
  have hx11 : (2 / 11 : ℝ) < ce.v ce.x := ce.two_elevenths_lt_vx
  dsimp only [wFfd_B4a_hi]; split_ifs <;> linarith

private theorem b4a_hi_sb3_has_Cbg (ce : MinBinPackingCE) {j j₂ : Fin ce.n}
    (hj_nA : j ∈ ce.nonAFfdIdx)
    (hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1)
    (hall₂ : ∀ u ∈ ce.B j₂, ce.v u ≤ 1 / 3)
    {c₂ : Fin ce.m} (hc₂B : c₂ ∈ ce.B j₂) (hc₂_gt : (1 - ce.v ce.x) / 3 < ce.v c₂) :
    ∃ c ∈ ce.B j, (1 - ce.v ce.x) / 3 < ce.v c ∧ ce.v c ≤ 1 / 3 := by
  classical
  obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
  have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
    hb₁_eq ▸ Finset.mem_singleton_self b₁
  have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
  have hne : j ≠ j₂ :=
    fun h ↦ by subst h; linarith [hall₂ b₁ hb₁B, (Finset.mem_filter.mp hb₁_mem).2]
  have hlt : j < j₂ := by
    rcases lt_or_gt_of_ne hne with h | hgt
    · exact h
    · exfalso
      have hb₁_not : ∀ r : Fin ce.n, r ≤ j₂ → b₁ ∉ ce.B r := fun r hr hcr ↦
        Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hgt))) hcr hb₁B
      have hrej := ce.ffd_reject_of_later hb₁_not
      have hemp : (ce.B j₂).filter (fun d ↦ ce.v b₁ ≤ ce.v d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d hd; push Not
        linarith [hall₂ d hd, (Finset.mem_filter.mp hb₁_mem).2]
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

theorem caseB4a_hi_or_noT1_noBt2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (5 - 8 * ce.v ce.x) / 12 < ce.v ystar)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnoT1 : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 3 → (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) →
      2 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card)
    (hnoBt2 : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 → ∀ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let w_ffd := wFfd_B4a_hi ce
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ := ce.caseB4a_hi_opt_A hx5 hy_lo hK_bound
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_b3 := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧ (ce.B j).card = 3
  let S_cbg := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
  let S_csm := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
    ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2 ∧ (ce.B j).card = 4
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hShi_le1 : S_hi.card ≤ 1 := ce.card_single_gt_le_one ((1 - x) / 2)
  have hSb3_le1 : S_b3.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
      (ce.card_single_gt_le_one (1 / 3 : ℝ))
  have hScbg_le1 : S_cbg.card ≤ 1 := ce.card_Cbg_trans_le_one
  have hScsm_le1 : S_csm.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1,
        (Finset.mem_filter.mp hj).2.2.1, (Finset.mem_filter.mp hj).2.2.2.1⟩).trans
      ce.card_Csm_trans_le_one
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hSb3_has_Cbg : S_cbg.Nonempty → ∀ j ∈ S_b3,
      ∃ c ∈ ce.B j, (1 - x) / 3 < ce.v c ∧ ce.v c ≤ 1 / 3 := by
    rintro ⟨j₂, hj₂⟩ j hj
    obtain ⟨hj_nA, hB1, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
    exact ce.b4a_hi_sb3_has_Cbg hj_nA hB1 hall₂ hc₂B hc₂_gt
  have hw_ge41 : ∀ u, (41 : ℝ) ≤ w_ffd u := ce.wFfd_B4a_hi_ge41
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4a_hi_ge45 h
  have hw_ge54 : ∀ u, (1 / 4 : ℝ) < ce.v u → 54 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4a_hi_ge54 h
  have hw_ge60 : ∀ u, (1 - x) / 3 < ce.v u → 60 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4a_hi_ge60 h
  have hw_ge83 : ∀ u, 2 * x < ce.v u → 83 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4a_hi_ge83 h
  have hw_eq90 : ∀ u, (1 - x) / 2 < ce.v u → w_ffd u = 90 := fun _ h ↦ ce.wFfd_B4a_hi_eq90 h
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi then (7 : ℝ) else 0) +
    (if j ∈ S_b3 then (if S_cbg.Nonempty then 0 else 11) else 0) +
    (if j ∈ S_cbg then 21 else 0) +
    (if j ∈ S_csm then (if S_d.Nonempty then 0 else 3) else 0) +
    (if j ∈ S_d then 12 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi then (7 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_b3 then (if S_cbg.Nonempty then (0 : ℝ) else 11) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_cbg then (21 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_csm then (if S_d.Nonempty then (0 : ℝ) else 3) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd5 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (12 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j, hd4 j, hd5 j]
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hw205 : 205 ≤ ∑ u ∈ ce.B j, w_ffd u := by
        calc (205 : ℝ) ≤ ((ce.B j).card : ℝ) * 41 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (41 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge41 u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
        · obtain ⟨u, huB, hu3⟩ := hB
          have hcer : ((ce.B j).erase u).card = 3 := by
            have := Finset.card_erase_add_one huB; omega
          have hw206 : 206 ≤ ∑ c ∈ ce.B j, w_ffd c := by
            rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
              calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (41 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge41 c
            linarith [hw_ge83 u (hB_2x j hj u huB hu3)]
          linarith
        · push Not at hB
          by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
          · by_cases h3c : 3 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
            · have hstep : ∀ u : Fin ce.m, 41 + (if (1 / 4 : ℝ) < ce.v u then (13 : ℝ) else 0) ≤
                  w_ffd u := fun u ↦ by
                split_ifs with hu1
                · linarith [hw_ge54 u hu1]
                · linarith [hw_ge41 u]
              have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real,
                h4] at hsum
              have h3r : (3 : ℝ) ≤ (((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) := by
                exact_mod_cast h3c
              push_cast at hsum; linarith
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
                have hstep : ∀ u : Fin ce.m, 41 +
                    (if (1 - x) / 4 < ce.v u then (4 : ℝ) else 0) +
                    (if (1 / 4 : ℝ) < ce.v u then (9 : ℝ) else 0) ≤ w_ffd u := fun u ↦ by
                  split_ifs with hu1 hu2 hu3
                  · linarith [hw_ge54 u hu2]
                  · linarith [hw_ge45 u hu1]
                  · linarith [hw_ge54 u hu3]
                  · linarith [hw_ge41 u]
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
              · obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
                have hcer : ((ce.B j).erase c₁).card = 3 := by
                  have := Finset.card_erase_add_one hc₁B; omega
                have hw177 : 177 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hrest : 123 ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := by
                    calc (123 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (41 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge41 u
                  linarith [hw_ge54 c₁ hc₁_gt]
                have hdb : 3 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_csm, hSd_ne, ↓reduceIte]
                  linarith [hd1 j, hd2 j, hd3 j, hd5 j]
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
              have hw168 : 168 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
                  calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (41 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge41 c
                linarith [hw_ge45 d₁ hd₁_gt]
              have hdb : 12 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]; linarith [hd1 j, hd2 j, hd3 j,
                  hd4 j]
              linarith
            · push Not at hexE
              have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                  _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
              linarith
      · by_cases h3 : (ce.B j).card = 3
        · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
          · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
            · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
                ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
              have hb₁B := (Finset.mem_filter.mp hb₁).1
              have hb₂B := (Finset.mem_filter.mp hb₂).1
              have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
              have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
                have := Finset.card_erase_add_one hb₁B
                have := Finset.card_erase_add_one hb₂_er; omega
              obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
              have hw207 : 207 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                  hc_eq, Finset.sum_singleton]
                linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2),
                  hw_ge83 b₂ (hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2), hw_ge41 c]
              linarith
            · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
              have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
                have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                  Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, hb₁3⟩⟩
                omega
              have hj_Sb3 : j ∈ S_b3 := Finset.mem_filter.mpr ⟨hj, hB1, h3⟩
              have hcer : ((ce.B j).erase b₁).card = 2 := by
                have := Finset.card_erase_add_one hb₁B; omega
              by_cases hSc_ne : S_cbg.Nonempty
              · obtain ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩ := hSb3_has_Cbg hSc_ne j hj_Sb3
                have hne_bc : b₁ ≠ c₁ := fun h ↦ by subst h; linarith
                have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hne_bc.symm, hc₁B⟩
                have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
                  have := Finset.card_erase_add_one hc₁_er; omega
                obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
                have hw184 : 184 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _),
                    hc_eq, Finset.sum_singleton]
                  linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B hb₁3), hw_ge60 c₁ hc₁_gt, hw_ge41 c]
                linarith
              · have hw169 : 169 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  by_cases hb1_hi : (1 - x) / 2 < ce.v b₁
                  · rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hrest : 82 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
                      calc (82 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (41 : ℝ) := by simp [hcer]; ring
                        _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u :=
                          Finset.sum_le_sum fun u _ ↦ hw_ge41 u
                    linarith [hw_eq90 b₁ hb1_hi]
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
                    have hcer2 : (((ce.B j).erase b₁).erase d₁).card = 1 := by
                      have := Finset.card_erase_add_one hd₁_er; omega
                    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
                    rw [hc_eq, Finset.sum_singleton]
                    linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B hb₁3), hw_ge45 d₁ hd₁_gt, hw_ge41 c]
                have hdb : 11 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_Sb3, hSc_ne, ↓reduceIte]
                  linarith [hd1 j, hd3 j, hd4 j, hd5 j]
                linarith
          · push Not at hB
            have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
              by_contra hall; push Not at hall
              have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
                  _ = 1 - x := by simp [h3]; ring
              linarith
            by_cases hex_le : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
            · have hj_Sc : j ∈ S_cbg := Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_le⟩
              obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hex_Cbg
              have hcer : ((ce.B j).erase c₁).card = 2 := by
                have := Finset.card_erase_add_one hc₁B; omega
              obtain ⟨u₁, u₂, hu12, hEreq⟩ := Finset.card_eq_two.mp hcer
              have hsum3 : 1 - x < ce.v c₁ + ce.v u₁ + ce.v u₂ := by
                rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  hEreq, Finset.sum_pair hu12] at hcost_gt; linarith
              have hw159 : 159 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  hEreq, Finset.sum_pair hu12]
                by_cases h2c : (1 - x) / 3 < ce.v u₁ ∨ (1 - x) / 3 < ce.v u₂
                · rcases h2c with h1 | h2
                  · linarith [hw_ge60 c₁ hc₁_gt, hw_ge60 u₁ h1, hw_ge41 u₂]
                  · linarith [hw_ge60 c₁ hc₁_gt, hw_ge60 u₂ h2, hw_ge41 u₁]
                · push Not at h2c
                  have hge2 := hnoT1 j hj h3 hB
                  have h14_or : (1 / 4 : ℝ) < ce.v u₁ ∨ (1 / 4 : ℝ) < ce.v u₂ := by
                    by_contra hno; push Not at hno
                    have hsub : (ce.B j).filter (fun u ↦ (1 / 4 : ℝ) < ce.v u) ⊆ {c₁} := by
                      intro u hu; obtain ⟨huB, hu4⟩ := Finset.mem_filter.mp hu
                      rw [Finset.mem_singleton]; by_contra hne
                      have hu_er : u ∈ (ce.B j).erase c₁ := Finset.mem_erase.mpr ⟨hne, huB⟩
                      rw [hEreq] at hu_er
                      rcases Finset.mem_insert.mp hu_er with rfl | hu_er
                      · linarith [hno.1]
                      · rw [Finset.mem_singleton.mp hu_er] at hu4; linarith [hno.2]
                    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
                  have hD1 : (1 - x) / 4 < ce.v u₁ := by linarith [hB c₁ hc₁B, h2c.2]
                  have hD2 : (1 - x) / 4 < ce.v u₂ := by linarith [hB c₁ hc₁B, h2c.1]
                  rcases h14_or with h1 | h2
                  · linarith [hw_ge60 c₁ hc₁_gt, hw_ge54 u₁ h1, hw_ge45 u₂ hD2]
                  · linarith [hw_ge60 c₁ hc₁_gt, hw_ge54 u₂ h2, hw_ge45 u₁ hD1]
              have hdb : 21 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_Sc, ↓reduceIte]
                linarith [hd1 j, hd2 j, hd4 j, hd5 j]
              linarith
            · push Not at hex_le
              have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                calc (180 : ℝ) = ∑ _u ∈ ce.B j, (60 : ℝ) := by simp [h3]; ring
                  _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge60 u (hex_le u hu)
              linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := hnoBt2 j hj hc2 u₁ (hBeq ▸ by simp)
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := hnoBt2 j hj hc2 u₂ (hBeq ▸ by simp)
          by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
          · have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [hBeq, Finset.sum_pair hu12]
              linarith [hw_eq90 u₁ hboth.1, hw_eq90 u₂ hboth.2]
            linarith
          · have hShi1 : j ∈ S_hi := by
              refine Finset.mem_filter.mpr ⟨hj, ?_⟩; rw [hBeq]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · have h2n : ¬ (1 - x) / 2 < ce.v u₂ := fun h2' ↦ hboth ⟨h1, h2'⟩
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₁} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · rfl
                    · exact (h2n hu).elim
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
            have hw173 : 173 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [hBeq, Finset.sum_pair hu12]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · linarith [hw_eq90 u₁ h1, hw_ge83 u₂ (hB_2x j hj u₂ (hBeq ▸ by simp) h13_2)]
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                linarith [hw_eq90 u₂ h2', hw_ge83 u₁ (hB_2x j hj u₁ (hBeq ▸ by simp) h13_1)]
            have hdb : 7 ≤ d_bin j := by
              dsimp only [d_bin]; simp only [hShi1, ↓reduceIte]
              linarith [hd2 j, hd3 j, hd4 j, hd5 j]
            linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 40 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        7 * (S_hi.card : ℝ) + (if S_cbg.Nonempty then (0 : ℝ) else 11) * (S_b3.card : ℝ) +
        21 * (S_cbg.card : ℝ) + (if S_d.Nonempty then (0 : ℝ) else 3) * (S_csm.card : ℝ) +
        12 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi (Finset.filter_subset _ _), hf S_b3 (Finset.filter_subset _ _),
        hf S_cbg (Finset.filter_subset _ _), hf S_csm (Finset.filter_subset _ _),
        hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast hShi_le1
    have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
    have h4 : (S_csm.card : ℝ) ≤ 1 := by exact_mod_cast hScsm_le1
    have hBC : (if S_cbg.Nonempty then (0 : ℝ) else 11) * (S_b3.card : ℝ) +
        21 * (S_cbg.card : ℝ) ≤ 21 := by
      by_cases hSc_ne : S_cbg.Nonempty
      · have h3 : (S_cbg.card : ℝ) ≤ 1 := by exact_mod_cast hScbg_le1
        simp only [hSc_ne, ↓reduceIte]; linarith
      · have hSc0 : S_cbg.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
        simp only [hSc_ne, hSc0, Nat.cast_zero, ↓reduceIte]; linarith
    have hCD : (if S_d.Nonempty then (0 : ℝ) else 3) * (S_csm.card : ℝ) +
        12 * (S_d.card : ℝ) ≤ 12 := by
      by_cases hSd_ne : S_d.Nonempty
      · have h5 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
        simp only [hSd_ne, ↓reduceIte]; linarith
      · have hSd0 : S_d.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSd_ne)
        simp only [hSd_ne, hSd0, Nat.cast_zero, ↓reduceIte]; linarith
    linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 40 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 41 := ce.wFfd_B4a_hi_x hx5
  exact ce.master_contradiction (R := 180) (M := 220) (D := 40) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)


private theorem opt_B3_ok :
    optCheckAll 5 660 220 true
      ![270, 240, 220, 165, 135, 120] ![264, 264, 220, 165, 132, 132]
      ![90, 82, 57, 52, 45, 40]
      ![true, true, true, true, true, false] ![false, false, false, false, false, false] =
        true := by
  decide

/-! ### Subcase `B3`: `1 / 4 < v y* ≤ (1 - v x) / 3` -/

private noncomputable def wFfd_B3 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if 2 * x < ce.v u then 82
  else if (1 / 3 : ℝ) < ce.v u then 57
  else if (1 / 4 : ℝ) < ce.v u then 47
  else if (1 - x) / 4 < ce.v u then 45
  else 40

private theorem caseB3_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 / 4 : ℝ) < ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B3 ce u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B3 ce z) - (∑ y ∈ ce.Yset, wFfd_B3 ce y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B3 ce u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ)) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro inBand w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 6 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0
      else if 2 * x < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if (1 / 4 : ℝ) < ce.v u then 3
      else if (1 - x) / 4 < ce.v u then 4
      else 5
    let wN : Fin 6 → ℕ := ![90, 82, 57, 52, 45, 40]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B3_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
        (fun _ _ ↦ rfl)
      · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
      · simp only [tag] at hs ⊢
        split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
          dsimp only [w_opt, wFfd_B3, tag, wN, inBand]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : (1 - x) / 2 < ce.v u
          · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
            simp only [h0, hn, ↓reduceIte]; norm_num
          · by_cases h1 : 2 * x < ce.v u
            · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
                simp only [h0, h1, h2, hn, ↓reduceIte]; norm_num
              · by_cases h3 : (1 / 4 : ℝ) < ce.v u
                · by_cases hb : ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3 <;>
                    simp only [h0, h1, h2, h3, hb, ↓reduceIte] <;> norm_num
                · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.1]
                  by_cases h4 : (1 - x) / 4 < ce.v u <;>
                    simp only [h0, h1, h2, h3, h4, hn, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · have hw_step : ∀ u : Fin ce.m, wFfd_B3 ce u = 40 +
        (if (1 - x) / 4 < ce.v u then (5 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < ce.v u then (2 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if 2 * x < ce.v u then (25 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (8 : ℝ) else 0) := by
      intro u; dsimp only [wFfd_B3]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h1 : (1 - x) / 2 < ce.v u
      · have h2 : 2 * x < ce.v u := by linarith
        have h3 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
        have h5 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
      · by_cases h2 : 2 * x < ce.v u
        · have h3 : (1 / 3 : ℝ) < ce.v u := by linarith
          have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
          have h5 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
        · by_cases h3 : (1 / 3 : ℝ) < ce.v u
          · have h4 : (1 / 4 : ℝ) < ce.v u := by linarith
            have h5 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
          · by_cases h4 : (1 / 4 : ℝ) < ce.v u
            · have h5 : (1 - x) / 4 < ce.v u := by linarith
              simp only [h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
            · by_cases h5 : (1 - x) / 4 < ce.v u <;>
                simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;> norm_num
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B3 ce u =
        40 * (S.card : ℝ) +
        5 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
        2 * ((S.filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        25 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        8 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
    have hdom14 : ((ce.Zset.filter fun z ↦ (1 / 4 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 4 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl
    have hY13 : (ce.KbigSet.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
      exact_mod_cast ce.card_Y_gt_third_sub_Z_ge
    have hdom2x : ((ce.Zset.filter fun z ↦ 2 * x < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ 2 * x < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := 2 * x) (by linarith)
    have hdomHi : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
        (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B3 ce u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B3 ce u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B3 ce u - w_opt u = if inBand u then (-5 : ℝ) else 0 := fun u ↦ by
          dsimp only [w_opt]; split_ifs <;> ring
        simp_rw [hrew, sum_ite_const_real]
      rw [Finset.sum_congr rfl hper_k, ← Finset.mul_sum]
    have hKr : (ce.Kset.card : ℝ) ≤ 3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) +
        3 * (ce.N1set.card : ℝ) +
        ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      exact_mod_cast hK_bound
    have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
        (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
    have hK3_nn : (0 : ℝ) ≤ (ce.K3set.card : ℝ) := Nat.cast_nonneg _
    have hN1_nn : (0 : ℝ) ≤ (ce.N1set.card : ℝ) := Nat.cast_nonneg _
    rw [hsum_w, hsum_w, hopt_diff]
    linarith

theorem caseB3 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 / 4 : ℝ) < ce.v ystar) (hy_hi : ce.v ystar ≤ (1 - ce.v ce.x) / 3)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let w_ffd : Fin ce.m → ℝ := wFfd_B3 ce
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ := ce.caseB3_opt_A hx5 hy_lo hK_bound
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_b := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1
  let S_csm := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
    ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2 ∧ (ce.B j).card = 4
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hShi_le1 : S_hi.card ≤ 1 := ce.card_single_gt_le_one ((1 - x) / 2)
  have hSb_le1 : S_b.card ≤ 1 := ce.card_single_gt_le_one (1 / 3 : ℝ)
  have hScsm_le1 : S_csm.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1,
        (Finset.mem_filter.mp hj).2.2.1, (Finset.mem_filter.mp hj).2.2.2.1⟩).trans
      ce.card_Csm_trans_le_one
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi then (8 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
    (if j ∈ S_csm then (if S_d.Nonempty then 3 else 13) else 0) +
    (if j ∈ S_d then 15 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi then (8 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_b then (13 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_csm then (if S_d.Nonempty then (3 : ℝ) else 13) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (15 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hw_ge40 : ∀ u, (40 : ℝ) ≤ w_ffd u := fun u ↦ by
    dsimp only [w_ffd, wFfd_B3]; split_ifs <;> norm_num
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B3]; split_ifs <;> linarith
  have hw_ge47 : ∀ u, (1 / 4 : ℝ) < ce.v u → 47 ≤ w_ffd u := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B3]; split_ifs <;> linarith
  have hw_ge82 : ∀ u, 2 * x < ce.v u → 82 ≤ w_ffd u := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B3]; split_ifs <;> linarith
  have hw_eq90 : ∀ u, (1 - x) / 2 < ce.v u → w_ffd u = 90 := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B3]; split_ifs <;> linarith
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j, hd4 j]
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hw200 : 200 ≤ ∑ u ∈ ce.B j, w_ffd u := by
        calc (200 : ℝ) ≤ ((ce.B j).card : ℝ) * 40 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (40 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge40 u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
        · obtain ⟨u, huB, hu3⟩ := hB
          have hcer : ((ce.B j).erase u).card = 3 := by
            have := Finset.card_erase_add_one huB; omega
          have hw202 : 202 ≤ ∑ c ∈ ce.B j, w_ffd c := by
            rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
              calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (40 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge40 c
            linarith [hw_ge82 u (hB_2x j hj u huB hu3)]
          linarith
        · push Not at hB
          by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
          · by_cases h3c : 3 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
            · have hw181 : 181 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                have hstep : ∀ u : Fin ce.m, 40 + (if (1 / 4 : ℝ) < ce.v u then (7 : ℝ) else 0) ≤
                    w_ffd u := fun u ↦ by
                  split_ifs with h
                  · linarith [hw_ge47 u h]
                  · linarith [hw_ge40 u]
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
                have hw177 : 177 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  have hstep : ∀ u : Fin ce.m, 40 +
                      (if (1 - x) / 4 < ce.v u then (5 : ℝ) else 0) +
                      (if (1 / 4 : ℝ) < ce.v u then (2 : ℝ) else 0) ≤ w_ffd u := fun u ↦ by
                    split_ifs with hu1 hu2 hu3
                    · linarith [hw_ge47 u hu2]
                    · linarith [hw_ge45 u hu1]
                    · linarith [hw_ge47 u hu3]
                    · linarith [hw_ge40 u]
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
                have hdb : 3 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_csm, show S_d.Nonempty from ⟨j₂, hj₂⟩,
                    ↓reduceIte]
                  linarith [hd1 j, hd2 j, hd4 j]
                linarith
              · obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
                have hcer : ((ce.B j).erase c₁).card = 3 := by
                  have := Finset.card_erase_add_one hc₁B; omega
                have hw167 : 167 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hrest : 120 ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := by
                    calc (120 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (40 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge40 u
                  linarith [hw_ge47 c₁ hc₁_gt]
                have hdb : 13 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_csm, hSd_ne, ↓reduceIte]
                  linarith [hd1 j, hd2 j, hd4 j]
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
              have hw165 : 165 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
                  calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (40 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge40 c
                linarith [hw_ge45 d₁ hd₁_gt]
              have hdb : 15 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]; linarith [hd1 j, hd2 j, hd3 j]
              linarith
            · push Not at hexE
              have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                  _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
              linarith
      · by_cases h3 : (ce.B j).card = 3
        · have hB_ex : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u := by
            by_contra hno; push Not at hno
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
              calc ∑ u ∈ ce.B j, ce.v u
                  ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) :=
                    Finset.sum_le_sum fun u hu ↦ (hnonA_le j hj u hu (hno u hu)).trans hy_hi
                _ = 1 - x := by simp [h3]; ring
            linarith
          by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
          · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
              ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
            have hb₁B := (Finset.mem_filter.mp hb₁).1
            have hb₂B := (Finset.mem_filter.mp hb₂).1
            have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
            have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
              have := Finset.card_erase_add_one hb₁B
              have := Finset.card_erase_add_one hb₂_er; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
            have hw204 : 204 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                hc_eq, Finset.sum_singleton]
              linarith [hw_ge82 b₁ (hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2),
                hw_ge82 b₂ (hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2), hw_ge40 c]
            linarith
          · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB_ex
            have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
              have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, hb₁3⟩⟩
              omega
            have hj_Sb : j ∈ S_b := Finset.mem_filter.mpr ⟨hj, hB1⟩
            have hcer : ((ce.B j).erase b₁).card = 2 := by
              have := Finset.card_erase_add_one hb₁B; omega
            have hw167 : 167 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              by_cases hb1_hi : (1 - x) / 2 < ce.v b₁
              · rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hrest : 80 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
                  calc (80 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (40 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge40 u
                linarith [hw_eq90 b₁ hb1_hi]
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
                have hcer2 : (((ce.B j).erase b₁).erase d₁).card = 1 := by
                  have := Finset.card_erase_add_one hd₁_er; omega
                obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
                rw [hc_eq, Finset.sum_singleton]
                linarith [hw_ge82 b₁ (hB_2x j hj b₁ hb₁B hb₁3), hw_ge45 d₁ hd₁_gt, hw_ge40 c]
            have hdb : 13 ≤ d_bin j := by
              dsimp only [d_bin]; simp only [hj_Sb, ↓reduceIte]; linarith [hd1 j, hd3 j, hd4 j]
            linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
          have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
            by_contra hle
            linarith [(hnonA_le j hj u₁ (hBeq ▸ by simp) (le_of_not_gt hle)).trans hy_hi]
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
            by_contra hle
            linarith [(hnonA_le j hj u₂ (hBeq ▸ by simp) (le_of_not_gt hle)).trans hy_hi]
          by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
          · have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [hBeq, Finset.sum_pair hu12]
              linarith [hw_eq90 u₁ hboth.1, hw_eq90 u₂ hboth.2]
            linarith
          · have hShi1 : j ∈ S_hi := by
              refine Finset.mem_filter.mpr ⟨hj, ?_⟩; rw [hBeq]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · have h2n : ¬ (1 - x) / 2 < ce.v u₂ := fun h2' ↦ hboth ⟨h1, h2'⟩
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₁} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · rfl
                    · exact (h2n hu).elim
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
            have hw172 : 172 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [hBeq, Finset.sum_pair hu12]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · linarith [hw_eq90 u₁ h1, hw_ge82 u₂ (hB_2x j hj u₂ (hBeq ▸ by simp) h13_2)]
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                linarith [hw_eq90 u₂ h2', hw_ge82 u₁ (hB_2x j hj u₁ (hBeq ▸ by simp) h13_1)]
            have hdb : 8 ≤ d_bin j := by
              dsimp only [d_bin]; simp only [hShi1, ↓reduceIte]; linarith [hd2 j, hd3 j, hd4 j]
            linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 39 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        8 * (S_hi.card : ℝ) + 13 * (S_b.card : ℝ) +
        (if S_d.Nonempty then (3 : ℝ) else 13) * (S_csm.card : ℝ) +
        15 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi (Finset.filter_subset _ _), hf S_b (Finset.filter_subset _ _),
        hf S_csm (Finset.filter_subset _ _), hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast hShi_le1
    have h2 : (S_b.card : ℝ) ≤ 1 := by exact_mod_cast hSb_le1
    have h3 : (S_csm.card : ℝ) ≤ 1 := by exact_mod_cast hScsm_le1
    by_cases hSd_ne : S_d.Nonempty
    · have h4 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
      simp only [hSd_ne, ↓reduceIte]; linarith
    · have hSd0 : S_d.card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hSd_ne)
      simp only [hSd_ne, hSd0, Nat.cast_zero, ↓reduceIte]; linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 39 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 40 := by dsimp only [w_ffd, wFfd_B3]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 39) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)


end MinBinPackingCE

end Papers.arxiv_2411_04391
