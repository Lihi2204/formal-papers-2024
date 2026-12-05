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

public import Papers.arxiv_2411_04391.BinPackingCaseA2
public import Papers.arxiv_2411_04391.BinPackingCaseB5

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Final Subcase and Main Theorem (`arXiv:2411.04391`, §3)

This module eliminates the final Case B subcase (`caseB4b_T1_hasBt2`: both a `T1` bin and a
`bt2` bin exist), assembles the complete Case B elimination (`binPacking_caseB`), and proves
the unconditional `11/9` First Fit Decreasing bin-packing bound
(`ffd_le_of_opt_le_nine_elevenths`, Dósa–Li–Han–Tuza 2013) under standard Lean axioms.

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB4b_T1_hasBt2`: eliminates the final `B4b`
  subcase (both `T1` and `bt2` present).
* `Papers.arxiv_2411_04391.MinBinPackingCE.binPacking_caseB`: eliminates all `v x ≤ 1 / 5`.
* `Papers.arxiv_2411_04391.ffd_le_of_opt_le_nine_elevenths`: if `0 < d`, `11 * d ≤ 9 * n`,
  `v` is positive, and `mms d hd v ≤ 1`, then `FFD(M, v, 1)` allocates all chores into `n` bins.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### Subcase `B4b_T1_hasBt2`: both a `T1` bin and a `bt2` bin exist -/

private def excl_bt2_8 (L : List (Fin 8)) : Bool :=
  3 ≤ L.length && L.contains 0 && L.contains 3

private theorem opt_B4b_T1_hasBt2_ok :
    optCheckAll 5 660 220 true
      ![320, 270, 220, 210, 210, 210, 135, 120]
      ![308, 264, 220, 198, 198, 198, 132, 132]
      ![102, 90, 70, 77, 73, 65, 45, 41]
      ![true, true, true, true, true, true, true, false]
      ![true, false, false, true, true, false, false, false]
      excl_bt2_8 = true := by
  decide

private noncomputable def wBase_B4b3 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if (1 / 3 : ℝ) < ce.v u then 70
  else if 1 / 2 - x < ce.v u then 60
  else if (1 - x) / 4 < ce.v u then 45
  else 41

private noncomputable def wFfd_B4b3 (ce : MinBinPackingCE) (b_t2 c_0 c_a u : Fin ce.m) : ℝ :=
  wBase_B4b3 ce u + (if u = b_t2 then 12 else 0) + (if u = c_0 then 12 else 0) +
    (if u = c_a then 8 else 0)

private theorem caseB4b_T1_hasBt2_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    {j_t2 : Fin ce.n} (hj_t2 : j_t2 ∈ ce.nonAFfdIdx) {b_t2 c_0 : Fin ce.m}
    (hbt2_ne : b_t2 ≠ c_0) (hBj_t2 : ce.B j_t2 = {b_t2, c_0})
    (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2) (hc_0_3 : ce.v c_0 ≤ 1 / 3)
    {j_T1 : Fin ce.n} (hj_T1 : j_T1 ∈ ce.nonAFfdIdx) {c_a : Fin ce.m}
    (hcaB : c_a ∈ ce.B j_T1) (hc0_ca : c_0 ≠ c_a)
    (hca_gt : 1 / 2 - ce.v ce.x < ce.v c_a) (hca_3 : ce.v c_a ≤ 1 / 3)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B4b3 ce b_t2 c_0 c_a u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B4b3 ce b_t2 c_0 c_a z) - (∑ y ∈ ce.Yset, wFfd_B4b3 ce b_t2 c_0 c_a y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4b3 ce b_t2 c_0 c_a u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ)) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  have hcost_t2 : 1 - x < ce.v b_t2 + ce.v c_0 := by
    have hgt := ce.B_cost_gt j_t2
    rw [hBj_t2, bundleCost_insert _ (by simp [hbt2_ne]), bundleCost_singleton] at hgt; exact hgt
  have hbt2_gt : 2 / 3 - x < ce.v b_t2 := by linarith
  have hc0_gt : 1 / 2 - x < ce.v c_0 := by
    linarith [ce.mem_nonAFfd_le_half hj_t2 (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0})]
  have hb_ca : b_t2 ≠ c_a := fun h ↦ by subst h; linarith
  intro inBand w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 8 := fun u ↦
      if u = b_t2 then 0
      else if (1 - x) / 2 < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if u = c_0 then 3
      else if u = c_a then 4
      else if 1 / 2 - x < ce.v u then 5
      else if (1 - x) / 4 < ce.v u then 6
      else 7
    let wN : Fin 8 → ℕ := ![102, 90, 70, 77, 73, 65, 45, 41]
    have htag_cases : ∀ u,
        (tag u = 0 ∧ u = b_t2) ∨ (tag u = 1 ∧ (1 - x) / 2 < ce.v u) ∨
        (tag u = 2 ∧ (1 / 3 : ℝ) < ce.v u) ∨ (tag u = 3 ∧ u = c_0) ∨
        (tag u = 4 ∧ u = c_a) ∨ (tag u = 5 ∧ 1 / 2 - x < ce.v u) ∨
        (tag u = 6 ∧ (1 - x) / 4 < ce.v u) ∨ (tag u = 7 ∧ x ≤ ce.v u) := by
      intro u; dsimp only [tag]
      by_cases h0 : u = b_t2
      · exact Or.inl ⟨by simp only [h0, ↓reduceIte], h0⟩
      · right; by_cases h1 : (1 - x) / 2 < ce.v u
        · exact Or.inl ⟨by simp only [h0, h1, ↓reduceIte], h1⟩
        · right; by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte], h2⟩
          · right; by_cases h3 : u = c_0
            · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte], h3⟩
            · right; by_cases h4 : u = c_a
              · exact Or.inl ⟨by
                  simp only [h0, h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte], h4⟩
              · right; by_cases h5 : 1 / 2 - x < ce.v u
                · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte], h5⟩
                · right; by_cases h6 : (1 - x) / 4 < ce.v u
                  · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte], h6⟩
                  · exact Or.inr ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte],
                      ce.hx_min u⟩
    have htag0 : ∀ u, tag u = 0 → u = b_t2 := fun u hu ↦ by
      rcases htag_cases u with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have htag3 : ∀ u, tag u = 3 → u = c_0 := fun u hu ↦ by
      rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have htag4 : ∀ u, tag u = 4 → u = c_a := fun u hu ↦ by
      rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B4b_T1_hasBt2_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ ?_) (fun L hperm ↦ ?_)
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, _⟩
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht] at hs; simp at hs
      · fin_cases i <;> simp at hi
        · exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
            (htag0 u (Finset.mem_filter.mp hu).2)).trans (by simp)
        · exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
            (htag3 u (Finset.mem_filter.mp hu).2)).trans (by simp)
        · exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
            (htag4 u (Finset.mem_filter.mp hu).2)).trans (by simp)
      · by_contra hne
        have htrue : excl_bt2_8 L = true := Bool.eq_true_of_not_eq_false hne
        simp only [excl_bt2_8, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at htrue
        have hcard3 : 3 ≤ (ce.O.bundle k).card := by
          rw [hperm.length_eq, List.length_map, Finset.length_toList] at htrue; exact htrue.1.1
        obtain ⟨u₀, hu₀L, hu₀t⟩ := List.mem_map.mp (hperm.subset htrue.1.2)
        obtain ⟨u₃, hu₃L, hu₃t⟩ := List.mem_map.mp (hperm.subset htrue.2)
        have h0O : b_t2 ∈ ce.O.bundle k := htag0 u₀ hu₀t ▸ Finset.mem_toList.mp hu₀L
        have h3O : c_0 ∈ ce.O.bundle k := htag3 u₃ hu₃t ▸ Finset.mem_toList.mp hu₃L
        exact ce.not_pair_in_ge3_opt hbt2_ne hBj_t2 h0O h3O hcard3
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
          dsimp only [w_opt, wFfd_B4b3, wBase_B4b3, tag, wN, inBand]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : u = b_t2
          · subst u
            have h1 : (1 - x) / 2 < ce.v b_t2 := by linarith
            have hn : ¬ (ce.v ystar ≤ ce.v b_t2 ∧ ce.v b_t2 ≤ 1 / 3) := fun h ↦ by linarith [h.2]
            simp only [h1, hbt2_ne, hb_ca, hn, ↓reduceIte]; norm_num
          · by_cases h1 : (1 - x) / 2 < ce.v u
            · have hne0 : u ≠ c_0 := fun h ↦ by subst u; linarith
              have hnea : u ≠ c_a := fun h ↦ by subst u; linarith
              have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hne0, hnea, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hne0 : u ≠ c_0 := fun h ↦ by subst u; linarith
                have hnea : u ≠ c_a := fun h ↦ by subst u; linarith
                have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
                simp only [h0, h1, h2, hne0, hnea, hn, ↓reduceIte]; norm_num
              · by_cases h3 : u = c_0
                · subst u
                  have h5 : 1 / 2 - x < ce.v c_0 := hc0_gt
                  by_cases hb : ce.v ystar ≤ ce.v c_0 ∧ ce.v c_0 ≤ 1 / 3 <;>
                    simp only [h0, h1, h2, hc0_ca, h5, hb, ↓reduceIte] <;> norm_num
                · by_cases h4 : u = c_a
                  · subst u
                    have h5 : 1 / 2 - x < ce.v c_a := hca_gt
                    by_cases hb : ce.v ystar ≤ ce.v c_a ∧ ce.v c_a ≤ 1 / 3 <;>
                      simp only [h0, h1, h2, h3, h5, hb, ↓reduceIte] <;> norm_num
                  · by_cases h5 : 1 / 2 - x < ce.v u
                    · by_cases hb : ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3 <;>
                        simp only [h0, h1, h2, h3, h4, h5, hb, ↓reduceIte] <;> norm_num
                    · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) :=
                      fun h ↦ by linarith [h.1]
                      by_cases h6 : (1 - x) / 4 < ce.v u <;>
                        simp only [h0, h1, h2, h3, h4, h5, h6, hn, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · have hw_step : ∀ u : Fin ce.m, wBase_B4b3 ce u = 41 +
        (if (1 - x) / 4 < ce.v u then (4 : ℝ) else 0) +
        (if 1 / 2 - x < ce.v u then (15 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (20 : ℝ) else 0) := by
      intro u; dsimp only [wBase_B4b3]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h2 : 1 / 2 - x < ce.v u := by linarith
        have h3 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h0, h1, h2, h3, ↓reduceIte]; norm_num
      · by_cases h1 : (1 / 3 : ℝ) < ce.v u
        · have h2 : 1 / 2 - x < ce.v u := by linarith
          have h3 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h0, h1, h2, h3, ↓reduceIte]; norm_num
        · by_cases h2 : 1 / 2 - x < ce.v u
          · have h3 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h0, h1, h2, h3, ↓reduceIte]; norm_num
          · by_cases h3 : (1 - x) / 4 < ce.v u <;>
              simp only [h0, h1, h2, h3, ↓reduceIte] <;> norm_num
    have hsum_base : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wBase_B4b3 ce u =
        41 * (S.card : ℝ) +
        4 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
        15 * ((S.filter fun u ↦ 1 / 2 - x < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        20 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hsum_ffd : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B4b3 ce b_t2 c_0 c_a u =
        (∑ u ∈ S, wBase_B4b3 ce u) +
        (if b_t2 ∈ S then (12 : ℝ) else 0) + (if c_0 ∈ S then 12 else 0) +
        (if c_a ∈ S then 8 else 0) := by
      intro S; simp only [wFfd_B4b3, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hnotY : ∀ {j : Fin ce.n} {u : Fin ce.m}, j ∈ ce.nonAFfdIdx → u ∈ ce.B j → u ∉ ce.Yset := by
      intro j u hj hu hmem; obtain ⟨i, hiY⟩ := ce.mem_Yset.mp hmem
      have hne : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) ≠ j :=
        Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj)))
      exact Finset.disjoint_left.mp (ce.B_disjoint hne) (ce.mem_Yi.mp hiY).2 hu
    have hbt2_notY : b_t2 ∉ ce.Yset := hnotY hj_t2 (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0})
    have hc0_notY : c_0 ∉ ce.Yset :=
      hnotY hj_t2 (hBj_t2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c_0))
    have hca_notY : c_a ∉ ce.Yset := hnotY hj_T1 hcaB
    let S_avoid : Finset (Fin ce.kA) :=
      Finset.univ.filter fun i ↦ b_t2 ∈ ce.Zi i ∨ c_0 ∈ ce.Zi i ∨ c_a ∈ ce.Zi i
    have hS_sub : S_avoid ⊆ ce.N1set := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hb | hc0 | hca
      · exact (ce.mem_Zi_gt_third_of_nonAFfd hj_t2
          (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0}) hb_t2_3 hb).1
      · exact (ce.mem_Zi_le_third_avoiding hc_0_3 (by linarith) hc0).1
      · exact (ce.mem_Zi_le_third_avoiding hca_3 (by linarith) hca).1
    have hS_avoid : ∀ i ∈ S_avoid,
        ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
        ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hb | hc0 | hca
      · exact (ce.mem_Zi_gt_third_of_nonAFfd hj_t2
          (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0}) hb_t2_3 hb).2
      · exact (ce.mem_Zi_le_third_avoiding hc_0_3 (by linarith) hc0).2
      · exact (ce.mem_Zi_le_third_avoiding hca_3 (by linarith) hca).2
    have hbonus_le : (if b_t2 ∈ ce.Zset then (12 : ℝ) else 0) +
        (if c_0 ∈ ce.Zset then 12 else 0) + (if c_a ∈ ce.Zset then 8 else 0) ≤
        12 * (S_avoid.card : ℝ) := by
      have hcard_le : (({b_t2, c_0, c_a} : Finset (Fin ce.m)).filter (· ∈ ce.Zset)).card ≤
          S_avoid.card := by
        have hEq_filt : ({b_t2, c_0, c_a} : Finset (Fin ce.m)).filter (· ∈ ce.Zset) =
            S_avoid.biUnion fun i ↦ (ce.Zi i).filter fun u ↦ u ∈ ({b_t2, c_0, c_a} : Finset _) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_biUnion, ce.mem_Zset,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu3, i, hi⟩
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi, hu3⟩
            rcases hu3 with rfl | rfl | rfl
            · exact Or.inl hi
            · exact Or.inr (Or.inl hi)
            · exact Or.inr (Or.inr hi)
          · rintro ⟨i, _, hi, hu3⟩; exact ⟨hu3, i, hi⟩
        rw [hEq_filt]
        calc (S_avoid.biUnion fun i ↦ (ce.Zi i).filter fun u ↦
                u ∈ ({b_t2, c_0, c_a} : Finset _)).card
            ≤ ∑ i ∈ S_avoid, ((ce.Zi i).filter fun u ↦ u ∈ ({b_t2, c_0, c_a} : Finset _)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ S_avoid, 1 := Finset.sum_le_sum fun i hi ↦
              (Finset.card_filter_le _ _).trans (le_of_eq (ce.mem_N1set.mp (hS_sub hi)))
          _ = S_avoid.card := by simp
      have hcard_eq : (({b_t2, c_0, c_a} : Finset (Fin ce.m)).filter (· ∈ ce.Zset)).card =
          (if b_t2 ∈ ce.Zset then 1 else 0) + (if c_0 ∈ ce.Zset then 1 else 0) +
          (if c_a ∈ ce.Zset then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_insert (by simp [hbt2_ne, hb_ca]),
          Finset.sum_pair hc0_ca]; omega
      have hcr : ((if b_t2 ∈ ce.Zset then (1 : ℝ) else 0) + (if c_0 ∈ ce.Zset then 1 else 0) +
          (if c_a ∈ ce.Zset then 1 else 0)) ≤ (S_avoid.card : ℝ) := by
        have : (if b_t2 ∈ ce.Zset then (1 : ℕ) else 0) + (if c_0 ∈ ce.Zset then 1 else 0) +
            (if c_a ∈ ce.Zset then 1 else 0) ≤ S_avoid.card := by omega
        have hr : (((if b_t2 ∈ ce.Zset then (1 : ℕ) else 0) + (if c_0 ∈ ce.Zset then 1 else 0) +
            (if c_a ∈ ce.Zset then 1 else 0) : ℕ) : ℝ) ≤ (S_avoid.card : ℝ) := by
              exact_mod_cast this
        by_cases h1 : b_t2 ∈ ce.Zset <;> by_cases h2 : c_0 ∈ ce.Zset <;>
          by_cases h3 : c_a ∈ ce.Zset <;> simp only [h1, h2, h3, ↓reduceIte] at hr ⊢ <;>
          push_cast at hr <;> linarith
      by_cases h1 : b_t2 ∈ ce.Zset <;> by_cases h2 : c_0 ∈ ce.Zset <;>
        by_cases h3 : c_a ∈ ce.Zset <;> simp only [h1, h2, h3, ↓reduceIte] at hcr ⊢ <;> linarith
    have hY13 : (ce.KbigSet.card : ℝ) + (S_avoid.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
      exact_mod_cast ce.card_Y_gt_third_sub_Z_ge_avoiding S_avoid hS_sub hS_avoid
    have hS_le_N1 : (S_avoid.card : ℝ) ≤ (ce.N1set.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
    have hdom_half : ((ce.Zset.filter fun z ↦ 1 / 2 - x < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ 1 / 2 - x < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := 1 / 2 - x) (by linarith)
    have hdomHi : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
        (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k,
        (wFfd_B4b3 ce b_t2 c_0 c_a u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B4b3 ce b_t2 c_0 c_a u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B4b3 ce b_t2 c_0 c_a u - w_opt u = if inBand u then (-5 : ℝ) else 0 :=
          fun u ↦ by dsimp only [w_opt]; split_ifs <;> ring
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
    rw [hsum_ffd, hsum_ffd, hsum_base, hsum_base, hopt_diff]
    simp only [hbt2_notY, hc0_notY, hca_notY, ↓reduceIte, add_zero]
    linarith

private theorem wFfd_B4b3_ge_base (ce : MinBinPackingCE) (b_t2 c_0 c_a u : Fin ce.m) :
    wBase_B4b3 ce u ≤ wFfd_B4b3 ce b_t2 c_0 c_a u := by
  dsimp only [wFfd_B4b3]; split_ifs <;> linarith

private theorem wFfd_B4b3_ge41 (ce : MinBinPackingCE) (b_t2 c_0 c_a u : Fin ce.m) :
    41 ≤ wFfd_B4b3 ce b_t2 c_0 c_a u := by
  have : 41 ≤ wBase_B4b3 ce u := by dsimp only [wBase_B4b3]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b3_ge_base b_t2 c_0 c_a u]

private theorem wFfd_B4b3_ge45 (ce : MinBinPackingCE) (b_t2 c_0 c_a : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 4 < ce.v u) : 45 ≤ wFfd_B4b3 ce b_t2 c_0 c_a u := by
  have : 45 ≤ wBase_B4b3 ce u := by dsimp only [wBase_B4b3]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b3_ge_base b_t2 c_0 c_a u]

private theorem wFfd_B4b3_ge60 (ce : MinBinPackingCE) (b_t2 c_0 c_a : Fin ce.m) {u : Fin ce.m}
    (hu : 1 / 2 - ce.v ce.x < ce.v u) : 60 ≤ wFfd_B4b3 ce b_t2 c_0 c_a u := by
  have : 60 ≤ wBase_B4b3 ce u := by dsimp only [wBase_B4b3]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b3_ge_base b_t2 c_0 c_a u]

private theorem wFfd_B4b3_ge90 (ce : MinBinPackingCE) (b_t2 c_0 c_a : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 2 < ce.v u) : 90 ≤ wFfd_B4b3 ce b_t2 c_0 c_a u := by
  have : 90 ≤ wBase_B4b3 ce u := by dsimp only [wBase_B4b3]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b3_ge_base b_t2 c_0 c_a u]

private theorem wFfd_B4b3_x (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {b_t2 c_0 c_a : Fin ce.m} (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2)
    (hc0_gt : 1 / 2 - ce.v ce.x < ce.v c_0) (hca_gt : 1 / 2 - ce.v ce.x < ce.v c_a) :
    wFfd_B4b3 ce b_t2 c_0 c_a ce.x = 41 := by
  have hx11 : (2 / 11 : ℝ) < ce.v ce.x := ce.two_elevenths_lt_vx
  have hxb : ce.x ≠ b_t2 := fun h ↦ by rw [← h] at hb_t2_3; linarith
  have hxc0 : ce.x ≠ c_0 := fun h ↦ by rw [← h] at hc0_gt; linarith
  have hxca : ce.x ≠ c_a := fun h ↦ by rw [← h] at hca_gt; linarith
  dsimp only [wFfd_B4b3, wBase_B4b3]; simp only [hxb, hxc0, hxca, ↓reduceIte]
  split_ifs <;> linarith

theorem caseB4b_T1_hasBt2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    {j_t2 : Fin ce.n} (hj_t2 : j_t2 ∈ ce.nonAFfdIdx) {b_t2 c_0 : Fin ce.m}
    (hbt2_ne : b_t2 ≠ c_0) (hBj_t2 : ce.B j_t2 = {b_t2, c_0})
    (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2) (hc_0_3 : ce.v c_0 ≤ 1 / 3)
    {j_T1 : Fin ce.n} (hj_T1 : j_T1 ∈ ce.nonAFfdIdx)
    {c_a d₁ d₂ : Fin ce.m} (hcd1 : c_a ≠ d₁) (hcd2 : c_a ≠ d₂) (hd12 : d₁ ≠ d₂)
    (hBj_T1 : ce.B j_T1 = {c_a, d₁, d₂})
    (hca3 : ce.v c_a ≤ 1 / 3) (hd1_4 : ce.v d₁ ≤ 1 / 4) (hd2_4 : ce.v d₂ ≤ 1 / 4)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  have hcost_t2 : 1 - x < ce.v b_t2 + ce.v c_0 := by
    have hgt := ce.B_cost_gt j_t2
    rw [hBj_t2, bundleCost_insert _ (by simp [hbt2_ne]), bundleCost_singleton] at hgt; exact hgt
  have hbt2_gt : 2 / 3 - x < ce.v b_t2 := by linarith
  have hc0_gt : 1 / 2 - x < ce.v c_0 := by
    linarith [ce.mem_nonAFfd_le_half hj_t2 (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0})]
  have hj_ne : j_t2 ≠ j_T1 := by
    intro heq
    have h2 : (ce.B j_t2).card = 2 := by rw [hBj_t2, Finset.card_pair hbt2_ne]
    have h3 : (ce.B j_T1).card = 3 := by
      rw [hBj_T1, Finset.card_insert_of_notMem (by simp [hcd1, hcd2]), Finset.card_pair hd12]
    rw [heq] at h2; omega
  have hc0_ca : c_0 ≠ c_a := fun h ↦ Finset.disjoint_left.mp (ce.B_disjoint hj_ne)
    (hBj_t2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c_0))
    (h ▸ hBj_T1 ▸ Finset.mem_insert_self c_a {d₁, d₂})
  have hb_ca : b_t2 ≠ c_a := fun h ↦ by subst h; linarith
  obtain ⟨hca_gt, hd1_gt, hd2_gt, hgt_T1, hlt_T1_C, _⟩ :=
    ce.T1_structure hx5 hj_T1 hcd1 hcd2 hd12 hBj_T1 hca3 hd1_4 hd2_4
  have hallB : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → (1 - x) / 2 < ce.v b :=
    fun j hj b hb hb3 ↦ by
      have := ce.all_nonA_B_ge_bt2 hj_t2 hBj_t2 hb_t2_3 hc_0_3 j hj b hb hb3; linarith
  have hjt2_card1 : ((ce.B j_t2).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
    rw [hBj_t2]
    have hEq : ({b_t2, c_0} : Finset _).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) = {b_t2} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hu⟩ ↦ h.elim id (fun hr ↦ by linarith [hr ▸ hu]),
        fun h ↦ ⟨Or.inl h, h ▸ hb_t2_3⟩⟩
    rw [hEq, Finset.card_singleton]
  have hno_other_B1 : ∀ j ∈ ce.nonAFfdIdx, j ≠ j_t2 →
      ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card ≠ 1 := by
    intro j hj hne h1
    have h2 : 2 ≤ (ce.nonAFfdIdx.filter fun r ↦
        ((ce.B r).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1).card :=
      Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h1⟩,
        j_t2, Finset.mem_filter.mpr ⟨hj_t2, hjt2_card1⟩, hne⟩
    have := ce.card_single_gt_le_one (1 / 3 : ℝ); omega
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let w_ffd := wFfd_B4b3 ce b_t2 c_0 c_a
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ := ce.caseB4b_T1_hasBt2_opt_A hx5 hy_lo hj_t2 hbt2_ne hBj_t2 hb_t2_3 hc_0_3
    hj_T1 (hBj_T1 ▸ Finset.mem_insert_self c_a {d₁, d₂}) hc0_ca hca_gt hca3 hK_bound
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hw_ge41 : ∀ u, (41 : ℝ) ≤ w_ffd u := ce.wFfd_B4b3_ge41 b_t2 c_0 c_a
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b3_ge45 b_t2 c_0 c_a h
  have hw_ge60 : ∀ u, 1 / 2 - x < ce.v u → 60 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b3_ge60 b_t2 c_0 c_a h
  have hw_ge90 : ∀ u, (1 - x) / 2 < ce.v u → 90 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b3_ge90 b_t2 c_0 c_a h
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j = j_t2 then (6 : ℝ) else 0) + (if j = j_T1 then 22 else 0) + (if j ∈ S_d then 12 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j = j_t2 then (6 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j = j_T1 then (22 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (12 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j]
    by_cases hjt : j = j_t2
    · subst j
      have hw174 : 174 ≤ ∑ u ∈ ce.B j_t2, w_ffd u := by
        rw [hBj_t2, Finset.sum_pair hbt2_ne]
        have h1 : w_ffd b_t2 = 102 := by
          dsimp only [w_ffd, wFfd_B4b3, wBase_B4b3]; simp only [hbt2_ne, hb_ca, ↓reduceIte]
          split_ifs <;> linarith
        have h2 : w_ffd c_0 = 72 := by
          dsimp only [w_ffd, wFfd_B4b3, wBase_B4b3]; simp only [hbt2_ne.symm, hc0_ca, ↓reduceIte]
          split_ifs <;> linarith
        linarith
      have hdb : 6 ≤ d_bin j_t2 := by
        dsimp only [d_bin]; simp only [↓reduceIte]; linarith [hd2 j_t2, hd3 j_t2]
      linarith
    · by_cases hjT : j = j_T1
      · subst j
        have hw158 : 158 ≤ ∑ u ∈ ce.B j_T1, w_ffd u := by
          rw [hBj_T1, Finset.sum_insert (by simp [hcd1, hcd2]), Finset.sum_pair hd12]
          have hca_w : w_ffd c_a = 68 := by
            dsimp only [w_ffd, wFfd_B4b3, wBase_B4b3]
            simp only [hb_ca.symm, hc0_ca.symm, ↓reduceIte]; split_ifs <;> linarith
          linarith [hw_ge45 d₁ hd1_gt, hw_ge45 d₂ hd2_gt]
        have hdb : 22 ≤ d_bin j_T1 := by
          dsimp only [d_bin]; simp only [↓reduceIte]; linarith [hd1 j_T1, hd3 j_T1]
        linarith
      · have h2 := ce.two_le_card_B j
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
              have hw213 : 213 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
                  calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (41 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge41 c
                linarith [hw_ge90 u (hallB j hj u huB hu3)]
              linarith
            · push Not at hB
              by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
              · have hlt : j < j_T1 := by
                  rcases lt_or_gt_of_ne hjT with h | hgt
                  · exact h
                  · obtain ⟨u, huB, hu4⟩ := hCsm; linarith [hgt_T1 j hj hgt u huB]
                have h3ge := hlt_T1_C j hj hlt hB
                have hstep : ∀ u : Fin ce.m, 41 + (if ce.v c_a ≤ ce.v u then (19 : ℝ) else 0) ≤
                    w_ffd u := fun u ↦ by
                  split_ifs with hu1
                  · linarith [hw_ge60 u (lt_of_lt_of_le hca_gt hu1)]
                  · linarith [hw_ge41 u]
                have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real,
                  h4] at hsum
                have h3r : (3 : ℝ) ≤ (((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u).card : ℝ) := by
                  exact_mod_cast h3ge
                push_cast at hsum; linarith
              · push Not at hCsm
                have hexD : ∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u := by
                  by_contra hno; push Not at hno
                  have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                    calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) :=
                      Finset.sum_le_sum hno
                      _ = 1 - x := by simp [h4]; ring
                  linarith
                by_cases hexE : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4
                · have hj_d : j ∈ S_d := Finset.mem_filter.mpr ⟨hj, hCsm, hexD, hexE⟩
                  obtain ⟨d₁', hd₁B, hd₁_gt'⟩ := hexD
                  have hcer : ((ce.B j).erase d₁').card = 3 := by
                    have := Finset.card_erase_add_one hd₁B; omega
                  have hw168 : 168 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                    rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase d₁', w_ffd c := by
                      calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁', (41 : ℝ) := by simp [hcer]; ring
                        _ ≤ ∑ c ∈ (ce.B j).erase d₁', w_ffd c :=
                          Finset.sum_le_sum fun c _ ↦ hw_ge41 c
                    linarith [hw_ge45 d₁' hd₁_gt']
                  have hdb : 12 ≤ d_bin j := by
                    dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]; linarith [hd1 j, hd2 j]
                  linarith
                · push Not at hexE
                  have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                    calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                      _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
                        Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
                  linarith
          · by_cases h3 : (ce.B j).card = 3
            · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
              · have hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card := by
                  obtain ⟨u, huB, hu3⟩ := hB
                  have hpos : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu3⟩⟩
                  have hne1 := hno_other_B1 j hj hjt; omega
                obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
                  ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
                have hb₁B := (Finset.mem_filter.mp hb₁).1
                have hb₂B := (Finset.mem_filter.mp hb₂).1
                have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
                have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
                  have := Finset.card_erase_add_one hb₁B
                  have := Finset.card_erase_add_one hb₂_er; omega
                obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
                have hw221 : 221 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                    hc_eq, Finset.sum_singleton]
                  linarith [hw_ge90 b₁ (hallB j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2),
                    hw_ge90 b₂ (hallB j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2), hw_ge41 c]
                linarith
              · push Not at hB
                have hlt : j < j_T1 := by
                  rcases lt_or_gt_of_ne hjT with h | hgt
                  · exact h
                  · exfalso
                    have hle : ∑ u ∈ ce.B j, ce.v u ≤ 3 / 4 := by
                      calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, (1 / 4 : ℝ) :=
                            Finset.sum_le_sum fun u hu ↦ hgt_T1 j hj hgt u hu
                        _ = 3 / 4 := by simp [h3]; ring
                    linarith
                have h3ge := hlt_T1_C j hj hlt hB
                have hEq : (ce.B j).filter (fun u ↦ ce.v c_a ≤ ce.v u) = ce.B j :=
                  Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
                have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  calc (180 : ℝ) = ∑ _u ∈ ce.B j, (60 : ℝ) := by simp [h3]; ring
                    _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ by
                        rw [← hEq] at hu
                        exact hw_ge60 u (lt_of_lt_of_le hca_gt (Finset.mem_filter.mp hu).2)
                linarith
            · have hc2 : (ce.B j).card = 2 := by omega
              obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
              have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
                rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
              have hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card := by
                have hne0 : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card := by
                  by_contra h0; push Not at h0
                  have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
                  have h1 : ce.v u₁ ≤ 1 / 3 := by
                    by_contra hgt
                    have hmem : u₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
                      Finset.mem_filter.mpr ⟨hBeq ▸ by simp, lt_of_not_ge hgt⟩
                    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
                  have h2 : ce.v u₂ ≤ 1 / 3 := by
                    by_contra hgt
                    have hmem : u₂ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
                      Finset.mem_filter.mpr ⟨hBeq ▸ by simp, lt_of_not_ge hgt⟩
                    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
                  linarith
                have hne1 := hno_other_B1 j hj hjt; omega
              have hEq : (ce.B j).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) = ce.B j :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
                have hu1 : u₁ ∈ ce.B j := hBeq ▸ Finset.mem_insert_self u₁ {u₂}
                rw [← hEq] at hu1; exact (Finset.mem_filter.mp hu1).2
              have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
                have hu2 : u₂ ∈ ce.B j :=
                  hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
                rw [← hEq] at hu2; exact (Finset.mem_filter.mp hu2).2
              have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                rw [hBeq, Finset.sum_pair hu12]
                linarith [hw_ge90 u₁ (hallB j hj u₁ (hBeq ▸ by simp) h13_1),
                  hw_ge90 u₂ (hallB j hj u₂ (hBeq ▸ by simp) h13_2)]
              linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 40 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j = 6 + 22 + 12 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, Finset.sum_ite_eq', hj_t2, hj_T1, ↓reduceIte,
        sum_ite_const_real]
      have hf : ce.nonAFfdIdx.filter (· ∈ S_d) = S_d := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rw [hf]
    rw [hsum_d]
    have h1 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
    linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 40 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 41 := ce.wFfd_B4b3_x hx5 hb_t2_3 hc0_gt hca_gt
  exact ce.master_contradiction (R := 180) (M := 220) (D := 40) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

/-! ### Top-level Case B elimination (`2/11 < v x ≤ 1/5`) -/

/-- **Case B Elimination**: no minimal counterexample has `v x ≤ 1 / 5`. -/
theorem binPacking_caseB (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5) : False := by
  classical
  have hx11 : (2 / 11 : ℝ) < ce.v ce.x := ce.two_elevenths_lt_vx
  by_cases hKne : ce.Kset.Nonempty
  · obtain ⟨ystar, _, _, _, _, hB_2x, hnonA_le, hK_ge, hK_bound⟩ := ce.k_blocking_theorem hKne
    by_cases hB1 : ce.v ystar ≤ (1 - ce.v ce.x) / 4
    · exact ce.caseB1 hx5 hB1 hB_2x hnonA_le
    · push Not at hB1
      by_cases hB2 : ce.v ystar ≤ 1 / 4
      · have hnot4 : ¬ (1 / 4 : ℝ) < ce.v ystar := not_lt.mpr hB2
        simp only [hnot4, ↓reduceIte] at hK_bound
        exact ce.caseB2 hx5 hB1 hB2 hB_2x hnonA_le hK_ge hK_bound
      · push Not at hB2
        simp only [hB2, ↓reduceIte, one_mul] at hK_bound
        by_cases hB3 : ce.v ystar ≤ (1 - ce.v ce.x) / 3
        · exact ce.caseB3 hx5 hB2 hB3 hB_2x hnonA_le hK_bound
        · push Not at hB3
          by_cases hB4a : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12
          · exact ce.caseB4a_lo hx5 hB3 hB4a hB_2x hnonA_le hK_bound
          · push Not at hB4a
            -- Extract whether a `T1` bin and/or a `bt2` bin exists in `nonAFfdIdx`.
            have hT1_dec :
                (∃ j ∈ ce.nonAFfdIdx, ∃ c_a d₁ d₂ : Fin ce.m,
                  c_a ≠ d₁ ∧ c_a ≠ d₂ ∧ d₁ ≠ d₂ ∧ ce.B j = {c_a, d₁, d₂} ∧
                  ce.v c_a ≤ 1 / 3 ∧ ce.v d₁ ≤ 1 / 4 ∧ ce.v d₂ ≤ 1 / 4) ∨
                (∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 3 → (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) →
                  2 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card) := by
              by_cases hno : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 3 →
                  (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) →
                  2 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
              · exact Or.inr hno
              · push Not at hno
                obtain ⟨j, hj, hc3, hall3, hlt2⟩ := hno
                have hex4 : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u := by
                  by_contra h0; push Not at h0
                  have hgt := ce.B_cost_gt j; rw [bundleCost_eq_sum] at hgt
                  have hle : ∑ u ∈ ce.B j, ce.v u ≤ 3 / 4 := by
                    calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, (1 / 4 : ℝ) := Finset.sum_le_sum h0
                      _ = 3 / 4 := by simp [hc3]; ring
                  linarith
                obtain ⟨c_a, hcaB, hca4⟩ := hex4
                have hcer : ((ce.B j).erase c_a).card = 2 := by
                  have := Finset.card_erase_add_one hcaB; omega
                obtain ⟨d₁, d₂, hd12, hEreq⟩ := Finset.card_eq_two.mp hcer
                have hcd1 : c_a ≠ d₁ :=
                  (Finset.mem_erase.mp (hEreq ▸ Finset.mem_insert_self d₁ {d₂})).1.symm
                have hcd2 : c_a ≠ d₂ := (Finset.mem_erase.mp
                  (hEreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂))).1.symm
                have hBj : ce.B j = {c_a, d₁, d₂} := by rw [← Finset.insert_erase hcaB, hEreq]
                have hd1_le : ce.v d₁ ≤ 1 / 4 := by
                  by_contra hgt
                  have hsub : ({c_a, d₁} : Finset _) ⊆
                      (ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u := by
                    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
                    · exact Finset.mem_filter.mpr ⟨hcaB, hca4⟩
                    · rw [Finset.mem_singleton.mp hu]
                      exact Finset.mem_filter.mpr ⟨hBj ▸ by simp, lt_of_not_ge hgt⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hcd1] at this; omega
                have hd2_le : ce.v d₂ ≤ 1 / 4 := by
                  by_contra hgt
                  have hsub : ({c_a, d₂} : Finset _) ⊆
                      (ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u := by
                    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
                    · exact Finset.mem_filter.mpr ⟨hcaB, hca4⟩
                    · rw [Finset.mem_singleton.mp hu]
                      exact Finset.mem_filter.mpr ⟨hBj ▸ by simp, lt_of_not_ge hgt⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hcd2] at this; omega
                exact Or.inl ⟨j, hj, c_a, d₁, d₂, hcd1, hcd2, hd12, hBj, hall3 c_a hcaB,
                  hd1_le, hd2_le⟩
            have hbt2_dec :
                (∃ j ∈ ce.nonAFfdIdx, ∃ b_t2 c_0 : Fin ce.m,
                  b_t2 ≠ c_0 ∧ ce.B j = {b_t2, c_0} ∧ (1 / 3 : ℝ) < ce.v b_t2 ∧ ce.v c_0 ≤ 1 / 3) ∨
                (∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 → ∀ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u) := by
              by_cases hno : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 →
                  ∀ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
              · exact Or.inr hno
              · push Not at hno
                obtain ⟨j, hj, hc2, c_0, hc0B, hc0_3⟩ := hno
                have hcer : ((ce.B j).erase c_0).card = 1 := by
                  have := Finset.card_erase_add_one hc0B; omega
                obtain ⟨b_t2, hb_eq⟩ := Finset.card_eq_one.mp hcer
                have hne : b_t2 ≠ c_0 :=
                  (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b_t2)).1
                have hBj : ce.B j = {b_t2, c_0} := by
                  rw [← Finset.insert_erase hc0B, hb_eq, Finset.pair_comm]
                have hcost := ce.B_cost_gt j
                rw [hBj, bundleCost_insert _ (by simp [hne]), bundleCost_singleton] at hcost
                exact Or.inl ⟨j, hj, b_t2, c_0, hne, hBj, by linarith, hc0_3⟩
            rcases hT1_dec with ⟨j_T1, hj_T1, c_a, d₁, d₂, hcd1, hcd2, hd12, hBj_T1, hca3, hd1_4,
              hd2_4⟩ |
                hnoT1
            · have hy_half : 1 / 2 - ce.v ce.x < ce.v ystar := by
                have hca_gt := (ce.T1_structure hx5 hj_T1 hcd1 hcd2 hd12 hBj_T1 hca3 hd1_4 hd2_4).1
                have hle := hnonA_le j_T1 hj_T1 c_a (hBj_T1 ▸ by simp) hca3
                linarith
              rcases hbt2_dec with ⟨j_t2, hj_t2, b_t2, c_0, hbt2_ne, hBj_t2, hb_t2_3, hc_0_3⟩ |
                  hnoBt2
              · exact ce.caseB4b_T1_hasBt2 hx5 hy_half hj_t2 hbt2_ne hBj_t2 hb_t2_3 hc_0_3
                  hj_T1 hcd1 hcd2 hd12 hBj_T1 hca3 hd1_4 hd2_4 hK_bound
              · exact ce.caseB4b_T1_noBt2 hx5 hy_half hB_2x hj_T1 hcd1 hcd2 hd12 hBj_T1
                  hca3 hd1_4 hd2_4 hnoBt2 hK_bound
            · rcases hbt2_dec with ⟨j_t2, hj_t2, b_t2, c_0, hbt2_ne, hBj_t2, hb_t2_3, hc_0_3⟩ |
                  hnoBt2
              · have hy_half : 1 / 2 - ce.v ce.x < ce.v ystar := by
                  have hcost := ce.B_cost_gt j_t2
                  rw [hBj_t2, bundleCost_insert _ (by simp [hbt2_ne]),
                    bundleCost_singleton] at hcost
                  have hb_mem : b_t2 ∈ ce.B j_t2 := hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0}
                  have hb_half := ce.mem_nonAFfd_le_half hj_t2 hb_mem
                  have hc0_le := hnonA_le j_t2 hj_t2 c_0 (hBj_t2 ▸ by simp) hc_0_3
                  linarith
                exact ce.caseB4b_noT1_hasBt2 hx5 hy_half hj_t2 hbt2_ne hBj_t2 hb_t2_3 hc_0_3
                  hnoT1 hK_bound
              · exact ce.caseB4a_hi_or_noT1_noBt2 hx5 hB4a hB_2x hnoT1 hnoBt2 hK_bound
  · exact ce.caseB0 hx5 (Finset.not_nonempty_iff_eq_empty.mp hKne)

end MinBinPackingCE

/-! ### Main `11/9` FFD Bin-Packing Theorem (Dósa–Li–Han–Tuza 2013) -/

/-- **Dósa–Li–Han–Tuza (2013) `11/9` FFD Bin-Packing Bound** (`arXiv:2411.04391`, §3,
`main.tex:279, 297`): if `0 < d`, `11 * d ≤ 9 * n`, `v` is a positive chore cost function,
and `mms d hd v ≤ 1`, then `FFD(M, v, 1)` allocates all chores into `n` bins. -/
theorem ffd_le_of_opt_le_nine_elevenths {n d m : ℕ} (hd : 0 < d) (h11 : 11 * d ≤ 9 * n)
    {v : Fin m → ℝ} (hv : IsPositiveCost v) (hmms : mms d hd v ≤ 1) :
    (ffdAlloc n hv.nonneg (by norm_num : (0 : ℝ) ≤ 1)).IsComplete := by
  by_contra hfail
  obtain ⟨ce⟩ := exists_minBinPackingCE hd h11 hv hmms hfail
  by_cases hx5 : ce.v ce.x ≤ 1 / 5
  · exact ce.binPacking_caseB hx5
  · exact ce.binPacking_caseA (lt_of_not_ge hx5) ce.vx_le_quarter

end Papers.arxiv_2411_04391
