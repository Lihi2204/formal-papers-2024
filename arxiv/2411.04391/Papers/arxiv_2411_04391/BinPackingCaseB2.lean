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

public import Papers.arxiv_2411_04391.BinPackingCaseB1

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case B Subcases `B1` and `B2` (`arXiv:2411.04391`, §3)

This module eliminates Case B (`2/11 < v x ≤ 1/5`, `Kset.Nonempty`) whenever `v y* ≤ 1 / 4`:
* `B1`: `v y* ≤ (1 - v x) / 4`,
* `B2`: `(1 - v x) / 4 < v y* ≤ 1 / 4` (unified across `B2a` and `B2b` via `K_hi`-blocking).

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB1`: eliminates `v y* ≤ (1 - v x) / 4`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB2`: eliminates `(1 - v x) / 4 < v y* ≤ 1 / 4`.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### OPT-bin checkers for `B1`, `B2`, and `B3` (`by decide`) -/

private theorem opt_B1_ok :
    optCheckAll 5 330 120 true
      ![135, 110, 60] ![132, 110, 66] ![50, 35, 20]
      ![true, true, false] ![false, false, false] = true := by
  decide

private theorem opt_B2_ok :
    optCheckAll 5 660 220 true
      ![270, 240, 220, 150, 135, 120] ![264, 264, 220, 132, 132, 132]
      ![90, 83, 60, 50, 45, 39]
      ![true, true, true, true, true, false] ![false, false, false, false, false, false] =
        true := by
  decide

/-! ### Subcase `B1`: `v y* ≤ (1 - v x) / 4` -/

theorem caseB1 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hyle : ce.v ystar ≤ (1 - ce.v ce.x) / 4)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar) :
    False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  let b : Fin ce.m → ℝ := fun u ↦
    if (1 - x) / 2 < ce.v u then 50 else if (1 / 3 : ℝ) < ce.v u then 35 else 20
  let w : Fin ce.m → ℝ := fun u ↦ 100 * ce.v u + b u
  have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w u ≤ 220 := by
    intro k _
    let tag : Fin ce.m → Fin 3 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0 else if (1 / 3 : ℝ) < ce.v u then 1 else 2
    let wN : Fin 3 → ℕ := ![50, 35, 20]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 120 := by
      refine optCheckAll_sound opt_B1_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
        (fun _ _ ↦ rfl)
      · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
      · simp only [tag] at hs ⊢
        split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
    have hb_le : ∑ u ∈ ce.O.bundle k, b u ≤ 120 := by
      calc ∑ u ∈ ce.O.bundle k, b u
          = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
            push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [b, tag, wN]; split_ifs <;> norm_num
        _ ≤ 120 := by exact_mod_cast hbound
    have hv_le : ∑ u ∈ ce.O.bundle k, ce.v u ≤ 1 := by
      simpa only [bundleCost_eq_sum] using ce.hO_cost k
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hA : (∑ z ∈ ce.Zset, w z) - (∑ y ∈ ce.Yset, w y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w u - w u) ≤ (220 - 180) * (ce.kA : ℝ) := by
    simp only [sub_self, Finset.sum_const_zero, add_zero]
    have hb_step : ∀ u : Fin ce.m, b u = 20 +
        (if (1 / 3 : ℝ) < ce.v u then (15 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (15 : ℝ) else 0) := by
      intro u; simp only [b]; split_ifs <;> linarith
    have hsum_b : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, b u =
        20 * (S.card : ℝ) +
        15 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        15 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hb_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hdom1 : ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 3 : ℝ)) (by norm_num)
    have hdom2 : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤ (ce.kA : ℝ) := by
      have := ce.card_Z_sub_Y_le; have := ce.kA_partition_card
      exact_mod_cast (by omega : (ce.Zset.card : ℤ) - (ce.Yset.card : ℤ) ≤ (ce.kA : ℤ))
    have hv_diff : (∑ z ∈ ce.Zset, ce.v z) - (∑ y ∈ ce.Yset, ce.v y) ≤ x * (ce.kA : ℝ) := by
      simpa only [mul_comm] using ce.sum_Z_sub_sum_Y_le
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w u =
        100 * (∑ u ∈ S, ce.v u) + ∑ u ∈ S, b u := fun S ↦ by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hkA_nn : (0 : ℝ) ≤ (ce.kA : ℝ) := Nat.cast_nonneg _
    rw [hsum_w, hsum_w, hsum_b, hsum_b]
    nlinarith
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_b := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1
  have hShi_le1 : S_hi.card ≤ 1 := ce.card_single_gt_le_one ((1 - x) / 2)
  have hSb_le1 : S_b.card ≤ 1 := ce.card_single_gt_le_one (1 / 3 : ℝ)
  have hb_ge20 : ∀ u : Fin ce.m, 20 ≤ b u := fun u ↦ by simp only [b]; split_ifs <;> norm_num
  have hb_ge35 : ∀ u : Fin ce.m, (1 / 3 : ℝ) < ce.v u → 35 ≤ b u := fun u hu ↦ by
    simp only [b]; split_ifs <;> linarith
  have hb_eq50 : ∀ u : Fin ce.m, (1 - x) / 2 < ce.v u → b u = 50 := fun u hu ↦ by
    simp only [b, hu, ↓reduceIte]
  have hper : ∀ j ∈ ce.nonAFfdIdx,
      180 - ((if j ∈ S_hi then (15 : ℝ) else 0) + (if j ∈ S_b then 5 else 0)) ≤
      ∑ u ∈ ce.B j, w u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hw_eq : ∑ u ∈ ce.B j, w u = 100 * (∑ u ∈ ce.B j, ce.v u) + ∑ u ∈ ce.B j, b u := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h100 : (80 : ℝ) ≤ 100 * ∑ u ∈ ce.B j, ce.v u := by linarith
    have hd_nn : 0 ≤ (if j ∈ S_hi then (15 : ℝ) else 0) + (if j ∈ S_b then 5 else 0) := by
      split_ifs <;> norm_num
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hb100 : 100 ≤ ∑ u ∈ ce.B j, b u := by
        calc (100 : ℝ) ≤ ((ce.B j).card : ℝ) * 20 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (20 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, b u := Finset.sum_le_sum fun u _ ↦ hb_ge20 u
      linarith
    · have hB_ex : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u := by
        by_contra hno; push Not at hno
        have hle4 : (ce.B j).card ≤ 4 := by omega
        have hsum_le : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
          calc ∑ u ∈ ce.B j, ce.v u
              ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) :=
                Finset.sum_le_sum fun u hu ↦ (hnonA_le j hj u hu (hno u hu)).trans hyle
            _ = ((ce.B j).card : ℝ) * ((1 - x) / 4) := by simp
            _ ≤ 4 * ((1 - x) / 4) := by
                have : ((ce.B j).card : ℝ) ≤ 4 := by exact_mod_cast hle4
                nlinarith
            _ = 1 - x := by ring
        linarith
      by_cases h4 : (ce.B j).card = 4
      · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
        · have hstep : ∀ u : Fin ce.m, 20 + (if (1 / 3 : ℝ) < ce.v u then (15 : ℝ) else 0) ≤
              b u := fun u ↦ by
            split_ifs with h
            · linarith [hb_ge35 u h]
            · linarith [hb_ge20 u]
          have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real,
            h4] at hsum
          have h2r : (2 : ℝ) ≤ (((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) := by
            exact_mod_cast hB2
          push_cast at hsum; linarith
        · obtain ⟨u, huB, hu3⟩ := hB_ex
          have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
            have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
              Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu3⟩⟩
            omega
          have hj_Sb : j ∈ S_b := Finset.mem_filter.mpr ⟨hj, hB1⟩
          have hcer : ((ce.B j).erase u).card = 3 := by
            have := Finset.card_erase_add_one huB; omega
          have hb95 : 95 ≤ ∑ c ∈ ce.B j, b c := by
            rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hrest : 60 ≤ ∑ c ∈ (ce.B j).erase u, b c := by
              calc (60 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (20 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ c ∈ (ce.B j).erase u, b c := Finset.sum_le_sum fun c _ ↦ hb_ge20 c
            linarith [hb_ge35 u hu3]
          have hd5 : 5 ≤ (if j ∈ S_hi then (15 : ℝ) else 0) + (if j ∈ S_b then 5 else 0) := by
            simp only [hj_Sb, ↓reduceIte]; split_ifs <;> norm_num
          linarith
      · by_cases h3 : (ce.B j).card = 3
        · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
          · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
              ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
            have hb₁B := (Finset.mem_filter.mp hb₁).1
            have hb₂B := (Finset.mem_filter.mp hb₂).1
            have hb₁_gt := hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2
            have hb₂_gt := hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2
            have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
            have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
              have := Finset.card_erase_add_one hb₁B
              have := Finset.card_erase_add_one hb₂_er; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
            have hv_gt : (10 / 11 : ℝ) < ∑ u ∈ ce.B j, ce.v u := by
              rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                hc_eq, Finset.sum_singleton]
              linarith [ce.hx_min c]
            have hb90 : 90 ≤ ∑ u ∈ ce.B j, b u := by
              rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                hc_eq, Finset.sum_singleton]
              linarith [hb_ge35 b₁ (Finset.mem_filter.mp hb₁).2,
                hb_ge35 b₂ (Finset.mem_filter.mp hb₂).2, hb_ge20 c]
            linarith
          · obtain ⟨u, huB, hu3⟩ := hB_ex
            have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
              have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu3⟩⟩
              omega
            have hj_Sb : j ∈ S_b := Finset.mem_filter.mpr ⟨hj, hB1⟩
            have hcer : ((ce.B j).erase u).card = 2 := by
              have := Finset.card_erase_add_one huB; omega
            have hu_hi : (1 - x) / 2 < ce.v u := by
              have hrest : ∑ c ∈ (ce.B j).erase u, ce.v c ≤ (1 - x) / 2 := by
                calc ∑ c ∈ (ce.B j).erase u, ce.v c
                    ≤ ∑ _c ∈ (ce.B j).erase u, ((1 - x) / 4) := Finset.sum_le_sum fun c hc ↦ by
                      have hcB := Finset.mem_of_mem_erase hc
                      have hne : c ≠ u := (Finset.mem_erase.mp hc).1
                      have hc3 : ce.v c ≤ 1 / 3 := by
                        by_contra hgt
                        have hsub : ({u, c} : Finset _) ⊆
                            (ce.B j).filter fun z ↦ (1 / 3 : ℝ) < ce.v z := by
                          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                          · exact Finset.mem_filter.mpr ⟨huB, hu3⟩
                          · rw [Finset.mem_singleton.mp hz]
                            exact Finset.mem_filter.mpr ⟨hcB, lt_of_not_ge hgt⟩
                        have := Finset.card_le_card hsub
                        rw [Finset.card_pair hne.symm] at this; omega
                      exact (hnonA_le j hj c hcB hc3).trans hyle
                  _ = (1 - x) / 2 := by simp [hcer]; ring
              rw [← Finset.insert_erase huB,
                Finset.sum_insert (Finset.notMem_erase _ _)] at hcost_gt
              linarith
            have hShi1 : j ∈ S_hi := by
              refine Finset.mem_filter.mpr ⟨hj, ?_⟩
              have hsub : (ce.B j).filter (fun z ↦ (1 - x) / 2 < ce.v z) ⊆
                  (ce.B j).filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) := fun z hz ↦
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
                  by linarith [(Finset.mem_filter.mp hz).2]⟩
              have hle1 := (Finset.card_le_card hsub).trans hB1.le
              have hpos : 0 < ((ce.B j).filter fun z ↦ (1 - x) / 2 < ce.v z).card :=
                Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu_hi⟩⟩
              omega
            have hb90 : 90 ≤ ∑ c ∈ ce.B j, b c := by
              rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hrest : 40 ≤ ∑ c ∈ (ce.B j).erase u, b c := by
                calc (40 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (20 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ c ∈ (ce.B j).erase u, b c := Finset.sum_le_sum fun c _ ↦ hb_ge20 c
              linarith [hb_eq50 u hu_hi]
            have hd15 : 15 ≤ (if j ∈ S_hi then (15 : ℝ) else 0) + (if j ∈ S_b then 5 else 0) := by
              simp only [hShi1, hj_Sb, ↓reduceIte]; norm_num
            linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
          have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
            by_contra hle
            linarith [(hnonA_le j hj u₁ (hBeq ▸ by simp) (le_of_not_gt hle)).trans hyle]
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
            by_contra hle
            linarith [(hnonA_le j hj u₂ (hBeq ▸ by simp) (le_of_not_gt hle)).trans hyle]
          by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
          · have hb100 : 100 ≤ ∑ u ∈ ce.B j, b u := by
              rw [hBeq, Finset.sum_pair hu12]
              linarith [hb_eq50 u₁ hboth.1, hb_eq50 u₂ hboth.2]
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
            have hb85 : 85 ≤ ∑ u ∈ ce.B j, b u := by
              rw [hBeq, Finset.sum_pair hu12]
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · linarith [hb_eq50 u₁ h1, hb_ge35 u₂ h13_2]
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                linarith [hb_eq50 u₂ h2', hb_ge35 u₁ h13_1]
            have hd15 : 15 ≤ (if j ∈ S_hi then (15 : ℝ) else 0) + (if j ∈ S_b then 5 else 0) := by
              simp only [hShi1, ↓reduceIte]; split_ifs <;> norm_num
            linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 20 ≤ ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      sum_ite_const_real, sum_ite_const_real] at hsum
    have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
    rw [hf S_hi (Finset.filter_subset _ _), hf S_b (Finset.filter_subset _ _)] at hsum
    have hr1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast hShi_le1
    have hr2 : (S_b.card : ℝ) ≤ 1 := by exact_mod_cast hSb_le1
    linarith
  have hwx : (20 : ℝ) < w ce.x := by
    have hbx : b ce.x = 20 := by simp only [b]; split_ifs <;> linarith
    simp only [w, hbx]; linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 20) (by norm_num) (by norm_num)
    w w hOPT hFFD hA hwx

/-! ### Subcase `B2`: `(1 - v x) / 4 < v y* ≤ 1 / 4` (unified `B2a` and `B2b`) -/

private noncomputable def wFfd_B2 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if 2 * x < ce.v u then 83
  else if (1 / 3 : ℝ) < ce.v u then 60
  else if (1 - x) / 4 < ce.v u then 45
  else 39

private theorem caseB2_core_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    (inBand : Fin ce.m → Prop) [DecidablePred inBand]
    (hband : ∀ u, inBand u → (1 - 3 * ce.v ce.x) / 2 < ce.v u ∧ ce.v u ≤ 1 / 3)
    (K_hi : Finset (Fin ce.kA)) (hKhi_sub : K_hi ⊆ ce.Kset)
    (hKlo : ∀ r ∈ ce.Kset \ K_hi, ∀ y ∈ ce.Yi r, ce.v y ≤ (1 - 3 * ce.v ce.x) / 2)
    (hKhi_gt : ∀ r ∈ K_hi, ∀ y ∈ ce.Yi r, (1 - ce.v ce.x) / 4 < ce.v y)
    (hKhi_bound : K_hi.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card) :
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B2 ce u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B2 ce z) - (∑ y ∈ ce.Yset, wFfd_B2 ce y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B2 ce u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ)) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 6 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0
      else if 2 * x < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if inBand u then 3
      else if (1 - x) / 4 < ce.v u then 4
      else 5
    let wN : Fin 6 → ℕ := ![90, 83, 60, 50, 45, 39]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B2_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
        (fun _ _ ↦ rfl)
      · simp only [tag]; split_ifs with h0 h1 h2 h3 h4
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith [(hband u h3).1]
        · norm_num; linarith
        · norm_num; linarith [ce.hx_min u]
      · simp only [tag] at hs ⊢
        split_ifs at hs ⊢ with h0 h1 h2 h3 h4
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith [(hband u h3).1]
        · norm_num; linarith
        · simp at hs
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [w_opt, wFfd_B2, tag, wN]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : (1 - x) / 2 < ce.v u
          · have hn : ¬ inBand u := fun h ↦ by linarith [(hband u h).2]
            simp only [h0, hn, ↓reduceIte]; norm_num
          · by_cases h1 : 2 * x < ce.v u
            · have hn : ¬ inBand u := fun h ↦ by linarith [(hband u h).2]
              simp only [h0, h1, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hn : ¬ inBand u := fun h ↦ by linarith [(hband u h).2]
                simp only [h0, h1, h2, hn, ↓reduceIte]; norm_num
              · by_cases h3 : inBand u
                · have h4 : (1 - x) / 4 < ce.v u := by linarith [(hband u h3).1]
                  simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
                · by_cases h4 : (1 - x) / 4 < ce.v u <;>
                    simp only [h0, h1, h2, h3, h4, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · let w_base : Fin ce.m → ℝ := fun u ↦ 39 + if (1 - x) / 4 < ce.v u then 6 else 0
    have hw_decomp : ∀ u : Fin ce.m, wFfd_B2 ce u = w_base u +
        (if (1 / 3 : ℝ) < ce.v u then (15 : ℝ) else 0) +
        (if 2 * x < ce.v u then (23 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (7 : ℝ) else 0) := by
      intro u; dsimp only [wFfd_B2, w_base]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      split_ifs <;> linarith
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B2 ce u =
        (∑ u ∈ S, w_base u) +
        15 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        23 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        7 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_decomp, Finset.sum_add_distrib, sum_ite_const_real]
    have hbase_ge39 : ∀ u, (39 : ℝ) ≤ w_base u :=
      fun u ↦ by dsimp only [w_base]; split_ifs <;> norm_num
    have hbase_le45 : ∀ u, w_base u ≤ 45 := fun u ↦ by dsimp only [w_base]; split_ifs <;> norm_num
    have hbase_diff : (∑ z ∈ ce.Zset, w_base z) - (∑ y ∈ ce.Yset, w_base y) ≤
        39 * ((ce.Kset \ K_hi).card : ℝ) + 45 * (K_hi.card : ℝ) +
        45 * (ce.KbigSet.card : ℝ) + 12 * (ce.K3set.card : ℝ) + 6 * (ce.N1set.card : ℝ) := by
      rw [ce.Zset_eq_biUnion, ce.Yset_eq_biUnion,
        Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij),
        Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij), ← Finset.sum_sub_distrib]
      have hper_i : ∀ i : Fin ce.kA,
          (∑ z ∈ ce.Zi i, w_base z) - (∑ y ∈ ce.Yi i, w_base y) ≤
          (if i ∈ ce.Kset \ K_hi then (39 : ℝ) else 0) + (if i ∈ K_hi then 45 else 0) +
          (if i ∈ ce.KbigSet then 45 else 0) + (if i ∈ ce.K3set then 12 else 0) +
          (if i ∈ ce.N1set then 6 else 0) := by
        intro i
        have hY1 := ce.one_le_card_Yi i; have hY2 := ce.card_Yi_le_two i
        have hZ1 := ce.one_le_card_Zi i; have hZ2 := ce.card_Zi_le_two i
        have hnn1 : (0 : ℝ) ≤ if i ∈ ce.Kset \ K_hi then (39 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hnn2 : (0 : ℝ) ≤ if i ∈ K_hi then (45 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn3 : (0 : ℝ) ≤ if i ∈ ce.KbigSet then (45 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn4 : (0 : ℝ) ≤ if i ∈ ce.K3set then (12 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn5 : (0 : ℝ) ≤ if i ∈ ce.N1set then (6 : ℝ) else 0 := by split_ifs <;> norm_num
        by_cases hN1 : (ce.Zi i).card = 1
        · have hi : i ∈ ce.N1set := ce.mem_N1set.mpr hN1
          have hz_le : ∑ z ∈ ce.Zi i, w_base z ≤ 45 := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hN1
            rw [hz, Finset.sum_singleton]; exact hbase_le45 z
          have hy_ge : 39 ≤ ∑ y ∈ ce.Yi i, w_base y := by
            calc (39 : ℝ) ≤ ((ce.Yi i).card : ℝ) * 39 := by
                  have : (1 : ℝ) ≤ ((ce.Yi i).card : ℝ) := by exact_mod_cast hY1
                  linarith
              _ = ∑ _y ∈ ce.Yi i, (39 : ℝ) := by simp
              _ ≤ ∑ y ∈ ce.Yi i, w_base y := Finset.sum_le_sum fun y _ ↦ hbase_ge39 y
          simp only [hi, ↓reduceIte]; linarith
        · have hZc2 : (ce.Zi i).card = 2 := by omega
          by_cases hYc2 : (ce.Yi i).card = 2
          · have hi : i ∈ ce.K3set := ce.mem_K3set.mpr ⟨hYc2, hZc2⟩
            have hz_le : ∑ z ∈ ce.Zi i, w_base z ≤ 90 := by
              calc ∑ z ∈ ce.Zi i, w_base z ≤ ∑ _z ∈ ce.Zi i, (45 : ℝ) :=
                    Finset.sum_le_sum fun z _ ↦ hbase_le45 z
                _ = 90 := by simp [hZc2]; ring
            have hy_ge : 78 ≤ ∑ y ∈ ce.Yi i, w_base y := by
              calc (78 : ℝ) = ∑ _y ∈ ce.Yi i, (39 : ℝ) := by simp [hYc2]; ring
                _ ≤ ∑ y ∈ ce.Yi i, w_base y := Finset.sum_le_sum fun y _ ↦ hbase_ge39 y
            simp only [hi, ↓reduceIte]; linarith
          · have hYc1 : (ce.Yi i).card = 1 := by omega
            obtain ⟨y, hYeq⟩ := Finset.card_eq_one.mp hYc1
            have hyY : y ∈ ce.Yi i := hYeq ▸ Finset.mem_singleton_self y
            by_cases hbig : ∃ u ∈ ce.Yi i, (1 / 3 : ℝ) < ce.v u
            · have hi : i ∈ ce.KbigSet := ce.mem_KbigSet.mpr ⟨hYc1, hZc2, hbig⟩
              obtain ⟨u, huY, hu3⟩ := hbig
              have huy : u = y := Finset.mem_singleton.mp (hYeq ▸ huY)
              rw [huy] at hu3
              have hwy : w_base y = 45 := by dsimp only [w_base]; split_ifs <;> linarith
              have hz_le : ∑ z ∈ ce.Zi i, w_base z ≤ 90 := by
                calc ∑ z ∈ ce.Zi i, w_base z ≤ ∑ _z ∈ ce.Zi i, (45 : ℝ) :=
                      Finset.sum_le_sum fun z _ ↦ hbase_le45 z
                  _ = 90 := by simp [hZc2]; ring
              rw [hYeq, Finset.sum_singleton, hwy]; simp only [hi, ↓reduceIte]; linarith
            · push Not at hbig
              have hiK : i ∈ ce.Kset := ce.mem_Kset.mpr ⟨hYc1, hZc2, hbig⟩
              by_cases hiKhi : i ∈ K_hi
              · have hy_gt := hKhi_gt i hiKhi y hyY
                have hwy : w_base y = 45 := by dsimp only [w_base]; split_ifs; norm_num
                have hz_le : ∑ z ∈ ce.Zi i, w_base z ≤ 90 := by
                  calc ∑ z ∈ ce.Zi i, w_base z ≤ ∑ _z ∈ ce.Zi i, (45 : ℝ) :=
                        Finset.sum_le_sum fun z _ ↦ hbase_le45 z
                    _ = 90 := by simp [hZc2]; ring
                rw [hYeq, Finset.sum_singleton, hwy]; simp only [hiKhi, ↓reduceIte]; linarith
              · have hiLo : i ∈ ce.Kset \ K_hi := Finset.mem_sdiff.mpr ⟨hiK, hiKhi⟩
                have hy_le := hKlo i hiLo y hyY
                obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZc2
                have hlt := ce.sum_Zi_sub_sum_Yi_lt i
                rw [hZeq, hYeq, Finset.sum_pair hz12, Finset.sum_singleton] at hlt
                have hdiff39 : (∑ z ∈ ce.Zi i, w_base z) - (∑ u ∈ ce.Yi i, w_base u) ≤ 39 := by
                  rw [hZeq, hYeq, Finset.sum_pair hz12, Finset.sum_singleton]
                  by_cases hyD : (1 - x) / 4 < ce.v y
                  · have hwy : w_base y = 45 := by dsimp only [w_base]; split_ifs; norm_num
                    by_cases hz1D : (1 - x) / 4 < ce.v z₁
                    · have hz2_le : ce.v z₂ ≤ (1 - x) / 4 := by linarith
                      have hw2 : w_base z₂ = 39 := by dsimp only [w_base]; split_ifs <;> linarith
                      linarith [hbase_le45 z₁]
                    · have hw1 : w_base z₁ = 39 := by dsimp only [w_base]; split_ifs; norm_num
                      linarith [hbase_le45 z₂]
                  · have hz1_le : ce.v z₁ ≤ (1 - x) / 4 := by linarith [ce.hx_min z₂]
                    have hz2_le : ce.v z₂ ≤ (1 - x) / 4 := by linarith [ce.hx_min z₁]
                    have hw1 : w_base z₁ = 39 := by dsimp only [w_base]; split_ifs <;> linarith
                    have hw2 : w_base z₂ = 39 := by dsimp only [w_base]; split_ifs <;> linarith
                    linarith [hbase_ge39 y]
                simp only [hiLo, ↓reduceIte]; linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper_i i
      simp only [Finset.sum_add_distrib, sum_ite_const_real, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at hsum
      linarith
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
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B2 ce u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B2 ce u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B2 ce u - w_opt u = if inBand u then (-5 : ℝ) else 0 := fun u ↦ by
          dsimp only [w_opt]; split_ifs <;> ring
        simp_rw [hrew, sum_ite_const_real]
      rw [Finset.sum_congr rfl hper_k, ← Finset.mul_sum]
    have hKhi_r : (K_hi.card : ℝ) ≤ 4 * (ce.K3set.card : ℝ) + 2 * (ce.KbigSet.card : ℝ) +
        3 * (ce.N1set.card : ℝ) +
        ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      exact_mod_cast hKhi_bound
    have hKsplit : ((ce.Kset \ K_hi).card : ℝ) + (K_hi.card : ℝ) = (ce.Kset.card : ℝ) := by
      have hcard := Finset.card_sdiff_add_card_eq_card hKhi_sub
      exact_mod_cast hcard
    have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
        (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
    have hKlo_nn : (0 : ℝ) ≤ ((ce.Kset \ K_hi).card : ℝ) := Nat.cast_nonneg _
    have hK3_nn : (0 : ℝ) ≤ (ce.K3set.card : ℝ) := Nat.cast_nonneg _
    have hN1_nn : (0 : ℝ) ≤ (ce.N1set.card : ℝ) := Nat.cast_nonneg _
    rw [hsum_w, hsum_w, hopt_diff]
    linarith

private theorem caseB2_core (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le4 : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ 1 / 4)
    (inBand : Fin ce.m → Prop) [DecidablePred inBand]
    (hband : ∀ u, inBand u → (1 - 3 * ce.v ce.x) / 2 < ce.v u ∧ ce.v u ≤ 1 / 3)
    (K_hi : Finset (Fin ce.kA)) (hKhi_sub : K_hi ⊆ ce.Kset)
    (hKlo : ∀ r ∈ ce.Kset \ K_hi, ∀ y ∈ ce.Yi r, ce.v y ≤ (1 - 3 * ce.v ce.x) / 2)
    (hKhi_gt : ∀ r ∈ K_hi, ∀ y ∈ ce.Yi r, (1 - ce.v ce.x) / 4 < ce.v y)
    (hKhi_bound : K_hi.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  let w_ffd : Fin ce.m → ℝ := wFfd_B2 ce
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ := ce.caseB2_core_opt_A hx5 inBand hband K_hi hKhi_sub hKlo hKhi_gt hKhi_bound
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_b := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hShi_le1 : S_hi.card ≤ 1 := ce.card_single_gt_le_one ((1 - x) / 2)
  have hSb_le1 : S_b.card ≤ 1 := ce.card_single_gt_le_one (1 / 3 : ℝ)
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hw_ge39 : ∀ u, (39 : ℝ) ≤ w_ffd u := fun u ↦ by
    dsimp only [w_ffd, wFfd_B2]; split_ifs <;> norm_num
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B2]; split_ifs <;> linarith
  have hw_ge83 : ∀ u, 2 * x < ce.v u → 83 ≤ w_ffd u := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B2]; split_ifs <;> linarith
  have hw_eq90 : ∀ u, (1 - x) / 2 < ce.v u → w_ffd u = 90 := fun u hu ↦ by
    dsimp only [w_ffd, wFfd_B2]; split_ifs <;> linarith
  have hper : ∀ j ∈ ce.nonAFfdIdx,
      180 - ((if j ∈ S_hi then (7 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
        (if j ∈ S_d then 18 else 0)) ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ (if j ∈ S_hi then (7 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
        (if j ∈ S_d then 18 else 0) := by split_ifs <;> norm_num
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hw195 : 195 ≤ ∑ u ∈ ce.B j, w_ffd u := by
        calc (195 : ℝ) ≤ ((ce.B j).card : ℝ) * 39 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (39 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge39 u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
        · obtain ⟨u, huB, hu3⟩ := hB
          have hcer : ((ce.B j).erase u).card = 3 := by
            have := Finset.card_erase_add_one huB; omega
          have hw200 : 200 ≤ ∑ c ∈ ce.B j, w_ffd c := by
            rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hrest : 117 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
              calc (117 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (39 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge39 c
            linarith [hw_ge83 u (hB_2x j hj u huB hu3)]
          linarith
        · push Not at hB
          have hall14 : ∀ u ∈ ce.B j, ce.v u ≤ 1 / 4 := fun u hu ↦ hnonA_le4 j hj u hu (hB u hu)
          have hexD : ∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u := by
            by_contra hno; push Not at hno
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
              calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) := Finset.sum_le_sum hno
                _ = 1 - x := by simp [h4]; ring
            linarith
          by_cases hexE : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4
          · have hj_d : j ∈ S_d := Finset.mem_filter.mpr ⟨hj, hall14, hexD, hexE⟩
            obtain ⟨d₁, hd₁B, hd₁_gt⟩ := hexD
            have hcer : ((ce.B j).erase d₁).card = 3 := by
              have := Finset.card_erase_add_one hd₁B; omega
            have hw162 : 162 ≤ ∑ c ∈ ce.B j, w_ffd c := by
              rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hrest : 117 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
                calc (117 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (39 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge39 c
              linarith [hw_ge45 d₁ hd₁_gt]
            have hd18 : 18 ≤ (if j ∈ S_hi then (7 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
                (if j ∈ S_d then 18 else 0) := by
              simp only [hj_d, ↓reduceIte]; split_ifs <;> norm_num
            linarith
          · push Not at hexE
            have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
            linarith
      · by_cases h3 : (ce.B j).card = 3
        · have hB_ex : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u := by
            by_contra hno; push Not at hno
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 3 / 4 := by
              calc ∑ u ∈ ce.B j, ce.v u
                  ≤ ∑ _u ∈ ce.B j, (1 / 4 : ℝ) :=
                    Finset.sum_le_sum fun u hu ↦ hnonA_le4 j hj u hu (hno u hu)
                _ = 3 / 4 := by simp [h3]; ring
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
            have hw205 : 205 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                hc_eq, Finset.sum_singleton]
              linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2),
                hw_ge83 b₂ (hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2), hw_ge39 c]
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
                have hrest : 78 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
                  calc (78 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (39 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge39 u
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
                linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B hb₁3), hw_ge45 d₁ hd₁_gt, hw_ge39 c]
            have hd13 : 13 ≤ (if j ∈ S_hi then (7 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
                (if j ∈ S_d then 18 else 0) := by
              simp only [hj_Sb, ↓reduceIte]; split_ifs <;> norm_num
            linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
          have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
            by_contra hle; linarith [hnonA_le4 j hj u₁ (hBeq ▸ by simp) (le_of_not_gt hle)]
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
            by_contra hle; linarith [hnonA_le4 j hj u₂ (hBeq ▸ by simp) (le_of_not_gt hle)]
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
            have hd7 : 7 ≤ (if j ∈ S_hi then (7 : ℝ) else 0) + (if j ∈ S_b then 13 else 0) +
                (if j ∈ S_d then 18 else 0) := by
              simp only [hShi1, ↓reduceIte]; split_ifs <;> norm_num
            linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 38 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      sum_ite_const_real] at hsum
    have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
    rw [hf S_hi (Finset.filter_subset _ _), hf S_b (Finset.filter_subset _ _),
      hf S_d (Finset.filter_subset _ _)] at hsum
    have hr1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast hShi_le1
    have hr2 : (S_b.card : ℝ) ≤ 1 := by exact_mod_cast hSb_le1
    have hr3 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
    linarith
  have hwx : w_ffd ce.x = 39 := by dsimp only [w_ffd, wFfd_B2]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 38) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

/-- `K_hi`-blocking bound when `K_hi` is nonempty. -/
private theorem k_hi_blocking (ce : MinBinPackingCE)
    (hKhi_ne : (ce.Kset.filter fun r ↦ ∃ y ∈ ce.Yi r, (1 - 3 * ce.v ce.x) / 2 < ce.v y).Nonempty) :
    let K_hi := ce.Kset.filter fun r ↦ ∃ y ∈ ce.Yi r, (1 - 3 * ce.v ce.x) / 2 < ce.v y
    ∃ y_hi : Fin ce.m,
      (1 - 3 * ce.v ce.x) / 2 < ce.v y_hi ∧ ce.v y_hi ≤ 1 / 3 ∧
      (∀ r ∈ K_hi, ∀ y ∈ ce.Yi r, ce.v y_hi ≤ ce.v y ∧ ce.v y ≤ 1 / 3) ∧
      K_hi.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
        ∑ k ∈ ce.nonAOptIdx,
          ((ce.O.bundle k).filter fun u ↦ ce.v y_hi ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  set K_hi := ce.Kset.filter fun r ↦ ∃ y ∈ ce.Yi r, (1 - 3 * x) / 2 < ce.v y
  set i_hi : Fin ce.kA := K_hi.max' hKhi_ne
  have hi_mem : i_hi ∈ K_hi := Finset.max'_mem K_hi hKhi_ne
  have hi_K : i_hi ∈ ce.Kset := (Finset.mem_filter.mp hi_mem).1
  obtain ⟨hY1_hi, hZ2_hi, hYle_hi⟩ := ce.mem_Kset.mp hi_K
  obtain ⟨y_hi, hy_hi_eq⟩ := Finset.card_eq_one.mp hY1_hi
  have hy_hi_mem : y_hi ∈ ce.Yi i_hi := hy_hi_eq ▸ Finset.mem_singleton_self y_hi
  have hy_hi_le : ce.v y_hi ≤ 1 / 3 := hYle_hi y_hi hy_hi_mem
  have hy_hi_gt : (1 - 3 * x) / 2 < ce.v y_hi := by
    obtain ⟨y', hy', hgt'⟩ := (Finset.mem_filter.mp hi_mem).2
    have heq : y' = y_hi := Finset.mem_singleton.mp (hy_hi_eq ▸ hy')
    rwa [← heq]
  have ha_le_of_K : ∀ r ∈ ce.Kset, ce.v (ce.aItem r) ≤ 1 - 2 * x := by
    intro r hr
    obtain ⟨_, hZ2r, _⟩ := ce.mem_Kset.mp hr
    obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2r
    have hz1Z : z₁ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2Z : z₂ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA r) := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA r
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (ce.mem_Zi.mp hz1Z).2
        · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hz2Z).2
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
    rw [bundleCost_insert _ (by simp [(ce.mem_Zi.mp hz1Z).1.symm, (ce.mem_Zi.mp hz2Z).1.symm]),
      bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
    linarith [ce.hx_min z₁, ce.hx_min z₂]
  have hBhi_eq : ce.B ⟨i_hi.val, i_hi.isLt.trans ce.kA_lt_n⟩ = {ce.aItem i_hi, y_hi} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu; by_cases h : u = ce.aItem i_hi
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp (hy_hi_eq ▸ ce.mem_Yi.mpr ⟨h, hu⟩))
    · rintro (rfl | rfl)
      · exact ce.aItem_mem_B i_hi
      · exact (ce.mem_Yi.mp hy_hi_mem).2
  have hBhi_gt : 1 - x < ce.v (ce.aItem i_hi) + ce.v y_hi := by
    have hgt := ce.B_cost_gt ⟨i_hi.val, i_hi.isLt.trans ce.kA_lt_n⟩
    rw [hBhi_eq, bundleCost_insert _ (by simp [(ce.mem_Yi.mp hy_hi_mem).1.symm]),
      bundleCost_singleton] at hgt
    exact hgt
  have hK_lt_yhi : ∀ r ∈ ce.Kset, r < i_hi → ∀ y ∈ ce.Yi r, ce.v y_hi ≤ ce.v y := by
    intro r hr hlt_r y hy
    by_contra hlt
    have hY1r := (ce.mem_Kset.mp hr).1
    have hYeq : ce.Yi r = {y} := by
      obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hY1r
      have heq : y = y' := Finset.mem_singleton.mp (hy' ▸ hy)
      rw [hy', heq]
    have hy_not : ∀ s : Fin ce.n, s ≤ ⟨r.val, r.isLt.trans ce.kA_lt_n⟩ → y_hi ∉ ce.B s :=
      fun s hs hmem ↦ Finset.disjoint_left.mp
        (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hs (Fin.mk_lt_mk.mpr hlt_r))))
        hmem (ce.mem_Yi.mp hy_hi_mem).2
    have hrej := ce.ffd_reject_of_later hy_not
    have hfilt_sub : (ce.B ⟨r.val, r.isLt.trans ce.kA_lt_n⟩).filter (fun d ↦ ce.v y_hi ≤ ce.v d) ⊆
        {ce.aItem r} := by
      intro d hd; obtain ⟨hdB, hdy⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_singleton]; by_contra hda
      have hdeq : d = y := Finset.mem_singleton.mp (hYeq ▸ ce.mem_Yi.mpr ⟨hda, hdB⟩)
      subst hdeq; linarith
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle
    linarith [ha_le_of_K r hr]
  have hKhi_ge : ∀ r ∈ K_hi, ∀ y ∈ ce.Yi r, ce.v y_hi ≤ ce.v y ∧ ce.v y ≤ 1 / 3 := by
    intro r hr y hy
    have hrK : r ∈ ce.Kset := (Finset.mem_filter.mp hr).1
    refine ⟨?_, (ce.mem_Kset.mp hrK).2.2 y hy⟩
    have hr_le : r ≤ i_hi := Finset.le_max' K_hi r hr
    rcases eq_or_lt_of_le hr_le with rfl | hlt_r
    · have heq : y = y_hi := Finset.mem_singleton.mp (hy_hi_eq ▸ hy)
      rw [heq]
    · exact hK_lt_yhi r hrK hlt_r y hy
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v y_hi ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  have hEq := ce.sum_nonA_ffd_eq_opt (fun u ↦ if inBand u then (1 : ℕ) else 0)
  have hLHS_ge : K_hi.card ≤ ∑ y ∈ ce.Yset, (if inBand y then (1 : ℕ) else 0) := by
    rw [ce.Yset_eq_biUnion, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Yi_disjoint hij)]
    calc K_hi.card = ∑ i : Fin ce.kA, (if i ∈ K_hi then 1 else 0) := by simp
      _ ≤ ∑ i : Fin ce.kA, ∑ y ∈ ce.Yi i, (if inBand y then (1 : ℕ) else 0) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]
            split_ifs with hi
            · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ce.mem_Kset.mp (Finset.mem_filter.mp hi).1).1
              have hy_mem : y ∈ ce.Yi i := hy ▸ Finset.mem_singleton_self y
              exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_mem, hKhi_ge i hi y hy_mem⟩⟩
            · exact Nat.zero_le _
  have hK_Z_le : ∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card ≤
      2 * ce.K3set.card + 2 * ce.N1set.card := by
    let K_hit := K_hi.filter fun r ↦ ((ce.Zi r).filter inBand).Nonempty
    have hKlo_zero : ∀ r ∈ ce.Kset, r ∉ K_hi → ((ce.Zi r).filter inBand).card = 0 := by
      intro r hr hr_not
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz; rintro ⟨hz_ge, _⟩
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (ce.mem_Kset.mp hr).1
      have hyY : y ∈ ce.Yi r := hy_eq ▸ Finset.mem_singleton_self y
      have hy_le : ce.v y ≤ (1 - 3 * x) / 2 := by
        by_contra hgt; exact hr_not (Finset.mem_filter.mpr ⟨hr, y, hyY, lt_of_not_ge hgt⟩)
      linarith [ce.mem_Zi_lt_of_Kset hr hyY hz]
    have hcard_sum : ∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card ≤ K_hit.card := by
      have hsub_sum : ∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card =
          ∑ r ∈ K_hi, ((ce.Zi r).filter inBand).card := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrn ↦ hKlo_zero r hr hrn).symm
      rw [hsub_sum, Finset.card_filter]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrK := (Finset.mem_filter.mp hr).1
      have hr_le : r ≤ i_hi := Finset.le_max' K_hi r hr
      obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp (ce.mem_Kset.mp hrK).2.1
      have hz1Z : z₁ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
      have hz2Z : z₂ ∈ ce.Zi r := hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
      have hcost_r : ce.v (ce.aItem r) + ce.v z₁ + ce.v z₂ ≤ 1 := by
        have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA r) := by
          intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ce.aItem_mem_optOfA r
          · rcases Finset.mem_insert.mp hc with rfl | hc
            · exact (ce.mem_Zi.mp hz1Z).2
            · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hz2Z).2
        have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
        rw [bundleCost_insert _ (by simp [(ce.mem_Zi.mp hz1Z).1.symm, (ce.mem_Zi.mp hz2Z).1.symm]),
          bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
        linarith
      have hnot_both : ¬ (ce.v y_hi ≤ ce.v z₁ ∧ ce.v y_hi ≤ ce.v z₂) := by
        rintro ⟨h1, h2⟩; linarith [ce.aItem_antitone hr_le, ce.hx_min y_hi]
      split_ifs with hne_r
      · by_contra h2
        have hall : (ce.Zi r).filter inBand = ce.Zi r :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by have := (ce.mem_Kset.mp hrK).2.1; omega)
        have hz1_in : z₁ ∈ (ce.Zi r).filter inBand := by rw [hall, hZeq]; simp
        have hz2_in : z₂ ∈ (ce.Zi r).filter inBand := by rw [hall, hZeq]; simp
        exact hnot_both ⟨(Finset.mem_filter.mp hz1_in).2.1, (Finset.mem_filter.mp hz2_in).2.1⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_r, Finset.card_empty]
    let Yother := (ce.K3set ∪ ce.N1set).biUnion ce.Yi
    have hKhit_le : K_hit.card ≤ Yother.card := by
      have hex_sm : ∀ r ∈ K_hit, ∃ z ∈ ce.Zi r, z ∈ Yother := by
        intro r hr
        obtain ⟨hrKhi, z₁, hz₁⟩ := Finset.mem_filter.mp hr
        obtain ⟨hz₁Z, hz₁_ge, _⟩ := Finset.mem_filter.mp hz₁
        have hrK := (Finset.mem_filter.mp hrKhi).1
        have hr_le : r ≤ i_hi := Finset.le_max' K_hi r hrKhi
        have hrem : ((ce.Zi r).erase z₁).card = 1 := by
          have := (ce.mem_Kset.mp hrK).2.1
          have := Finset.card_erase_add_one hz₁Z; omega
        obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hrem
        have hz₂Z : z₂ ∈ ce.Zi r :=
          Finset.mem_of_mem_erase (hz₂_eq ▸ Finset.mem_singleton_self z₂)
        have hz12 : z₁ ≠ z₂ :=
          (Finset.mem_erase.mp (hz₂_eq ▸ Finset.mem_singleton_self z₂)).1.symm
        have hcost_r : ce.v (ce.aItem r) + ce.v z₁ + ce.v z₂ ≤ 1 := by
          have hsub : ({ce.aItem r, z₁, z₂} : Finset (Fin ce.m)) ⊆
              ce.O.bundle (ce.optIdxOfA r) := by
            intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
            · exact ce.aItem_mem_optOfA r
            · rcases Finset.mem_insert.mp hc with rfl | hc
              · exact (ce.mem_Zi.mp hz₁Z).2
              · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hz₂Z).2
          have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA r))
          rw [bundleCost_insert _ (by simp [(ce.mem_Zi.mp hz₁Z).1.symm,
            (ce.mem_Zi.mp hz₂Z).1.symm]),
            bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
          linarith
        have hz₂_lt : ce.v z₂ < ce.v y_hi := by
          by_contra hge; linarith [ce.aItem_antitone hr_le, ce.hx_min y_hi]
        have hex_s : ∃ s : Fin ce.n,
            s ≤ ⟨i_hi.val, i_hi.isLt.trans ce.kA_lt_n⟩ ∧ z₂ ∈ ce.B s := by
          by_contra hno; push Not at hno
          have hrej := ce.ffd_reject_of_later hno
          have hle := bundleCost_mono ce.hv.nonneg
            (Finset.filter_subset (fun d ↦ ce.v z₂ ≤ ce.v d)
              (ce.B ⟨i_hi.val, i_hi.isLt.trans ce.kA_lt_n⟩))
          have hBeq_cost : bundleCost ce.v (ce.B ⟨i_hi.val, i_hi.isLt.trans ce.kA_lt_n⟩) =
              ce.v (ce.aItem i_hi) + ce.v y_hi := by
            rw [hBhi_eq, bundleCost_insert _ (by simp [(ce.mem_Yi.mp hy_hi_mem).1.symm]),
              bundleCost_singleton]
          linarith [ce.aItem_antitone hr_le]
        obtain ⟨s, hs_le, hz₂B⟩ := hex_s
        let j : Fin ce.kA := ⟨s.val, lt_of_le_of_lt hs_le i_hi.isLt⟩
        have hz₂_notA : z₂ ≠ ce.aItem j := fun heq ↦ by
          linarith [ce.half_lt_v_aItem j, heq ▸ ce.mem_Zi_le_half r hz₂Z]
        have hz₂Yj : z₂ ∈ ce.Yi j := ce.mem_Yi.mpr ⟨hz₂_notA, hz₂B⟩
        have hj_notK : j ∉ ce.Kset := fun hjK ↦ by
          have hj_le : j ≤ i_hi := hs_le
          rcases eq_or_lt_of_le hj_le with hj_eq | hlt_j
          · rw [hj_eq, hy_hi_eq] at hz₂Yj
            have : z₂ = y_hi := Finset.mem_singleton.mp hz₂Yj
            subst this; linarith
          · linarith [hK_lt_yhi j hjK hlt_j z₂ hz₂Yj]
        have hj_notKb : j ∉ ce.KbigSet := fun hjKb ↦ by
          obtain ⟨hY1j, _, yj, hyj, hgtj⟩ := ce.mem_KbigSet.mp hjKb
          have hyj_eq : yj = z₂ := Finset.card_le_one.mp (le_of_eq hY1j) yj hyj z₂ hz₂Yj
          subst hyj_eq; linarith
        have hj_in : j ∈ ce.K3set ∪ ce.N1set := by
          have hY1j := ce.one_le_card_Yi j; have hY2j := ce.card_Yi_le_two j
          have hZ1j := ce.one_le_card_Zi j; have hZ2j := ce.card_Zi_le_two j
          rw [Finset.mem_union, ce.mem_K3set, ce.mem_N1set]
          by_cases hZ1' : (ce.Zi j).card = 1
          · exact Or.inr hZ1'
          · have hZ2' : (ce.Zi j).card = 2 := by omega
            left; refine ⟨?_, hZ2'⟩
            by_contra hYnot2
            have hY1' : (ce.Yi j).card = 1 := by omega
            by_cases hall : ∀ y ∈ ce.Yi j, ce.v y ≤ 1 / 3
            · exact hj_notK (ce.mem_Kset.mpr ⟨hY1', hZ2', hall⟩)
            · push Not at hall; exact hj_notKb (ce.mem_KbigSet.mpr ⟨hY1', hZ2', hall⟩)
        exact ⟨z₂, hz₂Z, Finset.mem_biUnion.mpr ⟨j, hj_in, hz₂Yj⟩⟩
      let f : Fin ce.kA → Fin ce.m := fun r ↦
        if h : r ∈ K_hit then (hex_sm r h).choose else ce.x
      refine Finset.card_le_card_of_injOn f (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_)
      · have hr' : r ∈ K_hit := hr
        change f r ∈ Yother; simp only [f, hr', ↓reduceDIte]; exact (hex_sm r hr').choose_spec.2
      · have hr₁' : r₁ ∈ K_hit := hr₁; have hr₂' : r₂ ∈ K_hit := hr₂
        simp only [f, hr₁', hr₂', ↓reduceDIte] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp (ce.Zi_disjoint hne)
          (hex_sm r₁ hr₁').choose_spec.1 (hEq ▸ (hex_sm r₂ hr₂').choose_spec.1)
    have hYother_le : Yother.card ≤ 2 * ce.K3set.card + 2 * ce.N1set.card := by
      calc Yother.card
          ≤ ∑ j ∈ ce.K3set ∪ ce.N1set, (ce.Yi j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ ce.K3set ∪ ce.N1set, 2 := Finset.sum_le_sum fun j _ ↦ ce.card_Yi_le_two j
        _ = 2 * (ce.K3set ∪ ce.N1set).card := by simp [mul_comm]
        _ ≤ 2 * (ce.K3set.card + ce.N1set.card) :=
            Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)
        _ = 2 * ce.K3set.card + 2 * ce.N1set.card := by ring
    omega
  have hZ_sum_le : ∑ z ∈ ce.Zset, (if inBand z then (1 : ℕ) else 0) ≤
      4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card := by
    rw [ce.Zset_eq_biUnion, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij)]
    have hconv : ∀ i : Fin ce.kA,
        ∑ z ∈ ce.Zi i, (if inBand z then (1 : ℕ) else 0) = ((ce.Zi i).filter inBand).card := by
      intro i; rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hconv]
    have hsplit : ∑ i : Fin ce.kA, ((ce.Zi i).filter inBand).card ≤
        (∑ r ∈ ce.Kset, ((ce.Zi r).filter inBand).card) +
        (∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card) +
        (∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card) +
        (∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card) := by
      calc ∑ i : Fin ce.kA, ((ce.Zi i).filter inBand).card
          ≤ ∑ i : Fin ce.kA,
              ((if i ∈ ce.Kset then ((ce.Zi i).filter inBand).card else 0) +
               (if i ∈ ce.KbigSet then ((ce.Zi i).filter inBand).card else 0) +
               (if i ∈ ce.N1set then ((ce.Zi i).filter inBand).card else 0) +
               (if i ∈ ce.K3set then ((ce.Zi i).filter inBand).card else 0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hY1 := ce.one_le_card_Yi i; have hY2 := ce.card_Yi_le_two i
            have hZ1 := ce.one_le_card_Zi i; have hZ2 := ce.card_Zi_le_two i
            by_cases hZ : i ∈ ce.N1set
            · simp only [hZ, ↓reduceIte]; omega
            · have hZeq2 : (ce.Zi i).card = 2 := by rw [ce.mem_N1set] at hZ; omega
              by_cases hY : (ce.Yi i).card = 2
              · have hK3 : i ∈ ce.K3set := ce.mem_K3set.mpr ⟨hY, hZeq2⟩
                simp only [hK3, ↓reduceIte]; omega
              · have hYeq1 : (ce.Yi i).card = 1 := by omega
                by_cases hall : ∀ y ∈ ce.Yi i, ce.v y ≤ 1 / 3
                · have hK : i ∈ ce.Kset := ce.mem_Kset.mpr ⟨hYeq1, hZeq2, hall⟩
                  simp only [hK, ↓reduceIte]; omega
                · push Not at hall
                  have hKb : i ∈ ce.KbigSet := ce.mem_KbigSet.mpr ⟨hYeq1, hZeq2, hall⟩
                  simp only [hKb, ↓reduceIte]; omega
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hKb_le : ∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card ≤ 2 * ce.KbigSet.card := by
      calc ∑ r ∈ ce.KbigSet, ((ce.Zi r).filter inBand).card
          ≤ ∑ _r ∈ ce.KbigSet, 2 :=
            Finset.sum_le_sum fun r _ ↦ (Finset.card_filter_le _ _).trans (ce.card_Zi_le_two r)
        _ = 2 * ce.KbigSet.card := by simp [mul_comm]
    have hK3_le : ∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card ≤ 2 * ce.K3set.card := by
      calc ∑ r ∈ ce.K3set, ((ce.Zi r).filter inBand).card
          ≤ ∑ _r ∈ ce.K3set, 2 :=
            Finset.sum_le_sum fun r _ ↦ (Finset.card_filter_le _ _).trans (ce.card_Zi_le_two r)
        _ = 2 * ce.K3set.card := by simp [mul_comm]
    have hN1_le : ∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card ≤ ce.N1set.card := by
      calc ∑ r ∈ ce.N1set, ((ce.Zi r).filter inBand).card
          ≤ ∑ _r ∈ ce.N1set, 1 := Finset.sum_le_sum fun r hr ↦
            (Finset.card_filter_le _ _).trans (le_of_eq (ce.mem_N1set.mp hr))
        _ = ce.N1set.card := by simp
    omega
  have hO_eq : ∑ k ∈ ce.nonAOptIdx, ∑ c ∈ ce.O.bundle k, (if inBand c then (1 : ℕ) else 0) =
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v y_hi ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
  exact ⟨y_hi, hy_hi_gt, hy_hi_le, hKhi_ge, by omega⟩

theorem caseB2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 4 < ce.v ystar) (hy_hi : ce.v ystar ≤ 1 / 4)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_ge : ∀ r ∈ ce.Kset, ∀ y ∈ ce.Yi r, ce.v ystar ≤ ce.v y ∧ ce.v y ≤ 1 / 3)
    (hK_bound : ce.Kset.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  have hnonA_le4 : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ 1 / 4 :=
    fun j hj u hu hu3 ↦ (hnonA_le j hj u hu hu3).trans hy_hi
  by_cases hgt : (1 - 3 * ce.v ce.x) / 2 < ce.v ystar
  · exact ce.caseB2_core hx5 hB_2x hnonA_le4
      (fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3)
      (fun u hu ↦ ⟨lt_of_lt_of_le hgt hu.1, hu.2⟩)
      ce.Kset (Finset.Subset.refl _)
      (fun r hr ↦ by simp at hr)
      (fun r hr y hy ↦ lt_of_lt_of_le hy_lo (hK_ge r hr y hy).1)
      hK_bound
  · let K_hi := ce.Kset.filter fun r ↦ ∃ y ∈ ce.Yi r, (1 - 3 * ce.v ce.x) / 2 < ce.v y
    by_cases hne : K_hi.Nonempty
    · obtain ⟨y_hi, hy_hi_gt, _, hKhi_ge, hKhi_bound⟩ := ce.k_hi_blocking hne
      exact ce.caseB2_core hx5 hB_2x hnonA_le4
        (fun u ↦ ce.v y_hi ≤ ce.v u ∧ ce.v u ≤ 1 / 3)
        (fun u hu ↦ ⟨lt_of_lt_of_le hy_hi_gt hu.1, hu.2⟩)
        K_hi (Finset.filter_subset _ _)
        (fun r hr y hy ↦ by
          obtain ⟨hrK, hrn⟩ := Finset.mem_sdiff.mp hr
          by_contra h; exact hrn (Finset.mem_filter.mpr ⟨hrK, y, hy, lt_of_not_ge h⟩))
        (fun r hr y hy ↦ by linarith [(hKhi_ge r hr y hy).1])
        hKhi_bound
    · have hKhi_emp : K_hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ce.caseB2_core hx5 hB_2x hnonA_le4 (fun _ ↦ False) (fun _ h ↦ h.elim)
        ∅ (Finset.empty_subset _)
        (fun r hr y hy ↦ by
          have hrK : r ∈ ce.Kset := (Finset.mem_sdiff.mp hr).1
          by_contra h
          have : r ∈ K_hi := Finset.mem_filter.mpr ⟨hrK, y, hy, lt_of_not_ge h⟩
          simp [hKhi_emp] at this)
        (fun r hr ↦ by simp at hr)
        (by simp)

end MinBinPackingCE

end Papers.arxiv_2411_04391
