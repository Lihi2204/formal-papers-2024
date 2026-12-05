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

public import Papers.arxiv_2411_04391.BinPackingCaseA1

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case A (`1/5 < v x ≤ 1/4`, `arXiv:2411.04391`, §3)

This module completes the Case A elimination (`binPacking_caseA`: no minimal counterexample
`MinBinPackingCE` has `1/5 < v x ≤ 1/4`) via subcases `A0b`, `A2`, and `A1`.

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.binPacking_caseA`: elimination of `1/5 < v x ≤ 1/4`.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

private theorem opt_A0b_nobt2_ok :
    optCheckAll 4 60 44 true
      ![24, 20, 16, 12] ![30, 20, 15, 15] ![18, 16, 12, 9]
      ![true, true, true, false] ![false, false, false, false] = true := by
  decide

private theorem opt_A1_nobt2_ok :
    optCheckAll 4 60 44 true
      ![24, 20, 16, 12] ![30, 20, 15, 15] ![18, 14, 13, 9]
      ![true, true, true, false] ![false, false, false, false] = true := by
  decide


private theorem opt_A2_ok :
    optCheckAll 4 60 44 true
      ![24, 20, 12] ![30, 20, 15] ![18, 14, 10]
      ![true, true, false] ![false, false, false] = true := by
  decide

private theorem optCheckAll_caseA_sound {T : ℕ} (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    {lbLo lbHi wN : Fin T → ℕ} {isStrict isUnique : Fin T → Bool}
    (hchk : optCheckAll 4 60 44 true lbLo lbHi wN isStrict isUnique = true)
    (huniq : ∀ i : Fin T, isUnique i = false)
    (k : Fin ce.d) (tag : Fin ce.m → Fin T)
    (hlb : ∀ u ∈ ce.O.bundle k,
      ((1 - 20 * (ce.v ce.x - 1 / 5)) * (lbLo (tag u) : ℝ) +
        20 * (ce.v ce.x - 1 / 5) * (lbHi (tag u) : ℝ)) / 60 ≤ ce.v u)
    (hlb_strict : ∀ u ∈ ce.O.bundle k, isStrict (tag u) = true →
      ((1 - 20 * (ce.v ce.x - 1 / 5)) * (lbLo (tag u) : ℝ) +
        20 * (ce.v ce.x - 1 / 5) * (lbHi (tag u) : ℝ)) / 60 < ce.v u) :
    ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 :=
  optCheckAll_sound hchk (by omega) (ce.card_nonAOpt_le_four hx5 k)
    (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
    (t := 20 * (ce.v ce.x - 1 / 5)) (by linarith) (by linarith) (fun _ ↦ by linarith)
    hlb hlb_strict (fun i hi ↦ by simp [huniq i] at hi) (fun _ _ ↦ rfl)

private theorem card_Z_le_Y_gt_real (ce : MinBinPackingCE) {t : ℝ} (ht : (1 / 4 : ℝ) ≤ t) :
    ((ce.Zset.filter fun z ↦ t < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ t < ce.v y).card : ℝ) := by
  exact_mod_cast ce.aBin_card_gt_dominance (t := t) ht

private theorem aBin_card_real_bounds (ce : MinBinPackingCE) :
    ((ce.KbigSet.card : ℝ) - (ce.N1set.card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
      ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ)) ∧
    ((ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤ (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ)) ∧
    ((ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
      (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ)) :=
  ⟨by exact_mod_cast ce.card_Y_gt_third_sub_Z_ge,
    by exact_mod_cast ce.card_Z_sub_Y_le,
    by exact_mod_cast ce.kA_partition_card⟩


private theorem caseA0b (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    (hK0 : ce.Kset = ∅)
    (hKb_lo : ∃ i ∈ ce.KbigSet, ∃ y ∈ ce.Yi i, ce.v y ≤ (1 - ce.v ce.x) / 2) : False := by
  classical
  set x := ce.v ce.x
  obtain ⟨i₀, hi₀Kb, y₀, hy₀Y, hy₀_le⟩ := hKb_lo
  have hY1 : (ce.Yi i₀).card = 1 := (ce.mem_KbigSet.mp hi₀Kb).1
  have hZ2 : (ce.Zi i₀).card = 2 := (ce.mem_KbigSet.mp hi₀Kb).2.1
  have hy₀_eq : ce.Yi i₀ = {y₀} := by
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hY1
    have heq : y₀ = y' := Finset.mem_singleton.mp (hy' ▸ hy₀Y)
    rw [hy', heq]
  have ha₀_le : ce.v (ce.aItem i₀) ≤ 1 - 2 * x := by
    obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2
    have hz1Z : z₁ ∈ ce.Zi i₀ := hZeq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2Z : z₂ ∈ ce.Zi i₀ := hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hsub : ({ce.aItem i₀, z₁, z₂} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i₀) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA i₀
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (ce.mem_Zi.mp hz1Z).2
        · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hz2Z).2
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i₀))
    rw [bundleCost_insert _
        (by simp [(ce.mem_Zi.mp hz1Z).1.symm, (ce.mem_Zi.mp hz2Z).1.symm]),
      bundleCost_insert _ (by simp [hz12]), bundleCost_singleton] at hle
    linarith [ce.hx_min z₁, ce.hx_min z₂]
  -- Every non-A item `b > (1 - x) / 2` satisfies `2 * x < v b`!
  have hBhi_gt_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 - x) / 2 < ce.v b → 2 * x < ce.v b := by
    intro j hj b hb hbt
    have hlt_j : (⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j :=
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le i₀.isLt (ce.mem_nonAFfdIdx.mp hj))
    have hb_not : ∀ r : Fin ce.n, r ≤ ⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩ → b ∉ ce.B r :=
      fun r hr hmem ↦ Finset.disjoint_left.mp
        (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt_j))) hmem hb
    have hrej := ce.ffd_reject_of_later hb_not
    have hfilt_sub : (ce.B ⟨i₀.val, i₀.isLt.trans ce.kA_lt_n⟩).filter
        (fun d ↦ ce.v b ≤ ce.v d) ⊆ {ce.aItem i₀} := by
      intro d hd
      obtain ⟨hdB, hdb⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_singleton]
      by_contra hda
      have hdy : d = y₀ := Finset.mem_singleton.mp (hy₀_eq ▸ ce.mem_Yi.mpr ⟨hda, hdB⟩)
      subst hdy; linarith
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle; linarith
  -- Split on whether a 2-item `(B, ≤ 1/3)` bin exists!
  by_cases hbt2 : ∃ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 ∧
      (∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b) ∧ (∃ c ∈ ce.B j, ce.v c ≤ 1 / 3)
  · obtain ⟨j_t2, hj_t2, hc2, ⟨b_t2, hbB, hb3⟩, ⟨c_0, hcB, hc3⟩⟩ := hbt2
    have hbc : b_t2 ≠ c_0 := fun h ↦ by subst h; linarith
    have hsub_t2 : ({b_t2, c_0} : Finset (Fin ce.m)) ⊆ ce.B j_t2 := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hbB
      · exact Finset.mem_singleton.mp hu ▸ hcB
    have hBj : ce.B j_t2 = {b_t2, c_0} :=
      (Finset.eq_of_subset_of_card_le hsub_t2 (by rw [Finset.card_pair hbc]; omega)).symm
    have hBgt := ce.B_cost_gt j_t2
    rw [hBj, bundleCost_insert _ (by simp [hbc]), bundleCost_singleton] at hBgt
    have hb_gt_2x : 2 * x < ce.v b_t2 := hBhi_gt_2x j_t2 hj_t2 b_t2 hbB (by linarith)
    exact ce.caseA_bt2 hx5 hx4 hj_t2 hbc hBj hb3 hc3 hb_gt_2x (Or.inl hK0)
  · -- No 2-item `(B, ≤ 1/3)` bin: use `A0b_nobt2` (`B_mid=18, B_lo=16, C_bg=12, CD=9`)!
    let w : Fin ce.m → ℝ := fun u ↦
      if 2 * x < ce.v u then 18
      else if (1 / 3 : ℝ) < ce.v u then 16
      else if (1 - x) / 3 < ce.v u then 12
      else 9
    have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w u ≤ 44 := by
      intro k _
      let tag : Fin ce.m → Fin 4 := fun u ↦
        if 2 * x < ce.v u then 0
        else if (1 / 3 : ℝ) < ce.v u then 1
        else if (1 - x) / 3 < ce.v u then 2
        else 3
      let wN : Fin 4 → ℕ := ![18, 16, 12, 9]
      have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
        refine optCheckAll_caseA_sound ce hx5 hx4 opt_A0b_nobt2_ok (by decide) k tag
          (fun u _ ↦ ?_) (fun u _ hs ↦ ?_)
        · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
        · simp only [tag] at hs ⊢
          split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
      calc ∑ u ∈ ce.O.bundle k, w u
          = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
            push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [w, tag, wN]; split_ifs <;> norm_num
        _ ≤ 44 := by exact_mod_cast hbound
    have hA : (∑ z ∈ ce.Zset, w z) - (∑ y ∈ ce.Yset, w y) +
        ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w u - w u) ≤ (44 - 36) * (ce.kA : ℝ) := by
      simp only [sub_self, Finset.sum_const_zero, add_zero]
      have hw_step : ∀ u : Fin ce.m, w u = 9 +
          (if (1 - x) / 3 < ce.v u then (3 : ℝ) else 0) +
          (if (1 / 3 : ℝ) < ce.v u then (4 : ℝ) else 0) +
          (if 2 * x < ce.v u then (2 : ℝ) else 0) := by
        intro u; simp only [w]; split_ifs <;> linarith
      have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w u =
          9 * (S.card : ℝ) +
          3 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
          4 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
          2 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) := by
        intro S
        simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          sum_ite_const_real]
        ring
      have hdom1 := card_Z_le_Y_gt_real ce (t := (1 - x) / 3) (by linarith)
      have hdom2 := card_Z_le_Y_gt_real ce (t := (1 / 3 : ℝ)) (by norm_num)
      have hdom3 := card_Z_le_Y_gt_real ce (t := 2 * x) (by linarith)
      obtain ⟨hY13, hZY_r, hpart_r⟩ := aBin_card_real_bounds ce
      have hK0_r : (ce.Kset.card : ℝ) = 0 := by simp [hK0]
      have hK3_nn : (0 : ℝ) ≤ (ce.K3set.card : ℝ) := Nat.cast_nonneg _
      rw [hsum_w, hsum_w]
      linarith
    -- FFD deficits ≤ 8 < 9 = w x!
    let S_pq := ce.nonAFfdIdx.filter fun j ↦
      ((ce.B j).filter fun u ↦ 2 * x < ce.v u).card = 1 ∧ (ce.B j).card = 2
    let S_b3 := ce.nonAFfdIdx.filter fun j ↦
      ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧ (ce.B j).card = 3
    let S_c := ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
    have hSpq_le1 : S_pq.card ≤ 1 :=
      (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
        (ce.card_single_gt_le_one (2 * x))
    have hSb3_le1 : S_b3.card ≤ 1 :=
      (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
        (ce.card_single_gt_le_one (1 / 3 : ℝ))
    have hSc_le1 : S_c.card ≤ 1 := ce.card_Cbg_trans_le_one
    have hSb3_has_Cbg : S_c.Nonempty → ∀ j ∈ S_b3,
        (∃ b ∈ ce.B j, 2 * x < ce.v b) ∨ (∃ c ∈ ce.B j, (1 - x) / 3 < ce.v c ∧ ce.v c ≤ 1 / 3) := by
      rintro ⟨j₂, hj₂⟩ j hj
      by_cases h2x : ∃ b ∈ ce.B j, 2 * x < ce.v b
      · exact Or.inl h2x
      · right; push Not at h2x
        obtain ⟨hj_nA, hB1, _⟩ := Finset.mem_filter.mp hj
        obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
        obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
        have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
          hb₁_eq ▸ Finset.mem_singleton_self b₁
        have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
        have hb₁_gt := (Finset.mem_filter.mp hb₁_mem).2
        have hb₁_le : ce.v b₁ ≤ (1 - x) / 2 := by
          by_contra hgt; linarith [hBhi_gt_2x j hj_nA b₁ hb₁B (lt_of_not_ge hgt), h2x b₁ hb₁B]
        have hlt_j : j < j₂ := by
          have hne : j ≠ j₂ := fun h ↦ by subst h; linarith [hall₂ b₁ hb₁B]
          rcases lt_or_gt_of_ne hne with h | h
          · exact h
          · exfalso; obtain ⟨a, haB, hba⟩ := ce.first_item_antitone h hb₁B; linarith [hall₂ a haB]
        by_contra hno; push Not at hno
        have hc₂_not : ∀ r : Fin ce.n, r ≤ j → c₂ ∉ ce.B r := fun r hr hmem ↦
          Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt_j))) hmem hc₂B
        have hrej := ce.ffd_reject_of_later hc₂_not
        have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v c₂ ≤ ce.v d) ⊆ {b₁} := by
          intro d hd; obtain ⟨hdB, hdc⟩ := Finset.mem_filter.mp hd
          by_cases hd3 : (1 / 3 : ℝ) < ce.v d
          · rw [← hb₁_eq]; exact Finset.mem_filter.mpr ⟨hdB, hd3⟩
          · exfalso; linarith [hno d hdB (lt_of_lt_of_le hc₂_gt hdc)]
        have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
        rw [bundleCost_singleton] at hle; linarith [hall₂ c₂ hc₂B]
    let d_bin : Fin ce.n → ℝ := fun j ↦
      (if j ∈ S_pq then 2 else 0) +
      (if j ∈ S_b3 then (if S_c.Nonempty then 0 else 2) else 0) +
      (if j ∈ S_c then 6 else 0)
    have hper : ∀ j ∈ ce.nonAFfdIdx, 36 - d_bin j ≤ ∑ u ∈ ce.B j, w u := by
      intro j hj
      have hw_ge9 : ∀ u : Fin ce.m, 9 ≤ w u := fun u ↦ by simp only [w]; split_ifs <;> norm_num
      have hd_nn : 0 ≤ d_bin j := by simp only [d_bin]; split_ifs <;> norm_num
      have h2 := ce.two_le_card_B j
      by_cases h4 : 4 ≤ (ce.B j).card
      · have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
          calc (36 : ℝ) ≤ ((ce.B j).card : ℝ) * 9 := by
                have : (4 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h4
                linarith
            _ = ∑ _u ∈ ce.B j, (9 : ℝ) := by simp
            _ ≤ ∑ u ∈ ce.B j, w u := Finset.sum_le_sum fun u _ ↦ hw_ge9 u
        linarith
      · by_cases h3 : (ce.B j).card = 3
        · by_cases hB : ∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b
          · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
            · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
                ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
              have hb₁B := (Finset.mem_filter.mp hb₁).1
              have hb₂B := (Finset.mem_filter.mp hb₂).1
              have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
              have h41 : 41 ≤ ∑ u ∈ ce.B j, w u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : 16 ≤ w b₁ := by
                  have := (Finset.mem_filter.mp hb₁).2; simp only [w]; split_ifs <;> linarith
                have hw2 : 16 ≤ w b₂ := by
                  have := (Finset.mem_filter.mp hb₂).2; simp only [w]; split_ifs <;> linarith
                have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
                  have := Finset.card_erase_add_one hb₁B
                  have := Finset.card_erase_add_one hb₂_er; omega
                have hrest : 9 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, w u := by
                  calc (9 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase b₂, (9 : ℝ) := by simp [hcer2]
                    _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, w u :=
                        Finset.sum_le_sum fun u _ ↦ hw_ge9 u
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
              · rcases hSb3_has_Cbg hSc_ne j hj_Sb3 with ⟨b, hbB, hb2x⟩ | ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩
                · have hcer' : ((ce.B j).erase b).card = 2 := by
                    have := Finset.card_erase_add_one hbB; omega
                  have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
                    rw [← Finset.insert_erase hbB, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hw1 : w b = 18 := by simp [w, hb2x]
                    have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase b, w u := by
                      calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase b, (9 : ℝ) := by simp [hcer']; ring
                        _ ≤ ∑ u ∈ (ce.B j).erase b, w u := Finset.sum_le_sum fun u _ ↦ hw_ge9 u
                    linarith
                  linarith
                · have hcb : c₁ ≠ b₁ := fun h ↦ by subst h; linarith
                  have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hcb, hc₁B⟩
                  have h37 : 37 ≤ ∑ u ∈ ce.B j, w u := by
                    rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                      ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hw1 : 16 ≤ w b₁ := by simp only [w]; split_ifs <;> linarith
                    have hw2 : 12 ≤ w c₁ := by simp only [w]; split_ifs <;> linarith
                    have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
                      have := Finset.card_erase_add_one hc₁_er; omega
                    have hrest : 9 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, w u := by
                      calc (9 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase c₁, (9 : ℝ) := by simp [hcer2]
                        _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, w u :=
                            Finset.sum_le_sum fun u _ ↦ hw_ge9 u
                    linarith
                  linarith
              · have h34 : 34 ≤ ∑ u ∈ ce.B j, w u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hw1 : 16 ≤ w b₁ := by simp only [w]; split_ifs <;> linarith
                  have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase b₁, w u := by
                    calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (9 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ u ∈ (ce.B j).erase b₁, w u := Finset.sum_le_sum fun u _ ↦ hw_ge9 u
                  linarith
                have hd2 : 2 ≤ d_bin j := by
                  simp only [d_bin, hj_Sb3, hSc_ne, ↓reduceIte]; split_ifs <;> norm_num
                linarith
          · push Not at hB
            have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
              by_contra hall; push Not at hall
              have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
                  _ = 1 - x := by simp [h3]; ring
              have hgt := ce.B_cost_gt j; rw [bundleCost_eq_sum] at hgt; linarith
            by_cases hex_CD : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
            · have hj_Sc : j ∈ S_c := Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_CD⟩
              obtain ⟨c₀, hc₀B, hc₀_gt⟩ := hex_Cbg
              have hcer : ((ce.B j).erase c₀).card = 2 := by
                have := Finset.card_erase_add_one hc₀B; omega
              have h30 : 30 ≤ ∑ u ∈ ce.B j, w u := by
                rw [← Finset.insert_erase hc₀B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw0 : 12 ≤ w c₀ := by simp only [w]; split_ifs <;> linarith
                have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase c₀, w u := by
                  calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase c₀, (9 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase c₀, w u := Finset.sum_le_sum fun u _ ↦ hw_ge9 u
                linarith
              have hd6 : 6 ≤ d_bin j := by
                simp only [d_bin, hj_Sc, ↓reduceIte]; split_ifs <;> norm_num
              linarith
            · push Not at hex_CD
              have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
                calc (36 : ℝ) = ∑ _u ∈ ce.B j, (12 : ℝ) := by simp [h3]; ring
                  _ ≤ ∑ u ∈ ce.B j, w u := Finset.sum_le_sum fun u hu ↦ by
                      have := hex_CD u hu; simp only [w]; split_ifs <;> linarith
              linarith
        · -- `|B j| = 2`: since `¬ hbt2`, both items are `> 1/3` and one is `> (1-x)/2 > 2x`.
          have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            have := ce.B_cost_gt j; rw [bundleCost_eq_sum, hBeq, Finset.sum_pair hu12] at this
            exact this
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
            by_contra hle1
            have hgt2 : (1 / 3 : ℝ) < ce.v u₂ := by linarith
            exact hbt2 ⟨j, hj, hc2, ⟨u₂, hBeq ▸ by simp, hgt2⟩, ⟨u₁, hBeq ▸ by simp,
              le_of_not_gt hle1⟩⟩
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
            by_contra hle2
            exact hbt2 ⟨j, hj, hc2, ⟨u₁, hBeq ▸ by simp, h13_1⟩, ⟨u₂, hBeq ▸ by simp,
              le_of_not_gt hle2⟩⟩
          by_cases hboth : 2 * x < ce.v u₁ ∧ 2 * x < ce.v u₂
          · have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
              rw [hBeq, Finset.sum_pair hu12]; simp only [w, hboth.1, hboth.2, ↓reduceIte]; norm_num
            linarith
          · have hone_2x : 2 * x < ce.v u₁ ∨ 2 * x < ce.v u₂ := by
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · exact Or.inl (hBhi_gt_2x j hj u₁ (hBeq ▸ by simp) h1)
              · exact Or.inr (hBhi_gt_2x j hj u₂ (hBeq ▸ by simp) (by linarith))
            have hcard_2x : ((ce.B j).filter fun u ↦ 2 * x < ce.v u).card = 1 := by
              rw [hBeq]
              rcases hone_2x with h1 | h2'
              · have h2n : ¬ 2 * x < ce.v u₂ := fun h ↦ hboth ⟨h1, h⟩
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ 2 * x < ce.v u) = {u₁} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · rfl
                    · exact (h2n hu).elim
                  · rintro rfl; exact ⟨Or.inl rfl, h1⟩
                rw [hEq, Finset.card_singleton]
              · have h1n : ¬ 2 * x < ce.v u₁ := fun h ↦ hboth ⟨h, h2'⟩
                have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ 2 * x < ce.v u) = {u₂} := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hu⟩
                    · exact (h1n hu).elim
                    · rfl
                  · rintro rfl; exact ⟨Or.inr rfl, h2'⟩
                rw [hEq, Finset.card_singleton]
            have hj_Spq : j ∈ S_pq := Finset.mem_filter.mpr ⟨hj, hcard_2x, hc2⟩
            have h34 : 34 ≤ ∑ u ∈ ce.B j, w u := by
              rw [hBeq, Finset.sum_pair hu12]
              rcases hone_2x with h1 | h2'
              · simp only [w, h1, h13_2, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [w, h2', h13_1, ↓reduceIte]; split_ifs <;> norm_num
            have hd2 : 2 ≤ d_bin j := by
              simp only [d_bin, hj_Spq, ↓reduceIte]; split_ifs <;> norm_num
            linarith
    have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 8 := by
      have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
          2 * (S_pq.card : ℝ) + (if S_c.Nonempty then (0 : ℝ) else 2) * (S_b3.card : ℝ) +
          6 * (S_c.card : ℝ) := by
        simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
        have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
          ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
        rw [hf S_pq (Finset.filter_subset _ _), hf S_b3 (Finset.filter_subset _ _),
          hf S_c (Finset.filter_subset _ _)]
      rw [hsum_d]
      have h1 : (S_pq.card : ℝ) ≤ 1 := by exact_mod_cast hSpq_le1
      have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
      have h3 : (S_c.card : ℝ) ≤ 1 := by exact_mod_cast hSc_le1
      by_cases hSc_ne : S_c.Nonempty
      · simp only [hSc_ne, ↓reduceIte]; linarith
      · have hSc0 : S_c.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
        simp only [hSc_ne, hSc0, Nat.cast_zero, ↓reduceIte]; linarith
    have hFFD : (ce.nonAFfdIdx.card : ℝ) * 36 - 8 ≤
        ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w u := by
      have hsum := Finset.sum_le_sum hper
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
    have hwx : w ce.x = 9 := by simp only [w]; split_ifs <;> linarith
    exact ce.master_contradiction (R := 36) (M := 44) (D :=
      8) (by norm_num) (by norm_num) w w hOPT hFFD hA
      (by linarith)

/-! ### Subcases `A2` (`v y* ≤ (1 - x) / 3`) and `A1` (`(1 - x) / 3 < v y* ≤ 1/3`) -/

private theorem caseA2 (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    {ystar : Fin ce.m} (hyle : ce.v ystar ≤ (1 - ce.v ce.x) / 3)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let w_ffd : Fin ce.m → ℝ := fun u ↦
    if 2 * x < ce.v u then 18 else if (1 / 3 : ℝ) < ce.v u then 14 else 9
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + (if inBand u then 1 else 0)
  have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 44 := by
    intro k _
    let tag : Fin ce.m → Fin 3 := fun u ↦
      if 2 * x < ce.v u then 0 else if (1 / 3 : ℝ) < ce.v u then 1 else 2
    let wN : Fin 3 → ℕ := ![18, 14, 10]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
      refine optCheckAll_caseA_sound ce hx5 hx4 opt_A2_ok (by decide) k tag
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_)
      · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
      · simp only [tag] at hs ⊢
        split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
          simp only [w_opt, w_ffd, tag, wN]
          by_cases h0 : 2 * x < ce.v u
          · have hn : ¬ inBand u := fun h ↦ by linarith [h.2]
            simp [h0, hn]
          · by_cases h1 : (1 / 3 : ℝ) < ce.v u
            · have hn : ¬ inBand u := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hn, ↓reduceIte]; norm_num
            · simp only [h0, h1, ↓reduceIte]; split_ifs <;> norm_num
      _ ≤ 44 := by exact_mod_cast hbound
  have hA : (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤ (44 - 36) * (ce.kA : ℝ) := by
    have hdiff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) =
        - ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card := by
      push_cast; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : ∀ u : Fin ce.m, w_ffd u - w_opt u = -(if inBand u then (1 : ℝ) else 0) := by
        intro u; simp [w_opt]
      simp_rw [hneg, Finset.sum_neg_distrib, sum_ite_const_real, one_mul]
    rw [hdiff]
    have hw_step : ∀ u : Fin ce.m, w_ffd u = 9 +
        (if (1 / 3 : ℝ) < ce.v u then (5 : ℝ) else 0) +
        (if 2 * x < ce.v u then (4 : ℝ) else 0) := by
      intro u; simp only [w_ffd]; split_ifs <;> linarith
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w_ffd u =
        9 * (S.card : ℝ) +
        5 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        4 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hdom1 := card_Z_le_Y_gt_real ce (t := (1 / 3 : ℝ)) (by norm_num)
    have hdom2 := card_Z_le_Y_gt_real ce (t := 2 * x) (by linarith)
    obtain ⟨hY13, hZY_r, hpart_r⟩ := aBin_card_real_bounds ce
    have hKr : (ce.Kset.card : ℝ) - ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card ≤
        4 * (ce.K3set.card : ℝ) + 2 * (ce.KbigSet.card : ℝ) + 3 * (ce.N1set.card : ℝ) := by
      have : (ce.Kset.card : ℝ) ≤ 4 * (ce.K3set.card : ℝ) + 2 * (ce.KbigSet.card : ℝ) +
          3 * (ce.N1set.card : ℝ) + ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card := by
        exact_mod_cast hK_bound
      linarith
    rw [hsum_w, hsum_w]
    linarith
  -- ZERO transition deficits: every non-A FFD bin has weight `≥ 36`!
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 36 - 0 ≤ ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    rw [sub_zero, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hge9 : ∀ u : Fin ce.m, 9 ≤ w_ffd u := fun u ↦ by simp only [w_ffd]; split_ifs <;> norm_num
    have h2 := ce.two_le_card_B j
    by_cases h4 : 4 ≤ (ce.B j).card
    · calc (36 : ℝ) ≤ ((ce.B j).card : ℝ) * 9 := by
            have : (4 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h4
            linarith
        _ = ∑ _u ∈ ce.B j, (9 : ℝ) := by simp
        _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hge9 u
    · by_cases hB : ∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b
      · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
        have hb₁_2x := hB_2x j hj b₁ hb₁B hb₁3
        by_cases h3 : (ce.B j).card = 3
        · rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
          have hw1 : w_ffd b₁ = 18 := by simp [w_ffd, hb₁_2x]
          have hcer : ((ce.B j).erase b₁).card = 2 := by
            have := Finset.card_erase_add_one hb₁B; omega
          have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
            calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (9 : ℝ) := by simp [hcer]; ring
              _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hge9 u
          linarith
        · have hc2 : (ce.B j).card = 2 := by omega
          obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
          have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
            have := ce.B_cost_gt j; rw [bundleCost_eq_sum, hBeq, Finset.sum_pair hu12] at this
            exact this
          have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
            by_contra hle; have := hnonA_le j hj u₁ (hBeq ▸ by simp) (le_of_not_gt hle)
            linarith [ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp : u₂ ∈ ce.B j)]
          have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
            by_contra hle; have := hnonA_le j hj u₂ (hBeq ▸ by simp) (le_of_not_gt hle)
            linarith [ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp : u₁ ∈ ce.B j)]
          rw [hBeq, Finset.sum_pair hu12]
          simp [w_ffd, hB_2x j hj u₁ (hBeq ▸ by simp) h13_1, hB_2x j hj u₂ (hBeq ▸ by simp) h13_2]
          norm_num
      · exfalso; push Not at hB
        have hle3 : (ce.B j).card ≤ 3 := by omega
        have hsum_le : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
          calc ∑ u ∈ ce.B j, ce.v u
              ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) :=
                Finset.sum_le_sum fun u hu ↦ (hnonA_le j hj u hu (hB u hu)).trans hyle
            _ = ((ce.B j).card : ℝ) * ((1 - x) / 3) := by simp
            _ ≤ 3 * ((1 - x) / 3) := by
                have : ((ce.B j).card : ℝ) ≤ 3 := by exact_mod_cast hle3
                nlinarith
            _ = 1 - x := by ring
        have hgt := ce.B_cost_gt j; rw [bundleCost_eq_sum] at hgt; linarith
  have hwx : w_ffd ce.x = 9 := by simp only [w_ffd]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 36) (M := 44) (D := 0) (by norm_num) (by norm_num) w_ffd w_opt
    hOPT hFFD hA (by linarith)

private theorem caseA1 (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    {ystar : Fin ce.m} (hygt : (1 - ce.v ce.x) / 3 < ce.v ystar) (hyle : ce.v ystar ≤ 1 / 3)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  by_cases hbt2 : ∃ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 ∧
      (∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b) ∧ (∃ c ∈ ce.B j, ce.v c ≤ 1 / 3)
  · obtain ⟨j_t2, hj_t2, hc2, ⟨b_t2, hbB, hb3⟩, ⟨c_0, hcB, hc3⟩⟩ := hbt2
    have hbc : b_t2 ≠ c_0 := fun h ↦ by subst h; linarith
    have hsub_t2 : ({b_t2, c_0} : Finset (Fin ce.m)) ⊆ ce.B j_t2 := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hbB
      · exact Finset.mem_singleton.mp hu ▸ hcB
    have hBj : ce.B j_t2 = {b_t2, c_0} :=
      (Finset.eq_of_subset_of_card_le hsub_t2 (by rw [Finset.card_pair hbc]; omega)).symm
    exact ce.caseA_bt2 hx5 hx4 hj_t2 hbc hBj hb3 hc3 (hB_2x j_t2 hj_t2 b_t2 hbB hb3)
      (Or.inr ⟨ystar, hygt, hyle, hnonA_le j_t2 hj_t2 c_0 hcB hc3, hK_bound⟩)
  · -- `A1_nobt2`: `B_mid=18, B_lo=14, C_bg=12 (+1=13), CD=9`, `def ≤ 6 < 9`!
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_ffd : Fin ce.m → ℝ := fun u ↦
      if 2 * x < ce.v u then 18
      else if (1 / 3 : ℝ) < ce.v u then 14
      else if (1 - x) / 3 < ce.v u then 12
      else 9
    let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + (if inBand u then 1 else 0)
    have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 44 := by
      intro k _
      let tag : Fin ce.m → Fin 4 := fun u ↦
        if 2 * x < ce.v u then 0
        else if (1 / 3 : ℝ) < ce.v u then 1
        else if (1 - x) / 3 < ce.v u then 2
        else 3
      let wN : Fin 4 → ℕ := ![18, 14, 13, 9]
      have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
        refine optCheckAll_caseA_sound ce hx5 hx4 opt_A1_nobt2_ok (by decide) k tag
          (fun u _ ↦ ?_) (fun u _ hs ↦ ?_)
        · simp only [tag]; split_ifs <;> · norm_num; linarith [ce.hx_min u]
        · simp only [tag] at hs ⊢
          split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
      calc ∑ u ∈ ce.O.bundle k, w_opt u
          ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
            push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
            simp only [w_opt, w_ffd, tag, wN]
            by_cases hiB : inBand u
            · have h2x : ¬ 2 * x < ce.v u := by linarith [hiB.2]
              have h13 : ¬ (1 / 3 : ℝ) < ce.v u := by linarith [hiB.2]
              have hC : (1 - x) / 3 < ce.v u := lt_of_lt_of_le hygt hiB.1
              simp only [h2x, h13, hC, hiB, ↓reduceIte]; norm_num
            · simp only [hiB, ↓reduceIte]; split_ifs <;> norm_num
        _ ≤ 44 := by exact_mod_cast hbound
    have hA : (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
        ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤
        (44 - 36) * (ce.kA : ℝ) := by
      have hdiff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) =
          - ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card := by
        push_cast; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hneg : ∀ u : Fin ce.m, w_ffd u - w_opt u = -(if inBand u then (1 : ℝ) else 0) := by
          intro u; simp [w_opt]
        simp_rw [hneg, Finset.sum_neg_distrib, sum_ite_const_real, one_mul]
      rw [hdiff]
      have hw_step : ∀ u : Fin ce.m, w_ffd u = 9 +
          (if (1 - x) / 3 < ce.v u then (3 : ℝ) else 0) +
          (if (1 / 3 : ℝ) < ce.v u then (2 : ℝ) else 0) +
          (if 2 * x < ce.v u then (4 : ℝ) else 0) := by
        intro u; simp only [w_ffd]; split_ifs <;> linarith
      have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w_ffd u =
          9 * (S.card : ℝ) +
          3 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
          2 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
          4 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) := by
        intro S
        simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          sum_ite_const_real]
        ring
      have hdom1 := card_Z_le_Y_gt_real ce (t := (1 - x) / 3) (by linarith)
      have hdom2 := card_Z_le_Y_gt_real ce (t := (1 / 3 : ℝ)) (by norm_num)
      have hdom3 := card_Z_le_Y_gt_real ce (t := 2 * x) (by linarith)
      obtain ⟨hY13, hZY_r, hpart_r⟩ := aBin_card_real_bounds ce
      have hKr : (ce.Kset.card : ℝ) - ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card ≤
          3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) + 3 * (ce.N1set.card : ℝ) := by
        have : (ce.Kset.card : ℝ) ≤ 3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) +
            3 * (ce.N1set.card : ℝ) +
              ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card := by
          exact_mod_cast hK_bound
        linarith
      rw [hsum_w, hsum_w]
      linarith
    let S_c := ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
    have hSc_le1 : S_c.card ≤ 1 := ce.card_Cbg_trans_le_one
    have hper : ∀ j ∈ ce.nonAFfdIdx,
        36 - (if j ∈ S_c then (6 : ℝ) else 0) ≤ ∑ u ∈ ce.B j, w_ffd u := by
      intro j hj
      have hge9 : ∀ u : Fin ce.m, 9 ≤ w_ffd u :=
        fun u ↦ by simp only [w_ffd]; split_ifs <;> norm_num
      have h2 := ce.two_le_card_B j
      by_cases h4 : 4 ≤ (ce.B j).card
      · have h36 : 36 ≤ ∑ u ∈ ce.B j, w_ffd u := by
          calc (36 : ℝ) ≤ ((ce.B j).card : ℝ) * 9 := by
                have : (4 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h4
                linarith
            _ = ∑ _u ∈ ce.B j, (9 : ℝ) := by simp
            _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hge9 u
        split_ifs <;> linarith
      · by_cases hB : ∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b
        · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
          have hb₁_2x := hB_2x j hj b₁ hb₁B hb₁3
          by_cases h3 : (ce.B j).card = 3
          · have h36 : 36 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hw1 : w_ffd b₁ = 18 := by simp [w_ffd, hb₁_2x]
              have hcer : ((ce.B j).erase b₁).card = 2 := by
                have := Finset.card_erase_add_one hb₁B; omega
              have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
                calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (9 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hge9 u
              linarith
            split_ifs <;> linarith
          · have hc2 : (ce.B j).card = 2 := by omega
            obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
            have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
              by_contra hle1
              exact hbt2 ⟨j, hj, hc2, ⟨b₁, hb₁B, hb₁3⟩, ⟨u₁, hBeq ▸ by simp, le_of_not_gt hle1⟩⟩
            have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
              by_contra hle2
              exact hbt2 ⟨j, hj, hc2, ⟨b₁, hb₁B, hb₁3⟩, ⟨u₂, hBeq ▸ by simp, le_of_not_gt hle2⟩⟩
            have h36 : 36 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [hBeq, Finset.sum_pair hu12]
              simp [w_ffd, hB_2x j hj u₁ (hBeq ▸ by simp) h13_1,
                hB_2x j hj u₂ (hBeq ▸ by simp) h13_2]
              norm_num
            split_ifs <;> linarith
        · push Not at hB
          have h3 : (ce.B j).card = 3 := by
            by_contra hne3
            have hc2 : (ce.B j).card = 2 := by omega
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 2 / 3 := by
              calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, (1 / 3 : ℝ) := Finset.sum_le_sum hB
                _ = 2 / 3 := by simp [hc2]; ring
            have hgt := ce.B_cost_gt j; rw [bundleCost_eq_sum] at hgt; linarith
          have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
            by_contra hall; push Not at hall
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
              calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
                _ = 1 - x := by simp [h3]; ring
            have hgt := ce.B_cost_gt j; rw [bundleCost_eq_sum] at hgt; linarith
          by_cases hex_CD : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
          · have hj_Sc : j ∈ S_c := Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_CD⟩
            obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hex_Cbg
            have hcer : ((ce.B j).erase c₁).card = 2 := by
              have := Finset.card_erase_add_one hc₁B; omega
            have h30 : 30 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hw1 : 12 ≤ w_ffd c₁ := by simp only [w_ffd]; split_ifs <;> linarith
              have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := by
                calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (9 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := Finset.sum_le_sum fun u _ ↦ hge9 u
              linarith
            simp only [hj_Sc, ↓reduceIte]; linarith
          · push Not at hex_CD
            have h36 : 36 ≤ ∑ u ∈ ce.B j, w_ffd u := by
              calc (36 : ℝ) = ∑ _u ∈ ce.B j, (12 : ℝ) := by simp [h3]; ring
                _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ by
                    have := hex_CD u hu; simp only [w_ffd]; split_ifs <;> linarith
            split_ifs <;> linarith
    have hFFD : (ce.nonAFfdIdx.card : ℝ) * 36 - 6 ≤
        ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
      have hsum := Finset.sum_le_sum hper
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real] at hsum
      have hSc_c : (ce.nonAFfdIdx.filter (· ∈ S_c)).card = S_c.card := by
        congr 1; ext r; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rw [hSc_c] at hsum
      have hSc_r : (S_c.card : ℝ) ≤ 1 := by exact_mod_cast hSc_le1
      linarith
    have hwx : w_ffd ce.x = 9 := by simp only [w_ffd]; split_ifs <;> linarith
    exact ce.master_contradiction (R := 36) (M := 44) (D :=
      6) (by norm_num) (by norm_num) w_ffd w_opt
      hOPT hFFD hA (by linarith)

/-! ### Top-level Case A elimination (`1/5 < v x ≤ 1/4`) -/

/-- **Case A Elimination**: no minimal counterexample has `1 / 5 < v x ≤ 1 / 4`. -/
theorem binPacking_caseA (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4) : False := by
  by_cases hKne : ce.Kset.Nonempty
  · obtain ⟨ystar, _, _, _, hy3, hB_2x, hnonA_le, _, hK_bound⟩ := ce.k_blocking_theorem hKne
    by_cases hyC : (1 - ce.v ce.x) / 3 < ce.v ystar
    · have hy4 : (1 / 4 : ℝ) < ce.v ystar := by linarith
      simp only [hy4, ↓reduceIte, one_mul] at hK_bound
      exact ce.caseA1 hx5 hx4 hyC hy3 hB_2x hnonA_le hK_bound
    · have hK_le : ce.Kset.card ≤ 4 * ce.K3set.card + 2 * ce.KbigSet.card + 3 * ce.N1set.card +
          ∑ k ∈ ce.nonAOptIdx,
            ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card := by
        split_ifs at hK_bound <;> omega
      exact ce.caseA2 hx5 hx4 (le_of_not_gt hyC) hB_2x hnonA_le hK_le
  · have hK0 : ce.Kset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKne
    by_cases hKb_lo : ∃ i ∈ ce.KbigSet, ∃ y ∈ ce.Yi i, ce.v y ≤ (1 - ce.v ce.x) / 2
    · exact ce.caseA0b hx5 hx4 hK0 hKb_lo
    · push Not at hKb_lo
      exact ce.caseA0a hx5 hx4 hK0 hKb_lo

end MinBinPackingCE

end Papers.arxiv_2411_04391
