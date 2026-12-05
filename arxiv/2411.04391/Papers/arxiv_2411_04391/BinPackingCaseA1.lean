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
# Bin Packing `11/9` Bound: Case A (`A0a` & `bt2`, `arXiv:2411.04391`, §3)

This module proves the Case A (`1/5 < v x ≤ 1/4`) subcases `caseA0a` (`Kset = ∅` with all
`KbigSet` items `> (1 - x) / 2`) and `caseA_bt2` (existence of a 2-item `(B, ≤ 1/3)` FFD bin).

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.caseA0a`: elimination of subcase `A0a`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseA_bt2`: elimination of any Case A instance
  having a 2-item `(B, ≤ 1/3)` non-`A` FFD bin.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

private theorem opt_A0a_ok :
    optCheckAll 4 120 44 true
      ![48, 40, 32, 24] ![45, 40, 30, 30] ![19, 13, 12, 10]
      ![true, true, true, false] ![false, false, false, false] = true := by
  decide


private theorem opt_A1_bt2_hi_ok :
    optCheckAll 4 60 44 true
      ![28, 24, 20, 16, 12] ![30, 30, 20, 15, 15] ![22, 18, 14, 13, 9]
      ![false, true, true, true, false] ![true, false, false, false, false] = true := by
  decide

private theorem opt_A1_bt2_lo_1_ok :
    optCheckAll 4 135 44 true
      ![63, 54, 45, 45, 45, 36, 27] ![60, 60, 45, 40, 40, 35, 30] ![20, 18, 14, 15, 13, 12, 9]
      ![true, true, true, true, true, true, false]
      ![true, false, false, true, false, false, false]
      (fun L ↦ decide (3 ≤ L.length) && L.contains 0 && L.contains 3) = true := by
  decide

private theorem opt_A1_bt2_lo_2_ok :
    optCheckAll 4 108 44 false
      ![48, 48, 36, 32, 32, 28, 24] ![54, 54, 36, 27, 27, 27, 27] ![20, 18, 14, 15, 13, 12, 9]
      ![true, true, true, true, true, true, false]
      ![true, false, false, true, false, false, false]
      (fun L ↦ decide (3 ≤ L.length) && L.contains 0 && L.contains 3) = true := by
  decide


/-! ### Subcase `A0a`: `Kset = ∅` and all `KbigSet` items are `> (1 - x) / 2` -/

theorem caseA0a (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    (hK0 : ce.Kset = ∅)
    (hKb_hi : ∀ i ∈ ce.KbigSet, ∀ y ∈ ce.Yi i, (1 - ce.v ce.x) / 2 < ce.v y) : False := by
  classical
  set x := ce.v ce.x
  let w : Fin ce.m → ℝ := fun u ↦
    if (1 - x) / 2 < ce.v u then 19
    else if (1 / 3 : ℝ) < ce.v u then 13
    else if (1 - x) / 3 < ce.v u then 12
    else 10
  have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w u ≤ 44 := by
    intro k _
    let tag : Fin ce.m → Fin 4 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0
      else if (1 / 3 : ℝ) < ce.v u then 1
      else if (1 - x) / 3 < ce.v u then 2
      else 3
    let wN : Fin 4 → ℕ := ![19, 13, 12, 10]
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
      refine optCheckAll_sound opt_A0a_ok (by omega) (ce.card_nonAOpt_le_four hx5 k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 20 * (x - 1 / 5)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
        (fun _ _ ↦ rfl)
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
    have hw_step : ∀ u : Fin ce.m, w u = 10 +
        (if (1 - x) / 3 < ce.v u then (2 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (1 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (6 : ℝ) else 0) := by
      intro u; simp only [w]; split_ifs <;> linarith
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w u =
        10 * (S.card : ℝ) +
        2 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        6 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        sum_ite_const_real]
      ring
    have hdom1 : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
    have hdom2 : ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 3 : ℝ)) (by norm_num)
    have hdom3 : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hYhi_ge : (ce.KbigSet.card : ℤ) - (ce.N1set.card : ℤ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℤ) -
        ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℤ) := by
      have hY : ce.KbigSet.card ≤ (ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card := by
        have hEq : ce.Yset.filter (fun y ↦ (1 - x) / 2 < ce.v y) =
            Finset.univ.biUnion fun i : Fin ce.kA ↦
              (ce.Yi i).filter fun y ↦ (1 - x) / 2 < ce.v y := by ext u; simp [ce.mem_Yset]
        rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hKb_eq : ce.KbigSet.card = ∑ i : Fin ce.kA, if i ∈ ce.KbigSet then 1 else 0 := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        rw [hKb_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hiKb
        · obtain ⟨_, _, y, hyY, _⟩ := ce.mem_KbigSet.mp hiKb
          exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hKb_hi i hiKb y hyY⟩⟩
        · exact Nat.zero_le _
      have hZ : (ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card ≤ ce.N1set.card := by
        have hsub : ce.Zset.filter (fun z ↦ (1 - x) / 2 < ce.v z) ⊆
            ce.Zset.filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) :=
          fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, by
            linarith [(Finset.mem_filter.mp hz).2]⟩
        have hEq : ce.Zset.filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) =
            Finset.univ.biUnion fun i : Fin ce.kA ↦
              (ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z := by ext u; simp [ce.mem_Zset]
        have hZ13 : (ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤ ce.N1set.card := by
          rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          have hN1_eq : ce.N1set.card = ∑ i : Fin ce.kA, if i ∈ ce.N1set then 1 else 0 := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
          rw [hN1_eq]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hN1
          · exact (Finset.card_filter_le _ _).trans (le_of_eq (ce.mem_N1set.mp hN1))
          · have hZ2 : (ce.Zi i).card = 2 := by
              have := ce.one_le_card_Zi i; have := ce.card_Zi_le_two i
              have hne1 : (ce.Zi i).card ≠ 1 := fun h ↦ hN1 (ce.mem_N1set.mpr h); omega
            rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
              push Not; exact ce.mem_Zi_le_third_of_card_two i hZ2 hz)]
        exact (Finset.card_le_card hsub).trans hZ13
      omega
    have hZY := ce.card_Z_sub_Y_le; rw [hK0, Finset.card_empty] at hZY
    have hpart := ce.kA_partition_card; rw [hK0, Finset.card_empty] at hpart
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤ (ce.KbigSet.card : ℝ) := by
      exact_mod_cast (by omega : (ce.Zset.card : ℤ) - (ce.Yset.card : ℤ) ≤ (ce.KbigSet.card : ℤ))
    have hYhi_r : (ce.KbigSet.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) := by exact_mod_cast hYhi_ge
    have hpart_r : (ce.KbigSet.card : ℝ) + (ce.N1set.card : ℝ) ≤ (ce.kA : ℝ) := by
      exact_mod_cast (by omega : ce.KbigSet.card + ce.N1set.card ≤ ce.kA)
    rw [hsum_w, hsum_w]
    linarith
  -- FFD deficits ≤ 9 < 10 = w x!
  let S_pq_lo := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 ∧ (ce.B j).card = 2 ∧
    (∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u ∧ ce.v u ≤ (1 - x) / 2)
  let S_pq_c := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 ∧ (ce.B j).card = 2 ∧
    (∃ u ∈ ce.B j, ce.v u ≤ 1 / 3)
  let S_b3 := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ (1 - x) / 2) ∧
    ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧ (ce.B j).card = 3
  let S_c := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧
    (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
  have hSpq_le1 : (S_pq_lo ∪ S_pq_c).card ≤ 1 := by
    have hsub : S_pq_lo ∪ S_pq_c ⊆
        ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h <;>
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
    exact (Finset.card_le_card hsub).trans (ce.card_single_gt_le_one ((1 - x) / 2))
  have hSpq_disj : Disjoint S_pq_lo S_pq_c := by
    refine Finset.disjoint_left.mpr fun j h1 h2 ↦ ?_
    obtain ⟨_, hcard1, hc2, ⟨u1, hu1B, hu1_3, hu1_le⟩⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, _, ⟨u2, hu2B, hu2_3⟩⟩ := Finset.mem_filter.mp h2
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard1
    have hb_mem : b ∈ (ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u :=
      hb_eq ▸ Finset.mem_singleton_self b
    have hb_gt : (1 - x) / 2 < ce.v b := (Finset.mem_filter.mp hb_mem).2
    have hbB : b ∈ ce.B j := (Finset.mem_filter.mp hb_mem).1
    have hbu1 : b ≠ u1 := fun h ↦ by subst h; linarith
    have hbu2 : b ≠ u2 := fun h ↦ by subst h; linarith
    have hu12 : u1 ≠ u2 := fun h ↦ by subst h; linarith
    have hsub : ({b, u1, u2} : Finset (Fin ce.m)) ⊆ ce.B j := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hbB
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hu1B
        · exact Finset.mem_singleton.mp hc ▸ hu2B
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hbu1, hbu2]), Finset.card_pair hu12] at this
    omega
  have hSb3_le1 : S_b3.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.2.1⟩).trans
      (ce.card_single_gt_le_one (1 / 3 : ℝ))
  have hSc_le1 : S_c.card ≤ 1 := ce.card_Cbg_trans_le_one
  -- S_pq_c and S_b3 cannot BOTH be nonempty (both have `|B j ∩ (> 1/3)| = 1`!)
  have hSpqc_Sb3 : ¬ (S_pq_c.Nonempty ∧ S_b3.Nonempty) := by
    rintro ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
    have hj₁_1 : j₁ ∈ ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
      obtain ⟨hj₁_nA, hhi1, hc2, ⟨u2, hu2B, hu2_3⟩⟩ := Finset.mem_filter.mp hj₁
      refine Finset.mem_filter.mpr ⟨hj₁_nA, ?_⟩
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hhi1
      have hb_mem : b ∈ (ce.B j₁).filter fun u ↦ (1 - x) / 2 < ce.v u :=
        hb_eq ▸ Finset.mem_singleton_self b
      have hbB := (Finset.mem_filter.mp hb_mem).1
      have hb_gt := (Finset.mem_filter.mp hb_mem).2
      have hbu2 : b ≠ u2 := fun h ↦ by subst h; linarith
      have hsub_bu : ({b, u2} : Finset (Fin ce.m)) ⊆ ce.B j₁ := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hbB
        · exact Finset.mem_singleton.mp hc ▸ hu2B
      have hBeq : ce.B j₁ = {b, u2} :=
        (Finset.eq_of_subset_of_card_le hsub_bu (by rw [Finset.card_pair hbu2]; omega)).symm
      rw [hBeq]
      have hEq : ({b, u2} : Finset _).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) = {b} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · rfl
          · linarith
        · rintro rfl; exact ⟨Or.inl rfl, by linarith⟩
      rw [hEq, Finset.card_singleton]
    have hj₂_1 : j₂ ∈ ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj₂).1, (Finset.mem_filter.mp hj₂).2.2.1⟩
    have hne : j₁ ≠ j₂ := by
      rintro rfl
      have := (Finset.mem_filter.mp hj₁).2.2.1
      have := (Finset.mem_filter.mp hj₂).2.2.2
      omega
    have hcard2 : 2 ≤ (ce.nonAFfdIdx.filter fun j ↦
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1).card :=
      Finset.one_lt_card.mpr ⟨j₁, hj₁_1, j₂, hj₂_1, hne⟩
    have := ce.card_single_gt_le_one (1 / 3 : ℝ)
    omega
  -- If S_c is nonempty, every j ∈ S_b3 contains a C_bg item!
  have hSb3_has_Cbg : S_c.Nonempty → ∀ j ∈ S_b3,
      ∃ c ∈ ce.B j, (1 - x) / 3 < ce.v c ∧ ce.v c ≤ 1 / 3 := by
    rintro ⟨j₂, hj₂⟩ j hj
    obtain ⟨_, hall_le, hB1, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
    obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
    have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
      hb₁_eq ▸ Finset.mem_singleton_self b₁
    have hb₁B : b₁ ∈ ce.B j := (Finset.mem_filter.mp hb₁_mem).1
    have hb₁_gt : (1 / 3 : ℝ) < ce.v b₁ := (Finset.mem_filter.mp hb₁_mem).2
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
    rw [bundleCost_singleton] at hle
    linarith [hall_le b₁ hb₁B, hall₂ c₂ hc₂B]
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_pq_lo then 4 else 0) + (if j ∈ S_pq_c then 5 else 0) +
    (if j ∈ S_b3 then (if S_c.Nonempty then 1 else 3) else 0) + (if j ∈ S_c then 4 else 0)
  have hper : ∀ j ∈ ce.nonAFfdIdx, 36 - d_bin j ≤ ∑ u ∈ ce.B j, w u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hw_ge10 : ∀ u : Fin ce.m, 10 ≤ w u := fun u ↦ by simp only [w]; split_ifs <;> norm_num
    have hd_nn : 0 ≤ d_bin j := by simp only [d_bin]; split_ifs <;> norm_num
    have h2 := ce.two_le_card_B j
    by_cases h4 : 4 ≤ (ce.B j).card
    · have h40 : 40 ≤ ∑ u ∈ ce.B j, w u := by
        calc (40 : ℝ) ≤ ((ce.B j).card : ℝ) * 10 := by
              have : (4 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h4
              linarith
          _ = ∑ _u ∈ ce.B j, (10 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w u := Finset.sum_le_sum fun u _ ↦ hw_ge10 u
      linarith
    · by_cases h3 : (ce.B j).card = 3
      · by_cases hhi : ∃ u ∈ ce.B j, (1 - x) / 2 < ce.v u
        · obtain ⟨u₀, hu₀B, hu₀_gt⟩ := hhi
          have h39 : 39 ≤ ∑ u ∈ ce.B j, w u := by
            rw [← Finset.insert_erase hu₀B, Finset.sum_insert (Finset.notMem_erase _ _)]
            have hw0 : w u₀ = 19 := by simp [w, hu₀_gt]
            have hcer : ((ce.B j).erase u₀).card = 2 := by
              have := Finset.card_erase_add_one hu₀B; omega
            have hrest : 20 ≤ ∑ u ∈ (ce.B j).erase u₀, w u := by
              calc (20 : ℝ) = ∑ _u ∈ (ce.B j).erase u₀, (10 : ℝ) := by simp [hcer]; ring
                _ ≤ ∑ u ∈ (ce.B j).erase u₀, w u := Finset.sum_le_sum fun u _ ↦ hw_ge10 u
            linarith
          linarith
        · push Not at hhi
          by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
          · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
            · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
                ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
              have hb₁B := (Finset.mem_filter.mp hb₁).1
              have hb₂B := (Finset.mem_filter.mp hb₂).1
              have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
              have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : 13 ≤ w b₁ := by
                  have := (Finset.mem_filter.mp hb₁).2; simp only [w]; split_ifs <;> linarith
                have hw2 : 13 ≤ w b₂ := by
                  have := (Finset.mem_filter.mp hb₂).2; simp only [w]; split_ifs <;> linarith
                have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
                  have := Finset.card_erase_add_one hb₁B
                  have := Finset.card_erase_add_one hb₂_er; omega
                have hrest : 10 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, w u := by
                  calc (10 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase b₂, (10 : ℝ) := by simp [hcer2]
                    _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase b₂, w u :=
                        Finset.sum_le_sum fun u _ ↦ hw_ge10 u
                linarith
              linarith
            · have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
                obtain ⟨u, huB, hu3⟩ := hB
                have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu3⟩⟩
                omega
              have hj_Sb3 : j ∈ S_b3 := Finset.mem_filter.mpr ⟨hj, hhi, hB1, h3⟩
              obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
              have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
                hb₁_eq ▸ Finset.mem_singleton_self b₁
              have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
              have hb₁_gt := (Finset.mem_filter.mp hb₁_mem).2
              have hcer : ((ce.B j).erase b₁).card = 2 := by
                have := Finset.card_erase_add_one hb₁B; omega
              by_cases hSc_ne : S_c.Nonempty
              · obtain ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩ := hSb3_has_Cbg hSc_ne j hj_Sb3
                have hcb : c₁ ≠ b₁ := fun h ↦ by subst h; linarith
                have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hcb, hc₁B⟩
                have h35 : 35 ≤ ∑ u ∈ ce.B j, w u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hw1 : 13 ≤ w b₁ := by simp only [w]; split_ifs <;> linarith
                  have hw2 : 12 ≤ w c₁ := by simp only [w]; split_ifs <;> linarith
                  have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
                    have := Finset.card_erase_add_one hc₁_er; omega
                  have hrest : 10 ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, w u := by
                    calc (10 : ℝ) = ∑ _u ∈ ((ce.B j).erase b₁).erase c₁, (10 : ℝ) := by simp [hcer2]
                      _ ≤ ∑ u ∈ ((ce.B j).erase b₁).erase c₁, w u :=
                          Finset.sum_le_sum fun u _ ↦ hw_ge10 u
                  linarith
                have hd1 : 1 ≤ d_bin j := by
                  simp only [d_bin, hj_Sb3, hSc_ne, ↓reduceIte]; split_ifs <;> norm_num
                linarith
              · have h33 : 33 ≤ ∑ u ∈ ce.B j, w u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hw1 : 13 ≤ w b₁ := by simp only [w]; split_ifs <;> linarith
                  have hrest : 20 ≤ ∑ u ∈ (ce.B j).erase b₁, w u := by
                    calc (20 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (10 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ u ∈ (ce.B j).erase b₁, w u := Finset.sum_le_sum fun u _ ↦ hw_ge10 u
                  linarith
                have hd3 : 3 ≤ d_bin j := by
                  simp only [d_bin, hj_Sb3, hSc_ne, ↓reduceIte]; split_ifs <;> norm_num
                linarith
          · push Not at hB
            have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
              by_contra hall; push Not at hall
              have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
                calc ∑ u ∈ ce.B j, ce.v u
                    ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
                  _ = 1 - x := by simp [h3]; ring
              linarith
            by_cases hex_CD : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
            · have hj_Sc : j ∈ S_c := Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_CD⟩
              obtain ⟨c₀, hc₀B, hc₀_gt⟩ := hex_Cbg
              have hcer : ((ce.B j).erase c₀).card = 2 := by
                have := Finset.card_erase_add_one hc₀B; omega
              have h32 : 32 ≤ ∑ u ∈ ce.B j, w u := by
                rw [← Finset.insert_erase hc₀B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw0 : 12 ≤ w c₀ := by simp only [w]; split_ifs <;> linarith
                have hrest : 20 ≤ ∑ u ∈ (ce.B j).erase c₀, w u := by
                  calc (20 : ℝ) = ∑ _u ∈ (ce.B j).erase c₀, (10 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase c₀, w u := Finset.sum_le_sum fun u _ ↦ hw_ge10 u
                linarith
              have hd4 : 4 ≤ d_bin j := by
                simp only [d_bin, hj_Sc, ↓reduceIte]; split_ifs <;> norm_num
              linarith
            · push Not at hex_CD
              have h36 : 36 ≤ ∑ u ∈ ce.B j, w u := by
                calc (36 : ℝ) = ∑ _u ∈ ce.B j, (12 : ℝ) := by simp [h3]; ring
                  _ ≤ ∑ u ∈ ce.B j, w u := Finset.sum_le_sum fun u hu ↦ by
                      have := hex_CD u hu; simp only [w]; split_ifs <;> linarith
              linarith
      · have hc2 : (ce.B j).card = 2 := by omega
        obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
        have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
          rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
        have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
        have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
        by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
        · have h38 : 38 ≤ ∑ u ∈ ce.B j, w u := by
            rw [hBeq, Finset.sum_pair hu12]; simp only [w, hboth.1, hboth.2, ↓reduceIte]; norm_num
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
          · have hj_lo : j ∈ S_pq_lo := Finset.mem_filter.mpr ⟨hj, hcard_hi, hc2, hlo⟩
            have h32 : 32 ≤ ∑ u ∈ ce.B j, w u := by
              rw [hBeq, Finset.sum_pair hu12]
              obtain ⟨u, huB, hu3, hule⟩ := hlo
              rw [hBeq] at huB
              rcases Finset.mem_insert.mp huB with rfl | huB
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                simp only [w, h2', ↓reduceIte]; split_ifs <;> linarith
              · rw [Finset.mem_singleton.mp huB] at hu3 hule
                have h1' : (1 - x) / 2 < ce.v u₁ := by linarith
                simp only [w, h1', ↓reduceIte]; split_ifs <;> linarith
            have hd4 : 4 ≤ d_bin j := by
              simp only [d_bin, hj_lo, ↓reduceIte]; split_ifs <;> norm_num
            linarith
          · have hc_ex : ∃ u ∈ ce.B j, ce.v u ≤ 1 / 3 := by
              push Not at hlo
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · have h2' : ce.v u₂ ≤ (1 - x) / 2 := le_of_not_gt fun h ↦ hboth ⟨h1, h⟩
                refine ⟨u₂, hBeq ▸ by simp, ?_⟩
                by_contra hgt3; linarith [hlo u₂ (hBeq ▸ by simp) (lt_of_not_ge hgt3)]
              · have h1' : ce.v u₁ ≤ (1 - x) / 2 := le_of_not_gt h1
                refine ⟨u₁, hBeq ▸ by simp, ?_⟩
                by_contra hgt3; linarith [hlo u₁ (hBeq ▸ by simp) (lt_of_not_ge hgt3)]
            have hj_c : j ∈ S_pq_c := Finset.mem_filter.mpr ⟨hj, hcard_hi, hc2, hc_ex⟩
            have h31 : 31 ≤ ∑ u ∈ ce.B j, w u := by
              rw [hBeq, Finset.sum_pair hu12]
              have hgt1 : (1 - x) / 3 < ce.v u₁ := by linarith
              have hgt2 : (1 - x) / 3 < ce.v u₂ := by linarith
              by_cases h1 : (1 - x) / 2 < ce.v u₁
              · simp only [w, h1, ↓reduceIte]; split_ifs <;> linarith
              · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                simp only [w, h2', ↓reduceIte]; split_ifs <;> linarith
            have hd5 : 5 ≤ d_bin j := by
              simp only [d_bin, hj_c, ↓reduceIte]; split_ifs <;> norm_num
            linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 9 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        4 * (S_pq_lo.card : ℝ) + 5 * (S_pq_c.card : ℝ) +
        (if S_c.Nonempty then (1 : ℝ) else 3) * (S_b3.card : ℝ) + 4 * (S_c.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_pq_lo (Finset.filter_subset _ _), hf S_pq_c (Finset.filter_subset _ _),
        hf S_b3 (Finset.filter_subset _ _), hf S_c (Finset.filter_subset _ _)]
    rw [hsum_d]
    rw [Finset.card_union_of_disjoint hSpq_disj] at hSpq_le1
    by_cases hSc_ne : S_c.Nonempty
    · have hSc1 : S_c.card = 1 := by have := Finset.card_pos.mpr hSc_ne; omega
      by_cases hSpqc_ne : S_pq_c.Nonempty
      · have hSb3_0 : S_b3.card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          exact fun h ↦ hSpqc_Sb3 ⟨hSpqc_ne, h⟩
        have hSpqc1 : S_pq_c.card = 1 := by have := Finset.card_pos.mpr hSpqc_ne; omega
        have hSpqlo0 : S_pq_lo.card = 0 := by omega
        simp [hSc_ne, hSc1, hSb3_0, hSpqc1, hSpqlo0]; norm_num
      · have hSpqc0 : S_pq_c.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSpqc_ne)
        have h1 : (S_pq_lo.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S_pq_lo.card ≤ 1)
        have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
        simp only [hSc_ne, hSc1, hSpqc0, Nat.cast_zero, Nat.cast_one, ↓reduceIte]; linarith
    · have hSc0 : S_c.card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
      by_cases hSpqc_ne : S_pq_c.Nonempty
      · have hSb3_0 : S_b3.card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          exact fun h ↦ hSpqc_Sb3 ⟨hSpqc_ne, h⟩
        have hSpqc1 : S_pq_c.card = 1 := by have := Finset.card_pos.mpr hSpqc_ne; omega
        have hSpqlo0 : S_pq_lo.card = 0 := by omega
        simp [hSc_ne, hSc0, hSb3_0, hSpqc1, hSpqlo0]; norm_num
      · have hSpqc0 : S_pq_c.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hSpqc_ne)
        have h1 : (S_pq_lo.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S_pq_lo.card ≤ 1)
        have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast hSb3_le1
        simp only [hSc_ne, hSc0, hSpqc0, Nat.cast_zero, ↓reduceIte]; linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 36 - 9 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hwx : w ce.x = 10 := by simp only [w]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 36) (M := 44) (D :=
    9) (by norm_num) (by norm_num) w w hOPT hFFD hA
    (by linarith)

private theorem opt_A1_bt2_lo_bound (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    {j_t2 : Fin ce.n} {b_t2 c_0 : Fin ce.m} (hbc : b_t2 ≠ c_0) (hBj : ce.B j_t2 = {b_t2, c_0})
    (hbt2_2x : 2 * ce.v ce.x < ce.v b_t2) (hb_gt_23x : 2 / 3 - ce.v ce.x < ce.v b_t2)
    (hc0_gt_lo : (2 - 5 * ce.v ce.x) / 3 < ce.v c_0) (hc_le : ce.v c_0 ≤ 1 / 3)
    (inBand : Fin ce.m → Prop) [DecidablePred inBand]
    (hinBand_gt : ∀ u, inBand u → (1 - ce.v ce.x) / 3 < ce.v u ∧ ce.v u ≤ 1 / 3)
    (hinBand_c0 : ∀ u, inBand u → ce.v c_0 ≤ ce.v u)
    (k : Fin ce.d) :
    ∑ u ∈ ce.O.bundle k,
      ((if 2 * ce.v ce.x < ce.v u then (18 : ℝ)
        else if (1 / 3 : ℝ) < ce.v u then 14
        else if (1 - ce.v ce.x) / 3 < ce.v u then 12
        else 9) + (if u = b_t2 then 2 else 0) + (if u = c_0 then 2 else 0) +
        (if inBand u then 1 else 0)) ≤ 44 := by
  set x := ce.v ce.x
  have hc0_gt_Cbg : (1 - x) / 3 < ce.v c_0 := by linarith
  let tag : Fin ce.m → Fin 7 := fun u ↦
    if u = b_t2 then 0
    else if 2 * x < ce.v u then 1
    else if (1 / 3 : ℝ) < ce.v u then 2
    else if u = c_0 then 3
    else if inBand u then 4
    else if (1 - x) / 3 < ce.v u then 5
    else 6
  let wN : Fin 7 → ℕ := ![20, 18, 14, 15, 13, 12, 9]
  have htag0 : ∀ u, tag u = 0 → u = b_t2 := fun u hu ↦ by
    by_contra hne
    simp only [tag, hne, ↓reduceIte] at hu
    split_ifs at hu <;> exact absurd hu (by decide)
  have htag3 : ∀ u, tag u = 3 → u = c_0 := fun u hu ↦ by
    by_contra hne
    simp only [tag] at hu
    by_cases h0 : u = b_t2
    · simp only [h0, ↓reduceIte] at hu; exact absurd hu (by decide)
    · simp only [h0, ↓reduceIte] at hu
      by_cases h1 : 2 * x < ce.v u
      · simp only [h1, ↓reduceIte] at hu; exact absurd hu (by decide)
      · simp only [h1, ↓reduceIte] at hu
        by_cases h2 : (1 / 3 : ℝ) < ce.v u
        · simp only [h2, ↓reduceIte] at hu; exact absurd hu (by decide)
        · simp only [h2, hne, ↓reduceIte] at hu
          split_ifs at hu <;> exact absurd hu (by decide)
  have huniq_t : ∀ i : Fin 7,
      (![true, false, false, true, false, false, false] : Fin 7 → Bool) i = true →
      ((ce.O.bundle k).filter fun u ↦ tag u = i).card ≤ 1 := by
    intro i hi
    fin_cases i
    · refine (Finset.card_le_card (t := {b_t2}) fun u hu ↦ ?_).trans (by simp)
      exact Finset.mem_singleton.mpr (htag0 u (Finset.mem_filter.mp hu).2)
    · simp at hi
    · simp at hi
    · refine (Finset.card_le_card (t := {c_0}) fun u hu ↦ ?_).trans (by simp)
      exact Finset.mem_singleton.mpr (htag3 u (Finset.mem_filter.mp hu).2)
    · simp at hi
    · simp at hi
    · simp at hi
  have hexcl_t : ∀ L : List (Fin 7), L.Perm ((ce.O.bundle k).toList.map tag) →
      (decide (3 ≤ L.length) && L.contains 0 && L.contains 3) = false := by
    intro L hperm
    by_contra htrue
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at htrue
    have hcard3 : 3 ≤ (ce.O.bundle k).card := by
      have := hperm.length_eq; rw [List.length_map, Finset.length_toList] at this; omega
    obtain ⟨u0, hu0L, hu0t⟩ := List.mem_map.mp (hperm.subset htrue.1.2)
    obtain ⟨u3, hu3L, hu3t⟩ := List.mem_map.mp (hperm.subset htrue.2)
    exact ce.not_pair_in_ge3_opt hbc hBj (htag0 u0 hu0t ▸ Finset.mem_toList.mp hu0L)
      (htag3 u3 hu3t ▸ Finset.mem_toList.mp hu3L) hcard3
  have htag_spec : ∀ u : Fin ce.m,
      (tag u = 0 → 2 / 3 - x < ce.v u ∧ 2 * x < ce.v u) ∧
      (tag u = 1 → 2 * x < ce.v u) ∧
      (tag u = 2 → (1 / 3 : ℝ) < ce.v u) ∧
      (tag u = 3 → (2 - 5 * x) / 3 < ce.v u) ∧
      (tag u = 4 → (2 - 5 * x) / 3 < ce.v u) ∧
      (tag u = 5 → (1 - x) / 3 < ce.v u) := by
    intro u
    refine ⟨fun h ↦ by rw [htag0 u h]; exact ⟨hb_gt_23x, hbt2_2x⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; by_contra hn
      simp only [tag] at h; by_cases h0 : u = b_t2
      · simp only [h0, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [h0, hn, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    · intro h; by_contra hn
      simp only [tag] at h; by_cases h0 : u = b_t2
      · simp only [h0, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [h0, ↓reduceIte] at h
        by_cases h1 : 2 * x < ce.v u
        · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
        · simp only [h1, hn, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    · intro h; rw [htag3 u h]; exact hc0_gt_lo
    · intro h; by_contra hn
      have h4 : inBand u := by
        by_contra hni; simp only [tag, hni, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      linarith [hinBand_c0 u h4]
    · intro h; by_contra hn
      simp only [tag, hn, ↓reduceIte] at h
      split_ifs at h <;> exact absurd h (by decide)
  have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
    by_cases hx29 : x ≤ 2 / 9
    · refine optCheckAll_sound opt_A1_bt2_lo_1_ok (by omega) (ce.card_nonAOpt_le_four hx5 k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 45 * (x - 1 / 5)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) huniq_t hexcl_t
      · generalize ht : tag u = i
        have hs' := htag_spec u
        fin_cases i
        · norm_num; linarith [(hs'.1 ht).1]
        · norm_num; linarith [hs'.2.1 ht]
        · norm_num; linarith [hs'.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.2 ht]
        · norm_num; linarith [ce.hx_min u]
      · generalize ht : tag u = i at hs ⊢
        have hs' := htag_spec u
        fin_cases i
        · norm_num; linarith [(hs'.1 ht).1]
        · norm_num; linarith [hs'.2.1 ht]
        · norm_num; linarith [hs'.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.2 ht]
        · exact absurd hs (by decide)
    · have hx29' : (2 / 9 : ℝ) ≤ x := le_of_not_ge hx29
      refine optCheckAll_sound opt_A1_bt2_lo_2_ok (by omega) (ce.card_nonAOpt_le_four hx5 k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 36 * (x - 2 / 9)) (by linarith) (by linarith) (fun h ↦ by simp at h)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) huniq_t hexcl_t
      · generalize ht : tag u = i
        have hs' := htag_spec u
        fin_cases i
        · norm_num; linarith [(hs'.1 ht).2]
        · norm_num; linarith [hs'.2.1 ht]
        · norm_num; linarith [hs'.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.2 ht]
        · norm_num; linarith [ce.hx_min u]
      · generalize ht : tag u = i at hs ⊢
        have hs' := htag_spec u
        fin_cases i
        · norm_num; linarith [(hs'.1 ht).2]
        · norm_num; linarith [hs'.2.1 ht]
        · norm_num; linarith [hs'.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.1 ht]
        · norm_num; linarith [hs'.2.2.2.2.2 ht]
        · exact absurd hs (by decide)
  calc ∑ u ∈ ce.O.bundle k,
        ((if 2 * x < ce.v u then (18 : ℝ)
          else if (1 / 3 : ℝ) < ce.v u then 14
          else if (1 - x) / 3 < ce.v u then 12
          else 9) + (if u = b_t2 then 2 else 0) + (if u = c_0 then 2 else 0) +
          (if inBand u then 1 else 0))
      ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
        simp only [tag, wN]
        by_cases h0 : u = b_t2
        · subst h0
          have hn : ¬ inBand u := fun h ↦ by linarith [(hinBand_gt u h).2]
          simp only [↓reduceIte, hbt2_2x, hbc, hn]; norm_num
        · by_cases h3 : u = c_0
          · subst h3
            have h2x : ¬ 2 * x < ce.v u := by linarith
            have h13 : ¬ (1 / 3 : ℝ) < ce.v u := by linarith
            simp only [h0, h2x, h13, hc0_gt_Cbg, ↓reduceIte]; split_ifs <;> norm_num
          · by_cases hiB : inBand u
            · have hgt := hinBand_gt u hiB
              have h2x : ¬ 2 * x < ce.v u := by linarith
              have h13 : ¬ (1 / 3 : ℝ) < ce.v u := by linarith
              simp only [h0, h3, h2x, h13, hgt.1, hiB, ↓reduceIte]; norm_num
            · simp only [h0, h3, hiB, ↓reduceIte]; split_ifs <;> norm_num
    _ ≤ 44 := by exact_mod_cast hbound

/-! ### Shared `bt2` subcase (`A0b` with `alpha = 0` and `A1` with `alpha = 1`) -/

theorem caseA_bt2 (ce : MinBinPackingCE)
    (hx5 : (1 / 5 : ℝ) < ce.v ce.x) (hx4 : ce.v ce.x ≤ 1 / 4)
    {j_t2 : Fin ce.n} (hj_t2 : j_t2 ∈ ce.nonAFfdIdx)
    {b_t2 c_0 : Fin ce.m} (hbc : b_t2 ≠ c_0) (hBj : ce.B j_t2 = {b_t2, c_0})
    (hb_gt : (1 / 3 : ℝ) < ce.v b_t2) (hc_le : ce.v c_0 ≤ 1 / 3)
    (hbt2_2x : 2 * ce.v ce.x < ce.v b_t2)
    (hK_opt : ce.Kset = ∅ ∨
      ∃ ystar : Fin ce.m, (1 - ce.v ce.x) / 3 < ce.v ystar ∧ ce.v ystar ≤ 1 / 3 ∧
        ce.v c_0 ≤ ce.v ystar ∧
        ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
          ∑ k ∈ ce.nonAOptIdx,
            ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    False := by
  classical
  set x := ce.v ce.x
  have hall_B : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * x < ce.v b :=
    fun j hj b hb hbt ↦
      lt_of_lt_of_le hbt2_2x (ce.all_nonA_B_ge_bt2 hj_t2 hBj hb_gt hc_le j hj b hb hbt)
  have hBgt_t2 : 1 - x < ce.v b_t2 + ce.v c_0 := by
    have h := ce.B_cost_gt j_t2
    rw [hBj, bundleCost_insert _ (by simp [hbc]), bundleCost_singleton] at h; exact h
  have hb_le_half : ce.v b_t2 ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj_t2 (hBj ▸ by simp)
  have hc0_gt_Cbg : (1 - x) / 3 < ce.v c_0 := by linarith
  have hb_gt_23x : 2 / 3 - x < ce.v b_t2 := by linarith
  -- Choose `inBand : Fin ce.m → Prop` (empty if `Kset = ∅`, else `[v y*, 1/3]`) and `alpha ∈ {0,
  -- 1}`.
  let inBand : Fin ce.m → Prop :=
    if h : ce.Kset = ∅ then fun _ ↦ False
    else
      let ystar := (hK_opt.resolve_left h).choose
      fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  have hinBand_gt : ∀ u, inBand u → (1 - x) / 3 < ce.v u ∧ ce.v u ≤ 1 / 3 := by
    intro u hu
    simp only [inBand] at hu
    split_ifs at hu with h
    · exact hu.elim
    · have hspec := (hK_opt.resolve_left h).choose_spec
      exact ⟨lt_of_lt_of_le hspec.1 hu.1, hu.2⟩
  have hinBand_c0 : ∀ u, inBand u → ce.v c_0 ≤ ce.v u := by
    intro u hu
    simp only [inBand] at hu
    split_ifs at hu with h
    · exact hu.elim
    · have hspec := (hK_opt.resolve_left h).choose_spec
      exact hspec.2.2.1.trans hu.1
  have hK_block : (ce.Kset.card : ℝ) -
      ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card ≤
      3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) + 3 * (ce.N1set.card : ℝ) := by
    by_cases h : ce.Kset = ∅
    · rw [h, Finset.card_empty, Nat.cast_zero]
      have hnn : (0 : ℝ) ≤ ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card :=
        Nat.cast_nonneg _
      linarith [show (0 : ℝ) ≤ 3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) +
          3 * (ce.N1set.card : ℝ) by positivity]
    · have hspec := (hK_opt.resolve_left h).choose_spec.2.2.2
      have heq_f : ∀ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card =
          ((ce.O.bundle k).filter fun u ↦
            ce.v (hK_opt.resolve_left h).choose ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card := fun k _ ↦ by
        simp [inBand, h]
      have hsum_eq : ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card =
          ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter fun u ↦
            ce.v (hK_opt.resolve_left h).choose ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card :=
        Finset.sum_congr rfl heq_f
      have hr : (ce.Kset.card : ℝ) ≤ 3 * (ce.K3set.card : ℝ) + (ce.KbigSet.card : ℝ) +
          3 * (ce.N1set.card : ℝ) +
          ∑ k ∈ ce.nonAOptIdx, ((ce.O.bundle k).filter inBand).card := by
        rw [hsum_eq]; exact_mod_cast hspec
      linarith
  -- Base weight `b_base`: `B_mid (> 2x) = 18, B_lo ((1/3, 2x]) = 14, C_bg = 12, CD = 9`.
  let b_base : Fin ce.m → ℝ := fun u ↦
    if 2 * x < ce.v u then 18
    else if (1 / 3 : ℝ) < ce.v u then 14
    else if (1 - x) / 3 < ce.v u then 12
    else 9
  have hb_step : ∀ u : Fin ce.m, b_base u = 9 +
      (if (1 - x) / 3 < ce.v u then (3 : ℝ) else 0) +
      (if (1 / 3 : ℝ) < ce.v u then (2 : ℝ) else 0) +
      (if 2 * x < ce.v u then (4 : ℝ) else 0) := by
    intro u; simp only [b_base]; split_ifs <;> linarith
  have hsum_base : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, b_base u =
      9 * (S.card : ℝ) +
      3 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
      2 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
      4 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) := by
    intro S
    simp_rw [hb_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
    ring
  -- Common FFD deficit bound for any `w_ffd ≥ b_base` with `w_ffd b_t2 + w_ffd c_0 ≥ 34`:
  have hFFD_gen : ∀ w_ffd : Fin ce.m → ℝ, (∀ u, b_base u ≤ w_ffd u) →
      34 ≤ w_ffd b_t2 + w_ffd c_0 →
      (ce.nonAFfdIdx.card : ℝ) * 36 - 8 ≤ ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    intro w_ffd hge h34
    let S_c := ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
    have hSc_le1 : S_c.card ≤ 1 := ce.card_Cbg_trans_le_one
    have hper : ∀ j ∈ ce.nonAFfdIdx,
        36 - ((if j = j_t2 then (2 : ℝ) else 0) + (if j ∈ S_c then (6 : ℝ) else 0)) ≤
        ∑ u ∈ ce.B j, w_ffd u := by
      intro j hj
      by_cases hjeq : j = j_t2
      · subst hjeq
        have hnotSc : j ∉ S_c :=
          fun h ↦ by linarith [(Finset.mem_filter.mp h).2.1 b_t2 (hBj ▸ by simp)]
        rw [hBj, Finset.sum_pair hbc]
        simp only [↓reduceIte, hnotSc, add_zero]; linarith
      · have hbase_le : ∑ u ∈ ce.B j, b_base u ≤ ∑ u ∈ ce.B j, w_ffd u :=
          Finset.sum_le_sum fun u _ ↦ hge u
        have hge9 : ∀ u : Fin ce.m, 9 ≤ b_base u := fun u ↦ by
          simp only [b_base]; split_ifs <;> norm_num
        have h2 := ce.two_le_card_B j
        by_cases h4 : 4 ≤ (ce.B j).card
        · have h36 : 36 ≤ ∑ u ∈ ce.B j, b_base u := by
            calc (36 : ℝ) ≤ ((ce.B j).card : ℝ) * 9 := by
                  have : (4 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h4
                  linarith
              _ = ∑ _u ∈ ce.B j, (9 : ℝ) := by simp
              _ ≤ ∑ u ∈ ce.B j, b_base u := Finset.sum_le_sum fun u _ ↦ hge9 u
          have hnn : 0 ≤ (if j = j_t2 then (2 : ℝ) else 0) + (if j ∈ S_c then 6 else 0) := by
            split_ifs <;> norm_num
          linarith
        · by_cases hB : ∃ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b
          · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
            have hb₁_2x : 2 * x < ce.v b₁ := hall_B j hj b₁ hb₁B hb₁3
            by_cases h3 : (ce.B j).card = 3
            · have hcer : ((ce.B j).erase b₁).card = 2 := by
                have := Finset.card_erase_add_one hb₁B; omega
              have h36 : 36 ≤ ∑ u ∈ ce.B j, b_base u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : b_base b₁ = 18 := by simp [b_base, hb₁_2x]
                have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase b₁, b_base u := by
                  calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (9 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase b₁, b_base u := Finset.sum_le_sum fun u _ ↦ hge9 u
                linarith
              have hnn : 0 ≤ (if j = j_t2 then (2 : ℝ) else 0) + (if j ∈ S_c then 6 else 0) := by
                split_ifs <;> norm_num
              linarith
            · -- `|B j| = 2`, `j ≠ j_t2`: must have two `> 1/3` items (`card_single_gt_le_one`)!
              have hc2 : (ce.B j).card = 2 := by omega
              have hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card := by
                by_contra hlt2
                have hpos : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
                  Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, hb₁3⟩⟩
                have hj1 : j ∈ ce.nonAFfdIdx.filter fun r ↦
                    ((ce.B r).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 :=
                  Finset.mem_filter.mpr ⟨hj, by omega⟩
                have hjt1 : j_t2 ∈ ce.nonAFfdIdx.filter fun r ↦
                    ((ce.B r).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
                  refine Finset.mem_filter.mpr ⟨hj_t2, ?_⟩
                  rw [hBj]
                  have hEq : ({b_t2, c_0} : Finset _).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) =
                    {b_t2} := by
                    ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hu⟩
                      · rfl
                      · linarith
                    · rintro rfl; exact ⟨Or.inl rfl, hb_gt⟩
                  rw [hEq, Finset.card_singleton]
                have h2c : 2 ≤ (ce.nonAFfdIdx.filter fun r ↦
                    ((ce.B r).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1).card :=
                  Finset.one_lt_card.mpr ⟨j, hj1, j_t2, hjt1, hjeq⟩
                have := ce.card_single_gt_le_one (1 / 3 : ℝ); omega
              have hall2 : (ce.B j).filter (fun u ↦ (1 / 3 : ℝ) < ce.v u) = ce.B j :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              have h36 : 36 ≤ ∑ u ∈ ce.B j, b_base u := by
                calc (36 : ℝ) = ∑ _u ∈ ce.B j, (18 : ℝ) := by simp [hc2]; ring
                  _ ≤ ∑ u ∈ ce.B j, b_base u := Finset.sum_le_sum fun u hu ↦ by
                      have hu_f : u ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
                        hall2.symm ▸ hu
                      have hu3 : (1 / 3 : ℝ) < ce.v u := (Finset.mem_filter.mp hu_f).2
                      have hu2x := hall_B j hj u hu hu3
                      simp [b_base, hu2x]
              have hnn : 0 ≤ (if j = j_t2 then (2 : ℝ) else 0) + (if j ∈ S_c then 6 else 0) := by
                split_ifs <;> norm_num
              linarith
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
              have h30 : 30 ≤ ∑ u ∈ ce.B j, b_base u := by
                rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                have hw1 : 12 ≤ b_base c₁ := by simp only [b_base]; split_ifs <;> linarith
                have hrest : 18 ≤ ∑ u ∈ (ce.B j).erase c₁, b_base u := by
                  calc (18 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (9 : ℝ) := by simp [hcer]; ring
                    _ ≤ ∑ u ∈ (ce.B j).erase c₁, b_base u := Finset.sum_le_sum fun u _ ↦ hge9 u
                linarith
              simp only [hjeq, hj_Sc, ↓reduceIte]; linarith
            · push Not at hex_CD
              have h36 : 36 ≤ ∑ u ∈ ce.B j, b_base u := by
                calc (36 : ℝ) = ∑ _u ∈ ce.B j, (12 : ℝ) := by simp [h3]; ring
                  _ ≤ ∑ u ∈ ce.B j, b_base u := Finset.sum_le_sum fun u hu ↦ by
                      have := hex_CD u hu; simp only [b_base]; split_ifs <;> linarith
              have hnn : 0 ≤ (if j = j_t2 then (2 : ℝ) else 0) + (if j ∈ S_c then 6 else 0) := by
                split_ifs <;> norm_num
              linarith
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      sum_ite_const_real, sum_ite_const_real] at hsum
    have hjt2_c : (ce.nonAFfdIdx.filter (· = j_t2)).card = 1 := by
      have : ce.nonAFfdIdx.filter (· = j_t2) = {j_t2} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj_t2, h⟩⟩
      rw [this, Finset.card_singleton]
    have hSc_c : (ce.nonAFfdIdx.filter (· ∈ S_c)).card = S_c.card := by
      congr 1; ext r; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.filter_subset _ _) h, h⟩⟩
    rw [hjt2_c, hSc_c] at hsum
    have hSc_r : (S_c.card : ℝ) ≤ 1 := by exact_mod_cast hSc_le1
    push_cast at hsum
    linarith
  -- Now split on `(1 + 2 * x) / 3 ≤ ce.v b_t2` vs `ce.v b_t2 < (1 + 2 * x) / 3`!
  by_cases hhi : (1 + 2 * x) / 3 ≤ ce.v b_t2
  · -- `A1_bt2_hi`: `b_t2` gets `+4` (weight `22`).
    let w_ffd : Fin ce.m → ℝ := fun u ↦ b_base u + (if u = b_t2 then 4 else 0)
    let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + (if inBand u then 1 else 0)
    have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 44 := by
      intro k _
      let tag : Fin ce.m → Fin 5 := fun u ↦
        if u = b_t2 then 0
        else if 2 * x < ce.v u then 1
        else if (1 / 3 : ℝ) < ce.v u then 2
        else if (1 - x) / 3 < ce.v u then 3
        else 4
      let wN : Fin 5 → ℕ := ![22, 18, 14, 13, 9]
      have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 44 := by
        refine optCheckAll_sound opt_A1_bt2_hi_ok (by omega) (ce.card_nonAOpt_le_four hx5 k)
          (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
          (t := 20 * (x - 1 / 5)) (by linarith) (by linarith) (fun _ ↦ by linarith)
          (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [tag]
          split_ifs with h0
          · subst h0; norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith [ce.hx_min u]
        · simp only [tag] at hs ⊢
          split_ifs at hs ⊢ <;> first | (norm_num; linarith) | simp at hs
        · fin_cases i
          · refine (Finset.card_le_card (t := {b_t2}) fun u hu ↦ ?_).trans (by simp)
            have h0 := (Finset.mem_filter.mp hu).2
            by_contra hne
            have hne' : u ≠ b_t2 := by simpa using hne
            simp only [tag, hne', ↓reduceIte] at h0
            split_ifs at h0 <;> exact absurd h0 (by decide)
          · simp at hi
          · simp at hi
          · simp at hi
          · simp at hi
      calc ∑ u ∈ ce.O.bundle k, w_opt u
          ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
            push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
            simp only [w_opt, w_ffd, b_base, tag, wN]
            by_cases h0 : u = b_t2
            · subst h0
              have hn : ¬ inBand u := fun h ↦ by linarith [(hinBand_gt u h).2]
              simp only [↓reduceIte, hbt2_2x, hn]; norm_num
            · by_cases hiB : inBand u
              · have hgt := hinBand_gt u hiB
                have h2x : ¬ 2 * x < ce.v u := by linarith
                have h13 : ¬ (1 / 3 : ℝ) < ce.v u := by linarith
                simp only [h0, h2x, h13, hgt.1, hiB, ↓reduceIte]; norm_num
              · simp only [h0, hiB, ↓reduceIte]; split_ifs <;> norm_num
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
      have hbonus_Y : ∑ y ∈ ce.Yset, (if y = b_t2 then (4 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hne : y ≠ b_t2 := by
          rintro rfl
          obtain ⟨i, hi⟩ := ce.mem_Yset.mp hy
          have hlt_j : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j_t2 :=
            Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj_t2))
          exact Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt hlt_j))
            (ce.mem_Yi.mp hi).2 (hBj ▸ by simp)
        simp [hne]
      let S_avoid : Finset (Fin ce.kA) := Finset.univ.filter fun i ↦ b_t2 ∈ ce.Zi i
      have hS_sub : S_avoid ⊆ ce.N1set := fun i hi ↦
        (ce.mem_Zi_gt_third_of_nonAFfd hj_t2 (hBj ▸ by simp) hb_gt (Finset.mem_filter.mp hi).2).1
      have hS_av : ∀ i ∈ S_avoid, ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
          ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := fun i hi ↦
        (ce.mem_Zi_gt_third_of_nonAFfd hj_t2 (hBj ▸ by simp) hb_gt (Finset.mem_filter.mp hi).2).2
      have hbonus_Z : ∑ z ∈ ce.Zset, (if z = b_t2 then (4 : ℝ) else 0) =
        4 * (S_avoid.card : ℝ) := by
        rw [ce.Zset_eq_biUnion, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij)]
        have hper_i : ∀ i : Fin ce.kA,
            ∑ z ∈ ce.Zi i, (if z = b_t2 then (4 : ℝ) else 0) =
            (if i ∈ S_avoid then (4 : ℝ) else 0) := fun i ↦ by
          by_cases hmem : b_t2 ∈ ce.Zi i
          · have hi : i ∈ S_avoid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            simp [hi, hmem]
          · have hi : i ∉ S_avoid := fun h ↦ hmem (Finset.mem_filter.mp h).2
            simp [hi, hmem]
        simp_rw [hper_i, sum_ite_const_real, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hY13_av : (ce.KbigSet.card : ℝ) + (S_avoid.card : ℝ) - (ce.N1set.card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
          ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
        exact_mod_cast ce.card_Y_gt_third_sub_Z_ge_avoiding S_avoid hS_sub hS_av
      have hdom1 : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
      have hdom2 : ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 3 : ℝ)) (by norm_num)
      have hdom3 : ((ce.Zset.filter fun z ↦ 2 * x < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ 2 * x < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := 2 * x) (by linarith)
      have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
          (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
      have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
          (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
      have hSav_le : (S_avoid.card : ℝ) ≤ (ce.N1set.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS_sub
      have hZw : ∑ z ∈ ce.Zset, w_ffd z =
          (∑ z ∈ ce.Zset, b_base z) + ∑ z ∈ ce.Zset, (if z = b_t2 then (4 : ℝ) else 0) :=
        Finset.sum_add_distrib
      have hYw : ∑ y ∈ ce.Yset, w_ffd y =
          (∑ y ∈ ce.Yset, b_base y) + ∑ y ∈ ce.Yset, (if y = b_t2 then (4 : ℝ) else 0) :=
        Finset.sum_add_distrib
      rw [hZw, hYw, hbonus_Z, hbonus_Y, hsum_base, hsum_base]
      linarith
    have hFFD := hFFD_gen w_ffd (fun u ↦ by simp only [w_ffd]; split_ifs <;> linarith) (by
      have h1 : b_base b_t2 = 18 := by simp [b_base, hbt2_2x]
      have h2 : b_base c_0 = 12 := by
        have h2x : ¬ 2 * x < ce.v c_0 := by linarith
        have h13 : ¬ (1 / 3 : ℝ) < ce.v c_0 := by linarith
        simp only [b_base, h2x, h13, hc0_gt_Cbg, ↓reduceIte]
      simp only [w_ffd, h1, h2, hbc.symm, ↓reduceIte]; norm_num)
    have hwx : w_ffd ce.x = 9 := by
      have hne : ce.x ≠ b_t2 := fun h ↦ by subst h; linarith
      simp only [w_ffd, b_base, hne, ↓reduceIte]; split_ifs <;> linarith
    exact ce.master_contradiction (R := 36) (M := 44) (D :=
      8) (by norm_num) (by norm_num) w_ffd w_opt
      hOPT hFFD hA (by linarith)
  · -- `A1_bt2_lo`: `v b_t2 < (1 + 2 * x) / 3`, so `v c_0 > (2 - 5 * x) / 3`!
    have hb_lt : ce.v b_t2 < (1 + 2 * x) / 3 := lt_of_not_ge hhi
    have hc0_gt_lo : (2 - 5 * x) / 3 < ce.v c_0 := by linarith
    let w_ffd : Fin ce.m → ℝ := fun u ↦
      b_base u + (if u = b_t2 then 2 else 0) + (if u = c_0 then 2 else 0)
    let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + (if inBand u then 1 else 0)
    have hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 44 := fun k _ ↦
      ce.opt_A1_bt2_lo_bound hx5 hx4 hbc hBj hbt2_2x hb_gt_23x hc0_gt_lo hc_le
        inBand hinBand_gt hinBand_c0 k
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
      have hnotY : ∀ u ∈ ({b_t2, c_0} : Finset (Fin ce.m)), u ∉ ce.Yset := by
        intro u hu huY
        obtain ⟨i, hi⟩ := ce.mem_Yset.mp huY
        have hlt_j : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j_t2 :=
          Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj_t2))
        exact Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt hlt_j))
          (ce.mem_Yi.mp hi).2 (hBj ▸ hu)
      have hbonus_Y : ∑ y ∈ ce.Yset,
          ((if y = b_t2 then (2 : ℝ) else 0) + (if y = c_0 then (2 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have h1 : y ≠ b_t2 := fun h ↦ hnotY b_t2 (by simp) (h ▸ hy)
        have h2 : y ≠ c_0 := fun h ↦ hnotY c_0 (by simp) (h ▸ hy)
        simp [h1, h2]
      let S_avoid : Finset (Fin ce.kA) := Finset.univ.filter fun i ↦ b_t2 ∈ ce.Zi i ∨ c_0 ∈ ce.Zi i
      have hS_spec : ∀ i ∈ S_avoid, i ∈ ce.N1set ∧
          ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
          ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with hb | hc
        · exact ce.mem_Zi_gt_third_of_nonAFfd hj_t2 (hBj ▸ by simp) hb_gt hb
        · exact ce.mem_Zi_le_third_avoiding hc_le (by linarith) hc
      have hbonus_Z : ∑ z ∈ ce.Zset,
          ((if z = b_t2 then (2 : ℝ) else 0) + (if z = c_0 then (2 : ℝ) else 0)) =
          2 * (S_avoid.card : ℝ) := by
        rw [ce.Zset_eq_biUnion, Finset.sum_biUnion (fun i _ j _ hij ↦ ce.Zi_disjoint hij)]
        have hper_i : ∀ i : Fin ce.kA,
            ∑ z ∈ ce.Zi i, ((if z = b_t2 then (2 : ℝ) else 0) + (if z = c_0 then (2 : ℝ) else 0)) =
            (if i ∈ S_avoid then (2 : ℝ) else 0) := fun i ↦ by
          by_cases hi : i ∈ S_avoid
          · have h1 : (ce.Zi i).card = 1 := ce.mem_N1set.mp (hS_spec i hi).1
            rcases (Finset.mem_filter.mp hi).2 with hb | hc
            · have hZeq : ce.Zi i = {b_t2} := by
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
                have heq : b_t2 = z := Finset.mem_singleton.mp (hz ▸ hb)
                rw [hz, heq]
              rw [hZeq]; simp [hi, hbc]
            · have hZeq : ce.Zi i = {c_0} := by
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
                have heq : c_0 = z := Finset.mem_singleton.mp (hz ▸ hc)
                rw [hz, heq]
              rw [hZeq]; simp [hi, hbc.symm]
          · have hnot : b_t2 ∉ ce.Zi i ∧ c_0 ∉ ce.Zi i := by
              simp only [S_avoid, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
              exact hi
            simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun z hz ↦ ?_
            have h1 : z ≠ b_t2 := fun h ↦ hnot.1 (h ▸ hz)
            have h2 : z ≠ c_0 := fun h ↦ hnot.2 (h ▸ hz)
            simp [h1, h2]
        simp_rw [hper_i, sum_ite_const_real, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hY13_av : (ce.KbigSet.card : ℝ) + (S_avoid.card : ℝ) - (ce.N1set.card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
          ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
        exact_mod_cast ce.card_Y_gt_third_sub_Z_ge_avoiding S_avoid
          (fun i hi ↦ (hS_spec i hi).1) (fun i hi ↦ (hS_spec i hi).2)
      have hdom1 : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
      have hdom2 : ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 3 : ℝ)) (by norm_num)
      have hdom3 : ((ce.Zset.filter fun z ↦ 2 * x < ce.v z).card : ℝ) ≤
          ((ce.Yset.filter fun y ↦ 2 * x < ce.v y).card : ℝ) := by
        exact_mod_cast ce.aBin_card_gt_dominance (t := 2 * x) (by linarith)
      have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
          (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
      have hpart_r : (ce.kA : ℝ) = (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) +
          (ce.N1set.card : ℝ) + (ce.K3set.card : ℝ) := by exact_mod_cast ce.kA_partition_card
      have hSav_le : (S_avoid.card : ℝ) ≤ (ce.N1set.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun i hi ↦ (hS_spec i hi).1)
      have hZw : ∑ z ∈ ce.Zset, w_ffd z = (∑ z ∈ ce.Zset, b_base z) +
          ∑ z ∈ ce.Zset, ((if z = b_t2 then (2 : ℝ) else 0) + (if z =
            c_0 then (2 : ℝ) else 0)) := by
        simp only [w_ffd, add_assoc, Finset.sum_add_distrib]
      have hYw : ∑ y ∈ ce.Yset, w_ffd y = (∑ y ∈ ce.Yset, b_base y) +
          ∑ y ∈ ce.Yset, ((if y = b_t2 then (2 : ℝ) else 0) + (if y =
            c_0 then (2 : ℝ) else 0)) := by
        simp only [w_ffd, add_assoc, Finset.sum_add_distrib]
      rw [hZw, hYw, hbonus_Z, hbonus_Y, hsum_base, hsum_base]
      linarith
    have hFFD := hFFD_gen w_ffd (fun u ↦ by simp only [w_ffd]; split_ifs <;> linarith) (by
      have h1 : b_base b_t2 = 18 := by simp [b_base, hbt2_2x]
      have h2 : b_base c_0 = 12 := by
        have h2x : ¬ 2 * x < ce.v c_0 := by linarith
        have h13 : ¬ (1 / 3 : ℝ) < ce.v c_0 := by linarith
        simp only [b_base, h2x, h13, hc0_gt_Cbg, ↓reduceIte]
      simp only [w_ffd, h1, h2, hbc, hbc.symm, ↓reduceIte]; norm_num)
    have hwx : w_ffd ce.x = 9 := by
      have h1 : ce.x ≠ b_t2 := fun h ↦ by subst h; linarith
      have h2 : ce.x ≠ c_0 := fun h ↦ by subst h; linarith
      simp only [w_ffd, b_base, h1, h2, ↓reduceIte]; split_ifs <;> linarith
    exact ce.master_contradiction (R := 36) (M := 44) (D :=
      8) (by norm_num) (by norm_num) w_ffd w_opt
      hOPT hFFD hA (by linarith)

/-! ### Subcase `A0b`: `Kset = ∅` and `∃ i ∈ KbigSet` with `v y_i ≤ (1 - x) / 2` -/


end MinBinPackingCE

end Papers.arxiv_2411_04391
