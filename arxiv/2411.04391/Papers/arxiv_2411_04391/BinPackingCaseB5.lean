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

public import Papers.arxiv_2411_04391.BinPackingCaseB4

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case B Subcases `B4b` (`arXiv:2411.04391`, §3)

This module proves the shared `T1`-bin structural theorem and eliminates two of the three
remaining `B4b` subcases (`1 / 2 - v x < v y* ≤ 1 / 3`):
* `caseB4b_noT1_hasBt2`: no `T1` bin, with a `bt2` bin `{b_t2, c_0}`,
* `caseB4b_T1_noBt2`: with a `T1` bin `{c_a, d₁, d₂}`, no `bt2` bin.

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.T1_structure`: structural consequences of a `T1` bin
  `{c_a, d₁, d₂}` (`v c_a ≤ 1/3`, `v d₁, v d₂ ≤ 1/4`).
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB4b_noT1_hasBt2`: eliminates no-`T1`, has-`bt2`.
* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB4b_T1_noBt2`: eliminates has-`T1`, no-`bt2`.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### Shared `T1` structural lemma -/

/-- Structural consequences of a non-`A` FFD `T1` bin `B j_T1 = {c_a, d₁, d₂}` with `v c_a ≤ 1/3`
and `v d₁, v d₂ ≤ 1/4`:
1. `1/2 - v x < v c_a`, `(1 - v x) / 4 < v d₁`, and `(1 - v x) / 4 < v d₂`,
2. Every non-`A` bin `j > j_T1` has all items `≤ 1/4`,
3. Every non-`A` bin `j < j_T1` with all items `≤ 1/3` has at least `3` items `≥ v c_a`,
4. Every non-`A` bin `j < j_T1` with `|B j| = 3` and `1` item `> 1/3` contains an item `≤ 1/3`
   of cost `≥ v c_a`. -/
theorem T1_structure (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {j_T1 : Fin ce.n} (_hj_T1 : j_T1 ∈ ce.nonAFfdIdx)
    {c_a d₁ d₂ : Fin ce.m} (hcd1 : c_a ≠ d₁) (hcd2 : c_a ≠ d₂) (hd12 : d₁ ≠ d₂)
    (hBj : ce.B j_T1 = {c_a, d₁, d₂})
    (hca3 : ce.v c_a ≤ 1 / 3) (hd1_4 : ce.v d₁ ≤ 1 / 4) (hd2_4 : ce.v d₂ ≤ 1 / 4) :
    (1 / 2 - ce.v ce.x < ce.v c_a) ∧
    ((1 - ce.v ce.x) / 4 < ce.v d₁) ∧
    ((1 - ce.v ce.x) / 4 < ce.v d₂) ∧
    (∀ j ∈ ce.nonAFfdIdx, j_T1 < j → ∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∀ j ∈ ce.nonAFfdIdx, j < j_T1 → (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) →
      3 ≤ ((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u).card) ∧
    (∀ j ∈ ce.nonAFfdIdx, j < j_T1 →
      ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 →
      ∃ c ∈ ce.B j, ce.v c_a ≤ ce.v c ∧ ce.v c ≤ 1 / 3) := by
  classical
  have hcost : 1 - ce.v ce.x < ce.v c_a + ce.v d₁ + ce.v d₂ := by
    have hgt := ce.B_cost_gt j_T1
    rw [hBj, bundleCost_insert _ (by simp [hcd1, hcd2]), bundleCost_insert _ (by simp [hd12]),
      bundleCost_singleton] at hgt
    linarith
  have hca_gt : 1 / 2 - ce.v ce.x < ce.v c_a := by linarith
  have hd1_gt : (1 - ce.v ce.x) / 4 < ce.v d₁ := by linarith
  have hd2_gt : (1 - ce.v ce.x) / 4 < ce.v d₂ := by linarith
  have hca_mem : c_a ∈ ce.B j_T1 := hBj ▸ by simp
  refine ⟨hca_gt, hd1_gt, hd2_gt, ?_, ?_, ?_⟩
  · intro j hj hlt u hu
    by_contra hgt; push Not at hgt
    have hu_not : ∀ r : Fin ce.n, r ≤ j_T1 → u ∉ ce.B r := fun r hr hcr ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hu
    have hrej := ce.ffd_reject_of_later hu_not
    by_cases hu3 : (1 / 3 : ℝ) < ce.v u
    · have hemp : (ce.B j_T1).filter (fun d ↦ ce.v u ≤ ce.v d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d hd; push Not
        rw [hBj] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;> linarith
      rw [hemp, bundleCost_empty] at hrej
      linarith [ce.mem_nonAFfd_le_half hj hu]
    · have hsub : (ce.B j_T1).filter (fun d ↦ ce.v u ≤ ce.v d) ⊆ {c_a} := by
        intro d hd; obtain ⟨hdB, hdu⟩ := Finset.mem_filter.mp hd
        rw [hBj] at hdB; simp only [Finset.mem_insert, Finset.mem_singleton] at hdB
        rcases hdB with rfl | rfl | rfl
        · simp
        · linarith
        · linarith
      have hle := bundleCost_mono ce.hv.nonneg hsub
      rw [bundleCost_singleton] at hle; linarith
  · intro j _ hlt hall
    have hca_not : ∀ r : Fin ce.n, r ≤ j → c_a ∉ ce.B r := fun r hr hcr ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hca_mem
    have hrej := ce.ffd_reject_of_later hca_not
    by_contra hle2
    have h2 : ((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u).card ≤ 2 := by omega
    have hle : bundleCost ce.v ((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u) ≤ 2 / 3 := by
      rw [bundleCost_eq_sum]
      have h2r : (((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u).card : ℝ) ≤ 2 := by exact_mod_cast h2
      calc ∑ u ∈ (ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u, ce.v u
          ≤ ∑ _u ∈ (ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u, (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ hall u (Finset.mem_filter.mp hu).1
        _ = (((ce.B j).filter fun u ↦ ce.v c_a ≤ ce.v u).card : ℝ) * (1 / 3 : ℝ) := by simp
        _ ≤ 2 / 3 := by linarith
    linarith
  · intro j hj hlt hB1
    obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hB1
    have hb₁_mem : b₁ ∈ (ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u :=
      hb₁_eq ▸ Finset.mem_singleton_self b₁
    have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
    have hca_not : ∀ r : Fin ce.n, r ≤ j → c_a ∉ ce.B r := fun r hr hcr ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt))) hcr hca_mem
    have hrej := ce.ffd_reject_of_later hca_not
    by_contra hno; push Not at hno
    have hsub : (ce.B j).filter (fun d ↦ ce.v c_a ≤ ce.v d) ⊆ {b₁} := by
      intro d hd; obtain ⟨hdB, hdc⟩ := Finset.mem_filter.mp hd
      by_cases hd3 : (1 / 3 : ℝ) < ce.v d
      · rw [← hb₁_eq]; exact Finset.mem_filter.mpr ⟨hdB, hd3⟩
      · linarith [hno d hdB hdc]
    have hle := bundleCost_mono ce.hv.nonneg hsub
    rw [bundleCost_singleton] at hle
    linarith [ce.mem_nonAFfd_le_half hj hb₁B]

/-! ### OPT-bin checkers for `B4b_noT1_hasBt2` and `B4b_T1_noBt2` (`by decide`) -/

private def excl_bt2 (L : List (Fin 9)) : Bool :=
  3 ≤ L.length && L.contains 0 && L.contains 3

private theorem opt_B4b_noT1_hasBt2_ok :
    optCheckAll 5 660 220 true
      ![320, 270, 220, 210, 210, 180, 165, 135, 120]
      ![308, 264, 220, 198, 198, 176, 165, 132, 132]
      ![108, 90, 70, 70, 65, 60, 52, 45, 42]
      ![true, true, true, true, true, true, true, true, false]
      ![true, false, false, true, false, false, false, false, false]
      excl_bt2 = true := by
  decide

private theorem opt_B4b_T1_noBt2_ok :
    optCheckAll 5 660 220 true
      ![270, 240, 220, 210, 210, 180, 165, 135, 120]
      ![264, 264, 220, 198, 198, 176, 165, 132, 132]
      ![90, 83, 70, 74, 65, 55, 50, 45, 41]
      ![true, true, true, true, true, true, true, true, false]
      ![false, false, false, true, false, false, false, false, false] = true := by
  decide

/-! ### Subcase `B4b_noT1_hasBt2`: no `T1` bin, with a `bt2` bin `{b_t2, c_0}` -/

private noncomputable def wBase_B4b1 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if (1 / 3 : ℝ) < ce.v u then 70
  else if (1 - x) / 3 < ce.v u then 60
  else if (1 / 4 : ℝ) < ce.v u then 52
  else if (1 - x) / 4 < ce.v u then 45
  else 42

private noncomputable def wFfd_B4b1 (ce : MinBinPackingCE) (b_t2 c_0 u : Fin ce.m) : ℝ :=
  wBase_B4b1 ce u + (if u = b_t2 then 18 else 0) + (if u = c_0 then 5 else 0)

private theorem caseB4b_noT1_hasBt2_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    {j_t2 : Fin ce.n} (hj_t2 : j_t2 ∈ ce.nonAFfdIdx) {b_t2 c_0 : Fin ce.m}
    (hbt2_ne : b_t2 ≠ c_0) (hBj_t2 : ce.B j_t2 = {b_t2, c_0})
    (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2) (hc_0_3 : ce.v c_0 ≤ 1 / 3)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B4b1 ce b_t2 c_0 u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B4b1 ce b_t2 c_0 z) - (∑ y ∈ ce.Yset, wFfd_B4b1 ce b_t2 c_0 y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4b1 ce b_t2 c_0 u - w_opt u) ≤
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
  intro inBand w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 9 := fun u ↦
      if u = b_t2 then 0
      else if (1 - x) / 2 < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if u = c_0 then 3
      else if inBand u then 4
      else if (1 - x) / 3 < ce.v u then 5
      else if (1 / 4 : ℝ) < ce.v u then 6
      else if (1 - x) / 4 < ce.v u then 7
      else 8
    let wN : Fin 9 → ℕ := ![108, 90, 70, 70, 65, 60, 52, 45, 42]
    have htag_cases : ∀ u,
        (tag u = 0 ∧ u = b_t2) ∨ (tag u = 1 ∧ (1 - x) / 2 < ce.v u) ∨
        (tag u = 2 ∧ (1 / 3 : ℝ) < ce.v u) ∨ (tag u = 3 ∧ u = c_0) ∨
        (tag u = 4 ∧ ce.v ystar ≤ ce.v u) ∨ (tag u = 5 ∧ (1 - x) / 3 < ce.v u) ∨
        (tag u = 6 ∧ (1 / 4 : ℝ) < ce.v u) ∨ (tag u = 7 ∧ (1 - x) / 4 < ce.v u) ∨
        (tag u = 8 ∧ x ≤ ce.v u) := by
      intro u; dsimp only [tag]
      by_cases h0 : u = b_t2
      · exact Or.inl ⟨by simp only [h0, ↓reduceIte], h0⟩
      · right; by_cases h1 : (1 - x) / 2 < ce.v u
        · exact Or.inl ⟨by simp only [h0, h1, ↓reduceIte], h1⟩
        · right; by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte], h2⟩
          · right; by_cases h3 : u = c_0
            · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte], h3⟩
            · right; by_cases h4 : inBand u
              · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, ↓reduceIte], h4.1⟩
              · right; by_cases h5 : (1 - x) / 3 < ce.v u
                · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte], h5⟩
                · right; by_cases h6 : (1 / 4 : ℝ) < ce.v u
                  · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte], h6⟩
                  · right; by_cases h7 : (1 - x) / 4 < ce.v u
                    · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte], h7⟩
                    · exact Or.inr ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte],
                        ce.hx_min u⟩
    have htag0 : ∀ u, tag u = 0 → u = b_t2 := fun u hu ↦ by
      rcases htag_cases u with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have htag3 : ∀ u, tag u = 3 → u = c_0 := fun u hu ↦ by
      rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B4b_noT1_hasBt2_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ ?_) (fun L hperm ↦ ?_)
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, _⟩
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht] at hs; simp at hs
      · fin_cases i <;> simp at hi
        · exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
            (htag0 u (Finset.mem_filter.mp hu).2)).trans (by simp)
        · exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
            (htag3 u (Finset.mem_filter.mp hu).2)).trans (by simp)
      · by_contra hne
        have htrue : excl_bt2 L = true := Bool.eq_true_of_not_eq_false hne
        simp only [excl_bt2, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at htrue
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
          dsimp only [w_opt, wFfd_B4b1, wBase_B4b1, tag, wN, inBand]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : u = b_t2
          · subst u
            have h1 : (1 - x) / 2 < ce.v b_t2 := by linarith
            have hn : ¬ (ce.v ystar ≤ ce.v b_t2 ∧ ce.v b_t2 ≤ 1 / 3) := fun h ↦ by linarith [h.2]
            simp only [h1, hbt2_ne, hn, ↓reduceIte]; norm_num
          · by_cases h1 : (1 - x) / 2 < ce.v u
            · have hne_c : u ≠ c_0 := fun h ↦ by subst u; linarith
              have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hne_c, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hne_c : u ≠ c_0 := fun h ↦ by subst u; linarith
                have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
                simp only [h0, h1, h2, hne_c, hn, ↓reduceIte]; norm_num
              · by_cases h3 : u = c_0
                · subst u
                  have h5 : (1 - x) / 3 < ce.v c_0 := by linarith
                  by_cases hb : ce.v ystar ≤ ce.v c_0 ∧ ce.v c_0 ≤ 1 / 3 <;>
                    simp only [h0, h1, h2, h5, hb, ↓reduceIte] <;> norm_num
                · by_cases h4 : ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
                  · have h5 : (1 - x) / 3 < ce.v u := by linarith [h4.1]
                    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
                  · by_cases h5 : (1 - x) / 3 < ce.v u
                    · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
                    · by_cases h6 : (1 / 4 : ℝ) < ce.v u
                      · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
                      · by_cases h7 : (1 - x) / 4 < ce.v u <;>
                          simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · have hw_step : ∀ u : Fin ce.m, wBase_B4b1 ce u = 42 +
        (if (1 - x) / 4 < ce.v u then (3 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < ce.v u then (7 : ℝ) else 0) +
        (if (1 - x) / 3 < ce.v u then (8 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (20 : ℝ) else 0) := by
      intro u; dsimp only [wBase_B4b1]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h2 : (1 - x) / 3 < ce.v u := by linarith
        have h3 : (1 / 4 : ℝ) < ce.v u := by linarith
        have h4 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
      · by_cases h1 : (1 / 3 : ℝ) < ce.v u
        · have h2 : (1 - x) / 3 < ce.v u := by linarith
          have h3 : (1 / 4 : ℝ) < ce.v u := by linarith
          have h4 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
        · by_cases h2 : (1 - x) / 3 < ce.v u
          · have h3 : (1 / 4 : ℝ) < ce.v u := by linarith
            have h4 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
          · by_cases h3 : (1 / 4 : ℝ) < ce.v u
            · have h4 : (1 - x) / 4 < ce.v u := by linarith
              simp only [h0, h1, h2, h3, h4, ↓reduceIte]; norm_num
            · by_cases h4 : (1 - x) / 4 < ce.v u <;>
                simp only [h0, h1, h2, h3, h4, ↓reduceIte] <;> norm_num
    have hsum_base : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wBase_B4b1 ce u =
        42 * (S.card : ℝ) +
        3 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
        7 * ((S.filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) +
        8 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        20 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hsum_ffd : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B4b1 ce b_t2 c_0 u =
        (∑ u ∈ S, wBase_B4b1 ce u) +
        (if b_t2 ∈ S then (18 : ℝ) else 0) + (if c_0 ∈ S then 5 else 0) := by
      intro S; simp only [wFfd_B4b1, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hbt2_notY : b_t2 ∉ ce.Yset := by
      intro hmem; obtain ⟨i, hiY⟩ := ce.mem_Yset.mp hmem
      have hne : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) ≠ j_t2 :=
        Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj_t2)))
      exact Finset.disjoint_left.mp (ce.B_disjoint hne) (ce.mem_Yi.mp hiY).2
        (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0})
    have hc0_notY : c_0 ∉ ce.Yset := by
      intro hmem; obtain ⟨i, hiY⟩ := ce.mem_Yset.mp hmem
      have hne : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) ≠ j_t2 :=
        Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj_t2)))
      exact Finset.disjoint_left.mp (ce.B_disjoint hne) (ce.mem_Yi.mp hiY).2
        (hBj_t2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c_0))
    let S_avoid : Finset (Fin ce.kA) := Finset.univ.filter fun i ↦ b_t2 ∈ ce.Zi i ∨ c_0 ∈ ce.Zi i
    have hS_sub : S_avoid ⊆ ce.N1set := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exact (ce.mem_Zi_gt_third_of_nonAFfd hj_t2
          (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0}) hb_t2_3 hb).1
      · exact (ce.mem_Zi_le_third_avoiding hc_0_3 (by linarith) hc).1
    have hS_avoid : ∀ i ∈ S_avoid,
        ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
        ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exact (ce.mem_Zi_gt_third_of_nonAFfd hj_t2
          (hBj_t2 ▸ Finset.mem_insert_self b_t2 {c_0}) hb_t2_3 hb).2
      · exact (ce.mem_Zi_le_third_avoiding hc_0_3 (by linarith) hc).2
    have hbonus_le : (if b_t2 ∈ ce.Zset then (18 : ℝ) else 0) +
        (if c_0 ∈ ce.Zset then 5 else 0) ≤ 18 * (S_avoid.card : ℝ) := by
      by_cases hbZ : b_t2 ∈ ce.Zset <;> by_cases hcZ : c_0 ∈ ce.Zset
      · obtain ⟨ib, hib⟩ := ce.mem_Zset.mp hbZ
        obtain ⟨ic, hic⟩ := ce.mem_Zset.mp hcZ
        have hib_S : ib ∈ S_avoid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hib⟩
        have hic_S : ic ∈ S_avoid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hic⟩
        have hne_i : ib ≠ ic := by
          rintro rfl
          have h1 : (ce.Zi ib).card = 1 := ce.mem_N1set.mp (hS_sub hib_S)
          exact hbt2_ne (Finset.card_le_one.mp h1.le b_t2 hib c_0 hic)
        have h2 : 2 ≤ S_avoid.card := Finset.one_lt_card.mpr ⟨ib, hib_S, ic, hic_S, hne_i⟩
        have h2r : (2 : ℝ) ≤ (S_avoid.card : ℝ) := by exact_mod_cast h2
        simp only [hbZ, hcZ, ↓reduceIte]; linarith
      · obtain ⟨ib, hib⟩ := ce.mem_Zset.mp hbZ
        have h1 : 1 ≤ S_avoid.card :=
          Finset.card_pos.mpr ⟨ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hib⟩⟩
        have h1r : (1 : ℝ) ≤ (S_avoid.card : ℝ) := by exact_mod_cast h1
        simp only [hbZ, hcZ, ↓reduceIte]; linarith
      · obtain ⟨ic, hic⟩ := ce.mem_Zset.mp hcZ
        have h1 : 1 ≤ S_avoid.card :=
          Finset.card_pos.mpr ⟨ic, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hic⟩⟩
        have h1r : (1 : ℝ) ≤ (S_avoid.card : ℝ) := by exact_mod_cast h1
        simp only [hbZ, hcZ, ↓reduceIte]; linarith
      · have h0 : (0 : ℝ) ≤ (S_avoid.card : ℝ) := Nat.cast_nonneg _
        simp only [hbZ, hcZ, ↓reduceIte]; linarith
    have hY13 : (ce.KbigSet.card : ℝ) + (S_avoid.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
      exact_mod_cast ce.card_Y_gt_third_sub_Z_ge_avoiding S_avoid hS_sub hS_avoid
    have hS_le_N1 : (S_avoid.card : ℝ) ≤ (ce.N1set.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
    have hdom14 : ((ce.Zset.filter fun z ↦ (1 / 4 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 4 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl
    have hdom_cbg : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
    have hdomHi : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
        (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4b1 ce b_t2 c_0 u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B4b1 ce b_t2 c_0 u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B4b1 ce b_t2 c_0 u - w_opt u = if inBand u then (-5 : ℝ) else 0 :=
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
    simp only [hbt2_notY, hc0_notY, ↓reduceIte, add_zero]
    linarith

private theorem wFfd_B4b1_ge_base (ce : MinBinPackingCE) (b_t2 c_0 u : Fin ce.m) :
    wBase_B4b1 ce u ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  dsimp only [wFfd_B4b1]; split_ifs <;> linarith

private theorem wFfd_B4b1_ge42 (ce : MinBinPackingCE) (b_t2 c_0 u : Fin ce.m) :
    42 ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  have : 42 ≤ wBase_B4b1 ce u := by dsimp only [wBase_B4b1]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b1_ge_base b_t2 c_0 u]

private theorem wFfd_B4b1_ge45 (ce : MinBinPackingCE) (b_t2 c_0 : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 4 < ce.v u) : 45 ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  have : 45 ≤ wBase_B4b1 ce u := by dsimp only [wBase_B4b1]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b1_ge_base b_t2 c_0 u]

private theorem wFfd_B4b1_ge52 (ce : MinBinPackingCE) (b_t2 c_0 : Fin ce.m) {u : Fin ce.m}
    (hu : (1 / 4 : ℝ) < ce.v u) : 52 ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  have : 52 ≤ wBase_B4b1 ce u := by dsimp only [wBase_B4b1]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b1_ge_base b_t2 c_0 u]

private theorem wFfd_B4b1_ge60 (ce : MinBinPackingCE) (b_t2 c_0 : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 3 < ce.v u) : 60 ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  have : 60 ≤ wBase_B4b1 ce u := by dsimp only [wBase_B4b1]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b1_ge_base b_t2 c_0 u]

private theorem wFfd_B4b1_ge90 (ce : MinBinPackingCE) (b_t2 c_0 : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 2 < ce.v u) : 90 ≤ wFfd_B4b1 ce b_t2 c_0 u := by
  have : 90 ≤ wBase_B4b1 ce u := by dsimp only [wBase_B4b1]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b1_ge_base b_t2 c_0 u]

private theorem wFfd_B4b1_x (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {b_t2 c_0 : Fin ce.m} (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2)
    (hc0_gt : 1 / 2 - ce.v ce.x < ce.v c_0) :
    wFfd_B4b1 ce b_t2 c_0 ce.x = 42 := by
  have hx11 : (2 / 11 : ℝ) < ce.v ce.x := ce.two_elevenths_lt_vx
  have hxb : ce.x ≠ b_t2 := fun h ↦ by rw [← h] at hb_t2_3; linarith
  have hxc : ce.x ≠ c_0 := fun h ↦ by rw [← h] at hc0_gt; linarith
  dsimp only [wFfd_B4b1, wBase_B4b1]; simp only [hxb, hxc, ↓reduceIte]; split_ifs <;> linarith

theorem caseB4b_noT1_hasBt2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    {j_t2 : Fin ce.n} (hj_t2 : j_t2 ∈ ce.nonAFfdIdx) {b_t2 c_0 : Fin ce.m}
    (hbt2_ne : b_t2 ≠ c_0) (hBj_t2 : ce.B j_t2 = {b_t2, c_0})
    (hb_t2_3 : (1 / 3 : ℝ) < ce.v b_t2) (hc_0_3 : ce.v c_0 ≤ 1 / 3)
    (hnoT1 : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 3 → (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) →
      2 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card)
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
  let w_ffd := wFfd_B4b1 ce b_t2 c_0
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ :=
    ce.caseB4b_noT1_hasBt2_opt_A hx5 hy_lo hj_t2 hbt2_ne hBj_t2 hb_t2_3 hc_0_3 hK_bound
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
  have hScbg_le1 : S_cbg.card ≤ 1 := ce.card_Cbg_trans_le_one
  have hScsm_le1 : S_csm.card ≤ 1 :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1,
        (Finset.mem_filter.mp hj).2.2.1, (Finset.mem_filter.mp hj).2.2.2.1⟩).trans
      ce.card_Csm_trans_le_one
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hw_ge42 : ∀ u, (42 : ℝ) ≤ w_ffd u := ce.wFfd_B4b1_ge42 b_t2 c_0
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b1_ge45 b_t2 c_0 h
  have hw_ge52 : ∀ u, (1 / 4 : ℝ) < ce.v u → 52 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b1_ge52 b_t2 c_0 h
  have hw_ge60 : ∀ u, (1 - x) / 3 < ce.v u → 60 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b1_ge60 b_t2 c_0 h
  have hw_ge90 : ∀ u, (1 - x) / 2 < ce.v u → 90 ≤ w_ffd u :=
    fun _ h ↦ ce.wFfd_B4b1_ge90 b_t2 c_0 h
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j = j_t2 then (7 : ℝ) else 0) + (if j ∈ S_cbg then 23 else 0) +
    (if j ∈ S_csm then (if S_d.Nonempty then 0 else 2) else 0) + (if j ∈ S_d then 9 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j = j_t2 then (7 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_cbg then (23 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_csm then (if S_d.Nonempty then (0 : ℝ) else 2) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (9 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j, hd4 j]
    by_cases hjt : j = j_t2
    · subst j
      have hw173 : 173 ≤ ∑ u ∈ ce.B j_t2, w_ffd u := by
        rw [hBj_t2, Finset.sum_pair hbt2_ne]
        have h1 : w_ffd b_t2 = 108 := by
          dsimp only [w_ffd, wFfd_B4b1, wBase_B4b1]; simp only [hbt2_ne, ↓reduceIte]
          split_ifs <;> linarith
        have h2 : w_ffd c_0 = 65 := by
          dsimp only [w_ffd, wFfd_B4b1, wBase_B4b1]; simp only [hbt2_ne.symm, ↓reduceIte]
          split_ifs <;> linarith
        linarith
      have hdb : 7 ≤ d_bin j_t2 := by
        dsimp only [d_bin]; simp only [↓reduceIte]; linarith [hd2 j_t2, hd3 j_t2, hd4 j_t2]
      linarith
    · have h2 := ce.two_le_card_B j
      by_cases h5 : 5 ≤ (ce.B j).card
      · have hw210 : 210 ≤ ∑ u ∈ ce.B j, w_ffd u := by
          calc (210 : ℝ) ≤ ((ce.B j).card : ℝ) * 42 := by
                have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
                linarith
            _ = ∑ _u ∈ ce.B j, (42 : ℝ) := by simp
            _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u _ ↦ hw_ge42 u
        linarith
      · by_cases h4 : (ce.B j).card = 4
        · by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
          · obtain ⟨u, huB, hu3⟩ := hB
            have hcer : ((ce.B j).erase u).card = 3 := by
              have := Finset.card_erase_add_one huB; omega
            have hw216 : 216 ≤ ∑ c ∈ ce.B j, w_ffd c := by
              rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hrest : 126 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
                calc (126 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (42 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge42 c
              linarith [hw_ge90 u (hallB j hj u huB hu3)]
            linarith
          · push Not at hB
            by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
            · by_cases h3c : 3 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
              · have hstep : ∀ u : Fin ce.m, 42 + (if (1 / 4 : ℝ) < ce.v u then (10 : ℝ) else 0) ≤
                    w_ffd u := fun u ↦ by
                  split_ifs with hu1
                  · linarith [hw_ge52 u hu1]
                  · linarith [hw_ge42 u]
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
                  have hstep : ∀ u : Fin ce.m, 42 +
                      (if (1 - x) / 4 < ce.v u then (3 : ℝ) else 0) +
                      (if (1 / 4 : ℝ) < ce.v u then (7 : ℝ) else 0) ≤ w_ffd u := fun u ↦ by
                    split_ifs with hu1 hu2 hu3
                    · linarith [hw_ge52 u hu2]
                    · linarith [hw_ge45 u hu1]
                    · linarith [hw_ge52 u hu3]
                    · linarith [hw_ge42 u]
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
                  have hw178 : 178 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                    rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                    have hrest : 126 ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := by
                      calc (126 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (42 : ℝ) := by simp [hcer]; ring
                        _ ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u :=
                          Finset.sum_le_sum fun u _ ↦ hw_ge42 u
                    linarith [hw_ge52 c₁ hc₁_gt]
                  have hdb : 2 ≤ d_bin j := by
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
                have hw171 : 171 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                  rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hrest : 126 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
                    calc (126 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (42 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge42 c
                  linarith [hw_ge45 d₁ hd₁_gt]
                have hdb : 9 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]; linarith [hd1 j, hd2 j, hd3 j]
                linarith
              · push Not at hexE
                have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                    _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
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
              have hw222 : 222 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                  ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
                  hc_eq, Finset.sum_singleton]
                linarith [hw_ge90 b₁ (hallB j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2),
                  hw_ge90 b₂ (hallB j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2), hw_ge42 c]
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
                have hw157 : 157 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    hEreq, Finset.sum_pair hu12]
                  by_cases h2c : (1 - x) / 3 < ce.v u₁ ∨ (1 - x) / 3 < ce.v u₂
                  · rcases h2c with h1 | h2
                    · linarith [hw_ge60 c₁ hc₁_gt, hw_ge60 u₁ h1, hw_ge42 u₂]
                    · linarith [hw_ge60 c₁ hc₁_gt, hw_ge60 u₂ h2, hw_ge42 u₁]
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
                    · linarith [hw_ge60 c₁ hc₁_gt, hw_ge52 u₁ h1, hw_ge45 u₂ hD2]
                    · linarith [hw_ge60 c₁ hc₁_gt, hw_ge52 u₂ h2, hw_ge45 u₁ hD1]
                have hdb : 23 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_Sc, ↓reduceIte]; linarith [hd1 j, hd3 j, hd4 j]
                linarith
              · push Not at hex_le
                have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  calc (180 : ℝ) = ∑ _u ∈ ce.B j, (60 : ℝ) := by simp [h3]; ring
                    _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
                      Finset.sum_le_sum fun u hu ↦ hw_ge60 u (hex_le u hu)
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
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 39 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        7 + 23 * (S_cbg.card : ℝ) +
        (if S_d.Nonempty then (0 : ℝ) else 2) * (S_csm.card : ℝ) + 9 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, Finset.sum_ite_eq', hj_t2, ↓reduceIte,
        sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_cbg (Finset.filter_subset _ _), hf S_csm (Finset.filter_subset _ _),
        hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h2 : (S_cbg.card : ℝ) ≤ 1 := by exact_mod_cast hScbg_le1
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
  have hwx : w_ffd ce.x = 42 := ce.wFfd_B4b1_x hx5 hb_t2_3 hc0_gt
  exact ce.master_contradiction (R := 180) (M := 220) (D := 39) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

/-! ### Subcase `B4b_T1_noBt2`: with a `T1` bin `{c_a, d₁, d₂}`, no `bt2` bin -/

private noncomputable def wBase_B4b2 (ce : MinBinPackingCE) (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if 2 * x < ce.v u then 83
  else if (1 / 3 : ℝ) < ce.v u then 70
  else if 1 / 2 - x < ce.v u then 60
  else if (1 - x) / 3 < ce.v u then 55
  else if (1 / 4 : ℝ) < ce.v u then 50
  else if (1 - x) / 4 < ce.v u then 45
  else 41

private noncomputable def wFfd_B4b2 (ce : MinBinPackingCE) (c_a u : Fin ce.m) : ℝ :=
  wBase_B4b2 ce u + if u = c_a then 9 else 0

private theorem caseB4b_T1_noBt2_opt_A (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    {j_T1 : Fin ce.n} (hj_T1 : j_T1 ∈ ce.nonAFfdIdx) {c_a : Fin ce.m}
    (hcaB : c_a ∈ ce.B j_T1) (hca_gt : 1 / 2 - ce.v ce.x < ce.v c_a) (hca_3 : ce.v c_a ≤ 1 / 3)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) :
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_opt : Fin ce.m → ℝ := fun u ↦ wFfd_B4b2 ce c_a u + if inBand u then 5 else 0
    (∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ 220) ∧
    ((∑ z ∈ ce.Zset, wFfd_B4b2 ce c_a z) - (∑ y ∈ ce.Yset, wFfd_B4b2 ce c_a y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4b2 ce c_a u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ)) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro inBand w_opt
  constructor
  · intro k _
    let tag : Fin ce.m → Fin 9 := fun u ↦
      if (1 - x) / 2 < ce.v u then 0
      else if 2 * x < ce.v u then 1
      else if (1 / 3 : ℝ) < ce.v u then 2
      else if u = c_a then 3
      else if 1 / 2 - x < ce.v u then 4
      else if (1 - x) / 3 < ce.v u then 5
      else if (1 / 4 : ℝ) < ce.v u then 6
      else if (1 - x) / 4 < ce.v u then 7
      else 8
    let wN : Fin 9 → ℕ := ![90, 83, 70, 74, 65, 55, 50, 45, 41]
    have htag_cases : ∀ u,
        (tag u = 0 ∧ (1 - x) / 2 < ce.v u) ∨ (tag u = 1 ∧ 2 * x < ce.v u) ∨
        (tag u = 2 ∧ (1 / 3 : ℝ) < ce.v u) ∨ (tag u = 3 ∧ u = c_a) ∨
        (tag u = 4 ∧ 1 / 2 - x < ce.v u) ∨ (tag u = 5 ∧ (1 - x) / 3 < ce.v u) ∨
        (tag u = 6 ∧ (1 / 4 : ℝ) < ce.v u) ∨ (tag u = 7 ∧ (1 - x) / 4 < ce.v u) ∨
        (tag u = 8 ∧ x ≤ ce.v u) := by
      intro u; dsimp only [tag]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · exact Or.inl ⟨by simp only [h0, ↓reduceIte], h0⟩
      · right; by_cases h1 : 2 * x < ce.v u
        · exact Or.inl ⟨by simp only [h0, h1, ↓reduceIte], h1⟩
        · right; by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte], h2⟩
          · right; by_cases h3 : u = c_a
            · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte], h3⟩
            · right; by_cases h4 : 1 / 2 - x < ce.v u
              · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, ↓reduceIte], h4⟩
              · right; by_cases h5 : (1 - x) / 3 < ce.v u
                · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte], h5⟩
                · right; by_cases h6 : (1 / 4 : ℝ) < ce.v u
                  · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte], h6⟩
                  · right; by_cases h7 : (1 - x) / 4 < ce.v u
                    · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte], h7⟩
                    · exact Or.inr ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte],
                        ce.hx_min u⟩
    have htag3 : ∀ u, tag u = 3 → u = c_a := fun u hu ↦ by
      rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | exact h | exact absurd (h.symm.trans hu) (by decide)
    have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
      refine optCheckAll_sound opt_B4b_T1_noBt2_ok (by omega) (ce.card_nonAOpt_le_five k)
        (by simpa only [bundleCost_eq_sum] using ce.hO_cost k)
        (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
        (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
      · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
          ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, _⟩
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht, hv]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht]; norm_num; linarith
        · rw [ht] at hs; simp at hs
      · fin_cases i <;> simp at hi
        exact (Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr
          (htag3 u (Finset.mem_filter.mp hu).2)).trans (by simp)
    calc ∑ u ∈ ce.O.bundle k, w_opt u
        ≤ ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_le_sum fun u _ ↦ ?_
          dsimp only [w_opt, wFfd_B4b2, wBase_B4b2, tag, wN, inBand]
          have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
          by_cases h0 : (1 - x) / 2 < ce.v u
          · have hne : u ≠ c_a := fun h ↦ by subst u; linarith
            have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
            simp only [h0, hne, hn, ↓reduceIte]; norm_num
          · by_cases h1 : 2 * x < ce.v u
            · have hne : u ≠ c_a := fun h ↦ by subst u; linarith
              have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
              simp only [h0, h1, hne, hn, ↓reduceIte]; norm_num
            · by_cases h2 : (1 / 3 : ℝ) < ce.v u
              · have hne : u ≠ c_a := fun h ↦ by subst u; linarith
                have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.2]
                simp only [h0, h1, h2, hne, hn, ↓reduceIte]; norm_num
              · by_cases h3 : u = c_a
                · subst u
                  have h4 : 1 / 2 - x < ce.v c_a := hca_gt
                  by_cases hb : ce.v ystar ≤ ce.v c_a ∧ ce.v c_a ≤ 1 / 3 <;>
                    simp only [h0, h1, h2, h4, hb, ↓reduceIte] <;> norm_num
                · by_cases h4 : 1 / 2 - x < ce.v u
                  · by_cases hb : ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3 <;>
                      simp only [h0, h1, h2, h3, h4, hb, ↓reduceIte] <;> norm_num
                  · have hn : ¬ (ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3) := fun h ↦ by linarith [h.1]
                    by_cases h5 : (1 - x) / 3 < ce.v u
                    · simp only [h0, h1, h2, h3, h4, h5, hn, ↓reduceIte]; norm_num
                    · by_cases h6 : (1 / 4 : ℝ) < ce.v u
                      · simp only [h0, h1, h2, h3, h4, h5, h6, hn, ↓reduceIte]; norm_num
                      · by_cases h7 : (1 - x) / 4 < ce.v u <;>
                          simp only [h0, h1, h2, h3, h4, h5, h6, h7, hn, ↓reduceIte] <;> norm_num
      _ ≤ 220 := by exact_mod_cast hbound
  · have hw_step : ∀ u : Fin ce.m, wBase_B4b2 ce u = 41 +
        (if (1 - x) / 4 < ce.v u then (4 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < ce.v u then (5 : ℝ) else 0) +
        (if (1 - x) / 3 < ce.v u then (5 : ℝ) else 0) +
        (if 1 / 2 - x < ce.v u then (5 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if 2 * x < ce.v u then (13 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (7 : ℝ) else 0) := by
      intro u; dsimp only [wBase_B4b2]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : 2 * x < ce.v u := by linarith
        have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h3 : 1 / 2 - x < ce.v u := by linarith
        have h4 : (1 - x) / 3 < ce.v u := by linarith
        have h5 : (1 / 4 : ℝ) < ce.v u := by linarith
        have h6 : (1 - x) / 4 < ce.v u := by linarith
        simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
      · by_cases h1 : 2 * x < ce.v u
        · have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
          have h3 : 1 / 2 - x < ce.v u := by linarith
          have h4 : (1 - x) / 3 < ce.v u := by linarith
          have h5 : (1 / 4 : ℝ) < ce.v u := by linarith
          have h6 : (1 - x) / 4 < ce.v u := by linarith
          simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
        · by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · have h3 : 1 / 2 - x < ce.v u := by linarith
            have h4 : (1 - x) / 3 < ce.v u := by linarith
            have h5 : (1 / 4 : ℝ) < ce.v u := by linarith
            have h6 : (1 - x) / 4 < ce.v u := by linarith
            simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
          · by_cases h3 : 1 / 2 - x < ce.v u
            · have h4 : (1 - x) / 3 < ce.v u := by linarith
              have h5 : (1 / 4 : ℝ) < ce.v u := by linarith
              have h6 : (1 - x) / 4 < ce.v u := by linarith
              simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
            · by_cases h4 : (1 - x) / 3 < ce.v u
              · have h5 : (1 / 4 : ℝ) < ce.v u := by linarith
                have h6 : (1 - x) / 4 < ce.v u := by linarith
                simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
              · by_cases h5 : (1 / 4 : ℝ) < ce.v u
                · have h6 : (1 - x) / 4 < ce.v u := by linarith
                  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
                · by_cases h6 : (1 - x) / 4 < ce.v u <;>
                    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte] <;> norm_num
    have hsum_base : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wBase_B4b2 ce u =
        41 * (S.card : ℝ) +
        4 * ((S.filter fun u ↦ (1 - x) / 4 < ce.v u).card : ℝ) +
        5 * ((S.filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) +
        5 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        5 * ((S.filter fun u ↦ 1 / 2 - x < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        13 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        7 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    have hsum_ffd : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, wFfd_B4b2 ce c_a u =
        (∑ u ∈ S, wBase_B4b2 ce u) + (if c_a ∈ S then (9 : ℝ) else 0) := by
      intro S; simp only [wFfd_B4b2, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hca_notY : c_a ∉ ce.Yset := by
      intro hmem; obtain ⟨i, hiY⟩ := ce.mem_Yset.mp hmem
      have hne : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) ≠ j_T1 :=
        Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj_T1)))
      exact Finset.disjoint_left.mp (ce.B_disjoint hne) (ce.mem_Yi.mp hiY).2 hcaB
    let S_avoid : Finset (Fin ce.kA) := Finset.univ.filter fun i ↦ c_a ∈ ce.Zi i
    have hS_sub : S_avoid ⊆ ce.N1set := fun i hi ↦
      (ce.mem_Zi_le_third_avoiding hca_3 (by linarith) (Finset.mem_filter.mp hi).2).1
    have hS_avoid : ∀ i ∈ S_avoid,
        ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
        ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := fun i hi ↦
      (ce.mem_Zi_le_third_avoiding hca_3 (by linarith) (Finset.mem_filter.mp hi).2).2
    have hbonus_le : (if c_a ∈ ce.Zset then (9 : ℝ) else 0) ≤ 9 * (S_avoid.card : ℝ) := by
      by_cases hcZ : c_a ∈ ce.Zset
      · obtain ⟨ic, hic⟩ := ce.mem_Zset.mp hcZ
        have h1 : 1 ≤ S_avoid.card :=
          Finset.card_pos.mpr ⟨ic, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩⟩
        have h1r : (1 : ℝ) ≤ (S_avoid.card : ℝ) := by exact_mod_cast h1
        simp only [hcZ, ↓reduceIte]; linarith
      · have h0 : (0 : ℝ) ≤ (S_avoid.card : ℝ) := Nat.cast_nonneg _
        simp only [hcZ, ↓reduceIte]; linarith
    have hY13 : (ce.KbigSet.card : ℝ) + (S_avoid.card : ℝ) - (ce.N1set.card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℝ) -
        ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℝ) := by
      exact_mod_cast ce.card_Y_gt_third_sub_Z_ge_avoiding S_avoid hS_sub hS_avoid
    have hS_nn : (0 : ℝ) ≤ (S_avoid.card : ℝ) := Nat.cast_nonneg _
    have hD_step := ce.aBin_gt_step_bound (t := (1 - x) / 4) (by linarith)
    have hdom14 : ((ce.Zset.filter fun z ↦ (1 / 4 : ℝ) < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 / 4 : ℝ) < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl
    have hdom_cbg : ((ce.Zset.filter fun z ↦ (1 - x) / 3 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 3 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 3) (by linarith)
    have hdom_half : ((ce.Zset.filter fun z ↦ 1 / 2 - x < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ 1 / 2 - x < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := 1 / 2 - x) (by linarith)
    have hdom2x : ((ce.Zset.filter fun z ↦ 2 * x < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ 2 * x < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := 2 * x) (by linarith)
    have hdomHi : ((ce.Zset.filter fun z ↦ (1 - x) / 2 < ce.v z).card : ℝ) ≤
        ((ce.Yset.filter fun y ↦ (1 - x) / 2 < ce.v y).card : ℝ) := by
      exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - x) / 2) (by linarith)
    have hZY_r : (ce.Zset.card : ℝ) - (ce.Yset.card : ℝ) ≤
        (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) := by exact_mod_cast ce.card_Z_sub_Y_le
    have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (wFfd_B4b2 ce c_a u - w_opt u) =
        -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
      have hper_k : ∀ k ∈ ce.nonAOptIdx,
          ∑ u ∈ ce.O.bundle k, (wFfd_B4b2 ce c_a u - w_opt u) =
          -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
        have hrew : ∀ u, wFfd_B4b2 ce c_a u - w_opt u = if inBand u then (-5 : ℝ) else 0 :=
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
    simp only [hca_notY, ↓reduceIte, add_zero]
    linarith

private theorem wFfd_B4b2_ge_base (ce : MinBinPackingCE) (c_a u : Fin ce.m) :
    wBase_B4b2 ce u ≤ wFfd_B4b2 ce c_a u := by
  dsimp only [wFfd_B4b2]; split_ifs <;> linarith

private theorem wFfd_B4b2_ge41 (ce : MinBinPackingCE) (c_a u : Fin ce.m) :
    41 ≤ wFfd_B4b2 ce c_a u := by
  have : 41 ≤ wBase_B4b2 ce u := by dsimp only [wBase_B4b2]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b2_ge_base c_a u]

private theorem wFfd_B4b2_ge45 (ce : MinBinPackingCE) (c_a : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 4 < ce.v u) : 45 ≤ wFfd_B4b2 ce c_a u := by
  have : 45 ≤ wBase_B4b2 ce u := by dsimp only [wBase_B4b2]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b2_ge_base c_a u]

private theorem wFfd_B4b2_ge60 (ce : MinBinPackingCE) (c_a : Fin ce.m) {u : Fin ce.m}
    (hu : 1 / 2 - ce.v ce.x < ce.v u) : 60 ≤ wFfd_B4b2 ce c_a u := by
  have : 60 ≤ wBase_B4b2 ce u := by dsimp only [wBase_B4b2]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b2_ge_base c_a u]

private theorem wFfd_B4b2_ge83 (ce : MinBinPackingCE) (c_a : Fin ce.m) {u : Fin ce.m}
    (hu : 2 * ce.v ce.x < ce.v u) : 83 ≤ wFfd_B4b2 ce c_a u := by
  have : 83 ≤ wBase_B4b2 ce u := by dsimp only [wBase_B4b2]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b2_ge_base c_a u]

private theorem wFfd_B4b2_ge90 (ce : MinBinPackingCE) (c_a : Fin ce.m) {u : Fin ce.m}
    (hu : (1 - ce.v ce.x) / 2 < ce.v u) : 90 ≤ wFfd_B4b2 ce c_a u := by
  have : 90 ≤ wBase_B4b2 ce u := by dsimp only [wBase_B4b2]; split_ifs <;> norm_num
  linarith [ce.wFfd_B4b2_ge_base c_a u]

private theorem wFfd_B4b2_x (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {c_a : Fin ce.m} (hca_gt : 1 / 2 - ce.v ce.x < ce.v c_a) :
    wFfd_B4b2 ce c_a ce.x = 41 := by
  have hx11 : (2 / 11 : ℝ) < ce.v ce.x := ce.two_elevenths_lt_vx
  have hxc : ce.x ≠ c_a := fun h ↦ by rw [← h] at hca_gt; linarith
  dsimp only [wFfd_B4b2, wBase_B4b2]; simp only [hxc, ↓reduceIte]; split_ifs <;> linarith

theorem caseB4b_T1_noBt2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : 1 / 2 - ce.v ce.x < ce.v ystar)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    {j_T1 : Fin ce.n} (hj_T1 : j_T1 ∈ ce.nonAFfdIdx)
    {c_a d₁ d₂ : Fin ce.m} (hcd1 : c_a ≠ d₁) (hcd2 : c_a ≠ d₂) (hd12 : d₁ ≠ d₂)
    (hBj_T1 : ce.B j_T1 = {c_a, d₁, d₂})
    (hca3 : ce.v c_a ≤ 1 / 3) (hd1_4 : ce.v d₁ ≤ 1 / 4) (hd2_4 : ce.v d₂ ≤ 1 / 4)
    (hnoBt2 : ∀ j ∈ ce.nonAFfdIdx, (ce.B j).card = 2 → ∀ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  obtain ⟨hca_gt, hd1_gt, hd2_gt, hgt_T1, hlt_T1_C, hlt_T1_B⟩ :=
    ce.T1_structure hx5 hj_T1 hcd1 hcd2 hd12 hBj_T1 hca3 hd1_4 hd2_4
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let w_ffd := wFfd_B4b2 ce c_a
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  obtain ⟨hOPT, hA⟩ := ce.caseB4b_T1_noBt2_opt_A hx5 hy_lo hj_T1
    (hBj_T1 ▸ Finset.mem_insert_self c_a {d₁, d₂}) hca_gt hca3 hK_bound
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4)
  have hShi_le1 : S_hi.card ≤ 1 := ce.card_single_gt_le_one ((1 - x) / 2)
  have hSd_le1 : S_d.card ≤ 1 := ce.card_D_trans_le_one (t := (1 - x) / 4) le_rfl
  have hw_ge41 : ∀ u, (41 : ℝ) ≤ w_ffd u := ce.wFfd_B4b2_ge41 c_a
  have hw_ge45 : ∀ u, (1 - x) / 4 < ce.v u → 45 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4b2_ge45 c_a h
  have hw_ge60 : ∀ u, 1 / 2 - x < ce.v u → 60 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4b2_ge60 c_a h
  have hw_ge83 : ∀ u, 2 * x < ce.v u → 83 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4b2_ge83 c_a h
  have hw_ge90 : ∀ u, (1 - x) / 2 < ce.v u → 90 ≤ w_ffd u := fun _ h ↦ ce.wFfd_B4b2_ge90 c_a h
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi then (7 : ℝ) else 0) + (if j = j_T1 then 21 else 0) + (if j ∈ S_d then 12 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi then (7 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j = j_T1 then (21 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (12 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
      simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j]
    by_cases hjT : j = j_T1
    · subst j
      have hw159 : 159 ≤ ∑ u ∈ ce.B j_T1, w_ffd u := by
        rw [hBj_T1, Finset.sum_insert (by simp [hcd1, hcd2]), Finset.sum_pair hd12]
        have hca_w : w_ffd c_a = 69 := by
          dsimp only [w_ffd, wFfd_B4b2, wBase_B4b2]; simp only [↓reduceIte]; split_ifs <;> linarith
        linarith [hw_ge45 d₁ hd1_gt, hw_ge45 d₂ hd2_gt]
      have hdb : 21 ≤ d_bin j_T1 := by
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
            have hw206 : 206 ≤ ∑ c ∈ ce.B j, w_ffd c := by
              rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
              have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
                calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (41 : ℝ) := by simp [hcer]; ring
                  _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge41 c
              linarith [hw_ge83 u (hB_2x j hj u huB hu3)]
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
                  calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) := Finset.sum_le_sum hno
                    _ = 1 - x := by simp [h4]; ring
                linarith
              by_cases hexE : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 4
              · have hj_d : j ∈ S_d := Finset.mem_filter.mpr ⟨hj, hCsm, hexD, hexE⟩
                obtain ⟨d₁, hd₁B, hd₁_gt'⟩ := hexD
                have hcer : ((ce.B j).erase d₁).card = 3 := by
                  have := Finset.card_erase_add_one hd₁B; omega
                have hw168 : 168 ≤ ∑ c ∈ ce.B j, w_ffd c := by
                  rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
                  have hrest : 123 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
                    calc (123 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (41 : ℝ) := by simp [hcer]; ring
                      _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := Finset.sum_le_sum fun c _ ↦ hw_ge41 c
                  linarith [hw_ge45 d₁ hd₁_gt']
                have hdb : 12 ≤ d_bin j := by
                  dsimp only [d_bin]; simp only [hj_d, ↓reduceIte]; linarith [hd1 j, hd2 j]
                linarith
              · push Not at hexE
                have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
                    _ ≤ ∑ u ∈ ce.B j, w_ffd u := Finset.sum_le_sum fun u hu ↦ hw_ge45 u (hexE u hu)
                linarith
        · by_cases h3 : (ce.B j).card = 3
          · have hlt : j < j_T1 := by
              rcases lt_or_gt_of_ne hjT with h | hgt
              · exact h
              · exfalso
                have hle : ∑ u ∈ ce.B j, ce.v u ≤ 3 / 4 := by
                  calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, (1 / 4 : ℝ) :=
                        Finset.sum_le_sum fun u hu ↦ hgt_T1 j hj hgt u hu
                    _ = 3 / 4 := by simp [h3]; ring
                linarith
            by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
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
                obtain ⟨c₁, hc₁B, hc₁_ge, hc₁_le⟩ := hlt_T1_B j hj hlt hB1
                have hne_bc : b₁ ≠ c₁ := fun h ↦ by subst h; linarith
                have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hne_bc.symm, hc₁B⟩
                have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
                  have := Finset.card_erase_add_one hb₁B
                  have := Finset.card_erase_add_one hc₁_er; omega
                obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
                have hw184 : 184 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                  rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
                    ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _),
                    hc_eq, Finset.sum_singleton]
                  linarith [hw_ge83 b₁ (hB_2x j hj b₁ hb₁B hb₁3),
                    hw_ge60 c₁ (lt_of_lt_of_le hca_gt hc₁_ge), hw_ge41 c]
                linarith
            · push Not at hB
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
            have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := hnoBt2 j hj hc2 u₁ (hBeq ▸ by simp)
            have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := hnoBt2 j hj hc2 u₂ (hBeq ▸ by simp)
            by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
            · have hw180 : 180 ≤ ∑ u ∈ ce.B j, w_ffd u := by
                rw [hBeq, Finset.sum_pair hu12]
                linarith [hw_ge90 u₁ hboth.1, hw_ge90 u₂ hboth.2]
              linarith
            · have hShi1 : j ∈ S_hi := by
                refine Finset.mem_filter.mpr ⟨hj, ?_⟩; rw [hBeq]
                by_cases h1 : (1 - x) / 2 < ce.v u₁
                · have h2n : ¬ (1 - x) / 2 < ce.v u₂ := fun h2' ↦ hboth ⟨h1, h2'⟩
                  have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) =
                    {u₁} := by
                    ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hu⟩
                      · rfl
                      · exact (h2n hu).elim
                    · rintro rfl; exact ⟨Or.inl rfl, h1⟩
                  rw [hEq, Finset.card_singleton]
                · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                  have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) =
                    {u₂} := by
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
                · linarith [hw_ge90 u₁ h1, hw_ge83 u₂ (hB_2x j hj u₂ (hBeq ▸ by simp) h13_2)]
                · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
                  linarith [hw_ge90 u₂ h2', hw_ge83 u₁ (hB_2x j hj u₁ (hBeq ▸ by simp) h13_1)]
              have hdb : 7 ≤ d_bin j := by
                dsimp only [d_bin]; simp only [hShi1, ↓reduceIte]; linarith [hd2 j, hd3 j]
              linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 40 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        7 * (S_hi.card : ℝ) + 21 + 12 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, Finset.sum_ite_eq', hj_T1, ↓reduceIte,
        sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi (Finset.filter_subset _ _), hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast hShi_le1
    have h2 : (S_d.card : ℝ) ≤ 1 := by exact_mod_cast hSd_le1
    linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 40 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 41 := ce.wFfd_B4b2_x hx5 hca_gt
  exact ce.master_contradiction (R := 180) (M := 220) (D := 40) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

end MinBinPackingCE

end Papers.arxiv_2411_04391
