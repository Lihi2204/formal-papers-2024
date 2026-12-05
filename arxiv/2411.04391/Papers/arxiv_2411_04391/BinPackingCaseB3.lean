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

public import Papers.arxiv_2411_04391.BinPackingCaseB2

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Case B Subcase `B4a_lo` (`arXiv:2411.04391`, §3)

This module eliminates Case B (`2/11 < v x ≤ 1/5`, `Kset.Nonempty`) for
`(1 - v x) / 3 < v y* ≤ (5 - 8 * v x) / 12`, using dynamic thresholds `t_s2` and `d*`.

## Main results

* `Papers.arxiv_2411_04391.MinBinPackingCE.caseB4a_lo`: eliminates
  `(1 - v x) / 3 < v y* ≤ (5 - 8 * v x) / 12`.
-/

public section

namespace Papers.arxiv_2411_04391

namespace MinBinPackingCE

/-! ### Shared `List.Perm` count bridge and OPT-bin checkers -/

private theorem list_count_eq_filter_card {α : Type*} {k : ℕ}
    {S : Finset α} {tag : α → Fin k} {L : List (Fin k)}
    (hperm : L.Perm (S.toList.map tag)) (i : Fin k) :
    L.count i = (S.filter fun u ↦ tag u = i).card := by
  classical
  rw [hperm.count_eq, ← Finset.length_toList (S.filter fun u ↦ tag u = i)]
  have hp : (S.filter fun u ↦ tag u = i).toList.Perm
      (S.toList.filter fun u ↦ decide (tag u = i)) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList S).filter _)).mpr fun u ↦ by simp
  rw [hp.length_eq, List.count_eq_length_filter, List.filter_map, List.length_map]
  congr 1

private def excl_B4a_lo (L : List (Fin 9)) : Bool :=
  (4 ≤ L.length && 1 ≤ L.count 5 &&
    (2 ≤ L.count 3 || (1 ≤ L.count 3 && 2 ≤ L.count 3 + L.count 4 && L.count 8 == 0))) ||
  (1 ≤ L.count 7 && 1 ≤ L.count 6 && 3 ≤ L.count 3 + L.count 4 + L.count 6)

private theorem opt_B4a_lo_ok :
    optCheckAll 5 660 220 true
      ![270, 240, 220, 180, 180, 165, 165, 135, 120]
      ![264, 264, 220, 176, 176, 165, 165, 132, 132]
      ![90, 84, 70, 65, 60, 52, 50, 45, 40]
      ![true, true, true, true, true, true, true, true, false]
      ![false, false, false, false, false, false, false, false, false]
      excl_B4a_lo = true := by
  decide

/-! ### Subcase `B4a_lo`: `(1 - v x) / 3 < v y* ≤ (5 - 8 * v x) / 12` -/

private noncomputable def wFfd_B4a_lo (ce : MinBinPackingCE)
    (t_s2 : ℝ) (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    (u : Fin ce.m) : ℝ :=
  let x := ce.v ce.x
  if (1 - x) / 2 < ce.v u then 90
  else if 2 * x < ce.v u then 84
  else if (1 / 3 : ℝ) < ce.v u then 70
  else if (1 - x) / 3 < ce.v u then 60
  else if t_s2 < ce.v u then 52
  else if inChi u then 50
  else if inD u then 45
  else 40

private theorem caseB4a_lo_opt_bound (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 3 < ce.v ystar)
    (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (td : ℝ) (htd_lo : (1 - ce.v ce.x) / 4 < td) (htd_hi : td ≤ 1 / 4)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    (hChi_spec : ∀ u, inChi u → (1 - td) / 3 < ce.v u)
    (hD_spec : ∀ u, inD u → td ≤ ce.v u) :
    let t_s2 := 2 * (1 - ce.v ce.x) / 3 - ce.v ystar
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    ∀ k ∈ ce.nonAOptIdx,
      ∑ u ∈ ce.O.bundle k, (wFfd_B4a_lo ce t_s2 inChi inD u + if inBand u then 5 else 0) ≤ 220 := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro t_s2 inBand k _
  have hts2_def : t_s2 = 2 * (1 - x) / 3 - ce.v ystar := rfl
  have hts2_lo : (1 / 4 : ℝ) ≤ t_s2 := by linarith
  have hts2_hi : t_s2 < (1 - x) / 3 := by linarith
  have hchi_lo : (1 / 4 : ℝ) ≤ (1 - td) / 3 := by linarith
  have hchi_hi : (1 - td) / 3 < (1 - x) / 3 := by linarith
  let tag : Fin ce.m → Fin 9 := fun u ↦
    if (1 - x) / 2 < ce.v u then 0
    else if 2 * x < ce.v u then 1
    else if (1 / 3 : ℝ) < ce.v u then 2
    else if inBand u then 3
    else if (1 - x) / 3 < ce.v u then 4
    else if t_s2 < ce.v u then 5
    else if inChi u then 6
    else if inD u then 7
    else 8
  let wN : Fin 9 → ℕ := ![90, 84, 70, 65, 60, 52, 50, 45, 40]
  have hO_cost : ∑ u ∈ ce.O.bundle k, ce.v u ≤ 1 := by
    simpa only [bundleCost_eq_sum] using ce.hO_cost k
  have htag_cases : ∀ u,
      (tag u = 0 ∧ (1 - x) / 2 < ce.v u) ∨
      (tag u = 1 ∧ 2 * x < ce.v u) ∨
      (tag u = 2 ∧ (1 / 3 : ℝ) < ce.v u) ∨
      (tag u = 3 ∧ ce.v ystar ≤ ce.v u) ∨
      (tag u = 4 ∧ (1 - x) / 3 < ce.v u) ∨
      (tag u = 5 ∧ t_s2 < ce.v u) ∨
      (tag u = 6 ∧ (1 - td) / 3 < ce.v u) ∨
      (tag u = 7 ∧ td ≤ ce.v u) ∨
      (tag u = 8 ∧ x ≤ ce.v u) := by
    intro u; dsimp only [tag]
    by_cases h0 : (1 - x) / 2 < ce.v u
    · exact Or.inl ⟨by simp only [h0, ↓reduceIte], h0⟩
    · right; by_cases h1 : 2 * x < ce.v u
      · exact Or.inl ⟨by simp only [h0, h1, ↓reduceIte], h1⟩
      · right; by_cases h2 : (1 / 3 : ℝ) < ce.v u
        · exact Or.inl ⟨by simp only [h0, h1, h2, ↓reduceIte], h2⟩
        · right; by_cases h3 : inBand u
          · exact Or.inl ⟨by simp only [h0, h1, h2, h3, ↓reduceIte], h3.1⟩
          · right; by_cases h4 : (1 - x) / 3 < ce.v u
            · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, ↓reduceIte], h4⟩
            · right; by_cases h5 : t_s2 < ce.v u
              · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte], h5⟩
              · right; by_cases h6 : inChi u
                · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte],
                    hChi_spec u h6⟩
                · right; by_cases h7 : inD u
                  · exact Or.inl ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte],
                      hD_spec u h7⟩
                  · exact Or.inr ⟨by simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte],
                      ce.hx_min u⟩
  have htag_gt_d : ∀ u, tag u ≠ 8 → (1 - x) / 4 < ce.v u := by
    intro u hne
    rcases htag_cases u with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨h8, _⟩
    all_goals first | linarith | exact (hne h8).elim
  have hbound : ∑ u ∈ ce.O.bundle k, wN (tag u) ≤ 220 := by
    refine optCheckAll_sound opt_B4a_lo_ok (by omega) (ce.card_nonAOpt_le_five k) hO_cost
      (t := 55 * (x - 2 / 11)) (by linarith) (by linarith) (fun _ ↦ by linarith)
      (fun u _ ↦ ?_) (fun u _ hs ↦ ?_) (fun i hi ↦ by fin_cases i <;> simp at hi)
      (fun L hperm ↦ ?_)
    · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
        ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
      all_goals rw [ht]; norm_num; linarith
    · rcases htag_cases u with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ |
        ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, _⟩
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht]; norm_num; linarith
      · rw [ht] at hs; simp at hs
    · by_contra hne
      have htrue : excl_B4a_lo L = true := Bool.eq_true_of_not_eq_false hne
      have hlen : L.length = (ce.O.bundle k).card := by
        rw [hperm.length_eq, List.length_map, Finset.length_toList]
      have hcnt : ∀ i : Fin 9, L.count i = ((ce.O.bundle k).filter fun u ↦ tag u = i).card :=
        fun i ↦ list_count_eq_filter_card hperm i
      set S := ce.O.bundle k
      have hsum4 : ∀ a b c d : Fin ce.m, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          ce.v a + ce.v b + ce.v c + ce.v d ≤ 1 := by
        intro a b c d ha hb hc hd hab hac had hbc hbd hcd
        have hsub : ({a, b, c, d} : Finset (Fin ce.m)) ⊆ S := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ ce.hv.nonneg u
        rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd] at hle
        linarith
      have hval3 : ∀ u, tag u = 3 → ce.v ystar ≤ ce.v u := by
        intro u hu
        rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact hv | exact absurd (h.symm.trans hu) (by decide)
      have hval4 : ∀ u, tag u = 4 → (1 - x) / 3 < ce.v u := by
        intro u hu
        rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact hv | exact absurd (h.symm.trans hu) (by decide)
      have hval5 : ∀ u, tag u = 5 → t_s2 < ce.v u := by
        intro u hu
        rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact hv | exact absurd (h.symm.trans hu) (by decide)
      have hval6 : ∀ u, tag u = 6 → (1 - td) / 3 < ce.v u := by
        intro u hu
        rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact hv | exact absurd (h.symm.trans hu) (by decide)
      have hval7 : ∀ u, tag u = 7 → td ≤ ce.v u := by
        intro u hu
        rcases htag_cases u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, hv⟩ | ⟨h, _⟩
        all_goals first | exact hv | exact absurd (h.symm.trans hu) (by decide)
      simp only [excl_B4a_lo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, hlen, hcnt] at htrue
      rcases htrue with ⟨⟨hcard4, hc5⟩, h32 | ⟨⟨hc3, hc34⟩, hc8⟩⟩ | ⟨⟨hc7, hc6⟩, hc346⟩
      · obtain ⟨u₅, hu₅⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun u ↦ tag u = 5).card)
        obtain ⟨u₃a, hu₃a, u₃b, hu₃b, h3ab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (S.filter fun u ↦ tag u = 3).card)
        have h5S := (Finset.mem_filter.mp hu₅).1; have ht5 := (Finset.mem_filter.mp hu₅).2
        have h3aS := (Finset.mem_filter.mp hu₃a).1; have ht3a := (Finset.mem_filter.mp hu₃a).2
        have h3bS := (Finset.mem_filter.mp hu₃b).1; have ht3b := (Finset.mem_filter.mp hu₃b).2
        have h5a : u₅ ≠ u₃a :=
          fun h ↦ by rw [h] at ht5; rw [ht5] at ht3a; exact absurd ht3a (by decide)
        have h5b : u₅ ≠ u₃b :=
          fun h ↦ by rw [h] at ht5; rw [ht5] at ht3b; exact absurd ht3b (by decide)
        have hrem : 0 < (((S.erase u₅).erase u₃a).erase u₃b).card := by
          have h1 := Finset.card_erase_add_one h5S
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h5a.symm, h3aS⟩)
          have h3 := Finset.card_erase_add_one
            (Finset.mem_erase.mpr ⟨h3ab.symm, Finset.mem_erase.mpr ⟨h5b.symm, h3bS⟩⟩)
          omega
        obtain ⟨u₄, hu₄⟩ := Finset.card_pos.mp hrem
        have h4b : u₄ ≠ u₃b := (Finset.mem_erase.mp hu₄).1
        have h4a : u₄ ≠ u₃a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₄)).1
        have h45 : u₄ ≠ u₅ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))).1
        have h4S : u₄ ∈ S :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))
        have h4le := hsum4 u₅ u₃a u₃b u₄ h5S h3aS h3bS h4S h5a h5b h45.symm h3ab h4a.symm h4b.symm
        linarith [hval5 u₅ ht5, hval3 u₃a ht3a, hval3 u₃b ht3b, ce.hx_min u₄]
      · obtain ⟨u₅, hu₅⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun u ↦ tag u = 5).card)
        obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun u ↦ tag u = 3).card)
        have h5S := (Finset.mem_filter.mp hu₅).1; have ht5 := (Finset.mem_filter.mp hu₅).2
        have h3S := (Finset.mem_filter.mp hu₃).1; have ht3 := (Finset.mem_filter.mp hu₃).2
        have hdisj34 : Disjoint (S.filter fun u ↦ tag u = 3) (S.filter fun u ↦ tag u = 4) :=
          Finset.disjoint_left.mpr fun u h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
            exact absurd this (by decide)
        have hc_u : 2 ≤ ((S.filter fun u ↦ tag u = 3) ∪ (S.filter fun u ↦ tag u = 4)).card := by
          rw [Finset.card_union_of_disjoint hdisj34]; omega
        have hrem34 : 0 < (((S.filter fun u ↦ tag u = 3) ∪
            (S.filter fun u ↦ tag u = 4)).erase u₃).card := by
          have := Finset.card_erase_add_one
            (Finset.mem_union_left (S.filter fun u ↦ tag u = 4) hu₃)
          omega
        obtain ⟨u₃₄, hu₃₄⟩ := Finset.card_pos.mp hrem34
        have h34_ne : u₃₄ ≠ u₃ := (Finset.mem_erase.mp hu₃₄).1
        have h34_mem := Finset.mem_of_mem_erase hu₃₄
        have h34S : u₃₄ ∈ S := by
          rcases Finset.mem_union.mp h34_mem with h | h <;> exact (Finset.mem_filter.mp h).1
        have h34_gt : (1 - x) / 3 < ce.v u₃₄ := by
          rcases Finset.mem_union.mp h34_mem with h | h
          · linarith [hval3 u₃₄ (Finset.mem_filter.mp h).2]
          · exact hval4 u₃₄ (Finset.mem_filter.mp h).2
        have h53 : u₅ ≠ u₃ :=
          fun h ↦ by rw [h] at ht5; rw [ht5] at ht3; exact absurd ht3 (by decide)
        have h534 : u₅ ≠ u₃₄ := fun h ↦ by
          subst h; rcases Finset.mem_union.mp h34_mem with h' | h'
          · exact absurd (ht5.symm.trans (Finset.mem_filter.mp h').2) (by decide)
          · exact absurd (ht5.symm.trans (Finset.mem_filter.mp h').2) (by decide)
        have hrem4 : 0 < (((S.erase u₅).erase u₃).erase u₃₄).card := by
          have h1 := Finset.card_erase_add_one h5S
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h53.symm, h3S⟩)
          have h3 := Finset.card_erase_add_one
            (Finset.mem_erase.mpr ⟨h34_ne, Finset.mem_erase.mpr ⟨h534.symm, h34S⟩⟩)
          omega
        obtain ⟨u₄, hu₄⟩ := Finset.card_pos.mp hrem4
        have h434 : u₄ ≠ u₃₄ := (Finset.mem_erase.mp hu₄).1
        have h43 : u₄ ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₄)).1
        have h45 : u₄ ≠ u₅ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))).1
        have h4S : u₄ ∈ S :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))
        have h4_ne8 : tag u₄ ≠ 8 := fun h8 ↦ by
          have hpos : 0 < (S.filter fun u ↦ tag u = 8).card :=
            Finset.card_pos.mpr ⟨u₄, Finset.mem_filter.mpr ⟨h4S, h8⟩⟩
          omega
        have h4le := hsum4 u₅ u₃ u₃₄ u₄ h5S h3S h34S h4S h53 h534
          h45.symm h34_ne.symm h43.symm h434.symm
        linarith [hval5 u₅ ht5, hval3 u₃ ht3, h34_gt, htag_gt_d u₄ h4_ne8]
      · obtain ⟨u₇, hu₇⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun u ↦ tag u = 7).card)
        obtain ⟨u₆, hu₆⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun u ↦ tag u = 6).card)
        have h7S := (Finset.mem_filter.mp hu₇).1; have ht7 := (Finset.mem_filter.mp hu₇).2
        have h6S := (Finset.mem_filter.mp hu₆).1; have ht6 := (Finset.mem_filter.mp hu₆).2
        set U := (S.filter fun u ↦ tag u = 3) ∪ (S.filter fun u ↦ tag u = 4) ∪
            (S.filter fun u ↦ tag u = 6)
        have hU_card : 3 ≤ U.card := by
          have hd34 : Disjoint (S.filter fun u ↦ tag u = 3) (S.filter fun u ↦ tag u = 4) :=
            Finset.disjoint_left.mpr fun u h1 h2 ↦ absurd
              ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
          have hd34_6 : Disjoint ((S.filter fun u ↦ tag u = 3) ∪ (S.filter fun u ↦ tag u = 4))
              (S.filter fun u ↦ tag u = 6) :=
            Finset.disjoint_left.mpr fun u h1 h2 ↦ by
              rcases Finset.mem_union.mp h1 with h' | h'
              · exact absurd ((Finset.mem_filter.mp h').2.symm.trans (Finset.mem_filter.mp h2).2)
                  (by decide)
              · exact absurd ((Finset.mem_filter.mp h').2.symm.trans (Finset.mem_filter.mp h2).2)
                  (by decide)
          change 3 ≤ (((S.filter fun u ↦ tag u = 3) ∪ (S.filter fun u ↦ tag u = 4)) ∪
            (S.filter fun u ↦ tag u = 6)).card
          rw [Finset.card_union_of_disjoint hd34_6, Finset.card_union_of_disjoint hd34]; omega
        have h6U : u₆ ∈ U := Finset.mem_union_right _ hu₆
        have hU_er : 1 < (U.erase u₆).card := by
          have := Finset.card_erase_add_one h6U
          omega
        obtain ⟨ua, hua, ub, hub, hab⟩ := Finset.one_lt_card.mp hU_er
        have ha6 : ua ≠ u₆ := (Finset.mem_erase.mp hua).1
        have hb6 : ub ≠ u₆ := (Finset.mem_erase.mp hub).1
        have hU_prop : ∀ u ∈ U, u ∈ S ∧ (1 - td) / 3 < ce.v u ∧ u ≠ u₇ := by
          intro u hu
          rcases Finset.mem_union.mp hu with h34 | h6'
          · rcases Finset.mem_union.mp h34 with h3' | h4'
            · refine ⟨(Finset.mem_filter.mp h3').1,
                by linarith [hval3 u (Finset.mem_filter.mp h3').2], fun h ↦ by
                  subst h; exact absurd ((Finset.mem_filter.mp h3').2.symm.trans ht7) (by decide)⟩
            · refine ⟨(Finset.mem_filter.mp h4').1,
                by linarith [hval4 u (Finset.mem_filter.mp h4').2], fun h ↦ by
                  subst h; exact absurd ((Finset.mem_filter.mp h4').2.symm.trans ht7) (by decide)⟩
          · refine ⟨(Finset.mem_filter.mp h6').1, hval6 u (Finset.mem_filter.mp h6').2,
              fun h ↦ by
                subst h; exact absurd ((Finset.mem_filter.mp h6').2.symm.trans ht7) (by decide)⟩
        obtain ⟨haS, ha_gt, ha7⟩ := hU_prop ua (Finset.mem_of_mem_erase hua)
        obtain ⟨hbS, hb_gt, hb7⟩ := hU_prop ub (Finset.mem_of_mem_erase hub)
        have h67 : u₆ ≠ u₇ :=
          fun h ↦ by rw [h] at ht6; exact absurd (ht6.symm.trans ht7) (by decide)
        have h4le := hsum4 u₇ u₆ ua ub h7S h6S haS hbS h67.symm
          ha7.symm hb7.symm ha6.symm hb6.symm hab
        linarith [hval7 u₇ ht7, hval6 u₆ ht6, ha_gt, hb_gt]
  calc ∑ u ∈ ce.O.bundle k, (wFfd_B4a_lo ce t_s2 inChi inD u + if inBand u then 5 else 0)
      = ((∑ u ∈ ce.O.bundle k, wN (tag u) : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [wFfd_B4a_lo, tag, wN, inBand]
        have hx_eq : ce.v ce.x = x := rfl
        rw [hx_eq]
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
                · by_cases h5 : t_s2 < ce.v u
                  · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; norm_num
                  · by_cases h6 : inChi u
                    · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
                    · by_cases h7 : inD u <;>
                        simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] <;> norm_num
    _ ≤ 220 := by exact_mod_cast hbound

private theorem caseB4a_lo_A_bound (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 3 < ce.v ystar)
    (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    (hs2_imp_D : ∀ u, 2 * (1 - ce.v ce.x) / 3 - ce.v ystar < ce.v u → inD u)
    (hD_step_bound : ((ce.Zset.filter inD).card : ℝ) - ((ce.Yset.filter inD).card : ℝ) ≤
      (ce.Kset.card : ℝ) + (ce.KbigSet.card : ℝ) + 2 * (ce.K3set.card : ℝ) + (ce.N1set.card : ℝ))
    (hChi_dom : ((ce.Zset.filter inChi).card : ℝ) ≤ ((ce.Yset.filter inChi).card : ℝ))
    (hChi_cmp : (∀ u, 2 * (1 - ce.v ce.x) / 3 - ce.v ystar < ce.v u → inChi u) ∨
      (∀ u, inChi u → 2 * (1 - ce.v ce.x) / 3 - ce.v ystar < ce.v u))
    (hChi_imp_D : ∀ u, inChi u → inD u) :
    let t_s2 := 2 * (1 - ce.v ce.x) / 3 - ce.v ystar
    let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
    let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
    let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
    (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  intro t_s2 inBand w_ffd w_opt
  have hts2_lo : (1 / 4 : ℝ) ≤ t_s2 := by dsimp only [t_s2]; linarith
  have hts2_hi : t_s2 < (1 - x) / 3 := by dsimp only [t_s2]; linarith
  have hdom_s2 : ((ce.Zset.filter fun z ↦ t_s2 < ce.v z).card : ℝ) ≤
      ((ce.Yset.filter fun y ↦ t_s2 < ce.v y).card : ℝ) := by
    exact_mod_cast ce.aBin_card_gt_dominance (t := t_s2) hts2_lo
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
  have hopt_diff : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) =
      -5 * ∑ k ∈ ce.nonAOptIdx, (((ce.O.bundle k).filter inBand).card : ℝ) := by
    have hper_k : ∀ k ∈ ce.nonAOptIdx,
        ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) =
        -5 * (((ce.O.bundle k).filter inBand).card : ℝ) := fun k _ ↦ by
      have hrew : ∀ u, w_ffd u - w_opt u = if inBand u then (-5 : ℝ) else 0 := fun u ↦ by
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
  rcases hChi_cmp with hs2_imp_chi | hchi_imp_s2
  · have hw_step : ∀ u : Fin ce.m, w_ffd u = 40 +
        (if inD u then (5 : ℝ) else 0) +
        (if inChi u then (5 : ℝ) else 0) +
        (if t_s2 < ce.v u then (2 : ℝ) else 0) +
        (if (1 - x) / 3 < ce.v u then (8 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if 2 * x < ce.v u then (14 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (6 : ℝ) else 0) := by
      intro u; dsimp only [w_ffd, wFfd_B4a_lo]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : 2 * x < ce.v u := by linarith
        have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h3 : (1 - x) / 3 < ce.v u := by linarith
        have h4 : t_s2 < ce.v u := by linarith
        have h5 : inChi u := hs2_imp_chi u h4
        have h6 : inD u := hChi_imp_D u h5
        simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
      · by_cases h1 : 2 * x < ce.v u
        · have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
          have h3 : (1 - x) / 3 < ce.v u := by linarith
          have h4 : t_s2 < ce.v u := by linarith
          have h5 : inChi u := hs2_imp_chi u h4
          have h6 : inD u := hChi_imp_D u h5
          simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
        · by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · have h3 : (1 - x) / 3 < ce.v u := by linarith
            have h4 : t_s2 < ce.v u := by linarith
            have h5 : inChi u := hs2_imp_chi u h4
            have h6 : inD u := hChi_imp_D u h5
            simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
          · by_cases h3 : (1 - x) / 3 < ce.v u
            · have h4 : t_s2 < ce.v u := by linarith
              have h5 : inChi u := hs2_imp_chi u h4
              have h6 : inD u := hChi_imp_D u h5
              simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
            · by_cases h4 : t_s2 < ce.v u
              · have h5 : inChi u := hs2_imp_chi u h4
                have h6 : inD u := hChi_imp_D u h5
                simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
              · by_cases h5 : inChi u
                · have h6 : inD u := hChi_imp_D u h5
                  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; norm_num
                · by_cases h6 : inD u <;>
                    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte] <;> norm_num
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w_ffd u =
        40 * (S.card : ℝ) +
        5 * ((S.filter inD).card : ℝ) +
        5 * ((S.filter inChi).card : ℝ) +
        2 * ((S.filter fun u ↦ t_s2 < ce.v u).card : ℝ) +
        8 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        14 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        6 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    rw [hsum_w, hsum_w, hopt_diff]; linarith
  · have hw_step : ∀ u : Fin ce.m, w_ffd u = 40 +
        (if inD u then (5 : ℝ) else 0) +
        (if t_s2 < ce.v u then (7 : ℝ) else 0) +
        (if (1 - x) / 3 < ce.v u then (8 : ℝ) else 0) +
        (if (1 / 3 : ℝ) < ce.v u then (10 : ℝ) else 0) +
        (if 2 * x < ce.v u then (14 : ℝ) else 0) +
        (if (1 - x) / 2 < ce.v u then (6 : ℝ) else 0) := by
      intro u; dsimp only [w_ffd, wFfd_B4a_lo]
      have hx_eq : ce.v ce.x = x := rfl; rw [hx_eq]
      by_cases h0 : (1 - x) / 2 < ce.v u
      · have h1 : 2 * x < ce.v u := by linarith
        have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
        have h3 : (1 - x) / 3 < ce.v u := by linarith
        have h4 : t_s2 < ce.v u := by linarith
        have h6 : inD u := hs2_imp_D u h4
        simp only [h0, h1, h2, h3, h4, h6, ↓reduceIte]; norm_num
      · by_cases h1 : 2 * x < ce.v u
        · have h2 : (1 / 3 : ℝ) < ce.v u := by linarith
          have h3 : (1 - x) / 3 < ce.v u := by linarith
          have h4 : t_s2 < ce.v u := by linarith
          have h6 : inD u := hs2_imp_D u h4
          simp only [h0, h1, h2, h3, h4, h6, ↓reduceIte]; norm_num
        · by_cases h2 : (1 / 3 : ℝ) < ce.v u
          · have h3 : (1 - x) / 3 < ce.v u := by linarith
            have h4 : t_s2 < ce.v u := by linarith
            have h6 : inD u := hs2_imp_D u h4
            simp only [h0, h1, h2, h3, h4, h6, ↓reduceIte]; norm_num
          · by_cases h3 : (1 - x) / 3 < ce.v u
            · have h4 : t_s2 < ce.v u := by linarith
              have h6 : inD u := hs2_imp_D u h4
              simp only [h0, h1, h2, h3, h4, h6, ↓reduceIte]; norm_num
            · by_cases h4 : t_s2 < ce.v u
              · have h6 : inD u := hs2_imp_D u h4
                simp only [h0, h1, h2, h3, h4, h6, ↓reduceIte]; norm_num
              · have h5 : ¬ inChi u := fun hc ↦ h4 (hchi_imp_s2 u hc)
                by_cases h6 : inD u <;>
                  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte] <;> norm_num
    have hsum_w : ∀ S : Finset (Fin ce.m), ∑ u ∈ S, w_ffd u =
        40 * (S.card : ℝ) +
        5 * ((S.filter inD).card : ℝ) +
        7 * ((S.filter fun u ↦ t_s2 < ce.v u).card : ℝ) +
        8 * ((S.filter fun u ↦ (1 - x) / 3 < ce.v u).card : ℝ) +
        10 * ((S.filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card : ℝ) +
        14 * ((S.filter fun u ↦ 2 * x < ce.v u).card : ℝ) +
        6 * ((S.filter fun u ↦ (1 - x) / 2 < ce.v u).card : ℝ) := by
      intro S
      simp_rw [hw_step, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real]
      ring
    rw [hsum_w, hsum_w, hopt_diff]; linarith

private theorem wFfd_B4a_lo_ge40 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD] (u : Fin ce.m) :
    40 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_ge45 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : inD u) :
    45 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_ge50 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : inChi u) :
    50 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_ge52 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : t_s2 < ce.v u) :
    52 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_ge60 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : (1 - ce.v ce.x) / 3 < ce.v u) :
    60 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_ge84 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : 2 * ce.v ce.x < ce.v u) :
    84 ≤ wFfd_B4a_lo ce t_s2 inChi inD u := by
  dsimp only [wFfd_B4a_lo]; split_ifs <;> norm_num

private theorem wFfd_B4a_lo_eq90 (ce : MinBinPackingCE) (t_s2 : ℝ)
    (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {u : Fin ce.m} (hu : (1 - ce.v ce.x) / 2 < ce.v u) :
    wFfd_B4a_lo ce t_s2 inChi inD u = 90 := by
  dsimp only [wFfd_B4a_lo]; simp only [hu, ↓reduceIte]

private theorem sb3_has_Cbg (ce : MinBinPackingCE)
    {j j₂ : Fin ce.n} (hj_nA : j ∈ ce.nonAFfdIdx)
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

private theorem caseB4a_lo_card2 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (t_s2 : ℝ) (inChi inD : Fin ce.m → Prop) [DecidablePred inChi] [DecidablePred inD]
    {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx) (hc2 : (ce.B j).card = 2) :
    (180 ≤ ∑ u ∈ ce.B j, wFfd_B4a_lo ce t_s2 inChi inD u) ∨
    (((ce.B j).filter fun u ↦ (1 - ce.v ce.x) / 2 < ce.v u).card = 1 ∧
      174 ≤ ∑ u ∈ ce.B j, wFfd_B4a_lo ce t_s2 inChi inD u) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
    simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
  obtain ⟨u₁, u₂, hu12, hBeq⟩ := Finset.card_eq_two.mp hc2
  have hcost2 : 1 - x < ce.v u₁ + ce.v u₂ := by
    rw [hBeq, Finset.sum_pair hu12] at hcost_gt; exact hcost_gt
  have hle1 : ce.v u₁ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
  have hle2 : ce.v u₂ ≤ 1 / 2 := ce.mem_nonAFfd_le_half hj (hBeq ▸ by simp)
  have h13_1 : (1 / 3 : ℝ) < ce.v u₁ := by
    by_contra hle; linarith [hnonA_le j hj u₁ (hBeq ▸ by simp) (le_of_not_gt hle)]
  have h13_2 : (1 / 3 : ℝ) < ce.v u₂ := by
    by_contra hle; linarith [hnonA_le j hj u₂ (hBeq ▸ by simp) (le_of_not_gt hle)]
  by_cases hboth : (1 - x) / 2 < ce.v u₁ ∧ (1 - x) / 2 < ce.v u₂
  · left; rw [hBeq, Finset.sum_pair hu12]
    linarith [ce.wFfd_B4a_lo_eq90 t_s2 inChi inD hboth.1,
      ce.wFfd_B4a_lo_eq90 t_s2 inChi inD hboth.2]
  · right; refine ⟨?_, ?_⟩
    · rw [hBeq]
      by_cases h1 : (1 - x) / 2 < ce.v u₁
      · have h2n : ¬ (1 - x) / 2 < ce.v u₂ := fun h2' ↦ hboth ⟨h1, h2'⟩
        have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₁} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hu⟩ ↦ h.elim id fun hr ↦ (h2n (hr ▸ hu)).elim,
            fun h ↦ ⟨Or.inl h, h ▸ h1⟩⟩
        rw [hEq, Finset.card_singleton]
      · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
        have hEq : ({u₁, u₂} : Finset _).filter (fun u ↦ (1 - x) / 2 < ce.v u) = {u₂} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hu⟩ ↦ h.elim (fun hr ↦ (h1 (hr ▸ hu)).elim) id,
            fun h ↦ ⟨Or.inr h, h ▸ h2'⟩⟩
        rw [hEq, Finset.card_singleton]
    · rw [hBeq, Finset.sum_pair hu12]
      by_cases h1 : (1 - x) / 2 < ce.v u₁
      · linarith [ce.wFfd_B4a_lo_eq90 t_s2 inChi inD h1,
          ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj u₂ (hBeq ▸ by simp) h13_2)]
      · have h2' : (1 - x) / 2 < ce.v u₂ := by linarith
        linarith [ce.wFfd_B4a_lo_eq90 t_s2 inChi inD h2',
          ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj u₁ (hBeq ▸ by simp) h13_1)]

private theorem caseB4a_lo_D_nonempty_c4 (ce : MinBinPackingCE)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (t_s2 : ℝ) {j_d : Fin ce.n} (hall_jd : ∀ u ∈ ce.B j_d, ce.v u ≤ 1 / 4)
    {dstar : Fin ce.m} (hd_Bjd : dstar ∈ ce.B j_d)
    (hd_min : ∀ j ∈ ce.nonAFfdIdx, (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) →
      ∀ u ∈ ce.B j, (1 - ce.v ce.x) / 4 < ce.v u → ce.v dstar ≤ ce.v u)
    {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx) (h4 : (ce.B j).card = 4) :
    let inD : Fin ce.m → Prop := fun u ↦ ce.v dstar ≤ ce.v u
    let inChi : Fin ce.m → Prop := fun u ↦ (1 - ce.v dstar) / 3 < ce.v u
    let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
    (180 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    ((∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
      (∃ u ∈ ce.B j, ce.v dstar ≤ ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u < ce.v dstar) ∧
      165 ≤ ∑ u ∈ ce.B j, w_ffd u) := by
  classical
  set x := ce.v ce.x
  intro inD inChi w_ffd
  have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
    simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
  by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
  · left; obtain ⟨u, huB, hu3⟩ := hB
    have hcer : ((ce.B j).erase u).card = 3 := by have := Finset.card_erase_add_one huB; omega
    rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
      calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (40 : ℝ) := by simp [hcer]; ring
        _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c :=
          Finset.sum_le_sum fun c _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c
    linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj u huB hu3)]
  · push Not at hB
    by_cases hCbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u
    · left; obtain ⟨u, huB, hu_gt⟩ := hCbg
      have hcer : ((ce.B j).erase u).card = 3 := by have := Finset.card_erase_add_one huB; omega
      rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
        calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (40 : ℝ) := by simp [hcer]; ring
          _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c :=
            Finset.sum_le_sum fun c _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c
      linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hu_gt]
    · push Not at hCbg
      by_cases hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u
      · left; obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
        obtain ⟨hj_lt, h3ge⟩ := ce.csm_trans_has_three_ge_of_D hB hc₁B hc₁_gt hall_jd hd_Bjd
        by_cases h4ge : 4 ≤ ((ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u).card
        · have hall_d : ∀ u ∈ ce.B j, ce.v dstar ≤ ce.v u := by
            have hEq : (ce.B j).filter (fun u ↦ ce.v dstar ≤ ce.v u) = ce.B j :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            intro u hu; rw [← hEq] at hu; exact (Finset.mem_filter.mp hu).2
          calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
            _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
              Finset.sum_le_sum fun u hu ↦ ce.wFfd_B4a_lo_ge45 t_s2 inChi inD (hall_d u hu)
        · have hcard3 : ((ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u).card = 3 := by omega
          have hd_not : ∀ r : Fin ce.n, r ≤ j → dstar ∉ ce.B r := fun r hr hcr ↦
            Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hj_lt))) hcr hd_Bjd
          have hrej := ce.ffd_reject_of_later hd_not
          rw [bundleCost_eq_sum] at hrej
          have hex_chi : ∃ u ∈ (ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u,
              (1 - ce.v dstar) / 3 < ce.v u := by
            by_contra hno; push Not at hno
            have hle : ∑ u ∈ (ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u, ce.v u ≤
                1 - ce.v dstar := by
              calc ∑ u ∈ (ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u, ce.v u
                  ≤ ∑ _u ∈ (ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u,
                      ((1 - ce.v dstar) / 3) := Finset.sum_le_sum hno
                _ = 1 - ce.v dstar := by simp [hcard3]; ring
            linarith
          obtain ⟨u₀, hu₀_f, hu₀_chi⟩ := hex_chi
          have hstep : ∀ u : Fin ce.m, 40 + (if ce.v dstar ≤ ce.v u then (5 : ℝ) else 0) +
              (if (1 - ce.v dstar) / 3 < ce.v u then (5 : ℝ) else 0) ≤ w_ffd u := fun u ↦ by
            split_ifs with hu1 hu2 hu3
            · linarith [ce.wFfd_B4a_lo_ge50 t_s2 inChi inD hu2]
            · linarith [ce.wFfd_B4a_lo_ge45 t_s2 inChi inD hu1]
            · linarith [ce.wFfd_B4a_lo_ge50 t_s2 inChi inD hu3]
            · linarith [ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u]
          have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            sum_ite_const_real] at hsum
          have h1chi : (1 : ℝ) ≤
              (((ce.B j).filter fun u ↦ (1 - ce.v dstar) / 3 < ce.v u).card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr
              ⟨u₀, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₀_f).1, hu₀_chi⟩⟩)
          have h3r : (3 : ℝ) ≤ (((ce.B j).filter fun u ↦ ce.v dstar ≤ ce.v u).card : ℝ) := by
            exact_mod_cast h3ge
          rw [h4] at hsum; push_cast at hsum; linarith
      · push Not at hCsm
        have hexD : ∃ u ∈ ce.B j, ce.v dstar ≤ ce.v u := by
          have hex_gt : ∃ u ∈ ce.B j, (1 - x) / 4 < ce.v u := by
            by_contra hno; push Not at hno
            have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
              calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) := Finset.sum_le_sum hno
                _ = 1 - x := by simp [h4]; ring
            linarith
          obtain ⟨u, huB, hu_gt⟩ := hex_gt
          exact ⟨u, huB, hd_min j hj hCsm u huB hu_gt⟩
        by_cases hexE : ∃ u ∈ ce.B j, ce.v u < ce.v dstar
        · right; refine ⟨hCsm, hexD, hexE, ?_⟩
          obtain ⟨d₁, hd₁B, hd₁_ge⟩ := hexD
          have hcer : ((ce.B j).erase d₁).card = 3 := by
            have := Finset.card_erase_add_one hd₁B; omega
          rw [← Finset.insert_erase hd₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c := by
            calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase d₁, (40 : ℝ) := by simp [hcer]; ring
              _ ≤ ∑ c ∈ (ce.B j).erase d₁, w_ffd c :=
                Finset.sum_le_sum fun c _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c
          linarith [ce.wFfd_B4a_lo_ge45 t_s2 inChi inD hd₁_ge]
        · push Not at hexE; left
          calc (180 : ℝ) = ∑ _u ∈ ce.B j, (45 : ℝ) := by simp [h4]; ring
            _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
              Finset.sum_le_sum fun u hu ↦ ce.wFfd_B4a_lo_ge45 t_s2 inChi inD (hexE u hu)

private theorem caseB4a_lo_D_nonempty_c3 (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    {j_d : Fin ce.n} (hall_jd : ∀ u ∈ ce.B j_d, ce.v u ≤ 1 / 4)
    {dstar : Fin ce.m} (hd_Bjd : dstar ∈ ce.B j_d)
    {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx) (h3 : (ce.B j).card = 3) :
    let t_s2 := 2 * (1 - ce.v ce.x) / 3 - ce.v ystar
    let inD : Fin ce.m → Prop := fun u ↦ ce.v dstar ≤ ce.v u
    let inChi : Fin ce.m → Prop := fun u ↦ (1 - ce.v dstar) / 3 < ce.v u
    let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
    let S_cbg := ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - ce.v ce.x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 3)
    (180 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    (((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧
      ¬ S_cbg.Nonempty ∧ 169 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    (j ∈ S_cbg ∧ 164 ≤ ∑ u ∈ ce.B j, w_ffd u) := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  have hd_le4 : ce.v dstar ≤ 1 / 4 := hall_jd dstar hd_Bjd
  intro t_s2 inD inChi w_ffd S_cbg
  have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
    simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
  by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
  · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
    · left
      obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
      have hb₁B := (Finset.mem_filter.mp hb₁).1
      have hb₂B := (Finset.mem_filter.mp hb₂).1
      have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
      have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
        have := Finset.card_erase_add_one hb₁B
        have := Finset.card_erase_add_one hb₂_er; omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
      rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
        ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
        hc_eq, Finset.sum_singleton]
      have h1 := ce.wFfd_B4a_lo_ge84 t_s2 inChi inD
        (hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2)
      have h2 := ce.wFfd_B4a_lo_ge84 t_s2 inChi inD
        (hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2)
      linarith [h1, h2, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c]
    · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
      have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
        have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
          Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, hb₁3⟩⟩
        omega
      have hcer : ((ce.B j).erase b₁).card = 2 := by have := Finset.card_erase_add_one hb₁B; omega
      by_cases hSc_ne : S_cbg.Nonempty
      · left
        obtain ⟨j₂, hj₂⟩ := hSc_ne
        obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
        obtain ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩ := ce.sb3_has_Cbg hj hB1 hall₂ hc₂B hc₂_gt
        have hne_bc : b₁ ≠ c₁ := fun h ↦ by subst h; linarith
        have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hne_bc.symm, hc₁B⟩
        have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
          have := Finset.card_erase_add_one hc₁_er; omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
        rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
          ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _),
          hc_eq, Finset.sum_singleton]
        linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj b₁ hb₁B hb₁3),
          ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c]
      · right; left; refine ⟨hB1, hSc_ne, ?_⟩
        by_cases hb1_hi : (1 - x) / 2 < ce.v b₁
        · rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : 80 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
            calc (80 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (40 : ℝ) := by simp [hcer]; ring
              _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u :=
                Finset.sum_le_sum fun u _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u
          linarith [ce.wFfd_B4a_lo_eq90 t_s2 inChi inD hb1_hi]
        · have hex_d : ∃ u ∈ (ce.B j).erase b₁, ce.v dstar ≤ ce.v u := by
            by_contra hno; push Not at hno
            have hne_jd : j ≠ j_d := fun h ↦ by subst h; linarith [hall_jd b₁ hb₁B]
            have hlt_jd : j < j_d := by
              rcases lt_or_gt_of_ne hne_jd with h | hgt
              · exact h
              · exfalso
                have hb₁_not : ∀ r : Fin ce.n, r ≤ j_d → b₁ ∉ ce.B r := fun r hr hcr ↦
                  Finset.disjoint_left.mp
                    (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hgt))) hcr hb₁B
                have hrej := ce.ffd_reject_of_later hb₁_not
                have hemp : (ce.B j_d).filter (fun d ↦ ce.v b₁ ≤ ce.v d) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro d hd; push Not; linarith [hall_jd d hd]
                rw [hemp, bundleCost_empty] at hrej; linarith [ce.mem_nonAFfd_le_half hj hb₁B]
            have hd_not : ∀ r : Fin ce.n, r ≤ j → dstar ∉ ce.B r := fun r hr hcr ↦
              Finset.disjoint_left.mp
                (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt_jd))) hcr hd_Bjd
            have hrej := ce.ffd_reject_of_later hd_not
            have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v dstar ≤ ce.v d) ⊆ {b₁} := by
              intro d hd; obtain ⟨hdB, hdd⟩ := Finset.mem_filter.mp hd
              rw [Finset.mem_singleton]; by_contra hne
              linarith [hno d (Finset.mem_erase.mpr ⟨hne, hdB⟩)]
            have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
            rw [bundleCost_singleton] at hle; linarith
          obtain ⟨d₁, hd₁_er, hd₁_ge⟩ := hex_d
          rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
            ← Finset.insert_erase hd₁_er, Finset.sum_insert (Finset.notMem_erase _ _)]
          have hcer2 : (((ce.B j).erase b₁).erase d₁).card = 1 := by
            have := Finset.card_erase_add_one hd₁_er; omega
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
          rw [hc_eq, Finset.sum_singleton]
          linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj b₁ hb₁B hb₁3),
            ce.wFfd_B4a_lo_ge45 t_s2 inChi inD hd₁_ge, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c]
  · push Not at hB
    have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
      by_contra hall; push Not at hall
      have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
        calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
          _ = 1 - x := by simp [h3]; ring
      linarith
    by_cases hex_le : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
    · right; right; refine ⟨Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_le⟩, ?_⟩
      obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hex_Cbg
      have hcer : ((ce.B j).erase c₁).card = 2 := by have := Finset.card_erase_add_one hc₁B; omega
      obtain ⟨u₁, u₂, hu12, hEreq⟩ := Finset.card_eq_two.mp hcer
      have hu₁B : u₁ ∈ ce.B j :=
        Finset.mem_of_mem_erase (hEreq ▸ Finset.mem_insert_self u₁ {u₂})
      have hu₂B : u₂ ∈ ce.B j :=
        Finset.mem_of_mem_erase (hEreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
      have hsum3 : 1 - x < ce.v c₁ + ce.v u₁ + ce.v u₂ := by
        rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
          hEreq, Finset.sum_pair hu12] at hcost_gt; linarith
      rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
        hEreq, Finset.sum_pair hu12]
      by_cases h2c : (1 - x) / 3 < ce.v u₁ ∨ (1 - x) / 3 < ce.v u₂
      · have hlt_jd : j < j_d :=
          (ce.csm_trans_has_three_ge_of_D hB hc₁B (by linarith) hall_jd hd_Bjd).1
        have hd_not : ∀ r : Fin ce.n, r ≤ j → dstar ∉ ce.B r := fun r hr hcr ↦
          Finset.disjoint_left.mp
            (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt_jd))) hcr hd_Bjd
        have hrej := ce.ffd_reject_of_later hd_not
        rcases h2c with h1 | h2
        · have hu2_ge : ce.v dstar ≤ ce.v u₂ := by
            by_contra hlt
            have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v dstar ≤ ce.v d) ⊆ {c₁, u₁} := by
              intro d hd; obtain ⟨hdB, hdd⟩ := Finset.mem_filter.mp hd
              by_cases hdc : d = c₁
              · simp [hdc]
              · have hd_er : d ∈ (ce.B j).erase c₁ := Finset.mem_erase.mpr ⟨hdc, hdB⟩
                rw [hEreq] at hd_er
                rcases Finset.mem_insert.mp hd_er with rfl | hd_er
                · simp
                · rw [Finset.mem_singleton.mp hd_er] at hdd; linarith
            have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
            have hnc1 : c₁ ≠ u₁ := (Finset.mem_erase.mp
              (hEreq ▸ Finset.mem_insert_self u₁ {u₂})).1.symm
            rw [bundleCost_insert _ (by simp [hnc1]), bundleCost_singleton] at hle
            linarith [hnonA_le j hj c₁ hc₁B (hB c₁ hc₁B), hnonA_le j hj u₁ hu₁B (hB u₁ hu₁B)]
          linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
            ce.wFfd_B4a_lo_ge60 t_s2 inChi inD h1, ce.wFfd_B4a_lo_ge45 t_s2 inChi inD hu2_ge]
        · have hu1_ge : ce.v dstar ≤ ce.v u₁ := by
            by_contra hlt
            have hfilt_sub : (ce.B j).filter (fun d ↦ ce.v dstar ≤ ce.v d) ⊆ {c₁, u₂} := by
              intro d hd; obtain ⟨hdB, hdd⟩ := Finset.mem_filter.mp hd
              by_cases hdc : d = c₁
              · simp [hdc]
              · have hd_er : d ∈ (ce.B j).erase c₁ := Finset.mem_erase.mpr ⟨hdc, hdB⟩
                rw [hEreq] at hd_er
                rcases Finset.mem_insert.mp hd_er with rfl | hd_er
                · linarith
                · rw [Finset.mem_singleton.mp hd_er]; simp
            have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
            have hnc2 : c₁ ≠ u₂ := (Finset.mem_erase.mp
              (hEreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))).1.symm
            rw [bundleCost_insert _ (by simp [hnc2]), bundleCost_singleton] at hle
            linarith [hnonA_le j hj c₁ hc₁B (hB c₁ hc₁B), hnonA_le j hj u₂ hu₂B (hB u₂ hu₂B)]
          linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
            ce.wFfd_B4a_lo_ge60 t_s2 inChi inD h2, ce.wFfd_B4a_lo_ge45 t_s2 inChi inD hu1_ge]
      · push Not at h2c
        have hc1_le : ce.v c₁ ≤ ce.v ystar := hnonA_le j hj c₁ hc₁B (hB c₁ hc₁B)
        have hs1 : t_s2 < ce.v u₁ := by dsimp only [t_s2]; linarith [h2c.2]
        have hs2 : t_s2 < ce.v u₂ := by dsimp only [t_s2]; linarith [h2c.1]
        linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
          ce.wFfd_B4a_lo_ge52 t_s2 inChi inD hs1, ce.wFfd_B4a_lo_ge52 t_s2 inChi inD hs2]
    · push Not at hex_le; left
      calc (180 : ℝ) = ∑ _u ∈ ce.B j, (60 : ℝ) := by simp [h3]; ring
        _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
          Finset.sum_le_sum fun u hu ↦ ce.wFfd_B4a_lo_ge60 t_s2 inChi inD (hex_le u hu)

private theorem caseB4a_lo_D_nonempty (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 3 < ce.v ystar)
    (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card)
    {j_d : Fin ce.n} (hall_jd : ∀ u ∈ ce.B j_d, ce.v u ≤ 1 / 4)
    {dstar : Fin ce.m} (hd_Bjd : dstar ∈ ce.B j_d) (hd_gt : (1 - ce.v ce.x) / 4 < ce.v dstar)
    (hd_min : ∀ j ∈ ce.nonAFfdIdx, (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) →
      ∀ u ∈ ce.B j, (1 - ce.v ce.x) / 4 < ce.v u → ce.v dstar ≤ ce.v u) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  set t_s2 := 2 * (1 - x) / 3 - ce.v ystar
  have hts2_lo : (1 / 4 : ℝ) ≤ t_s2 := by dsimp only [t_s2]; linarith
  have hts2_hi : t_s2 < (1 - x) / 3 := by dsimp only [t_s2]; linarith
  have hd_le4 : ce.v dstar ≤ 1 / 4 := hall_jd dstar hd_Bjd
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let inD : Fin ce.m → Prop := fun u ↦ ce.v dstar ≤ ce.v u
  let inChi : Fin ce.m → Prop := fun u ↦ (1 - ce.v dstar) / 3 < ce.v u
  let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  have hOPT := ce.caseB4a_lo_opt_bound hx5 hy_lo hy_hi (ce.v dstar) hd_gt hd_le4 inChi inD
    (fun _ h ↦ h) (fun _ h ↦ h)
  have hA : (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ) := by
    refine ce.caseB4a_lo_A_bound hx5 hy_lo hy_hi hK_bound inChi inD
      (fun u hu ↦ by dsimp only [inD]; linarith)
      (ce.aBin_ge_step_bound (t := ce.v dstar) (by linarith))
      (by exact_mod_cast ce.aBin_card_gt_dominance (t := (1 - ce.v dstar) / 3) (by linarith))
      ?_ (fun u hu ↦ by dsimp only [inChi] at hu; dsimp only [inD]; linarith)
    by_cases hcmp : (1 - ce.v dstar) / 3 ≤ t_s2
    · exact Or.inl fun u hu ↦ by dsimp only [inChi]; dsimp only [t_s2] at hcmp; linarith
    · exact Or.inr fun u hu ↦ by dsimp only [inChi] at hu; dsimp only [t_s2] at hcmp; linarith
  let S_hi := ce.nonAFfdIdx.filter fun j ↦ ((ce.B j).filter fun u ↦ (1 - x) / 2 < ce.v u).card = 1
  let S_b3 := ce.nonAFfdIdx.filter fun j ↦
    ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧ (ce.B j).card = 3
  let S_cbg := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3)
  let S_d := ce.nonAFfdIdx.filter fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) ∧
    (∃ u ∈ ce.B j, ce.v dstar ≤ ce.v u) ∧ (∃ u ∈ ce.B j, ce.v u < ce.v dstar)
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi then (6 : ℝ) else 0) +
    (if j ∈ S_b3 then (if S_cbg.Nonempty then 0 else 11) else 0) +
    (if j ∈ S_cbg then 16 else 0) + (if j ∈ S_d then 15 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi then (6 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_b3 then (if S_cbg.Nonempty then (0 : ℝ) else 11) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_cbg then (16 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_d then (15 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j, hd4 j]
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hw200 : 200 ≤ ∑ u ∈ ce.B j, w_ffd u := by
        calc (200 : ℝ) ≤ ((ce.B j).card : ℝ) * 40 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (40 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
            Finset.sum_le_sum fun u _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · rcases ce.caseB4a_lo_D_nonempty_c4 hB_2x t_s2 hall_jd hd_Bjd hd_min hj h4 with
          hw | ⟨ha, hb, hc, hw⟩
        · linarith
        · have hj_d : j ∈ S_d := Finset.mem_filter.mpr ⟨hj, ha, hb, hc⟩
          have hv : (if j ∈ S_d then (15 : ℝ) else 0) = 15 :=
            ite_eq_left_of_eq_true _ _ (eq_true hj_d)
          have : 15 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j]
          linarith
      · by_cases h3 : (ce.B j).card = 3
        · rcases ce.caseB4a_lo_D_nonempty_c3 hx5 hy_hi hB_2x hnonA_le hall_jd hd_Bjd hj h3 with
            hw | ⟨hB1, hne, hw⟩ | ⟨hj_Sc, hw⟩
          · linarith
          · have hj_Sb3 : j ∈ S_b3 := Finset.mem_filter.mpr ⟨hj, hB1, h3⟩
            have hv : (if j ∈ S_b3 then (if S_cbg.Nonempty then (0 : ℝ) else 11) else 0) = 11 := by
              rw [ite_eq_left_of_eq_true _ _ (eq_true hj_Sb3),
                ite_eq_right_of_eq_false _ _ (eq_false hne)]
            have : 11 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd3 j, hd4 j]
            linarith
          · have hv : (if j ∈ S_cbg then (16 : ℝ) else 0) = 16 :=
              ite_eq_left_of_eq_true _ _ (eq_true hj_Sc)
            have : 16 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd4 j]
            linarith
        · rcases ce.caseB4a_lo_card2 hx5 hy_hi hB_2x hnonA_le t_s2 inChi inD hj (by omega) with
            hw | ⟨h1, hw⟩
          · linarith
          · have hShi1 : j ∈ S_hi := Finset.mem_filter.mpr ⟨hj, h1⟩
            have hv : (if j ∈ S_hi then (6 : ℝ) else 0) = 6 :=
              ite_eq_left_of_eq_true _ _ (eq_true hShi1)
            have : 6 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd2 j, hd3 j, hd4 j]
            linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 37 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        6 * (S_hi.card : ℝ) + (if S_cbg.Nonempty then (0 : ℝ) else 11) * (S_b3.card : ℝ) +
        16 * (S_cbg.card : ℝ) + 15 * (S_d.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi (Finset.filter_subset _ _), hf S_b3 (Finset.filter_subset _ _),
        hf S_cbg (Finset.filter_subset _ _), hf S_d (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast ce.card_single_gt_le_one ((1 - x) / 2)
    have h2_nat : S_b3.card ≤ 1 :=
      (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
        (ce.card_single_gt_le_one (1 / 3 : ℝ))
    have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast h2_nat
    have h4 : (S_d.card : ℝ) ≤ 1 := by
      exact_mod_cast ce.card_D_trans_ge_le_one (t := ce.v dstar) hd_gt
    by_cases hSc_ne : S_cbg.Nonempty
    · have h3 : (S_cbg.card : ℝ) ≤ 1 := by exact_mod_cast ce.card_Cbg_trans_le_one
      have hv : (if S_cbg.Nonempty then (0 : ℝ) else 11) = 0 :=
        ite_eq_left_of_eq_true _ _ (eq_true hSc_ne)
      rw [hv]; linarith
    · have hSc0 : S_cbg.card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
      have hv : (if S_cbg.Nonempty then (0 : ℝ) else 11) = 11 :=
        ite_eq_right_of_eq_false _ _ (eq_false hSc_ne)
      rw [hv, hSc0, Nat.cast_zero]; linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 37 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 40 := by
    dsimp only [w_ffd, wFfd_B4a_lo, inChi, inD]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 37) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

private theorem caseB4a_lo_D_empty_c4 (ce : MinBinPackingCE)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (t_s2 : ℝ)
    (hDp_empty : ∀ j ∈ ce.nonAFfdIdx, (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) →
      ∀ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 4)
    {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx) (h4 : (ce.B j).card = 4) :
    let inChi : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
    let inD : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
    let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
    (180 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    ((∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧ (∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u) ∧
      ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card ≤ 2 ∧
      170 ≤ ∑ u ∈ ce.B j, w_ffd u) := by
  classical
  set x := ce.v ce.x
  intro inChi inD w_ffd
  have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
    simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
  by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
  · left; obtain ⟨u, huB, hu3⟩ := hB
    have hcer : ((ce.B j).erase u).card = 3 := by have := Finset.card_erase_add_one huB; omega
    rw [← Finset.insert_erase huB, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : 120 ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c := by
      calc (120 : ℝ) = ∑ _c ∈ (ce.B j).erase u, (40 : ℝ) := by simp [hcer]; ring
        _ ≤ ∑ c ∈ (ce.B j).erase u, w_ffd c :=
          Finset.sum_le_sum fun c _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c
    linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj u huB hu3)]
  · push Not at hB
    have hCsm : ∃ u ∈ ce.B j, (1 / 4 : ℝ) < ce.v u := by
      by_contra hno; push Not at hno
      have hs : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
        calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 4) :=
              Finset.sum_le_sum fun u hu ↦ hDp_empty j hj hno u hu
          _ = 1 - x := by simp [h4]; ring
      linarith
    by_cases h3c : 3 ≤ ((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card
    · left
      have hstep : ∀ u : Fin ce.m, 40 + (if (1 / 4 : ℝ) < ce.v u then (10 : ℝ) else 0) ≤
          w_ffd u := fun u ↦ by
        split_ifs with hu1
        · linarith [ce.wFfd_B4a_lo_ge50 t_s2 inChi inD hu1]
        · linarith [ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u]
      have hsum := Finset.sum_le_sum fun u (_ : u ∈ ce.B j) ↦ hstep u
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_ite_const_real, h4] at hsum
      have h3r : (3 : ℝ) ≤ (((ce.B j).filter fun u ↦ (1 / 4 : ℝ) < ce.v u).card : ℝ) := by
        exact_mod_cast h3c
      push_cast at hsum; linarith
    · right; refine ⟨hB, hCsm, by omega, ?_⟩
      obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hCsm
      have hcer : ((ce.B j).erase c₁).card = 3 := by have := Finset.card_erase_add_one hc₁B; omega
      rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hrest : 120 ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u := by
        calc (120 : ℝ) = ∑ _u ∈ (ce.B j).erase c₁, (40 : ℝ) := by simp [hcer]; ring
          _ ≤ ∑ u ∈ (ce.B j).erase c₁, w_ffd u :=
            Finset.sum_le_sum fun u _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u
      linarith [ce.wFfd_B4a_lo_ge50 t_s2 inChi inD hc₁_gt]

private theorem caseB4a_lo_D_empty_c3 (ce : MinBinPackingCE)
    {ystar : Fin ce.m}
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx) (h3 : (ce.B j).card = 3) :
    let t_s2 := 2 * (1 - ce.v ce.x) / 3 - ce.v ystar
    let inChi : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
    let inD : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
    let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
    let S_cbg := ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - ce.v ce.x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 3)
    (180 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    (((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 ∧
      ¬ S_cbg.Nonempty ∧ 164 ≤ ∑ u ∈ ce.B j, w_ffd u) ∨
    (j ∈ S_cbg ∧ 160 ≤ ∑ u ∈ ce.B j, w_ffd u) := by
  classical
  set x := ce.v ce.x
  intro t_s2 inChi inD w_ffd S_cbg
  have hcost_gt : 1 - x < ∑ u ∈ ce.B j, ce.v u := by
    simpa only [bundleCost_eq_sum] using ce.B_cost_gt j
  by_cases hB : ∃ u ∈ ce.B j, (1 / 3 : ℝ) < ce.v u
  · by_cases hB2 : 2 ≤ ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card
    · left
      obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 <
        ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card)
      have hb₁B := (Finset.mem_filter.mp hb₁).1
      have hb₂B := (Finset.mem_filter.mp hb₂).1
      have hb₂_er : b₂ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hb12.symm, hb₂B⟩
      have hcer2 : (((ce.B j).erase b₁).erase b₂).card = 1 := by
        have := Finset.card_erase_add_one hb₁B
        have := Finset.card_erase_add_one hb₂_er; omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
      rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
        ← Finset.insert_erase hb₂_er, Finset.sum_insert (Finset.notMem_erase _ _),
        hc_eq, Finset.sum_singleton]
      have h1 := ce.wFfd_B4a_lo_ge84 t_s2 inChi inD
        (hB_2x j hj b₁ hb₁B (Finset.mem_filter.mp hb₁).2)
      have h2 := ce.wFfd_B4a_lo_ge84 t_s2 inChi inD
        (hB_2x j hj b₂ hb₂B (Finset.mem_filter.mp hb₂).2)
      linarith [h1, h2, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c]
    · obtain ⟨b₁, hb₁B, hb₁3⟩ := hB
      have hB1 : ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card = 1 := by
        have : 0 < ((ce.B j).filter fun u ↦ (1 / 3 : ℝ) < ce.v u).card :=
          Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁B, hb₁3⟩⟩
        omega
      have hcer : ((ce.B j).erase b₁).card = 2 := by have := Finset.card_erase_add_one hb₁B; omega
      by_cases hSc_ne : S_cbg.Nonempty
      · left
        obtain ⟨j₂, hj₂⟩ := hSc_ne
        obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
        obtain ⟨c₁, hc₁B, hc₁_gt, hc₁_le⟩ := ce.sb3_has_Cbg hj hB1 hall₂ hc₂B hc₂_gt
        have hne_bc : b₁ ≠ c₁ := fun h ↦ by subst h; linarith
        have hc₁_er : c₁ ∈ (ce.B j).erase b₁ := Finset.mem_erase.mpr ⟨hne_bc.symm, hc₁B⟩
        have hcer2 : (((ce.B j).erase b₁).erase c₁).card = 1 := by
          have := Finset.card_erase_add_one hc₁_er; omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcer2
        rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _),
          ← Finset.insert_erase hc₁_er, Finset.sum_insert (Finset.notMem_erase _ _),
          hc_eq, Finset.sum_singleton]
        linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj b₁ hb₁B hb₁3),
          ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD c]
      · right; left; refine ⟨hB1, hSc_ne, ?_⟩
        rw [← Finset.insert_erase hb₁B, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hrest : 80 ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u := by
          calc (80 : ℝ) = ∑ _u ∈ (ce.B j).erase b₁, (40 : ℝ) := by simp [hcer]; ring
            _ ≤ ∑ u ∈ (ce.B j).erase b₁, w_ffd u :=
              Finset.sum_le_sum fun u _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u
        linarith [ce.wFfd_B4a_lo_ge84 t_s2 inChi inD (hB_2x j hj b₁ hb₁B hb₁3)]
  · push Not at hB
    have hex_Cbg : ∃ u ∈ ce.B j, (1 - x) / 3 < ce.v u := by
      by_contra hall; push Not at hall
      have hle : ∑ u ∈ ce.B j, ce.v u ≤ 1 - x := by
        calc ∑ u ∈ ce.B j, ce.v u ≤ ∑ _u ∈ ce.B j, ((1 - x) / 3) := Finset.sum_le_sum hall
          _ = 1 - x := by simp [h3]; ring
      linarith
    by_cases hex_le : ∃ u ∈ ce.B j, ce.v u ≤ (1 - x) / 3
    · right; right; refine ⟨Finset.mem_filter.mpr ⟨hj, hB, hex_Cbg, hex_le⟩, ?_⟩
      obtain ⟨c₁, hc₁B, hc₁_gt⟩ := hex_Cbg
      have hcer : ((ce.B j).erase c₁).card = 2 := by have := Finset.card_erase_add_one hc₁B; omega
      obtain ⟨u₁, u₂, hu12, hEreq⟩ := Finset.card_eq_two.mp hcer
      have hsum3 : 1 - x < ce.v c₁ + ce.v u₁ + ce.v u₂ := by
        rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
          hEreq, Finset.sum_pair hu12] at hcost_gt; linarith
      rw [← Finset.insert_erase hc₁B, Finset.sum_insert (Finset.notMem_erase _ _),
        hEreq, Finset.sum_pair hu12]
      by_cases h2c : (1 - x) / 3 < ce.v u₁ ∨ (1 - x) / 3 < ce.v u₂
      · rcases h2c with h1 | h2
        · linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
            ce.wFfd_B4a_lo_ge60 t_s2 inChi inD h1, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u₂]
        · linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
            ce.wFfd_B4a_lo_ge60 t_s2 inChi inD h2, ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u₁]
      · push Not at h2c
        have hc1_le : ce.v c₁ ≤ ce.v ystar := hnonA_le j hj c₁ hc₁B (hB c₁ hc₁B)
        have hs1 : t_s2 < ce.v u₁ := by dsimp only [t_s2]; linarith [h2c.2]
        have hs2 : t_s2 < ce.v u₂ := by dsimp only [t_s2]; linarith [h2c.1]
        linarith [ce.wFfd_B4a_lo_ge60 t_s2 inChi inD hc₁_gt,
          ce.wFfd_B4a_lo_ge52 t_s2 inChi inD hs1, ce.wFfd_B4a_lo_ge52 t_s2 inChi inD hs2]
    · push Not at hex_le; left
      calc (180 : ℝ) = ∑ _u ∈ ce.B j, (60 : ℝ) := by simp [h3]; ring
        _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
          Finset.sum_le_sum fun u hu ↦ ce.wFfd_B4a_lo_ge60 t_s2 inChi inD (hex_le u hu)

private theorem caseB4a_lo_D_empty (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 3 < ce.v ystar)
    (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card)
    (hDp_empty : ∀ j ∈ ce.nonAFfdIdx, (∀ u ∈ ce.B j, ce.v u ≤ 1 / 4) →
      ∀ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 4) : False := by
  classical
  set x := ce.v ce.x
  have hx11 : (2 / 11 : ℝ) < x := ce.two_elevenths_lt_vx
  set t_s2 := 2 * (1 - x) / 3 - ce.v ystar
  have hts2_lo : (1 / 4 : ℝ) ≤ t_s2 := by dsimp only [t_s2]; linarith
  let inBand : Fin ce.m → Prop := fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3
  let inChi : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
  let inD : Fin ce.m → Prop := fun u ↦ (1 / 4 : ℝ) < ce.v u
  let w_ffd := wFfd_B4a_lo ce t_s2 inChi inD
  let w_opt : Fin ce.m → ℝ := fun u ↦ w_ffd u + if inBand u then 5 else 0
  have hOPT := ce.caseB4a_lo_opt_bound hx5 hy_lo hy_hi (1 / 4 : ℝ) (by linarith) le_rfl
    inChi inD (fun u hu ↦ by dsimp only [inChi] at hu; linarith)
    (fun u hu ↦ by dsimp only [inD] at hu; linarith)
  have hA : (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤
      (220 - 180) * (ce.kA : ℝ) :=
    ce.caseB4a_lo_A_bound hx5 hy_lo hy_hi hK_bound inChi inD
      (fun u hu ↦ by dsimp only [inD]; linarith)
      (ce.aBin_gt_step_bound (t := (1 / 4 : ℝ)) (by norm_num))
      (by exact_mod_cast ce.aBin_card_gt_dominance (t := (1 / 4 : ℝ)) le_rfl)
      (Or.inl fun u hu ↦ by dsimp only [inChi]; linarith)
      (fun _ h ↦ h)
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
  let d_bin : Fin ce.n → ℝ := fun j ↦
    (if j ∈ S_hi then (6 : ℝ) else 0) +
    (if j ∈ S_b3 then (if S_cbg.Nonempty then 0 else 16) else 0) +
    (if j ∈ S_cbg then 20 else 0) + (if j ∈ S_csm then 10 else 0)
  have hd1 : ∀ j, (0 : ℝ) ≤ if j ∈ S_hi then (6 : ℝ) else 0 := fun j ↦ by split_ifs <;> norm_num
  have hd2 : ∀ j, (0 : ℝ) ≤ if j ∈ S_b3 then (if S_cbg.Nonempty then (0 : ℝ) else 16) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd3 : ∀ j, (0 : ℝ) ≤ if j ∈ S_cbg then (20 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hd4 : ∀ j, (0 : ℝ) ≤ if j ∈ S_csm then (10 : ℝ) else 0 :=
    fun j ↦ by split_ifs <;> norm_num
  have hper : ∀ j ∈ ce.nonAFfdIdx, 180 - d_bin j ≤ ∑ u ∈ ce.B j, w_ffd u := by
    intro j hj
    have hd_nn : 0 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j, hd4 j]
    have h2 := ce.two_le_card_B j
    by_cases h5 : 5 ≤ (ce.B j).card
    · have hw200 : 200 ≤ ∑ u ∈ ce.B j, w_ffd u := by
        calc (200 : ℝ) ≤ ((ce.B j).card : ℝ) * 40 := by
              have : (5 : ℝ) ≤ ((ce.B j).card : ℝ) := by exact_mod_cast h5
              linarith
          _ = ∑ _u ∈ ce.B j, (40 : ℝ) := by simp
          _ ≤ ∑ u ∈ ce.B j, w_ffd u :=
            Finset.sum_le_sum fun u _ ↦ ce.wFfd_B4a_lo_ge40 t_s2 inChi inD u
      linarith
    · by_cases h4 : (ce.B j).card = 4
      · rcases ce.caseB4a_lo_D_empty_c4 hB_2x t_s2 hDp_empty hj h4 with hw | ⟨ha, hb, hc, hw⟩
        · linarith
        · have hj_csm : j ∈ S_csm := Finset.mem_filter.mpr ⟨hj, ha, hb, hc, h4⟩
          have hv : (if j ∈ S_csm then (10 : ℝ) else 0) = 10 :=
            ite_eq_left_of_eq_true _ _ (eq_true hj_csm)
          have : 10 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd3 j]
          linarith
      · by_cases h3 : (ce.B j).card = 3
        · rcases ce.caseB4a_lo_D_empty_c3 hB_2x hnonA_le hj h3 with
            hw | ⟨hB1, hne, hw⟩ | ⟨hj_Sc, hw⟩
          · linarith
          · have hj_Sb3 : j ∈ S_b3 := Finset.mem_filter.mpr ⟨hj, hB1, h3⟩
            have hv : (if j ∈ S_b3 then (if S_cbg.Nonempty then (0 : ℝ) else 16) else 0) = 16 := by
              rw [ite_eq_left_of_eq_true _ _ (eq_true hj_Sb3),
                ite_eq_right_of_eq_false _ _ (eq_false hne)]
            have : 16 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd3 j, hd4 j]
            linarith
          · have hv : (if j ∈ S_cbg then (20 : ℝ) else 0) = 20 :=
              ite_eq_left_of_eq_true _ _ (eq_true hj_Sc)
            have : 20 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd1 j, hd2 j, hd4 j]
            linarith
        · rcases ce.caseB4a_lo_card2 hx5 hy_hi hB_2x hnonA_le t_s2 inChi inD hj (by omega) with
            hw | ⟨h1, hw⟩
          · linarith
          · have hShi1 : j ∈ S_hi := Finset.mem_filter.mpr ⟨hj, h1⟩
            have hv : (if j ∈ S_hi then (6 : ℝ) else 0) = 6 :=
              ite_eq_left_of_eq_true _ _ (eq_true hShi1)
            have : 6 ≤ d_bin j := by dsimp only [d_bin]; linarith [hd2 j, hd3 j, hd4 j]
            linarith
  have hD_le : ∑ j ∈ ce.nonAFfdIdx, d_bin j ≤ 36 := by
    have hsum_d : ∑ j ∈ ce.nonAFfdIdx, d_bin j =
        6 * (S_hi.card : ℝ) + (if S_cbg.Nonempty then (0 : ℝ) else 16) * (S_b3.card : ℝ) +
        20 * (S_cbg.card : ℝ) + 10 * (S_csm.card : ℝ) := by
      simp only [d_bin, Finset.sum_add_distrib, sum_ite_const_real]
      have hf : ∀ S ⊆ ce.nonAFfdIdx, ce.nonAFfdIdx.filter (· ∈ S) = S := fun S hS ↦ by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
      rw [hf S_hi (Finset.filter_subset _ _), hf S_b3 (Finset.filter_subset _ _),
        hf S_cbg (Finset.filter_subset _ _), hf S_csm (Finset.filter_subset _ _)]
    rw [hsum_d]
    have h1 : (S_hi.card : ℝ) ≤ 1 := by exact_mod_cast ce.card_single_gt_le_one ((1 - x) / 2)
    have h2_nat : S_b3.card ≤ 1 :=
      (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩).trans
        (ce.card_single_gt_le_one (1 / 3 : ℝ))
    have h2 : (S_b3.card : ℝ) ≤ 1 := by exact_mod_cast h2_nat
    have h4_nat : S_csm.card ≤ 1 :=
      (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1,
          (Finset.mem_filter.mp hj).2.2.1, (Finset.mem_filter.mp hj).2.2.2.1⟩).trans
        ce.card_Csm_trans_le_one
    have h4 : (S_csm.card : ℝ) ≤ 1 := by exact_mod_cast h4_nat
    by_cases hSc_ne : S_cbg.Nonempty
    · have h3 : (S_cbg.card : ℝ) ≤ 1 := by exact_mod_cast ce.card_Cbg_trans_le_one
      have hv : (if S_cbg.Nonempty then (0 : ℝ) else 16) = 0 :=
        ite_eq_left_of_eq_true _ _ (eq_true hSc_ne)
      rw [hv]; linarith
    · have hSc0 : S_cbg.card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hSc_ne)
      have hv : (if S_cbg.Nonempty then (0 : ℝ) else 16) = 16 :=
        ite_eq_right_of_eq_false _ _ (eq_false hSc_ne)
      rw [hv, hSc0, Nat.cast_zero]; linarith
  have hFFD : (ce.nonAFfdIdx.card : ℝ) * 180 - 36 ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u := by
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; linarith
  have hwx : w_ffd ce.x = 40 := by
    dsimp only [w_ffd, wFfd_B4a_lo, inChi, inD]; split_ifs <;> linarith
  exact ce.master_contradiction (R := 180) (M := 220) (D := 36) (by norm_num) (by norm_num)
    w_ffd w_opt hOPT hFFD hA (by linarith)

theorem caseB4a_lo (ce : MinBinPackingCE) (hx5 : ce.v ce.x ≤ 1 / 5)
    {ystar : Fin ce.m} (hy_lo : (1 - ce.v ce.x) / 3 < ce.v ystar)
    (hy_hi : ce.v ystar ≤ (5 - 8 * ce.v ce.x) / 12)
    (hB_2x : ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → 2 * ce.v ce.x < ce.v b)
    (hnonA_le : ∀ j ∈ ce.nonAFfdIdx, ∀ u ∈ ce.B j, ce.v u ≤ 1 / 3 → ce.v u ≤ ce.v ystar)
    (hK_bound : ce.Kset.card ≤ 3 * ce.K3set.card + ce.KbigSet.card + 3 * ce.N1set.card +
      ∑ k ∈ ce.nonAOptIdx,
        ((ce.O.bundle k).filter fun u ↦ ce.v ystar ≤ ce.v u ∧ ce.v u ≤ 1 / 3).card) : False := by
  classical
  let D_bins := ce.nonAFfdIdx.filter fun j ↦ ∀ u ∈ ce.B j, ce.v u ≤ 1 / 4
  let D_pure := D_bins.biUnion fun j ↦ (ce.B j).filter fun u ↦ (1 - ce.v ce.x) / 4 < ce.v u
  by_cases hDp : D_pure.Nonempty
  · obtain ⟨dstar, hd_mem, hd_min⟩ := D_pure.exists_min_image ce.v hDp
    obtain ⟨j_d, hj_d_mem, hd_filt⟩ := Finset.mem_biUnion.mp hd_mem
    obtain ⟨_, hall_jd⟩ := Finset.mem_filter.mp hj_d_mem
    obtain ⟨hd_Bjd, hd_gt⟩ := Finset.mem_filter.mp hd_filt
    exact ce.caseB4a_lo_D_nonempty hx5 hy_lo hy_hi hB_2x hnonA_le hK_bound hall_jd hd_Bjd
      hd_gt fun j hj hall u hu hu_gt ↦
        hd_min u (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨hj, hall⟩, Finset.mem_filter.mpr ⟨hu, hu_gt⟩⟩)
  · have hDp_emp : D_pure = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDp
    exact ce.caseB4a_lo_D_empty hx5 hy_lo hy_hi hB_2x hnonA_le hK_bound fun j hj hall u hu ↦ by
      by_contra hgt; push Not at hgt
      have hu_mem : u ∈ D_pure := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hall⟩, Finset.mem_filter.mpr ⟨hu, hgt⟩⟩
      simp [hDp_emp] at hu_mem

end MinBinPackingCE

end Papers.arxiv_2411_04391
