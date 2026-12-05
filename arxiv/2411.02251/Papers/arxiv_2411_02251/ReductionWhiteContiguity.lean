module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.ReductionRows

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# White-Park Contiguity Helpers for the $(c, r)$-Tree Reduction

Proves row-step lemmas showing that every white square in bands 1–3 of `reducedRows c r φ` can
walk horizontally to a white square in the row above.

## Main results

- `Papers.arxiv_2411_02251.getD_zero`, `getD_succ`, `getD_map_range`: `List.getD` indexing
  helpers used across the reduction row-extraction proofs.
- `Papers.arxiv_2411_02251.white_step_band1`, `white_step_band2`, `white_step_band3`:
  row-step lemmas for white squares in the OR-gate, gray-filler, and IFF-gate bands.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

lemma getD_zero {α : Type*} (a : α) (l : List α) (d : α) :
    (a :: l).getD 0 d = a := rfl

lemma getD_succ {α : Type*} (a : α) (l : List α) (n : ℕ) (d : α) :
    (a :: l).getD (n + 1) d = l.getD n d := rfl

lemma getD_map_range (f : ℕ → ℕ) {C j : ℕ} (hj : j < C) :
    ((List.range C).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private lemma decompose_band2_idx {c N r' : ℕ} (hN : 0 < N)
    (hlo : 4 * c + 9 * N ≤ r') (hhi : r' < 4 * c + 9 * N + 6 * (c - 1) * N) :
    ∃ d < c - 1, ∃ q < N, ∃ s < 6, r' = 4 * c + 9 * N + 6 * (d * N + q) + s := by
  let t := r' - (4 * c + 9 * N); let dq := t / 6; let s := t % 6
  have hdq : dq < (c - 1) * N := by
    have ht : t < 6 * ((c - 1) * N) := by rw [← Nat.mul_assoc]; omega
    omega
  refine ⟨dq / N, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), dq % N, Nat.mod_lt _ hN, s,
    by omega, ?_⟩
  have h1 := Nat.div_add_mod dq N
  rw [Nat.mul_comm] at h1
  omega

private lemma reducedRows_band1_getD_gt_cIFF {c r : ℕ} {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) {q s j : ℕ} (hq : q < φ.length) (hs : s < 9)
    (hj_ge : 2 * r * (3 * φ.length + 2 * (varList φ).length) ≤ j)
    (hj_lt : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hs_teeth : s = 0 ∨ s = 3 ∨ s = 6) :
    ((reducedRows c r φ).getD (4 * c + 9 * q + s) []).getD j 0 = 0 := by
  have hspec := clauseSpec_bounds h3 hq
  have hcIFF : 2 * r * totalIFFBlocks φ =
      2 * r * (3 * φ.length + 2 * (varList φ).length) := by rw [totalIFFBlocks_eq h3]
  have htooth : ∀ b odd, inTooth r b odd j = true → 2 * r * b ≤ j ∧ j < 2 * r * (b + 1) := by
    intro b odd h
    simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h2r : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
    rcases h with ⟨s', hs', rfl⟩; split_ifs <;> omega
  have hb_le : ∀ b, b + 1 < totalIFFBlocks φ →
      2 * r * b + 2 * r ≤ j ∧ 2 * r * (b + 1) ≤ j := fun b hb ↦ by
    have h1 : 2 * r * (b + 1) ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
    omega
  rw [reducedRows_band1 φ hq hs]
  rcases hs_teeth with rfl | rfl | rfl
  · simp only [buildORGateRows_eq, getD_zero]; rw [getD_map_range _ hj_lt]
    split_ifs with hc'
    · exfalso
      rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
      · simp only [inBlock_eq, decide_eq_true_eq] at hb
        have := hb_le (clauseSpec φ q).1.1 (by omega); omega
      · have := htooth _ _ ht; have := hb_le (clauseSpec φ q).2.1.1 (by omega); omega
    · rfl
  · simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj_lt]
    split_ifs with hc'
    · exfalso
      rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
      · simp only [inBlock_eq, decide_eq_true_eq] at hb
        have := hb_le (clauseSpec φ q).2.1.1 (by omega); omega
      · have := htooth _ _ ht; have := hb_le (clauseSpec φ q).2.2.1 (by omega); omega
    · rfl
  · simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj_lt]
    split_ifs with hc'
    · exfalso
      rcases Bool.or_eq_true _ _ |>.mp hc' with h01 | ht2
      · rcases Bool.or_eq_true _ _ |>.mp h01 with ht0 | ht1
        · have := htooth _ _ ht0; have := hb_le (clauseSpec φ q).1.1 (by omega); omega
        · have := htooth _ _ ht1; have := hb_le (clauseSpec φ q).2.1.1 (by omega); omega
      · have := htooth _ _ ht2; have := hb_le (clauseSpec φ q).2.2.1 (by omega); omega
    · rfl

private lemma reducedRows_col_c0_white {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) {r' : ℕ}
    (hr'1 : 4 * c ≤ r') (hr'2 : r' < 4 * c * (3 * φ.length + (varList φ).length + 1)) :
    ((reducedRows c r φ).getD r' []).getD
      (2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length) 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M)
  set c0 := cIFF + 6 * r * N
  set C := 4 * r * (3 * N + M + 1)
  have hc0_lt : c0 < C := by dsimp [C, c0, cIFF]; nlinarith
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  by_cases hb1 : r' < 4 * c + 9 * N
  · let q := (r' - 4 * c) / 9; let s := (r' - 4 * c) % 9
    have hq : q < N := by omega
    have hs : s < 9 := by omega
    have hr'_eq : r' = 4 * c + 9 * q + s := by omega
    have hspec := clauseSpec_bounds h3 hq
    have hgcol : cIFF + 6 * r * q + 6 * r ≤ c0 := by dsimp [c0]; nlinarith
    have hb2_le : 2 * r * ((clauseSpec φ q).2.2.1 + 1) ≤ cIFF := by
      rw [hcIFF_eq]; exact Nat.mul_le_mul_left _ (by omega)
    have hs_cases : s = 0 ∨ s = 3 ∨ s = 6 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8 := by
      omega
    rcases hs_cases with hs0 | hs3 | hs6 | hs1 | hs2 | hs4 | hs5 | hs7 | hs8
    · rw [hr'_eq, hs0]; exact reducedRows_band1_getD_gt_cIFF h3 hq (by omega)
        (by dsimp [c0, cIFF, N, M]; omega) hc0_lt (Or.inl rfl)
    · rw [hr'_eq, hs3]; exact reducedRows_band1_getD_gt_cIFF h3 hq (by omega)
        (by dsimp [c0, cIFF, N, M]; omega) hc0_lt (Or.inr (Or.inl rfl))
    · rw [hr'_eq, hs6]; exact reducedRows_band1_getD_gt_cIFF h3 hq (by omega)
        (by dsimp [c0, cIFF, N, M]; omega) hc0_lt (Or.inr (Or.inr rfl))
    · rw [hr'_eq, hs1, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      have : 2 * r * ((clauseSpec φ q).2.1.1 + 1) ≤ cIFF :=
        by rw [hcIFF_eq]; exact Nat.mul_le_mul_left _ (by omega)
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · rw [hr'_eq, hs2, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · rw [hr'_eq, hs4, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · rw [hr'_eq, hs5, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · rw [hr'_eq, hs7, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · rw [hr'_eq, hs8, reducedRows_band1 φ hq (by omega)]
      simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
  · by_cases hb2 : r' < 4 * c + 9 * N + 6 * (c - 1) * N
    · obtain ⟨d, hd, q, hq, s, hs, hr'_eq⟩ := decompose_band2_idx hN (by omega) hb2
      have hgcol : cIFF + 6 * r * q + 6 * r ≤ c0 := by dsimp [c0]; nlinarith
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5
      · rw [hr'_eq, hs0, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs1, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs2, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs3, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs4, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs5, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hc0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · have hidx_lt : r' - (4 * c + 9 * N + 6 * (c - 1) * N) <
          ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
        have hge : 4 * c + 9 * N + 6 * (c - 1) * N ≤ r' := Nat.le_of_not_lt hb2
        rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
        dsimp [N, M] at hr'2 hge ⊢; zify [hc1, hge] at hr'2 ⊢; linarith
      obtain ⟨vi, hvi, s, hs, hdec⟩ :=
        exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
      have hr'_eq : r' = iffBaseRow c φ vi + s := by
        dsimp only [N] at hb2 hdec ⊢; simp only [iffBaseRow_eq] at hb2 hdec ⊢; omega
      set a := varCount φ ((varList φ)[vi])
      have hle_b := gateBlockStart_add_le hvi
      have hgate_le : 2 * r * gateBlockStart φ vi + 2 * r * (a + 2) ≤ cIFF := by
        have h1 : 2 * r * gateBlockStart φ vi + 2 * r * (a + 2) =
            2 * r * (gateBlockStart φ vi + (a + 2)) := by ring
        rw [h1, hcIFF_eq]; exact Nat.mul_le_mul_left _ hle_b
      have hgate_le' : ∀ t ≤ a + 2, 2 * r * gateBlockStart φ vi + 2 * r * t ≤ c0 := fun t ht ↦ by
        have : 2 * r * t ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ ht; omega
      rw [hr'_eq, reducedRows_band3 φ hvi hs]
      set row := (buildIFFGateRows c r C (gateBlockStart φ vi) a (iffBaseRow c φ vi)).getD s []
      change row.getD c0 0 = 0
      have hrow_mem : row ∈
          buildIFFGateRows c r C (gateBlockStart φ vi) a (iffBaseRow c φ vi) := by
        dsimp only [row]
        rw [List.getD_eq_getElem _ _ (by rw [(length_buildIFFGateRows ..).1]; exact hs)]
        exact List.getElem_mem _
      simp only [buildIFFGateRows_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_range] at hrow_mem
      rcases hrow_mem with (((heq | heq) | ⟨t, ht, heq⟩) | (heq | heq)) |
          ⟨d, hd, ((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | heq)⟩
      · rw [heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' 1 (by omega); have := hgate_le' (a + 2) (le_refl _)
        split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' 1 (by omega); have := hgate_le' (a + 2) (le_refl _)
        split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' (t + 2) (by omega); split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' 1 (by omega); split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' (t + 2) (by omega); split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have h1' := hgate_le' (t + 1) (by omega)
        have h2' : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
        split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hc0_lt]; simp only [decide_eq_true_eq]
        have := hgate_le' 1 (by omega); split_ifs <;> first | rfl | omega

private lemma reducedRows_col_0_white {c r : ℕ} (_hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) {r' : ℕ}
    (hr' : r' < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) :
    ((reducedRows c r φ).getD r' []).getD 0 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M)
  set c0 := cIFF + 6 * r * N
  set C := 4 * r * (3 * N + M + 1)
  have h0_lt : 0 < C := by dsimp [C]; positivity
  have hc0_pos : 0 < c0 := by dsimp [c0, cIFF, N, M]; nlinarith
  have hcIFF_pos : 0 < cIFF := by dsimp [cIFF, N, M]; nlinarith
  by_cases hb0 : r' < 4 * c
  · rw [reducedRows_band0 φ hb0]
    by_cases hr0 : r' = 0
    · simp only [hr0, decide_true, ↓reduceIte]; rw [getD_map_range _ h0_lt]
    · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [getD_map_range _ h0_lt]
      simp only [decide_eq_true_eq]
      rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
      rw [show cIFF + 6 * r * φ.length = c0 from rfl]
      split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
  · by_cases hb1 : r' < 4 * c + 9 * N
    · let q := (r' - 4 * c) / 9; let s := (r' - 4 * c) % 9
      have hq : q < N := by omega
      have hs : s < 9 := by omega
      have hr'_eq : r' = 4 * c + 9 * q + s := by omega
      have hspec := clauseSpec_bounds h3 hq
      have h2r_pos : ∀ b, 1 ≤ b → 0 < 2 * r * b := fun b hb ↦ by nlinarith
      have htooth0 : ∀ b odd, 1 ≤ b → inTooth r b odd 0 = false := fun b odd hb ↦ by
        rw [Bool.eq_false_iff]; intro h
        simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
        rcases h with ⟨s', hs', heq'⟩; have := h2r_pos b hb
        cases odd <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq' <;> omega
      have hblock0 : ∀ b, 1 ≤ b → inBlock r b 0 = false := fun b hb ↦ by
        simp only [inBlock_eq, decide_eq_false_iff_not]; have := h2r_pos b hb; omega
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by
        omega
      rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5 | hs6 | hs7 | hs8
      · rw [hr'_eq, hs0, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [hblock0 _ hspec.1, htooth0 _ _ (by omega : 1 ≤ (clauseSpec φ q).2.1.1),
          Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      · rw [hr'_eq, hs1, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        have := h2r_pos _ hspec.1; simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs2, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs3, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [hblock0 _ (by omega : 1 ≤ (clauseSpec φ q).2.1.1),
          htooth0 _ _ (by omega : 1 ≤ (clauseSpec φ q).2.2.1), Bool.or_self, Bool.false_eq_true,
          ↓reduceIte]
      · rw [hr'_eq, hs4, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        have := h2r_pos _ (by omega : 1 ≤ (clauseSpec φ q).2.1.1)
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs5, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs6, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [htooth0 _ _ hspec.1, htooth0 _ _ (by omega : 1 ≤ (clauseSpec φ q).2.1.1),
          htooth0 _ _ (by omega : 1 ≤ (clauseSpec φ q).2.2.1), Bool.or_self, Bool.false_eq_true,
          ↓reduceIte]
      · rw [hr'_eq, hs7, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        have := h2r_pos _ hspec.1; simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs8, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
    · obtain ⟨d, hd, q, hq, s, hs, hr'_eq⟩ := decompose_band2_idx hN (by omega) hr'
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5
      · rw [hr'_eq, hs0, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs1, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs2, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs3, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs4, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)
      · rw [hr'_eq, hs5, reducedRows_band2 φ hd hq (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h0_lt]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [N, M] at *; omega)

private lemma white_step_col_bounds {r : ℕ} (hr : 0 < r) {φ : CNF ℕ} (hN : 0 < φ.length) :
    let N := φ.length; let M := (varList φ).length
    let cIFF := 2 * r * (3 * N + 2 * M); let c0 := cIFF + 6 * r * N
    let C := 4 * r * (3 * N + M + 1)
    C = c0 + 4 * r ∧ 0 < C ∧ c0 < C ∧ 0 < cIFF := by
  have h1 : 4 * r * (3 * φ.length + (varList φ).length + 1) =
      2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length + 4 * r := by ring
  refine ⟨h1, by positivity, by omega, by nlinarith⟩

lemma white_step_band1 {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) {i j : ℕ}
    (hi_lo : 4 * c ≤ i) (hi_hi : i < 4 * c + 9 * φ.length)
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hwhite : ((reducedRows c r φ).getD i []).getD j 0 = 0) :
    ∃ w < 4 * r * (3 * φ.length + (varList φ).length + 1),
      ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
      ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
        ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
  set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
  obtain ⟨(hC_eq : C = c0 + 4 * r), (h0_lt : 0 < C), (hc0_lt : c0 < C), _⟩ :=
    white_step_col_bounds hr hN
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hR_or : 4 * c + 9 * N ≤ R := by dsimp [R]; nlinarith
  have hcIFF_lt : cIFF < C := by omega
  let q := (i - 4 * c) / 9; let s := (i - 4 * c) % 9
  have hq : q < N := by omega
  have hs : s < 9 := by omega
  have hi_eq : i = 4 * c + 9 * q + s := by omega
  have hspec := clauseSpec_bounds h3 hq
  set b0 := (clauseSpec φ q).1.1; set b1 := (clauseSpec φ q).2.1.1
  set b2 := (clauseSpec φ q).2.2.1; set gcol := cIFF + 6 * r * q
  have hgcol_c0 : gcol + 6 * r ≤ c0 := by dsimp [gcol, c0]; nlinarith
  have hb_cIFF : ∀ b, b + 1 < totalIFFBlocks φ → 2 * r * (b + 1) ≤ cIFF := fun b hb ↦ by
    rw [hcIFF_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hb0_cIFF := hb_cIFF b0 (by omega)
  have hb1_cIFF := hb_cIFF b1 (by omega)
  have hb2_cIFF := hb_cIFF b2 (by omega)
  have h2r_b01 : 2 * r * b0 ≤ 2 * r * (b1 + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2r_b12 : 2 * r * b1 ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2r_b02 : 2 * r * b0 ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hteeth : s = 0 ∨ s = 3 ∨ s = 6
  · by_cases hj_lt : j < cIFF
    · refine ⟨j, hj, ?_, fun j'' h1 h2 ↦ (show j'' = j by omega) ▸ hwhite⟩
      by_cases hi4c : i = 4 * c
      · rw [show i - 1 = 4 * c - 1 by omega, reducedRows_band0 φ (by omega)]
        by_cases hc41 : 4 * c - 1 = 0
        · simp only [hc41, decide_true, ↓reduceIte]; rw [getD_map_range _ hj]
        · simp only [hc41, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [getD_map_range _ hj]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          rw [show cIFF + 6 * r * φ.length = c0 from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · rcases hteeth with hs0 | hs3 | hs6
        · have hq0 : 0 < q := by omega
          rw [show i - 1 = 4 * c + 9 * (q - 1) + 8 by omega,
            reducedRows_band1 φ (by omega) (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · rw [show i - 1 = 4 * c + 9 * q + 2 by omega, reducedRows_band1 φ hq (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · rw [show i - 1 = 4 * c + 9 * q + 5 by omega, reducedRows_band1 φ hq (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · refine ⟨cIFF, hcIFF_lt, ?_, fun j'' h1 h2 ↦ ?_⟩
      · by_cases hi4c : i = 4 * c
        · rw [show i - 1 = 4 * c - 1 by omega, reducedRows_band0 φ (by omega)]
          by_cases hc41 : 4 * c - 1 = 0
          · simp only [hc41, decide_true, ↓reduceIte]; rw [getD_map_range _ hcIFF_lt]
          · simp only [hc41, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [getD_map_range _ hcIFF_lt]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            rw [show cIFF + 6 * r * φ.length = c0 from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · rcases hteeth with hs0 | hs3 | hs6
          · have hq0 : 0 < q := by omega
            rw [show i - 1 = 4 * c + 9 * (q - 1) + 8 by omega,
              reducedRows_band1 φ (by omega) (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hcIFF_lt]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
          · rw [show i - 1 = 4 * c + 9 * q + 2 by omega, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hcIFF_lt]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
          · rw [show i - 1 = 4 * c + 9 * q + 5 by omega, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hcIFF_lt]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · rw [hi_eq]; exact reducedRows_band1_getD_gt_cIFF h3 hq hs
          (by dsimp only [cIFF, N, M] at *; omega)
          (by dsimp only [C, N, M] at hj h1 h2 ⊢; omega) hteeth
  · have hstep_0 : ∀ L, j < L → (∀ j'' < L, ((reducedRows c r φ).getD i []).getD j'' 0 = 0) →
        ∃ w < C, ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
          ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
            ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := fun L hL hall ↦
      ⟨0, h0_lt, reducedRows_col_0_white hc hr h3 hN (by omega),
        fun j'' _ h2 ↦ hall j'' (by omega)⟩
    have hstep_c0 : ∀ Rp, Rp ≤ j → Rp ≤ c0 →
        (∀ j'', Rp ≤ j'' → j'' < C → ((reducedRows c r φ).getD i []).getD j'' 0 = 0) →
        ∃ w < C, ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
          ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
            ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := fun Rp hRp hRpc0 hall ↦
      ⟨c0, hc0_lt,
        reducedRows_col_c0_white hc hr h3 hN (by omega) (by dsimp only [R, N, M] at *; omega),
        fun j'' h1 h2 ↦ hall j'' (by omega) (by omega)⟩
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8 := by omega
    rcases hs_cases with hs1 | hs2 | hs4 | hs5 | hs7 | hs8
    · by_cases hj1 : j < 2 * r * b0
      · refine hstep_0 (2 * r * b0) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs1, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · by_cases hj2 : j < gcol
        · have hj_ge : 2 * r * (b1 + 1) ≤ j := by
            rw [hi_eq, hs1, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite <;> (dsimp only [b0, b1, b2] at *; omega)
          refine ⟨2 * r * (b1 + 1), by omega, ?_, fun j'' h1 h2 ↦ ?_⟩
          · rw [show i - 1 = 4 * c + 9 * q + 0 by omega, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_zero]
            rw [getD_map_range _ (by omega : 2 * r * (b1 + 1) < C)]
            split_ifs with hbad
            · exfalso; rcases Bool.or_eq_true _ _ |>.mp hbad with hb | ht
              · simp only [inBlock_eq, decide_eq_true_eq] at hb
                have h1' : 2 * r * (b0 + 1) ≤ 2 * r * (b1 + 1) := Nat.mul_le_mul_left _ (by omega)
                have h2' : 2 * r * (b0 + 1) = 2 * r * b0 + 2 * r := by ring
                dsimp only [b0, b1] at h1' h2' hb; omega
              · simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
                rcases ht with ⟨s', hs', heq'⟩
                have h2' : 2 * r * (b1 + 1) = 2 * r * b1 + 2 * r := by ring
                dsimp only [b1] at h2' heq'
                split_ifs at heq' <;> omega
            · rfl
          · rw [hi_eq, hs1, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]
            rw [getD_map_range _ (by omega : j'' < C)]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · refine hstep_c0 (gcol + (2 * r - 1)) (by
            rw [hi_eq, hs1, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite <;> (dsimp only [gcol, b0, b1, b2, N, M] at *; omega))
            (by omega) fun j'' h1 h2 ↦ ?_
          rw [hi_eq, hs1, reducedRows_band1 φ hq (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · by_cases hj1 : j < gcol + 2 * r
      · refine hstep_0 (gcol + 2 * r) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs2, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · refine hstep_c0 (gcol + 2 * r + (2 * r - 1)) (by
          rw [hi_eq, hs2, reducedRows_band1 φ hq (by omega)] at hwhite
          simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
          rw [getD_map_range _ hj] at hwhite
          simp only [decide_eq_true_eq] at hwhite
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
          split_ifs at hwhite; dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
          (by omega) fun j'' h1 h2 ↦ ?_
        rw [hi_eq, hs2, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · by_cases hj1 : j < 2 * r * b1
      · refine hstep_0 (2 * r * b1) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs4, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · by_cases hj2 : j < gcol + 4 * r
        · have hj_ge : 2 * r * (b2 + 1) ≤ j := by
            rw [hi_eq, hs4, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite; dsimp only [b0, b1, b2] at *; omega
          refine ⟨2 * r * (b2 + 1), by omega, ?_, fun j'' h1 h2 ↦ ?_⟩
          · rw [show i - 1 = 4 * c + 9 * q + 3 by omega, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]
            rw [getD_map_range _ (by omega : 2 * r * (b2 + 1) < C)]
            split_ifs with hbad
            · exfalso; rcases Bool.or_eq_true _ _ |>.mp hbad with hb | ht
              · simp only [inBlock_eq, decide_eq_true_eq] at hb
                have h1' : 2 * r * (b1 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
                have h2' : 2 * r * (b1 + 1) = 2 * r * b1 + 2 * r := by ring
                dsimp only [b1, b2] at h1' h2' hb; omega
              · simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
                rcases ht with ⟨s', hs', heq'⟩
                have h2' : 2 * r * (b2 + 1) = 2 * r * b2 + 2 * r := by ring
                dsimp only [b2] at h2' heq'
                split_ifs at heq' <;> omega
            · rfl
          · rw [hi_eq, hs4, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]
            rw [getD_map_range _ (by omega : j'' < C)]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · refine hstep_c0 (gcol + 4 * r + (2 * r - 1)) (by
            rw [hi_eq, hs4, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite; dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
            (by omega) fun j'' h1 h2 ↦ ?_
          rw [hi_eq, hs4, reducedRows_band1 φ hq (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · by_cases hj1 : j < gcol + 1
      · refine hstep_0 (gcol + 1) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs5, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · refine hstep_c0 (gcol + 2 * r) (by
          rw [hi_eq, hs5, reducedRows_band1 φ hq (by omega)] at hwhite
          simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
          rw [getD_map_range _ hj] at hwhite
          simp only [decide_eq_true_eq] at hwhite
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
          split_ifs at hwhite; dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
          (by omega) fun j'' h1 h2 ↦ ?_
        rw [hi_eq, hs5, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · by_cases hj1 : j < 2 * r * b0
      · refine hstep_0 (2 * r * b0) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs7, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · by_cases hj2 : j < gcol + 2 * r + 1
        · have hj_ge : 2 * r * (b2 + 1) ≤ j := by
            rw [hi_eq, hs7, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite; dsimp only [b0, b1, b2] at *; omega
          refine ⟨2 * r * (b2 + 1), by omega, ?_, fun j'' h1 h2 ↦ ?_⟩
          · rw [show i - 1 = 4 * c + 9 * q + 6 by omega, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]
            rw [getD_map_range _ (by omega : 2 * r * (b2 + 1) < C)]
            split_ifs with hbad
            · exfalso
              have htooth : ∀ b odd, inTooth r b odd (2 * r * (b2 + 1)) = true →
                  2 * r * b ≤ 2 * r * (b2 + 1) ∧ 2 * r * (b2 + 1) < 2 * r * (b + 1) := by
                intro b odd h
                simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
                have : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
                rcases h with ⟨s', hs', heq'⟩; split_ifs at heq' <;> omega
              rcases Bool.or_eq_true _ _ |>.mp hbad with h01 | ht2
              · rcases Bool.or_eq_true _ _ |>.mp h01 with ht0 | ht1
                · have h0' := htooth _ _ ht0
                  have h1' : 2 * r * (b0 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
                  dsimp only [b0, b2] at h0' h1'; omega
                · have h0' := htooth _ _ ht1
                  have h1' : 2 * r * (b1 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
                  dsimp only [b1, b2] at h0' h1'; omega
              · have h0' := htooth _ _ ht2; dsimp only [b2] at h0'; omega
            · rfl
          · rw [hi_eq, hs7, reducedRows_band1 φ hq (by omega)]
            simp only [buildORGateRows_eq, getD_succ, getD_zero]
            rw [getD_map_range _ (by omega : j'' < C)]
            simp only [decide_eq_true_eq]
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
            split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
        · refine hstep_c0 (gcol + 4 * r) (by
            rw [hi_eq, hs7, reducedRows_band1 φ hq (by omega)] at hwhite
            simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
            split_ifs at hwhite; dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
            (by omega) fun j'' h1 h2 ↦ ?_
          rw [hi_eq, hs7, reducedRows_band1 φ hq (by omega)]
          simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
          simp only [decide_eq_true_eq]
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
          split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
    · by_cases hj1 : j < gcol + 4 * r + 1
      · refine hstep_0 (gcol + 4 * r + 1) hj1 fun j'' hj'' ↦ ?_
        rw [hi_eq, hs8, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
      · refine hstep_c0 (gcol + 6 * r) (by
          rw [hi_eq, hs8, reducedRows_band1 φ hq (by omega)] at hwhite
          simp only [buildORGateRows_eq, getD_succ, getD_zero] at hwhite
          rw [getD_map_range _ hj] at hwhite
          simp only [decide_eq_true_eq] at hwhite
          rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl] at hwhite
          split_ifs at hwhite; dsimp only [gcol, b0, b1, b2, N, M] at *; omega)
          (by omega) fun j'' h1 h2 ↦ ?_
        rw [hi_eq, hs8, reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ h2]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, b0, b1, b2, N, M] at *; omega)

lemma white_step_band2 {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) {i j : ℕ}
    (hi_lo : 4 * c + 9 * φ.length ≤ i)
    (hi_hi : i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length)
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hwhite : ((reducedRows c r φ).getD i []).getD j 0 = 0) :
    ∃ w < 4 * r * (3 * φ.length + (varList φ).length + 1),
      ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
      ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
        ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
  set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
  obtain ⟨(hC_eq : C = c0 + 4 * r), (h0_lt : 0 < C), (hc0_lt : c0 < C), (hcIFF_pos : 0 < cIFF)⟩ :=
    white_step_col_bounds hr hN
  have hR_gf : 4 * c + 9 * N + 6 * (c - 1) * N ≤ R := by
    have : R = 4 * c + 9 * N + 6 * (c - 1) * N +
        ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
      rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; dsimp [R]; zify [hc1]; ring
    omega
  obtain ⟨d, hd, q, hq, s, hs, hi_eq⟩ := decompose_band2_idx hN hi_lo hi_hi
  set gcol := cIFF + 6 * r * q
  have hgcol_c0 : gcol + 6 * r ≤ c0 := by dsimp [gcol, c0]; nlinarith
  have hgf : ∀ L Rp, L ≤ Rp → Rp ≤ c0 → 0 < L →
      (∀ j'' < C, ((reducedRows c r φ).getD i []).getD j'' 0 = 0 ↔ j'' < L ∨ Rp ≤ j'') →
      ∃ w < C, ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
        ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
          ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
    intro L Rp hLR hRpc0 hLpos hiff
    rcases (hiff j hj).mp hwhite with hjL | hjR
    · refine ⟨0, h0_lt,
        reducedRows_col_0_white hc hr h3 hN (by dsimp only [N] at *; omega), fun j'' _ h2 ↦
        (hiff j'' (by omega)).mpr (Or.inl (by omega))⟩
    · refine ⟨c0, hc0_lt,
        reducedRows_col_c0_white hc hr h3 hN (by omega) (by dsimp only [R, N, M] at *; omega),
        fun j'' h1 h2 ↦ (hiff j'' (by omega)).mpr (Or.inr (by omega))⟩
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5
  · refine hgf (gcol + 2 * r + 1) (gcol + 4 * r) (by omega) (by omega) (by omega) fun j'' hj'' ↦ ?_
    rw [hi_eq, hs0, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs <;> (
      dsimp only [gcol, N, M] at *
      exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | h <;> omega⟩)
  · refine hgf (gcol + 4 * r + 1) (gcol + 6 * r) (by omega) (by omega) (by omega) fun j'' hj'' ↦ ?_
    rw [hi_eq, hs1, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs with hcond
    · exact ⟨fun h ↦ h.elim,
        fun h ↦ by dsimp only [gcol] at *; rcases h with h | h <;> omega⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [gcol] at *; by_cases hlt : j'' < cIFF + 6 * r * q + 4 * r + 1
      · exact Or.inl hlt
      · exact Or.inr (by omega)
  · refine hgf gcol (gcol + (2 * r - 1)) (by omega) (by omega) (by omega) fun j'' hj'' ↦ ?_
    rw [hi_eq, hs2, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs with hcond
    · exact ⟨fun h ↦ h.elim,
        fun h ↦ by dsimp only [gcol] at *; rcases h with h | h <;> omega⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [gcol] at *; by_cases hlt : j'' < cIFF + 6 * r * q
      · exact Or.inl hlt
      · exact Or.inr (by omega)
  · refine hgf (gcol + 2 * r) (gcol + 2 * r + (2 * r - 1)) (by omega) (by omega) (by omega)
      fun j'' hj'' ↦ ?_
    rw [hi_eq, hs3, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs with hcond
    · exact ⟨fun h ↦ h.elim,
        fun h ↦ by dsimp only [gcol] at *; rcases h with h | h <;> omega⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [gcol] at *; by_cases hlt : j'' < cIFF + 6 * r * q + 2 * r
      · exact Or.inl hlt
      · exact Or.inr (by omega)
  · refine hgf (gcol + 4 * r) (gcol + 4 * r + (2 * r - 1)) (by omega) (by omega) (by omega)
      fun j'' hj'' ↦ ?_
    rw [hi_eq, hs4, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs with hcond
    · exact ⟨fun h ↦ h.elim,
        fun h ↦ by dsimp only [gcol] at *; rcases h with h | h <;> omega⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [gcol] at *; by_cases hlt : j'' < cIFF + 6 * r * q + 4 * r
      · exact Or.inl hlt
      · exact Or.inr (by omega)
  · refine hgf (gcol + 1) (gcol + 2 * r) (by omega) (by omega) (by omega) fun j'' hj'' ↦ ?_
    rw [hi_eq, hs5, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'']
    simp only [decide_eq_true_eq]
    rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
    split_ifs with hcond
    · exact ⟨fun h ↦ h.elim,
        fun h ↦ by dsimp only [gcol] at *; rcases h with h | h <;> omega⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [gcol] at *; by_cases hlt : j'' < cIFF + 6 * r * q + 1
      · exact Or.inl hlt
      · exact Or.inr (by omega)

private lemma white_step_band3_filler {c r : ℕ} (hr : 0 < r) {φ : CNF ℕ}
    {i j vi s c0 : ℕ} (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi])))
    (hi_eq : i = iffBaseRow c φ vi + s)
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hwhite : ((reducedRows c r φ).getD i []).getD j 0 = 0)
    (hc0_lt : c0 < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hc0_prev : ((reducedRows c r φ).getD (i - 1) []).getD c0 0 = 0)
    (hiff_c0 : 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2) ≤ c0)
    (hiff_C : ∀ t ≤ varCount φ ((varList φ)[vi]) + 2,
      2 * r * gateBlockStart φ vi + 2 * r * t <
        4 * r * (3 * φ.length + (varList φ).length + 1))
    (hfill : (∃ d < c - 1, ∃ t < varCount φ ((varList φ)[vi]) + 1,
        s = (varCount φ ((varList φ)[vi]) + 4) + d * (2 * (varCount φ ((varList φ)[vi]) + 2)) + t) ∨
      (∃ d < c - 1, ∃ t < varCount φ ((varList φ)[vi]) + 2,
        s = (varCount φ ((varList φ)[vi]) + 4) + d * (2 * (varCount φ ((varList φ)[vi]) + 2)) +
          (varCount φ ((varList φ)[vi]) + 1) + t) ∨
      (∃ d < c - 1,
        s = (varCount φ ((varList φ)[vi]) + 4) + d * (2 * (varCount φ ((varList φ)[vi]) + 2)) +
          2 * varCount φ ((varList φ)[vi]) + 3)) :
    ∃ w < 4 * r * (3 * φ.length + (varList φ).length + 1),
      ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
      ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
        ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set C := 4 * r * (3 * N + M + 1)
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi; set gcol := 2 * r * bs
  have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
  rcases hfill with ⟨d, hd, t, ht, rfl⟩ | ⟨d, hd, t, ht, rfl⟩ | ⟨d, hd, rfl⟩
  · set s' := a + 4 + d * (2 * (a + 2)) + t
    have hrem_d : (s' - (a + 4)) / (2 * (a + 2)) = d := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + t by omega, Nat.mul_comm d _,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hrem_u : (s' - (a + 4)) % (2 * (a + 2)) = t := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + t by omega, Nat.mul_comm d _,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases hj_lo : j < gcol + 2 * r * (t + 1) + 1
    · have hstep_C : gcol + 2 * r * (t + 1) < C := hiff_C (t + 1) (by omega)
      refine ⟨gcol + 2 * r * (t + 1), hstep_C, ?_, fun j'' h1 h2 ↦ ?_⟩
      · rw [show i - 1 = iffBaseRow c φ vi + (s' - 1) by omega,
          reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
          buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
        rw [show varCount φ (varList φ)[vi] = a from rfl]
        by_cases ht0 : t = 0
        · by_cases hd0 : d = 0
          · have hs1' : s' - 1 = a + 3 := by dsimp [s']; rw [ht0, hd0]; omega
            rw [hs1']
            simp only [show a + 3 ≠ 0 by omega, show a + 3 ≠ 1 by omega,
              show ¬a + 3 < a + 2 by omega, show a + 3 ≠ a + 2 by omega, ↓reduceIte]
            rw [getD_map_range _ hstep_C]
            rw [ht0]; simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
          · have hrem_d' : (s' - 1 - (a + 4)) / (2 * (a + 2)) = d - 1 := by
              rw [show s' - 1 - (a + 4) = (d - 1) * (2 * (a + 2)) + (2 * a + 3) by
                simp only [s', ht0]
                have : d * (2 * (a + 2)) = (d - 1) * (2 * (a + 2)) + 2 * (a + 2) := by
                  conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.succ_mul]
                omega, Nat.mul_comm (d - 1) _, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega), add_zero]
            have hrem_u' : (s' - 1 - (a + 4)) % (2 * (a + 2)) = 2 * a + 3 := by
              rw [show s' - 1 - (a + 4) = (d - 1) * (2 * (a + 2)) + (2 * a + 3) by
                simp only [s', ht0]
                have : d * (2 * (a + 2)) = (d - 1) * (2 * (a + 2)) + 2 * (a + 2) := by
                  conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.succ_mul]
                omega, Nat.mul_comm (d - 1) _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hs_ge : a + 4 ≤ s' - 1 := by
              have : 1 * (2 * (a + 2)) ≤ d * (2 * (a + 2)) := Nat.mul_le_mul_right _ (by omega)
              dsimp only [s']; omega
            simp only [show s' - 1 ≠ 0 by omega, show s' - 1 ≠ 1 by omega,
              show ¬s' - 1 < a + 2 by omega, show s' - 1 ≠ a + 2 by omega,
              show s' - 1 ≠ a + 3 by omega, hrem_d', hrem_u',
              show ¬2 * a + 3 < a + 1 by omega, show ¬2 * a + 3 < 2 * a + 3 by omega,
              ↓reduceIte]
            rw [getD_map_range _ hstep_C]
            rw [ht0]; simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
        · have hrem_d' : (s' - 1 - (a + 4)) / (2 * (a + 2)) = d := by
            rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (t - 1) by omega,
              Nat.mul_comm d _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
              add_zero]
          have hrem_u' : (s' - 1 - (a + 4)) % (2 * (a + 2)) = t - 1 := by
            rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (t - 1) by omega,
              Nat.mul_comm d _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [show s' - 1 ≠ 0 by omega, show s' - 1 ≠ 1 by omega,
            show ¬s' - 1 < a + 2 by omega, show s' - 1 ≠ a + 2 by omega,
            show s' - 1 ≠ a + 3 by omega, hrem_d', hrem_u', show t - 1 < a + 1 by omega,
            ↓reduceIte]
          rw [getD_map_range _ hstep_C]
          simp only [show t - 1 + 2 = t + 1 by omega, decide_eq_true_eq]
          split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u, ht, ↓reduceIte]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hj_ge : gcol + 2 * r * (t + 2) ≤ j := by
        rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u, ht, ↓reduceIte]
          at hwhite
        rw [getD_map_range _ hj] at hwhite
        simp only [decide_eq_true_eq] at hwhite
        split_ifs at hwhite <;> (dsimp only [gcol, bs, a] at *; omega)
      refine ⟨c0, hc0_lt, hc0_prev, fun j'' h1 h2 ↦ ?_⟩
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
        show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u, ht, ↓reduceIte]
      rw [getD_map_range _ (by omega : j'' < C)]
      simp only [decide_eq_true_eq]
      have : 2 * r * (t + 2) ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ (by omega)
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
  · set s' := a + 4 + d * (2 * (a + 2)) + (a + 1) + t
    have hrem_d : (s' - (a + 4)) / (2 * (a + 2)) = d := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + (a + 1 + t) by omega, Nat.mul_comm d _,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hrem_u : (s' - (a + 4)) % (2 * (a + 2)) = a + 1 + t := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + (a + 1 + t) by omega, Nat.mul_comm d _,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases hj_lo : j < gcol + 2 * r * t
    · by_cases ht0 : t = 0
      · refine ⟨j, hj, ?_, fun j'' h1 h2 ↦ (show j'' = j by omega) ▸ hwhite⟩
        rw [show i - 1 = iffBaseRow c φ vi + (s' - 1) by omega,
          reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
          buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
        rw [show varCount φ (varList φ)[vi] = a from rfl]
        have hrem_d' : (s' - 1 - (a + 4)) / (2 * (a + 2)) = d := by
          rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + a by omega, Nat.mul_comm d _,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem_u' : (s' - 1 - (a + 4)) % (2 * (a + 2)) = a := by
          rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + a by omega, Nat.mul_comm d _,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show s' - 1 ≠ 0 by omega, show s' - 1 ≠ 1 by omega,
          show ¬s' - 1 < a + 2 by omega, show s' - 1 ≠ a + 2 by omega,
          show s' - 1 ≠ a + 3 by omega, hrem_d', hrem_u', show a < a + 1 by omega, ↓reduceIte]
        rw [getD_map_range _ hj]
        rw [ht0] at hj_lo
        have := h2r_mul 0 (a + 1) (by omega); simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · have hstep_C : gcol + 2 * r * t - 1 < C := by
          have := hiff_C t (by omega); omega
        refine ⟨gcol + 2 * r * t - 1, hstep_C, ?_, fun j'' h1 h2 ↦ ?_⟩
        · rw [show i - 1 = iffBaseRow c φ vi + (s' - 1) by omega,
            reducedRows_band3 φ hvi
              (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
            buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
          rw [show varCount φ (varList φ)[vi] = a from rfl]
          have hrem_d' : (s' - 1 - (a + 4)) / (2 * (a + 2)) = d := by
            rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (a + t) by omega, Nat.mul_comm d _,
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hrem_u' : (s' - 1 - (a + 4)) % (2 * (a + 2)) = a + t := by
            rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (a + t) by omega, Nat.mul_comm d _,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [show s' - 1 ≠ 0 by omega, show s' - 1 ≠ 1 by omega,
            show ¬s' - 1 < a + 2 by omega, show s' - 1 ≠ a + 2 by omega,
            show s' - 1 ≠ a + 3 by omega, hrem_d', hrem_u',
            show ¬a + t < a + 1 by omega, show a + t < 2 * a + 3 by omega,
            show a + t - (a + 1) = t - 1 by omega, ↓reduceIte]
          rw [getD_map_range _ hstep_C]
          have : 2 * r * (t - 1) + 2 * r = 2 * r * t := by
            rw [show 2 * r * t = 2 * r * ((t - 1) + 1) by congr 1; omega]; ring
          simp only [decide_eq_true_eq]
          split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
        · rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
          simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
            show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
            show ¬a + 1 + t < a + 1 by omega, show a + 1 + t < 2 * a + 3 by omega,
            show a + 1 + t - (a + 1) = t by omega, ↓reduceIte]
          rw [getD_map_range _ (by omega : j'' < C)]
          simp only [decide_eq_true_eq]
          split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hj_ge : gcol + 2 * r * t + (2 * r - 1) ≤ j := by
        rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
          show ¬a + 1 + t < a + 1 by omega, show a + 1 + t < 2 * a + 3 by omega,
          show a + 1 + t - (a + 1) = t by omega, ↓reduceIte] at hwhite
        rw [getD_map_range _ hj] at hwhite
        simp only [decide_eq_true_eq] at hwhite
        split_ifs at hwhite <;> (dsimp only [gcol, bs, a] at *; omega)
      refine ⟨c0, hc0_lt, hc0_prev, fun j'' h1 h2 ↦ ?_⟩
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
        show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
        show ¬a + 1 + t < a + 1 by omega, show a + 1 + t < 2 * a + 3 by omega,
        show a + 1 + t - (a + 1) = t by omega, ↓reduceIte]
      rw [getD_map_range _ (by omega : j'' < C)]
      simp only [decide_eq_true_eq]
      have h1' : 2 * r * (t + 1) ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ (by omega)
      have h2' : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
  · set s' := a + 4 + d * (2 * (a + 2)) + 2 * a + 3
    have hrem_d : (s' - (a + 4)) / (2 * (a + 2)) = d := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + (2 * a + 3) by omega, Nat.mul_comm d _,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hrem_u : (s' - (a + 4)) % (2 * (a + 2)) = 2 * a + 3 := by
      rw [show s' - (a + 4) = d * (2 * (a + 2)) + (2 * a + 3) by omega, Nat.mul_comm d _,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases hj_lo : j ≤ gcol
    · have hgcol_C : gcol < C := by have := hiff_C 0 (by omega); omega
      refine ⟨gcol, hgcol_C, ?_, fun j'' h1 h2 ↦ ?_⟩
      · rw [show i - 1 = iffBaseRow c φ vi + (s' - 1) by omega,
          reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
          buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
        rw [show varCount φ (varList φ)[vi] = a from rfl]
        have hrem_d' : (s' - 1 - (a + 4)) / (2 * (a + 2)) = d := by
          rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (2 * a + 2) by omega,
            Nat.mul_comm d _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            add_zero]
        have hrem_u' : (s' - 1 - (a + 4)) % (2 * (a + 2)) = 2 * a + 2 := by
          rw [show s' - 1 - (a + 4) = d * (2 * (a + 2)) + (2 * a + 2) by omega,
            Nat.mul_comm d _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show s' - 1 ≠ 0 by omega, show s' - 1 ≠ 1 by omega,
          show ¬s' - 1 < a + 2 by omega, show s' - 1 ≠ a + 2 by omega,
          show s' - 1 ≠ a + 3 by omega, hrem_d', hrem_u',
          show ¬2 * a + 2 < a + 1 by omega, show 2 * a + 2 < 2 * a + 3 by omega,
          show 2 * a + 2 - (a + 1) = a + 1 by omega, ↓reduceIte]
        rw [getD_map_range _ hgcol_C]
        have := h2r_mul 0 (a + 1) (by omega); simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
          show ¬2 * a + 3 < a + 1 by omega, show ¬2 * a + 3 < 2 * a + 3 by omega, ↓reduceIte]
        rw [getD_map_range _ (by omega : j'' < C)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hj_ge : gcol + 2 * r ≤ j := by
        rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
          show ¬2 * a + 3 < a + 1 by omega, show ¬2 * a + 3 < 2 * a + 3 by omega, ↓reduceIte]
          at hwhite
        rw [getD_map_range _ hj] at hwhite
        simp only [decide_eq_true_eq] at hwhite
        split_ifs at hwhite; dsimp only [gcol, bs, a] at *; omega
      refine ⟨c0, hc0_lt, hc0_prev, fun j'' h1 h2 ↦ ?_⟩
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬s' < a + 2 by omega,
        show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, hrem_d, hrem_u,
        show ¬2 * a + 3 < a + 1 by omega, show ¬2 * a + 3 < 2 * a + 3 by omega, ↓reduceIte]
      rw [getD_map_range _ (by omega : j'' < C)]
      simp only [decide_eq_true_eq]
      have := h2r_mul 1 (a + 2) (by omega)
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)

private lemma white_step_band3_core {c r : ℕ} (hr : 0 < r) {φ : CNF ℕ}
    {i j vi s c0 : ℕ} (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi])))
    (hi_eq : i = iffBaseRow c φ vi + s)
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hwhite : ((reducedRows c r φ).getD i []).getD j 0 = 0)
    (hc0_lt : c0 < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hc0_prev : ((reducedRows c r φ).getD (i - 1) []).getD c0 0 = 0)
    (hiff_c0 : 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2) ≤ c0)
    (hj_right : j < 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2))
    (hiff_C : ∀ t ≤ varCount φ ((varList φ)[vi]) + 2,
      2 * r * gateBlockStart φ vi + 2 * r * t <
        4 * r * (3 * φ.length + (varList φ).length + 1))
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∃ w < 4 * r * (3 * φ.length + (varList φ).length + 1),
      ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
      ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
        ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set C := 4 * r * (3 * N + M + 1)
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi; set gcol := 2 * r * bs
  have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
  have hcore_or_fill :
      (∃ t < a, s = 2 + t) ∨ s = a + 2 ∨ s = a + 3 ∨
      (∃ d < c - 1, ∃ t < a + 1, s = (a + 4) + d * (2 * (a + 2)) + t) ∨
      (∃ d < c - 1, ∃ t < a + 2, s = (a + 4) + d * (2 * (a + 2)) + (a + 1) + t) ∨
      (∃ d < c - 1, s = (a + 4) + d * (2 * (a + 2)) + 2 * a + 3) := by
    by_cases hlt_c : s < a + 4
    · by_cases hlt_v : s < a + 2
      · left; exact ⟨s - 2, by omega, by omega⟩
      · by_cases hpa : s = a + 2
        · right; left; exact hpa
        · right; right; left; omega
    · right; right; right
      set rem := s - (a + 4); set K := 2 * (a + 2)
      set d := rem / K; set u := rem % K
      have hd : d < c - 1 := by
        simp only [iffGateRowCount_eq] at hs
        have hrem_lt : rem < K * (c - 1) := by dsimp [rem, K]; rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul hrem_lt
      have hu : u < K := Nat.mod_lt _ (by omega)
      have hs_eq : s = (a + 4) + d * K + u := by
        have hdm := Nat.div_add_mod rem K; change K * d + u = rem at hdm
        rw [Nat.mul_comm] at hdm; omega
      by_cases hu1 : u < a + 1
      · left; exact ⟨d, hd, u, hu1, hs_eq⟩
      · by_cases hu2 : u < 2 * a + 3
        · right; left; exact ⟨d, hd, u - (a + 1), by omega, by omega⟩
        · right; right; exact ⟨d, hd, by omega⟩
  rcases hcore_or_fill with ⟨t, ht, rfl⟩ | rfl | rfl | hfill
  · by_cases hj_lo : j < gcol + 2 * r * (t + 1)
    · refine ⟨gcol, by have := hiff_C 0 (by omega); omega, ?_, fun j'' h1 h2 ↦ ?_⟩
      · rw [show i - 1 = iffBaseRow c φ vi + (1 + t) by omega,
          reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
          buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
        rw [show varCount φ (varList φ)[vi] = a from rfl]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [show 1 + 0 ≠ 0 by omega, ↓reduceIte]
          rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : gcol < C)]
          have := h2r_mul 1 (a + 2) (by omega); simp only [decide_eq_true_eq]
          split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
        · simp only [show 1 + t ≠ 0 by omega, show 1 + t ≠ 1 by omega,
            show 1 + t < a + 2 by omega, ↓reduceIte]
          rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : gcol < C)]
          have := h2r_mul 0 t (by omega); simp only [decide_eq_true_eq, show 1 + t - 1 = t by omega]
          split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
        simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega,
          show 2 + t < a + 2 by omega, ↓reduceIte]
        rw [getD_map_range _ (by have := hiff_C 0 (by omega); dsimp [gcol] at *; omega : j'' < C)]
        have := h2r_mul 0 (t + 1) (by omega)
        simp only [decide_eq_true_eq, show 2 + t - 1 = t + 1 by omega]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hj_ge : gcol + 2 * r * (t + 2) ≤ j := by
        rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
        simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega,
          show 2 + t < a + 2 by omega, ↓reduceIte] at hwhite
        rw [getD_map_range _ hj] at hwhite
        simp only [decide_eq_true_eq, show 2 + t = t + 2 by omega,
          show t + 2 - 1 = t + 1 by omega] at hwhite
        split_ifs at hwhite; dsimp only [gcol, bs, a] at *; omega
      refine ⟨c0, hc0_lt, hc0_prev, fun j'' h1 h2 ↦ ?_⟩
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega,
        show 2 + t < a + 2 by omega, ↓reduceIte]
      rw [getD_map_range _ (by omega : j'' < C)]
      simp only [decide_eq_true_eq, show 2 + t = t + 2 by omega, show t + 2 - 1 = t + 1 by omega]
      have : 2 * r * (t + 2) ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ (by omega)
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
  · have hj_lo : j < gcol + 2 * r * (a + 1) := by
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
      simp only [show a + 2 ≠ 0 by omega, show a + 2 ≠ 1 by omega,
        show ¬a + 2 < a + 2 by omega, ↓reduceIte] at hwhite
      rw [getD_map_range _ hj] at hwhite
      simp only [decide_eq_true_eq] at hwhite
      split_ifs at hwhite; dsimp only [gcol, bs, a] at *; omega
    refine ⟨gcol, by have := hiff_C 0 (by omega); omega, ?_, fun j'' h1 h2 ↦ ?_⟩
    · rw [show i - 1 = iffBaseRow c φ vi + (a + 1) by omega,
        reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
        buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
      rw [show varCount φ (varList φ)[vi] = a from rfl]
      simp only [show a + 1 ≠ 0 by omega, show a + 1 ≠ 1 by omega,
        show a + 1 < a + 2 by omega, ↓reduceIte]
      rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : gcol < C)]
      have := h2r_mul 0 a (by omega); simp only [decide_eq_true_eq, show a + 1 - 1 = a by omega]
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show a + 2 ≠ 0 by omega, show a + 2 ≠ 1 by omega,
        show ¬a + 2 < a + 2 by omega, ↓reduceIte]
      rw [getD_map_range _ (by have := hiff_C 0 (by omega); dsimp [gcol] at *; omega : j'' < C)]
      have := h2r_mul 0 (a + 1) (by omega); simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
  · by_cases hj_lo : j < gcol
    · refine ⟨j, hj, ?_, fun j'' h1 h2 ↦ (show j'' = j by omega) ▸ hwhite⟩
      rw [show i - 1 = iffBaseRow c φ vi + (a + 2) by omega,
        reducedRows_band3 φ hvi (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega),
        buildIFFGateRows_getD (by rw [iffGateRowCount_eq] at hs ⊢; dsimp only [a] at *; omega)]
      rw [show varCount φ (varList φ)[vi] = a from rfl]
      simp only [show a + 2 ≠ 0 by omega, show a + 2 ≠ 1 by omega,
        show ¬a + 2 < a + 2 by omega, ↓reduceIte]
      rw [getD_map_range _ hj]
      simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hj_ge : gcol + (2 * r - 1) ≤ j := by
        rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hwhite
        simp only [show a + 3 ≠ 0 by omega, show a + 3 ≠ 1 by omega,
          show ¬a + 3 < a + 2 by omega, show a + 3 ≠ a + 2 by omega, ↓reduceIte] at hwhite
        rw [getD_map_range _ hj] at hwhite
        simp only [decide_eq_true_eq] at hwhite
        split_ifs at hwhite; dsimp only [gcol, bs, a] at *; omega
      refine ⟨c0, hc0_lt, hc0_prev, fun j'' h1 h2 ↦ ?_⟩
      rw [hi_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
      simp only [show a + 3 ≠ 0 by omega, show a + 3 ≠ 1 by omega,
        show ¬a + 3 < a + 2 by omega, show a + 3 ≠ a + 2 by omega, ↓reduceIte]
      rw [getD_map_range _ (by omega : j'' < C)]
      simp only [decide_eq_true_eq]
      have := h2r_mul 1 (a + 2) (by omega)
      split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
  · exact white_step_band3_filler hr hvi hs hi_eq hj hwhite hc0_lt hc0_prev hiff_c0 hiff_C hfill


lemma white_step_band3 {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) {i j : ℕ}
    (hi_lo : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i)
    (hi_hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hwhite : ((reducedRows c r φ).getD i []).getD j 0 = 0) :
    ∃ w < 4 * r * (3 * φ.length + (varList φ).length + 1),
      ((reducedRows c r φ).getD (i - 1) []).getD w 0 = 0 ∧
      ∀ j'', min j w ≤ j'' → j'' ≤ max j w →
        ((reducedRows c r φ).getD i []).getD j'' 0 = 0 := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
  set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
  obtain ⟨(hC_eq : C = c0 + 4 * r), _, (hc0_lt : c0 < C), _⟩ := white_step_col_bounds hr hN
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hidx_lt : i - (4 * c + 9 * N + 6 * (c - 1) * N) <
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
    dsimp [R, N, M] at hi_lo hi_hi ⊢; zify [hc1, hi_lo] at hi_hi ⊢; linarith
  obtain ⟨vi, hvi, s, hs, hdec⟩ :=
    exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
  have hi_eq : i = iffBaseRow c φ vi + s := by
    dsimp only [N] at hi_lo hdec ⊢; simp only [iffBaseRow_eq] at hi_lo hdec ⊢; omega
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi
  set gcol := 2 * r * bs
  have hle_b := gateBlockStart_add_le hvi
  have hiff_cIFF : ∀ t, t ≤ a + 2 → gcol + 2 * r * t ≤ cIFF := fun t ht ↦ by
    have h1 : gcol + 2 * r * t = 2 * r * (bs + t) := by dsimp [gcol]; ring
    rw [h1, hcIFF_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hiff_C : ∀ t, t ≤ a + 2 → gcol + 2 * r * t < C := fun t ht ↦ by
    have := hiff_cIFF t ht; omega
  have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
  have hrow_prev_white_outside_gate :
      s = 0 → ∀ j' < C, gcol ≤ j' → j' < cIFF →
      ((reducedRows c r φ).getD (i - 1) []).getD j' 0 = 0 := by
    intro hs0 j' hj'1 hj'2 hj'3
    by_cases hvi0 : vi = 0
    · have hi_prev : i - 1 = 4 * c + 9 * N + 6 * (c - 1) * N - 1 := by
        rw [hi_eq, hs0, hvi0]; simp [iffBaseRow_eq, N]
      by_cases hc1 : c = 1
      · rw [show i - 1 = 4 * c + 9 * (N - 1) + 8 by rw [hi_prev, hc1]; omega,
          reducedRows_band1 φ (by omega) (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'1]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · rw [show i - 1 = 4 * c + 9 * N + 6 * ((c - 2) * N + (N - 1)) + 5 by
            have hsub : (c - 2) * N + (N - 1) + 1 = (c - 1) * N := by
              have : c - 2 + 1 = c - 1 := by omega
              calc (c - 2) * N + (N - 1) + 1 = (c - 2) * N + N := by omega
                _ = (c - 2 + 1) * N := by rw [Nat.succ_mul]
                _ = (c - 1) * N := by rw [this]
            rw [Nat.mul_assoc] at hi_prev; omega,
          reducedRows_band2 φ (by omega) (by omega) (by omega)]
        simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]; rw [getD_map_range _ hj'1]
        simp only [decide_eq_true_eq]
        rw [show 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF from rfl]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · have hvi_prev : vi - 1 < M := by omega
      set a' := varCount φ ((varList φ)[vi - 1])
      have hbase_prev : iffBaseRow c φ vi = iffBaseRow c φ (vi - 1) + iffGateRowCount c a' := by
        simp only [iffBaseRow_eq]
        have htake : (varList φ).take vi = (varList φ).take (vi - 1) ++ [(varList φ)[vi - 1]] := by
          conv_lhs => rw [show vi = (vi - 1) + 1 by omega]
          exact List.take_succ_eq_append_getElem hvi_prev
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        dsimp only [a']; omega
      have hcol_prev : gateBlockStart φ (vi - 1) + (a' + 2) ≤ bs := by
        dsimp only [bs]; simp only [gateBlockStart_eq]
        have htake : (varList φ).take vi = (varList φ).take (vi - 1) ++ [(varList φ)[vi - 1]] := by
          conv_lhs => rw [show vi = (vi - 1) + 1 by omega]
          exact List.take_succ_eq_append_getElem hvi_prev
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hprev_le : ∀ t ≤ a' + 2,
          2 * r * gateBlockStart φ (vi - 1) + 2 * r * t ≤ gcol := fun t ht ↦ by
        have h1 : 2 * r * gateBlockStart φ (vi - 1) + 2 * r * t =
            2 * r * (gateBlockStart φ (vi - 1) + t) := by ring
        rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
      have hi_prev : i - 1 = iffBaseRow c φ (vi - 1) + (iffGateRowCount c a' - 1) := by
        have : 0 < iffGateRowCount c a' := by simp only [iffGateRowCount_eq]; omega
        omega
      rw [hi_prev, reducedRows_band3 φ hvi_prev
        (by have : 0 < iffGateRowCount c a' := by simp only [iffGateRowCount_eq]; omega
            dsimp only [a'] at *; omega)]
      set row := (buildIFFGateRows c r C (gateBlockStart φ (vi - 1)) a'
          (iffBaseRow c φ (vi - 1))).getD (iffGateRowCount c a' - 1) []
      change row.getD j' 0 = 0
      have hrow_mem : row ∈
          buildIFFGateRows c r C (gateBlockStart φ (vi - 1)) a' (iffBaseRow c φ (vi - 1)) := by
        dsimp only [row]
        rw [List.getD_eq_getElem _ _
          (by rw [(length_buildIFFGateRows ..).1]; simp only [iffGateRowCount_eq]; omega)]
        exact List.getElem_mem _
      simp only [buildIFFGateRows_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_range] at hrow_mem
      rcases hrow_mem with (((heq | heq) | ⟨t, ht, heq⟩) | (heq | heq)) |
          ⟨d, hd, ((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | heq)⟩
      · rw [heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le 1 (by omega); have := hprev_le (a' + 2) (le_refl _)
        split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le 1 (by omega); have := hprev_le (a' + 2) (le_refl _)
        split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le (t + 2) (by omega); split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le (a' + 2) (le_refl _); split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le 1 (by omega); split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le (t + 2) (by omega); split_ifs <;> first | rfl | omega
      · rw [← heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have h1' := hprev_le (t + 1) (by omega)
        have h2' : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
        split_ifs <;> first | rfl | omega
      · rw [heq, getD_map_range _ hj'1]; simp only [decide_eq_true_eq]
        have := hprev_le 1 (by omega); split_ifs <;> first | rfl | omega
  by_cases hj_right : gcol + 2 * r * (a + 2) ≤ j
  · refine ⟨c0, hc0_lt, reducedRows_col_c0_white hc hr h3 hN (by
      have : 4 * c + 9 * N + 6 * (c - 1) * N ≤ iffBaseRow c φ vi := by
        dsimp only [N]; simp only [iffBaseRow_eq]; omega
      omega) (by dsimp only [R, N, M] at *; omega), fun j'' h1 h2 ↦ ?_⟩
    rw [hi_eq, reducedRows_band3 φ hvi hs]
    set row := (buildIFFGateRows c r C bs a (iffBaseRow c φ vi)).getD s []
    have hrow_mem : row ∈
        buildIFFGateRows c r C bs a (iffBaseRow c φ vi) := by
      dsimp only [row]
      rw [List.getD_eq_getElem _ _ (by rw [(length_buildIFFGateRows ..).1]; exact hs)]
      exact List.getElem_mem _
    simp only [buildIFFGateRows_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range] at hrow_mem
    have hge_t : ∀ t ≤ a + 2, gcol + 2 * r * t ≤ j'' := fun t ht ↦ by
      have : 2 * r * t ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ ht
      have := hiff_cIFF (a + 2) (le_refl _); omega
    have hj''_lt : j'' < C := by omega
    rcases hrow_mem with (((heq | heq) | ⟨t, ht, heq⟩) | (heq | heq)) |
        ⟨d, hd, ((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | heq)⟩
    · rw [heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t 1 (by omega); have := hge_t (a + 2) (le_refl _)
      split_ifs <;> first | rfl | omega
    · rw [heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t 1 (by omega); have := hge_t (a + 2) (le_refl _)
      split_ifs <;> first | rfl | omega
    · rw [← heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t (t + 2) (by omega); split_ifs <;> first | rfl | omega
    · rw [heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t (a + 2) (le_refl _); split_ifs <;> first | rfl | omega
    · rw [heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t 1 (by omega); split_ifs <;> first | rfl | omega
    · rw [← heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t (t + 2) (by omega); split_ifs <;> first | rfl | omega
    · rw [← heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have h1' := hge_t (t + 1) (by omega)
      have h2' : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
      split_ifs <;> first | rfl | omega
    · rw [heq, getD_map_range _ hj''_lt]; simp only [decide_eq_true_eq]
      have := hge_t 1 (by omega); split_ifs <;> first | rfl | omega
  · by_cases hs0 : s = 0
    · by_cases hj_lo : j < gcol + (2 * r - 1)
      · refine ⟨gcol, by have := hiff_C 0 (by omega); omega,
          hrow_prev_white_outside_gate hs0 gcol (by have := hiff_C 0 (by omega); omega)
            (le_refl _) (by have := hiff_cIFF 1 (by omega); omega), fun j'' h1 h2 ↦ ?_⟩
        rw [hi_eq, hs0, reducedRows_band3 φ hvi (by rw [← hs0]; exact hs)]
        simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero]
        rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : j'' < C)]
        have := h2r_mul 1 (a + 1) (by omega)
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · have hj_mid : gcol + 2 * r ≤ j ∧ j < gcol + 2 * r * (a + 1) := by
          rw [hi_eq, hs0, reducedRows_band3 φ hvi (by rw [← hs0]; exact hs)] at hwhite
          simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero] at hwhite
          rw [getD_map_range _ hj] at hwhite
          simp only [decide_eq_true_eq] at hwhite
          split_ifs at hwhite <;> (dsimp only [gcol, bs, a] at *; omega)
        refine ⟨gcol + 2 * r, by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega,
          hrow_prev_white_outside_gate hs0 (gcol + 2 * r)
            (by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega) (by omega)
            (by have := hiff_cIFF (a + 2) (le_refl _); have := h2r_mul 1 (a + 2) (by omega);
                dsimp [gcol] at *; omega), fun j'' h1 h2 ↦ ?_⟩
        rw [hi_eq, hs0, reducedRows_band3 φ hvi (by rw [← hs0]; exact hs)]
        simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero]
        rw [getD_map_range _ (by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega : j'' < C)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
    · by_cases hs1 : s = 1
      · by_cases hj_lo : j ≤ gcol
        · refine ⟨gcol, by have := hiff_C 0 (by omega); omega, ?_, fun j'' h1 h2 ↦ ?_⟩
          · rw [show i - 1 = iffBaseRow c φ vi + 0 by omega,
              reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)]
            simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero]
            rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : gcol < C)]
            have := h2r_mul 1 (a + 1) (by omega); simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
          · rw [hi_eq, hs1, reducedRows_band3 φ hvi (by rw [← hs1]; exact hs)]
            simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ, getD_zero]
            rw [getD_map_range _ (by have := hiff_C 0 (by omega); omega : j'' < C)]
            have := h2r_mul 1 (a + 2) (by omega); simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
        · have hj_mid : gcol + 2 * r ≤ j ∧ j < gcol + 2 * r * (a + 2) - 1 := by
            rw [hi_eq, hs1, reducedRows_band3 φ hvi (by rw [← hs1]; exact hs)] at hwhite
            simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ, getD_zero]
              at hwhite
            rw [getD_map_range _ hj] at hwhite
            simp only [decide_eq_true_eq] at hwhite
            split_ifs at hwhite <;> (dsimp only [gcol, bs, a] at *; omega)
          refine ⟨gcol + 2 * r, by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega, ?_,
            fun j'' h1 h2 ↦ ?_⟩
          · rw [show i - 1 = iffBaseRow c φ vi + 0 by omega,
              reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)]
            simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero]
            rw [getD_map_range _
              (by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega : gcol + 2 * r < C)]
            have := h2r_mul 1 (a + 1) (by omega); simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
          · rw [hi_eq, hs1, reducedRows_band3 φ hvi (by rw [← hs1]; exact hs)]
            simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ, getD_zero]
            rw [getD_map_range _
              (by have := hiff_C 1 (by omega); dsimp [gcol] at *; omega : j'' < C)]
            simp only [decide_eq_true_eq]
            split_ifs <;> first | rfl | (dsimp only [gcol, bs, a] at *; omega)
      · exact white_step_band3_core hr hvi hs hi_eq hj hwhite hc0_lt
          (reducedRows_col_c0_white hc hr h3 hN (by
            have : 4 * c + 9 * N + 6 * (c - 1) * N ≤ iffBaseRow c φ vi := by
              dsimp only [N]; simp only [iffBaseRow_eq]; omega
            omega) (by dsimp only [R, N, M] at *; omega))
          (hiff_cIFF (a + 2) (le_refl _) |>.trans (by omega))
          (by dsimp [gcol, bs, a] at *; omega) hiff_C hs0 hs1

end Papers.arxiv_2411_02251
