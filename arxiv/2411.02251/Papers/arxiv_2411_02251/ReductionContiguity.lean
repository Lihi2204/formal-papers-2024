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

public import Papers.arxiv_2411_02251.ReductionWhiteContiguity

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Park Contiguity of the $(c, r)$-Tree Reduction

Proves `reduceExactThreeSAT_isContiguous`: every park of `reduceExactThreeSAT c r φ` — including
the white border park — induces a connected subgraph of the $4$-neighbor grid graph for all
positive `c, r`.

## Main results

- `Papers.arxiv_2411_02251.reduceExactThreeSAT_isContiguous`: grid-contiguity of every reduced
  puzzle.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

private lemma nonwhite_band1_connected {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    {R C : ℕ} (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1))
    (park : Square R C → Fin R)
    (hpark_eq : ∀ p, (park p).val = ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0)
    (hbounds : ∀ p, (park p).val ≠ 0 →
      ∀ q < φ.length, 4 * c + 9 * q ≤ (park p).val → (park p).val < 4 * c + 9 * q + 9 →
        4 * c + 9 * q ≤ p.1.val ∧ p.1.val < 4 * c + 9 * q + 9)
    {k : Fin R}
    (hk1 : ¬k.val < 4 * c) (hk2 : k.val < 4 * c + 9 * φ.length) :
    ((gridGraph R C).induce {p | park p = k}).Connected := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hC_eq : C = c0 + 4 * r := by rw [hC]; dsimp [c0, cIFF]; ring
  have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
  have h2r_le_cIFF : ∀ x, x ≤ totalIFFBlocks φ → 2 * r * x ≤ cIFF := fun x h ↦ by
    rw [hcIFF_eq]; exact Nat.mul_le_mul_left _ h
  have h2r_le_C : ∀ x, x ≤ totalIFFBlocks φ → 2 * r * x ≤ C := fun x h ↦ by
    have := h2r_le_cIFF x h; omega
  have hgcol_C : ∀ q' < φ.length, cIFF + 6 * r * q' + 6 * r ≤ C := fun q' hq' ↦ by
    have h1 : 6 * r * q' + 6 * r ≤ 6 * r * φ.length := by nlinarith
    omega
  have hR_or : 4 * c + 9 * φ.length ≤ R := by rw [hR]; nlinarith
  let q := (k.val - 4 * c) / 9; let s := (k.val - 4 * c) % 9
  have hq : q < φ.length := by dsimp only [q]; omega
  have hs : s < 9 := by dsimp only [s]; omega
  have hk_eq : k.val = 4 * c + 9 * q + s := by dsimp only [q, s]; omega
  have hspec := clauseSpec_bounds h3 hq
  set b0 := (clauseSpec φ q).1.1; set b1 := (clauseSpec φ q).2.1.1
  set b2 := (clauseSpec φ q).2.2.1; set gcol := cIFF + 6 * r * q
  have hb1_gcol : 2 * r * (b1 + 1) ≤ gcol := by
    have := h2r_le_cIFF (b1 + 1) (by omega); dsimp only [gcol]; omega
  have hb2_gcol : 2 * r * (b2 + 1) ≤ gcol := by
    have := h2r_le_cIFF (b2 + 1) (by omega); dsimp only [gcol]; omega
  have hor_row : ∀ p : Square R C, park p = k →
      4 * c + 9 * q ≤ p.1.val ∧ p.1.val < 4 * c + 9 * q + 9 :=
    fun p hp ↦ hbounds p (by have := congrArg Fin.val hp; omega) q hq
      (by have := congrArg Fin.val hp; omega) (by have := congrArg Fin.val hp; omega)
  have hor_other : ∀ s' < 9, ∀ j : Fin C,
      let v := ((reducedRows c r φ).getD (4 * c + 9 * q + s') []).getD j.val 0
      v = 0 ∨
      (v = 4 * c + 9 * q ∧ (s' = 0 ∨ s' = 1)) ∨
      (v = 4 * c + 9 * q + 1 ∧ (s' = 3 ∨ s' = 4)) ∨
      (v = 4 * c + 9 * q + 2 ∧ (s' = 6 ∨ s' = 7)) ∨
      (v = 4 * c + 9 * q + 3 ∧ s' = 1) ∨
      (v = 4 * c + 9 * q + 4 ∧ s' = 2) ∨
      (v = 4 * c + 9 * q + 5 ∧ s' = 4) ∨
      (v = 4 * c + 9 * q + 6 ∧ s' = 5) ∨
      (v = 4 * c + 9 * q + 7 ∧ s' = 7) ∨
      (v = 4 * c + 9 * q + 8 ∧ s' = 8) := by
    intro s' hs' j
    dsimp only
    rw [reducedRows_band1 φ hq hs']
    have hs'_cases : s' = 0 ∨ s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨
        s' = 8 := by omega
    rcases hs'_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [buildORGateRows_eq, getD_succ, getD_zero]
       rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
       split_ifs <;> simp)
  have hgray : ∀ (s0 L Rp : ℕ), s0 < 9 → L < Rp → Rp ≤ C →
      (∀ j : Fin C, ((reducedRows c r φ).getD (4 * c + 9 * q + s0) []).getD j.val 0 = k.val ↔
        L ≤ j.val ∧ j.val < Rp) →
      (∀ (s' : ℕ), s' < 9 → s' ≠ s0 → ∀ j : Fin C,
        ((reducedRows c r φ).getD (4 * c + 9 * q + s') []).getD j.val 0 ≠ k.val) →
      ((gridGraph R C).induce {p | park p = k}).Connected := by
    intro s0 L Rp hs0 hLR hRp hiff hother
    refine connected_of_horiz_interval park k ⟨4 * c + 9 * q + s0, by omega⟩ L Rp hLR hRp
      fun p ↦ ?_
    constructor
    · intro hp
      have hpr := hor_row p hp
      have hs' : p.1.val - (4 * c + 9 * q) < 9 := by omega
      have hpv : ((reducedRows c r φ).getD (4 * c + 9 * q + (p.1.val - (4 * c + 9 * q))) []).getD
          p.2.val 0 = k.val := by
        rw [show 4 * c + 9 * q + (p.1.val - (4 * c + 9 * q)) = p.1.val by omega, ← hpark_eq]
        exact congrArg Fin.val hp
      have heq_s : p.1.val - (4 * c + 9 * q) = s0 := by
        by_contra hne; exact hother _ hs' hne p.2 hpv
      refine ⟨Fin.ext (by dsimp only; omega), ?_⟩
      rw [heq_s] at hpv; exact (hiff p.2).mp hpv
    · rintro ⟨hp1, h1, h2⟩
      apply Fin.ext; rw [hpark_eq, hp1]; exact (hiff p.2).mpr ⟨h1, h2⟩
  have hcomb : ∀ (s0 L Rp : ℕ), s0 + 1 < 9 → L < Rp → Rp ≤ C →
      (∀ j : Fin C, ((reducedRows c r φ).getD (4 * c + 9 * q + (s0 + 1)) []).getD j.val 0 =
        k.val ↔ L ≤ j.val ∧ j.val < Rp) →
      (∀ j : Fin C, ((reducedRows c r φ).getD (4 * c + 9 * q + s0) []).getD j.val 0 = k.val →
        L ≤ j.val ∧ j.val < Rp) →
      (∀ (s' : ℕ), s' < 9 → s' ≠ s0 → s' ≠ s0 + 1 → ∀ j : Fin C,
        ((reducedRows c r φ).getD (4 * c + 9 * q + s') []).getD j.val 0 ≠ k.val) →
      ((gridGraph R C).induce {p | park p = k}).Connected := by
    intro s0 L Rp hs0 hLR hRp hbot htop hother
    refine connected_of_comb park k (4 * c + 9 * q + s0) (by omega) L Rp hLR hRp
      (fun j ↦ by rw [Fin.ext_iff, hpark_eq]; exact hbot j)
      (fun j hj ↦ htop j (by
        have h := hpark_eq (⟨4 * c + 9 * q + s0, by omega⟩, j)
        dsimp only at h; rw [← h]; exact congrArg Fin.val hj))
      (fun p hp ↦ ?_)
    have hpr := hor_row p hp
    have hs' : p.1.val - (4 * c + 9 * q) < 9 := by omega
    have hpv : ((reducedRows c r φ).getD (4 * c + 9 * q + (p.1.val - (4 * c + 9 * q))) []).getD
        p.2.val 0 = k.val := by
      rw [show 4 * c + 9 * q + (p.1.val - (4 * c + 9 * q)) = p.1.val by omega, ← hpark_eq]
      exact congrArg Fin.val hp
    by_cases h1 : p.1.val - (4 * c + 9 * q) = s0
    · left; omega
    · by_cases h2 : p.1.val - (4 * c + 9 * q) = s0 + 1
      · right; omega
      · exact absurd hpv (hother _ hs' h1 h2 p.2)
  have htooth_bounds : ∀ b odd j, inTooth r b odd j = true →
      2 * r * b ≤ j ∧ j < 2 * r * (b + 1) := by
    intro b odd j h
    simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h2r : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
    rcases h with ⟨s', hs', rfl⟩; split_ifs <;> omega
  have hfold : 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF := rfl
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5 | hs6 | hs7 | hs8
  · refine hcomb 0 (2 * r * b0) (2 * r * (b1 + 1)) (by omega)
      (by have := h2r_mul b0 (b1 + 1) (by omega); omega) (h2r_le_C (b1 + 1) (by omega))
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b0, b1, gcol] at *; split_ifs <;> omega)
      (fun j hj ↦ by
        rw [reducedRows_band1 φ hq (by omega)] at hj
        simp only [buildORGateRows_eq, getD_zero] at hj
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)] at hj
        split_ifs at hj with hc'
        · rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
          · simp only [inBlock_eq, decide_eq_true_eq] at hb
            have h1' : 2 * r * (b0 + 1) ≤ 2 * r * (b1 + 1) := Nat.mul_le_mul_left _ (by omega)
            have h2' : 2 * r * (b0 + 1) = 2 * r * b0 + 2 * r := by ring
            dsimp only [b0, b1] at h1' h2' ⊢; omega
          · have := htooth_bounds _ _ _ ht
            have : 2 * r * b0 ≤ 2 * r * b1 := Nat.mul_le_mul_left _ (by omega)
            dsimp only [b0, b1] at *; omega
        · omega)
      (fun s' hs' h0 h1 j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hcomb 3 (2 * r * b1) (2 * r * (b2 + 1)) (by omega)
      (by have := h2r_mul b1 (b2 + 1) (by omega); omega) (h2r_le_C (b2 + 1) (by omega))
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b1, b2, gcol] at *; split_ifs <;> omega)
      (fun j hj ↦ by
        rw [reducedRows_band1 φ hq (by omega)] at hj
        simp only [buildORGateRows_eq, getD_succ, getD_zero] at hj
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)] at hj
        split_ifs at hj with hc'
        · rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
          · simp only [inBlock_eq, decide_eq_true_eq] at hb
            have h1' : 2 * r * (b1 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
            have h2' : 2 * r * (b1 + 1) = 2 * r * b1 + 2 * r := by ring
            dsimp only [b1, b2] at h1' h2' ⊢; omega
          · have := htooth_bounds _ _ _ ht
            have : 2 * r * b1 ≤ 2 * r * b2 := Nat.mul_le_mul_left _ (by omega)
            dsimp only [b1, b2] at *; omega
        · omega)
      (fun s' hs' h0 h1 j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hcomb 6 (2 * r * b0) (2 * r * (b2 + 1)) (by omega)
      (by have := h2r_mul b0 (b2 + 1) (by omega); omega) (h2r_le_C (b2 + 1) (by omega))
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b0, b2, gcol] at *; split_ifs <;> omega)
      (fun j hj ↦ by
        rw [reducedRows_band1 φ hq (by omega)] at hj
        simp only [buildORGateRows_eq, getD_succ, getD_zero] at hj
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)] at hj
        split_ifs at hj with hc'
        · rcases Bool.or_eq_true _ _ |>.mp hc' with h01 | ht2
          · rcases Bool.or_eq_true _ _ |>.mp h01 with ht0 | ht1
            · have := htooth_bounds _ _ _ ht0
              have : 2 * r * (b0 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
              dsimp only [b0, b2] at *; omega
            · have := htooth_bounds _ _ _ ht1
              have : 2 * r * b0 ≤ 2 * r * b1 := Nat.mul_le_mul_left _ (by omega)
              have : 2 * r * (b1 + 1) ≤ 2 * r * (b2 + 1) := Nat.mul_le_mul_left _ (by omega)
              dsimp only [b0, b1, b2] at *; omega
          · have := htooth_bounds _ _ _ ht2
            have : 2 * r * b0 ≤ 2 * r * b2 := Nat.mul_le_mul_left _ (by omega)
            dsimp only [b0, b2] at *; omega
        · omega)
      (fun s' hs' h0 h1 j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 1 gcol (gcol + (2 * r - 1)) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b0, b1, gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 2 (gcol + 2 * r) (gcol + 2 * r + (2 * r - 1)) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 4 (gcol + 4 * r) (gcol + 4 * r + (2 * r - 1)) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b1, b2, gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 5 (gcol + 1) (gcol + 2 * r) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 7 (gcol + 2 * r + 1) (gcol + 4 * r) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [b0, b2, gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
  · refine hgray 8 (gcol + 4 * r + 1) (gcol + 6 * r) (by omega) (by omega)
      (by have := hgcol_C q hq; omega)
      (fun j ↦ by
        rw [reducedRows_band1 φ hq (by omega)]
        simp only [buildORGateRows_eq, getD_succ, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq, hfold]
        dsimp only [gcol] at *; split_ifs <;> omega)
      (fun s' hs' hne j hv ↦ by
        rcases hor_other s' hs' j with h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
          ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)

private lemma nonwhite_band2_connected {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (hN : 0 < φ.length)
    {R C : ℕ} (hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1))
    (park : Square R C → Fin R)
    (hpark_eq : ∀ p, (park p).val = ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0)
    (hbounds : ∀ p, (park p).val ≠ 0 →
      ∀ d < c - 1, ∀ q < φ.length, ∀ s < 6,
        (park p).val = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s →
        p.1.val = (park p).val)
    {k : Fin R}
    (hk0 : k.val ≠ 0) (hk2 : ¬k.val < 4 * c + 9 * φ.length)
    (hk3 : k.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) :
    ((gridGraph R C).induce {p | park p = k}).Connected := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hC_eq : C = c0 + 4 * r := by rw [hC]; dsimp [c0, cIFF]; ring
  have hgcol_C : ∀ q' < φ.length, cIFF + 6 * r * q' + 6 * r ≤ C := fun q' hq' ↦ by
    have h1 : 6 * r * q' + 6 * r ≤ 6 * r * φ.length := by nlinarith
    omega
  let t := k.val - (4 * c + 9 * φ.length); let dq := t / 6; let s := t % 6
  have hdq : dq < (c - 1) * φ.length := by
    have ht : t < 6 * ((c - 1) * φ.length) := by rw [← Nat.mul_assoc]; dsimp only [t]; omega
    dsimp only [dq]; omega
  let d := dq / φ.length; let q := dq % φ.length
  have hd : d < c - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hq : q < φ.length := Nat.mod_lt _ hN
  have hs : s < 6 := by dsimp only [s]; omega
  have hk_eq : k.val = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s := by
    have h1 := Nat.div_add_mod dq φ.length; change φ.length * d + q = dq at h1
    rw [Nat.mul_comm] at h1; dsimp only [t, dq, s] at *; omega
  set gcol := cIFF + 6 * r * q
  have hfold : 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF := rfl
  have hgf_bar : ∀ (L Rp : ℕ), L < Rp → Rp ≤ C →
      (∀ j : Fin C, ((reducedRows c r φ).getD k.val []).getD j.val 0 = k.val ↔
        L ≤ j.val ∧ j.val < Rp) →
      ((gridGraph R C).induce {p | park p = k}).Connected := by
    intro L Rp hLR hRp hiff
    refine connected_of_horiz_interval park k k L Rp hLR hRp fun p ↦ ?_
    constructor
    · intro hp
      have hpv := congrArg Fin.val hp
      have hi_eq := hbounds p (by omega) d hd q hq s hs (hpv.trans hk_eq)
      have hk_row : p.1.val = k.val := hi_eq.trans hpv
      refine ⟨Fin.ext hk_row, ?_⟩
      rw [hpark_eq, hk_row] at hpv; exact (hiff p.2).mp hpv
    · rintro ⟨rfl, h1, h2⟩
      apply Fin.ext; rw [hpark_eq]; exact (hiff p.2).mpr ⟨h1, h2⟩
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5
  · refine hgf_bar (gcol + 2 * r + 1) (gcol + 4 * r) (by omega)
      (by have := hgcol_C q hq; omega) fun j ↦ ?_
    rw [hk_eq, hs0, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]; split_ifs <;> omega
  · refine hgf_bar (gcol + 4 * r + 1) (gcol + 6 * r) (by omega)
      (by have := hgcol_C q hq; omega) fun j ↦ ?_
    rw [hk_eq, hs1, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]
    split_ifs with hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
  · refine hgf_bar gcol (gcol + (2 * r - 1)) (by omega) (by have := hgcol_C q hq; omega)
      fun j ↦ ?_
    rw [hk_eq, hs2, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]
    split_ifs with hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
  · refine hgf_bar (gcol + 2 * r) (gcol + 2 * r + (2 * r - 1)) (by omega)
      (by have := hgcol_C q hq; omega) fun j ↦ ?_
    rw [hk_eq, hs3, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]
    split_ifs with hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
  · refine hgf_bar (gcol + 4 * r) (gcol + 4 * r + (2 * r - 1)) (by omega)
      (by have := hgcol_C q hq; omega) fun j ↦ ?_
    rw [hk_eq, hs4, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]
    split_ifs with hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
  · refine hgf_bar (gcol + 1) (gcol + 2 * r) (by omega) (by have := hgcol_C q hq; omega)
      fun j ↦ ?_
    rw [hk_eq, hs5, reducedRows_band2 φ hd hq (by omega)]
    simp only [buildGrayFillerRows_eq, getD_succ, getD_zero]
    rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
    simp only [decide_eq_true_eq, hfold]; dsimp only [gcol]
    split_ifs with hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩

private lemma nonwhite_band3_connected {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3)
    {R C : ℕ} (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1))
    (park : Square R C → Fin R)
    (hpark_eq : ∀ p, (park p).val = ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0)
    (hbounds : ∀ p, (park p).val ≠ 0 →
      ∀ (vi : ℕ) (hvi : vi < (varList φ).length),
        iffBaseRow c φ vi ≤ (park p).val →
        (park p).val < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])) →
        iffBaseRow c φ vi ≤ p.1.val ∧
          p.1.val < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])))
    {k : Fin R}
    (hk0 : k.val ≠ 0) (hk3 : ¬k.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) :
    ((gridGraph R C).induce {p | park p = k}).Connected := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hC_eq : C = c0 + 4 * r := by rw [hC]; dsimp [c0, cIFF]; ring
  have h2r_mul : ∀ x y, x < y → 2 * r * x + 2 * r ≤ 2 * r * y := fun x y h ↦ by nlinarith
  have h2r_le_C : ∀ x, x ≤ totalIFFBlocks φ → 2 * r * x ≤ C := fun x h ↦ by
    have h1 : 2 * r * x ≤ cIFF := by rw [hcIFF_eq]; exact Nat.mul_le_mul_left _ h
    omega
  have hidx_lt : k.val - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    have hk_lt : k.val < 4 * c * (3 * φ.length + (varList φ).length + 1) := hR ▸ k.isLt
    have hge : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ k.val := Nat.le_of_not_lt hk3
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc
    zify [hc1, hge] at hk_lt ⊢; linarith
  obtain ⟨vi, hvi, s, hs, hdec⟩ :=
    exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
  have hk_eq : k.val = iffBaseRow c φ vi + s := by simp only [iffBaseRow_eq] at hdec ⊢; omega
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi; set gcol := 2 * r * bs
  have hle_b := gateBlockStart_add_le hvi
  have hgate_row : ∀ p : Square R C, park p = k →
      iffBaseRow c φ vi ≤ p.1.val ∧ p.1.val < iffBaseRow c φ vi + iffGateRowCount c a :=
    fun p hp ↦ hbounds p (by have := congrArg Fin.val hp; omega) vi hvi
      (by have := congrArg Fin.val hp; omega)
      (by have := congrArg Fin.val hp; dsimp only [a] at hs; omega)
  have hself_only : ∀ (u : ℕ) (hu : u < iffGateRowCount c a), 2 ≤ u → ∀ j' < C,
      ((buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
          bs a (iffBaseRow c φ vi)).getD u []).getD j' 0 = 0 ∨
      ((buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
          bs a (iffBaseRow c φ vi)).getD u []).getD j' 0 =
        iffBaseRow c φ vi + u := by
    intro u hu hu2 j' hj'
    rw [buildIFFGateRows_getD hu]
    simp only [show u ≠ 0 by omega, show u ≠ 1 by omega, ↓reduceIte]
    have hdm := Nat.div_add_mod (u - (a + 4)) (2 * (a + 2))
    rw [Nat.mul_comm] at hdm
    have hmod : (u - (a + 4)) % (2 * (a + 2)) < 2 * (a + 2) := Nat.mod_lt _ (by omega)
    split_ifs <;> (
      rw [getD_map_range _ (by rw [← hC]; exact hj')]
      simp only [decide_eq_true_eq]
      split_ifs
      · right; omega
      · left; rfl)
  have hiff_C : ∀ t, t ≤ a + 2 → gcol + 2 * r * t ≤ C := fun t ht ↦ by
    have h1 : gcol + 2 * r * t = 2 * r * (bs + t) := by dsimp [gcol]; ring
    rw [h1]; exact h2r_le_C (bs + t) (by omega)
  have hbase_R : iffBaseRow c φ vi + iffGateRowCount c a ≤ R := by
    have hsplit : varList φ = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
      (List.take_append_drop _ _).symm
    have htake1 : (varList φ).take (vi + 1) = (varList φ).take vi ++ [(varList φ)[vi]] :=
      List.take_succ_eq_append_getElem hvi
    have hsum_le : (((varList φ).take vi).map fun v ↦ iffGateRowCount c (varCount φ v)).sum +
        iffGateRowCount c a ≤
        ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
      conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake1, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      dsimp only [a]; omega
    rw [sum_iffGateRowCount hc h3] at hsum_le
    simp only [iffBaseRow_eq]; have hc1 : 1 ≤ c := hc; zify [hc1] at hR hsum_le ⊢; linarith
  by_cases hs0 : s = 0
  · refine connected_of_comb park k (iffBaseRow c φ vi)
      (by simp only [iffGateRowCount_eq] at hbase_R; omega) (gcol + 1) (gcol + 2 * r)
      (by omega) (by have := hiff_C 1 (by omega); dsimp only [gcol] at this ⊢; omega)
      (fun j ↦ ?_) (fun j hj ↦ ?_) (fun p hp ↦ ?_)
    · rw [Fin.ext_iff, hpark_eq]; dsimp only; rw [hk_eq, hs0, add_zero]
      rw [reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)]
      simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ, getD_zero]
      rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
      simp only [decide_eq_true_eq]; dsimp only [gcol, bs, a]
      split_ifs with h1 _
      · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩
    · have hjv := congrArg Fin.val hj
      rw [hpark_eq] at hjv; dsimp only at hjv
      rw [show iffBaseRow c φ vi = iffBaseRow c φ vi + 0 from rfl,
        reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)] at hjv
      simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero] at hjv
      rw [getD_map_range _ (by rw [← hC]; exact j.isLt), hk_eq, hs0, add_zero] at hjv
      simp only [decide_eq_true_eq] at hjv
      have := h2r_mul 1 (a + 1) (by omega)
      dsimp only [gcol, bs, a] at hjv this ⊢; split_ifs at hjv <;> omega
    · have hgr := hgate_row p hp
      set s' := p.1.val - iffBaseRow c φ vi
      have hs' : s' < iffGateRowCount c a := by omega
      have hpv : ((buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
            bs a (iffBaseRow c φ vi)).getD s' []).getD p.2.val 0 =
          iffBaseRow c φ vi := by
        rw [← reducedRows_band3 φ hvi hs', show iffBaseRow c φ vi + s' = p.1.val by omega,
          ← hpark_eq, show iffBaseRow c φ vi = k.val by omega]
        exact congrArg Fin.val hp
      by_cases h01 : s' = 0 ∨ s' = 1
      · rcases h01 with h0' | h1' <;> [left; right] <;> omega
      · rcases hself_only s' hs' (by omega) p.2.val p.2.isLt with h' | h' <;> omega
  · by_cases hs1 : s = 1
    · refine connected_of_comb_top park k (iffBaseRow c φ vi)
        (by simp only [iffGateRowCount_eq] at hbase_R; omega)
        (gcol + 2 * r * (a + 1)) (gcol + 2 * r * (a + 2))
        (by have := h2r_mul (a + 1) (a + 2) (by omega); omega) (hiff_C (a + 2) (le_refl _))
        (fun j ↦ ?_) (fun j hj ↦ ?_) (fun p hp ↦ ?_)
      · rw [Fin.ext_iff, hpark_eq]; dsimp only; rw [hk_eq, hs1]
        rw [show iffBaseRow c φ vi = iffBaseRow c φ vi + 0 from rfl,
          reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)]
        simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq]
        have hdisj := h2r_mul 1 (a + 1) (by omega)
        dsimp only [gcol, bs, a] at hdisj ⊢
        split_ifs with h1 h2
        · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h h2⟩
      · have hjv := congrArg Fin.val hj
        rw [hpark_eq] at hjv; dsimp only at hjv
        rw [reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega)] at hjv
        simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ,
          getD_zero] at hjv
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt), hk_eq, hs1] at hjv
        simp only [decide_eq_true_eq] at hjv
        have := h2r_mul (a + 1) (a + 2) (by omega)
        dsimp only [gcol, bs, a] at hjv this ⊢
        split_ifs at hjv <;> omega
      · have hgr := hgate_row p hp
        set s' := p.1.val - iffBaseRow c φ vi
        have hs' : s' < iffGateRowCount c a := by omega
        have hpv : ((buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
              bs a (iffBaseRow c φ vi)).getD s' []).getD p.2.val 0 =
            iffBaseRow c φ vi + 1 := by
          rw [← reducedRows_band3 φ hvi hs', show iffBaseRow c φ vi + s' = p.1.val by omega,
            ← hpark_eq, show iffBaseRow c φ vi + 1 = k.val by omega]
          exact congrArg Fin.val hp
        by_cases h01 : s' = 0 ∨ s' = 1
        · rcases h01 with h0' | h1' <;> [left; right] <;> omega
        · rcases hself_only s' hs' (by omega) p.2.val p.2.isLt with h' | h' <;> omega
    · have hs_bar : ∀ (L Rp : ℕ), L < Rp → Rp ≤ C →
          (∀ j : Fin C, ((reducedRows c r φ).getD k.val []).getD j.val 0 = k.val ↔
            L ≤ j.val ∧ j.val < Rp) →
          ((gridGraph R C).induce {p | park p = k}).Connected := by
        intro L Rp hLR hRp hiff
        refine connected_of_horiz_interval park k k L Rp hLR hRp fun p ↦ ?_
        constructor
        · intro hp
          have hgr := hgate_row p hp
          set s' := p.1.val - iffBaseRow c φ vi
          have hs' : s' < iffGateRowCount c a := by omega
          have hpv : ((reducedRows c r φ).getD (iffBaseRow c φ vi + s') []).getD p.2.val 0 =
              k.val := by
            rw [show iffBaseRow c φ vi + s' = p.1.val by omega, ← hpark_eq]
            exact congrArg Fin.val hp
          have heq_s : s' = s := by
            by_contra hne
            rw [reducedRows_band3 φ hvi hs'] at hpv
            by_cases h01' : s' = 0 ∨ s' = 1
            · rcases h01' with hs'0 | hs'1
              · rw [hs'0] at hpv
                simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_zero] at hpv
                rw [getD_map_range _ (by rw [← hC]; exact p.2.isLt)] at hpv
                simp only [decide_eq_true_eq] at hpv; split_ifs at hpv <;> omega
              · rw [hs'1] at hpv
                simp only [buildIFFGateRows_eq, List.cons_append, List.nil_append, getD_succ,
                  getD_zero] at hpv
                rw [getD_map_range _ (by rw [← hC]; exact p.2.isLt)] at hpv
                simp only [decide_eq_true_eq] at hpv; split_ifs at hpv <;> omega
            · rcases hself_only s' hs' (by omega) p.2.val p.2.isLt with h' | h' <;>
                (dsimp only [bs, a] at h'; omega)
          refine ⟨Fin.ext (by omega), ?_⟩
          rw [heq_s, ← hk_eq] at hpv; exact (hiff p.2).mp hpv
        · rintro ⟨rfl, h1, h2⟩
          apply Fin.ext; rw [hpark_eq]; exact (hiff p.2).mpr ⟨h1, h2⟩
      by_cases hv' : s < a + 2
      · refine hs_bar (gcol + 2 * r * (s - 1)) (gcol + 2 * r * s)
          (by have := h2r_mul (s - 1) s (by omega); omega) (hiff_C s (by omega)) fun j ↦ ?_
        rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
        simp only [hs0, hs1, hv', ↓reduceIte]
        rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
        simp only [decide_eq_true_eq]; dsimp only [gcol, bs, a]
        split_ifs with hcond
        · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
        · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hcond⟩
      · by_cases hp' : s = a + 2
        · refine hs_bar (gcol + 2 * r * (a + 1)) (gcol + 2 * r * (a + 2))
            (by have := h2r_mul (a + 1) (a + 2) (by omega); omega) (hiff_C (a + 2) (le_refl _))
            fun j ↦ ?_
          rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
          simp only [hs0, hs1, hv', ↓reduceIte]; simp only [hp', ↓reduceIte]
          rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
          simp only [decide_eq_true_eq]; dsimp only [gcol, bs, a]
          split_ifs with hcond
          · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
          · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
        · by_cases hbl' : s = a + 3
          · refine hs_bar gcol (gcol + (2 * r - 1)) (by omega)
              (by have := hiff_C 1 (by omega); dsimp only [gcol] at this ⊢; omega) fun j ↦ ?_
            rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
            simp only [hs0, hs1, hv', hp', ↓reduceIte]; simp only [hbl', ↓reduceIte]
            rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
            simp only [decide_eq_true_eq]; dsimp only [gcol, bs, a]
            split_ifs with hcond
            · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
            · exact ⟨fun h ↦ h.elim, fun h ↦ absurd h hcond⟩
          · set rem := s - (a + 4); set K := 2 * (a + 2)
            set d := rem / K; set v := rem % K
            have hd : d < c - 1 := by
              simp only [iffGateRowCount_eq] at hs
              have hrem_lt : rem < K * (c - 1) := by dsimp only [rem, K]; rw [Nat.mul_comm]; omega
              exact Nat.div_lt_of_lt_mul hrem_lt
            have hv_lt : v < K := Nat.mod_lt _ (by omega)
            have hrem : rem = d * K + v := by
              have hdm := Nat.div_add_mod rem K; change K * d + v = rem at hdm
              rw [Nat.mul_comm] at hdm; omega
            by_cases hv1 : v < a + 1
            · refine hs_bar (gcol + 2 * r * (v + 1) + 1) (gcol + 2 * r * (v + 2))
                (by have := h2r_mul (v + 1) (v + 2) (by omega); omega) (hiff_C (v + 2) (by omega))
                fun j ↦ ?_
              rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
              simp only [hs0, hs1, hv', hp', hbl', ↓reduceIte]
              have hv1' : (s - (a + 4)) % (2 * (a + 2)) < a + 1 := hv1
              simp only [hv1', ↓reduceIte]
              rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
              dsimp only [gcol, bs, a, rem, K, d, v] at *; simp only [decide_eq_true_eq]
              split_ifs with hcond
              · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
              · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hcond⟩
            · by_cases hv2 : v < 2 * a + 3
              · refine hs_bar (gcol + 2 * r * (v - (a + 1)))
                  (gcol + 2 * r * (v - (a + 1)) + (2 * r - 1)) (by omega)
                  (by
                    have h1 := hiff_C (v - (a + 1) + 1) (by omega)
                    have h2 : gcol + 2 * r * (v - (a + 1) + 1) =
                        gcol + 2 * r * (v - (a + 1)) + 2 * r := by ring
                    omega)
                  fun j ↦ ?_
                rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
                simp only [hs0, hs1, hv', hp', hbl', ↓reduceIte]
                have hv1' : ¬(s - (a + 4)) % (2 * (a + 2)) < a + 1 := hv1
                have hv2' : (s - (a + 4)) % (2 * (a + 2)) < 2 * a + 3 := hv2
                simp only [hv1', hv2', ↓reduceIte]
                rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
                dsimp only [gcol, bs, a, rem, K, d, v] at *; simp only [decide_eq_true_eq]
                split_ifs with hcond
                · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
                · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hcond⟩
              · refine hs_bar (gcol + 1) (gcol + 2 * r) (by omega)
                  (by have := hiff_C 1 (by omega); dsimp only [gcol] at this ⊢; omega) fun j ↦ ?_
                rw [hk_eq, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
                simp only [hs0, hs1, hv', hp', hbl', ↓reduceIte]
                have hv1' : ¬(s - (a + 4)) % (2 * (a + 2)) < a + 1 := hv1
                have hv2' : ¬(s - (a + 4)) % (2 * (a + 2)) < 2 * a + 3 := hv2
                simp only [hv1', hv2', ↓reduceIte]
                rw [getD_map_range _ (by rw [← hC]; exact j.isLt)]
                dsimp only [gcol, bs, a, rem, K, d, v] at *; simp only [decide_eq_true_eq]
                split_ifs with hcond
                · exact ⟨fun _ ↦ hcond, fun _ ↦ by omega⟩
                · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hcond⟩

/-- Every park of `reduceExactThreeSAT c r φ` is grid-contiguous for all positive `c, r`. -/
theorem reduceExactThreeSAT_isContiguous {c r : ℕ} (hc : 0 < c) (hr : 0 < r) (φ : CNF ℕ) :
    ((reduceExactThreeSAT c r φ).toPuzzle c r
      (reduceExactThreeSAT_isWellFormed hc hr φ)).IsContiguous := by
  simp only [reduceExactThreeSAT_eq]
  split_ifs with hsyn hemp
  · exact emptySatParksInstance_isContiguous hc hr
  · have h3 : ∀ cl ∈ φ, cl.length = 3 := by
      simpa [exact3SyntaxCheck_eq, List.all_eq_true] using hsyn
    have hN : 0 < φ.length := by
      cases φ with
      | nil => simp at hemp
      | cons _ _ => exact Nat.succ_pos _
    set N := φ.length; set M := (varList φ).length
    set cIFF := 2 * r * (3 * N + 2 * M)
    set c0 := cIFF + 6 * r * N
    set R := 4 * c * (3 * N + M + 1)
    set C := 4 * r * (3 * N + M + 1)
    have hC_eq : C = c0 + 4 * r := by dsimp [C, c0, cIFF]; ring
    set x := buildNonemptyReduced c r φ
    set hx := reduceExactThreeSAT_isWellFormed hc hr φ
    have hx_eq : x.IsWellFormed := by simpa [reduceExactThreeSAT_eq, hsyn, hemp, x] using hx
    let π := x.toPuzzle c r hx_eq
    let park : Square R C → Fin R := π.parkOf
    have hpark_eq : ∀ p : Square R C, (park p).val =
        ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
      buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
    have hbounds := fun (p : Square R C) (hk0 : (park p).val ≠ 0) ↦
      reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt (hpark_eq p).symm hk0
    have hfold : 2 * r * (3 * φ.length + 2 * (varList φ).length) = cIFF := rfl
    have hfold0 : cIFF + 6 * r * φ.length = c0 := rfl
    rw [ParksPuzzle.isContiguous_iff]
    change ∀ k : Fin R, ((gridGraph R C).induce {p : Square R C | park p = k}).Connected
    intro k
    by_cases hk0 : k.val = 0
    · have hR_pos : 0 < R := by dsimp [R]; positivity
      have hk_eq : k = ⟨0, hR_pos⟩ := Fin.ext hk0
      subst hk_eq
      refine connected_of_row_step (by dsimp [R]; positivity) (by dsimp [C]; positivity)
        park ⟨0, hR_pos⟩ (fun j ↦ ?_) fun i hi j hwhite ↦ ?_
      · apply Fin.ext
        rw [hpark_eq]; dsimp only; rw [reducedRows_band0 φ (by omega)]
        simp only [decide_true, ↓reduceIte]; rw [getD_map_range _ j.isLt]
      · have hwhite_val : ((reducedRows c r φ).getD i.val []).getD j.val 0 = 0 :=
          (hpark_eq (i, j)).symm.trans (congrArg Fin.val hwhite)
        have mk_step :
            (∃ w < C, ((reducedRows c r φ).getD (i.val - 1) []).getD w 0 = 0 ∧
              ∀ j'', min j.val w ≤ j'' → j'' ≤ max j.val w →
                ((reducedRows c r φ).getD i.val []).getD j'' 0 = 0) →
            ∃ w : Fin C, park (⟨i.val - 1, by omega⟩, w) = ⟨0, hR_pos⟩ ∧
              ∀ j'' : Fin C, min j.val w.val ≤ j''.val → j''.val ≤ max j.val w.val →
                park (i, j'') = ⟨0, hR_pos⟩ := by
          rintro ⟨w, hw, hup, hhor⟩
          exact ⟨⟨w, hw⟩, Fin.ext (by rw [hpark_eq]; exact hup), fun j'' h1 h2 ↦
            Fin.ext (by rw [hpark_eq]; exact hhor j''.val h1 h2)⟩
        by_cases h0 : i.val < 4 * c
        · refine mk_step ⟨j.val, j.isLt, ?_, fun j'' h1 h2 ↦ (show j'' = j.val by omega) ▸
            hwhite_val⟩
          rw [reducedRows_band0 φ (by omega)]
          have hjc0 : j.val < c0 := by
            rw [reducedRows_band0 φ h0] at hwhite_val
            simp only [show i.val ≠ 0 by omega, decide_false, Bool.false_eq_true,
              ↓reduceIte] at hwhite_val
            rw [getD_map_range _ j.isLt] at hwhite_val
            simp only [decide_eq_true_eq, hfold, hfold0] at hwhite_val
            split_ifs at hwhite_val <;> omega
          by_cases hi1 : i.val - 1 = 0
          · simp only [hi1, decide_true, ↓reduceIte]; rw [getD_map_range _ j.isLt]
          · simp only [hi1, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [getD_map_range _ j.isLt]; simp only [decide_eq_true_eq, hfold, hfold0]
            split_ifs <;> first | rfl | omega
        · by_cases hb1 : i.val < 4 * c + 9 * N
          · exact mk_step (white_step_band1 hc hr h3 hN (by omega) hb1 j.isLt hwhite_val)
          · by_cases hb2 : i.val < 4 * c + 9 * N + 6 * (c - 1) * N
            · exact mk_step (white_step_band2 hc hr h3 hN (by omega) hb2 j.isLt hwhite_val)
            · exact mk_step (white_step_band3 hc hr h3 hN (by dsimp only [N] at *; omega) i.isLt
                j.isLt hwhite_val)
    · by_cases hk1 : k.val < 4 * c
      · refine connected_of_horiz_interval park k k c0 C (by omega) (le_refl _) fun p ↦ ?_
        constructor
        · intro hp
          have hpv := congrArg Fin.val hp
          have hi_eq := (hbounds p (by omega)).1 (by omega)
          have hk_row : p.1.val = k.val := hi_eq.trans hpv
          refine ⟨Fin.ext hk_row, ?_, p.2.isLt⟩
          rw [hpark_eq, hk_row, reducedRows_band0 φ hk1] at hpv
          simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpv
          rw [getD_map_range _ p.2.isLt] at hpv
          simp only [decide_eq_true_eq, hfold, hfold0] at hpv
          split_ifs at hpv <;> omega
        · rintro ⟨rfl, h1, _⟩
          apply Fin.ext
          rw [hpark_eq, reducedRows_band0 φ hk1]
          simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [getD_map_range _ p.2.isLt]; simp only [decide_eq_true_eq, hfold, hfold0]
          split_ifs; rfl
      · by_cases hk2 : k.val < 4 * c + 9 * N
        · exact nonwhite_band1_connected hc hr h3 hN rfl rfl park hpark_eq
            (fun p hp ↦ (hbounds p hp).2.1) hk1 hk2
        · by_cases hk3 : k.val < 4 * c + 9 * N + 6 * (c - 1) * N
          · exact nonwhite_band2_connected hc hr hN rfl park hpark_eq
              (fun p hp ↦ (hbounds p hp).2.2.1) hk0 hk2 hk3
          · exact nonwhite_band3_connected hc hr h3 rfl rfl park hpark_eq
              (fun p hp ↦ (hbounds p hp).2.2.2) hk0 hk3
  · exact unsatParksInstance_isContiguous

end Papers.arxiv_2411_02251
