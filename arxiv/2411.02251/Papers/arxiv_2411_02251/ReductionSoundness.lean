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

public import Papers.arxiv_2411_02251.ReductionSoundnessBars

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# IFF-Gate Forcing for the $(c, r)$-Tree Parks Reduction

Proves the IFF-gate filler forcing, yellow-block last-column forcing, and variable-parity forcing
lemma (`iffGate_var_forced`) used in the soundness direction of the Karp reduction from
`ExactThreeSAT` to $(c, r)$-tree Parks (Sections 5–6 of `arXiv:2411.02251`).

## Main results

- `Papers.arxiv_2411_02251.iffGate_var_forced`: in any valid solution of
  `buildNonemptyReduced c r φ`, every IFF gate `vi` forces a consistent variable parity across
  all `a` variable blocks, blocking opposite-parity trees above Band 3.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

private lemma iffGate_block_bounds {r : ℕ} {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3)
    {vi : ℕ} (hvi : vi < (varList φ).length) :
    let a := varCount φ ((varList φ)[vi])
    let gcol := 2 * r * gateBlockStart φ vi
    0 < a ∧
    gcol + 2 * r * (a + 2) ≤ 2 * r * (3 * φ.length + 2 * (varList φ).length) ∧
    2 * r ≤ 2 * r * (a + 2) := by
  have ha_pos : 0 < varCount φ ((varList φ)[vi]) := varCount_pos_of_mem (List.getElem_mem hvi)
  refine ⟨ha_pos, ?_, Nat.le_mul_of_pos_right _ (by omega)⟩
  rw [← totalIFFBlocks_eq h3]
  calc 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2)
      = 2 * r * (gateBlockStart φ vi + (varCount φ ((varList φ)[vi]) + 2)) := by ring
    _ ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left (2 * r) (gateBlockStart_add_le hvi)

private lemma iffGate_stepB {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hwf : (buildNonemptyReduced c r φ).IsWellFormed)
    {T : Finset (Square (4 * c * (3 * φ.length + (varList φ).length + 1))
        (4 * r * (3 * φ.length + (varList φ).length + 1)))}
    (hT : ((buildNonemptyReduced c r φ).toPuzzle c r hwf).IsValidSolution T)
    (vi : ℕ) (hvi : vi < (varList φ).length) :
    let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
    let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
    let a := varCount φ ((varList φ)[vi]); let bs := gateBlockStart φ vi
    let base := iffBaseRow c φ vi
    let parkOf : Square R C → Fin R := ((buildNonemptyReduced c r φ).toPuzzle c r hwf).parkOf
    (∀ (p : Square R C) (s : ℕ), s < iffGateRowCount c a → (parkOf p).val = base + s →
      base ≤ p.1.val ∧ p.1.val < base + iffGateRowCount c a ∧ (2 ≤ s → p.1.val = base + s)) ∧
    (∀ (t : ℕ), t < a + 2 → ∀ j : Fin C,
      2 * r * (bs + t) ≤ j.val → j.val < 2 * r * (bs + t + 1) →
      (T.filter fun p ↦ p.2 = j ∧ base + (a + 4) ≤ p.1.val ∧
        p.1.val < base + iffGateRowCount c a).card = c - 1) ∧
    (∀ (t : ℕ), t < a + 2 → ∀ j : Fin C,
      2 * r * (bs + t) ≤ j.val → j.val < 2 * r * (bs + t + 1) →
      ∀ p₁ p₂ : Square R C, p₁ ∈ T → p₂ ∈ T → p₁.2 = j → p₂.2 = j →
        ¬ (base + (a + 4) ≤ p₁.1.val ∧ p₁.1.val < base + iffGateRowCount c a) →
        ¬ (base + (a + 4) ≤ p₂.1.val ∧ p₂.1.val < base + iffGateRowCount c a) → p₁ = p₂) := by
  let cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
  let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
  have hcIFF_lt_C : cIFF < C := by
    have : C = cIFF + 6 * r * φ.length + 4 * r := by dsimp only [C, cIFF]; ring
    omega
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  let π := (buildNonemptyReduced c r φ).toPuzzle c r hwf
  let parkOf : Square R C → Fin R := π.parkOf
  have hcolCount : ∀ j : Fin C, (T.filter fun p ↦ p.2 = j).card = c := hT.colCount
  have hpark_eq : ∀ (p : Square R C), (parkOf p).val =
      ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
    buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
  have hsingle_row_bar := (iffGate_stepA hc hr h3 hN hwf hT).2.2.2
  let a := varCount φ ((varList φ)[vi])
  let bs := gateBlockStart φ vi; let gcol := 2 * r * bs; let base := iffBaseRow c φ vi
  obtain ⟨(ha_pos : 0 < a), (h2r_le : gcol + 2 * r * (a + 2) ≤ cIFF),
      (h2r_one : 2 * r ≤ 2 * r * (a + 2))⟩ := iffGate_block_bounds (r := r) h3 hvi
  have h2r_step : ∀ t ≤ a + 1, gcol + 2 * r * (t + 1) ≤ gcol + 2 * r * (a + 2) :=
    fun t ht ↦ by
    have := Nat.mul_le_mul_left (2 * r) (show t + 1 ≤ a + 2 by omega); omega
  have hbase_le : base + iffGateRowCount c a ≤ R := iffBaseRow_add_le hc h3 hvi
  have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ base := by
    dsimp only [base]; simp only [iffBaseRow_eq]; omega
  have hgate_park_rows : ∀ (p : Square R C) (s : ℕ), s < iffGateRowCount c a →
      (parkOf p).val = base + s →
      base ≤ p.1.val ∧ p.1.val < base + iffGateRowCount c a ∧
      (2 ≤ s → p.1.val = base + s) := by
    intro p s hs hpk
    have hband := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
      (hpark_eq p).symm (by omega)
    have hgr := hband.2.2.2 vi hvi (by dsimp only [base] at hpk; omega)
      (by dsimp only [base, a] at hpk hs ⊢; omega)
    refine ⟨hgr.1, hgr.2, fun hs2 ↦ ?_⟩
    set sp := p.1.val - base
    have hsp : sp < iffGateRowCount c a := by dsimp only [sp, base, a] at hgr ⊢; omega
    have hpv := hpark_eq p
    rw [show p.1.val = base + sp by omega, reducedRows_band3 φ hvi hsp,
      buildIFFGateRows_getD hsp] at hpv
    by_cases hsp0 : sp = 0
    · simp only [hsp0, ↓reduceIte] at hpv
      rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
      split_ifs at hpv <;> omega
    · simp only [hsp0, ↓reduceIte] at hpv
      by_cases hsp1 : sp = 1
      · simp only [hsp1, ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        split_ifs at hpv <;> omega
      · simp only [hsp1, ↓reduceIte] at hpv
        have hdiv_sp :
            (sp - (a + 4)) / (2 * (a + 2)) * (2 * (a + 2)) +
              (sp - (a + 4)) % (2 * (a + 2)) = sp - (a + 4) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hu_sp : (sp - (a + 4)) % (2 * (a + 2)) < 2 * (a + 2) := Nat.mod_lt _ (by omega)
        split_ifs at hpv <;>
          (rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
           split_ifs at hpv <;> omega)
  have hfill_forced : ∀ (d : ℕ) (hd : d < c - 1),
      (∀ (t : ℕ) (ht : t < a + 1), ∀ j : Fin C,
        (⟨base + (a + 4) + d * (2 * (a + 2)) + t, by
          have hdm : d * (2 * (a + 2)) + t < (c - 1) * (2 * (a + 2)) := by
            calc d * (2 * (a + 2)) + t < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
              _ = (d + 1) * (2 * (a + 2)) := by ring
              _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
          simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T ↔
        ∃ w < r, j.val = gcol + 2 * r * (t + 1) + 2 * w + 1) ∧
      (∀ (t : ℕ) (ht : t < a + 2), ∀ j : Fin C,
        (⟨base + (a + 4) + d * (2 * (a + 2)) + (a + 1) + t, by
          have hdm : d * (2 * (a + 2)) + (a + 1) + t < (c - 1) * (2 * (a + 2)) := by
            calc d * (2 * (a + 2)) + (a + 1) + t
                < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
              _ = (d + 1) * (2 * (a + 2)) := by ring
              _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
          simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T ↔
        ∃ w < r, j.val = gcol + 2 * r * t + 2 * w) ∧
      (∀ j : Fin C,
        (⟨base + (a + 4) + d * (2 * (a + 2)) + 2 * a + 3, by
          have hdm : d * (2 * (a + 2)) + 2 * a + 3 < (c - 1) * (2 * (a + 2)) := by
            calc d * (2 * (a + 2)) + 2 * a + 3
                < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
              _ = (d + 1) * (2 * (a + 2)) := by ring
              _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
          simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T ↔
        ∃ w < r, j.val = gcol + 2 * w + 1) := by
    intro d hd
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · set s := (a + 4) + d * (2 * (a + 2)) + t
      have hs : s < iffGateRowCount c a := by
        have hdm : d * (2 * (a + 2)) + t < (c - 1) * (2 * (a + 2)) := by
          calc d * (2 * (a + 2)) + t < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
            _ = (d + 1) * (2 * (a + 2)) := by ring
            _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
        simp only [iffGateRowCount_eq]; omega
      have hrem_d : (s - (a + 4)) / (2 * (a + 2)) = d := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + t by omega, Nat.mul_comm d _,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hrem_u : (s - (a + 4)) % (2 * (a + 2)) = t := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + t by omega, Nat.mul_comm d _,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmul_t2 : 2 * r * (t + 2) = 2 * r * (t + 1) + 2 * r := by ring
      have hmul_t11 : 2 * r * (t + 1 + 1) = 2 * r * (t + 1) + 2 * r := by ring
      have hbar := hsingle_row_bar ⟨base + s, by omega⟩ ⟨base + s, by omega⟩
        (gcol + 2 * r * (t + 1) + 1) (by dsimp only; omega)
        (by have := h2r_step (t + 1) (by omega); omega)
        fun p hpk ↦ ?_
      · intro j
        have hrow_eq : (⟨base + (a + 4) + d * (2 * (a + 2)) + t, by omega⟩ : Fin R) =
            ⟨base + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrow_eq, hbar j]
        constructor <;> rintro ⟨w, hw, h⟩ <;> exact ⟨w, hw, by omega⟩
      · have hpk_v : (parkOf p).val = base + s := congrArg Fin.val hpk
        have hpi := (hgate_park_rows p s hs hpk_v).2.2 (by omega)
        refine ⟨Fin.ext hpi, ?_⟩
        have hpv := hpark_eq p
        rw [hpi, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs, hpk_v] at hpv
        simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show ¬ s < a + 2 by omega,
          show s ≠ a + 2 by omega, show s ≠ a + 3 by omega, hrem_d, hrem_u, ht,
          ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        dsimp only [base, a, gcol, bs] at *; split_ifs at hpv <;> omega
    · set s := (a + 4) + d * (2 * (a + 2)) + (a + 1) + t
      have hs : s < iffGateRowCount c a := by
        have hdm : d * (2 * (a + 2)) + (a + 1) + t < (c - 1) * (2 * (a + 2)) := by
          calc d * (2 * (a + 2)) + (a + 1) + t
              < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
            _ = (d + 1) * (2 * (a + 2)) := by ring
            _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
        simp only [iffGateRowCount_eq]; omega
      have hrem_d : (s - (a + 4)) / (2 * (a + 2)) = d := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + (a + 1 + t) by omega, Nat.mul_comm d _,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hrem_u : (s - (a + 4)) % (2 * (a + 2)) = a + 1 + t := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + (a + 1 + t) by omega, Nat.mul_comm d _,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h2r_t : gcol + 2 * r * t + 2 * r ≤ gcol + 2 * r * (a + 2) := by
        have : 2 * r * t + 2 * r = 2 * r * (t + 1) := by ring
        have := h2r_step t (by omega); omega
      have hbar := hsingle_row_bar ⟨base + s, by omega⟩ ⟨base + s, by omega⟩
        (gcol + 2 * r * t) (by dsimp only; omega) (by omega) fun p hpk ↦ ?_
      · intro j
        have hrow_eq : (⟨base + (a + 4) + d * (2 * (a + 2)) + (a + 1) + t, by omega⟩ : Fin R) =
            ⟨base + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrow_eq, hbar j]
      · have hpi := (hgate_park_rows p s hs (congrArg Fin.val hpk)).2.2 (by omega)
        refine ⟨Fin.ext hpi, ?_⟩
        have hpv := hpark_eq p
        rw [hpi, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs,
          congrArg Fin.val hpk] at hpv
        simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show ¬ s < a + 2 by omega,
          show s ≠ a + 2 by omega, show s ≠ a + 3 by omega, hrem_d, hrem_u,
          show ¬ a + 1 + t < a + 1 by omega, show a + 1 + t < 2 * a + 3 by omega,
          show a + 1 + t - (a + 1) = t by omega, ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        dsimp only [base, a, gcol, bs] at *; split_ifs at hpv <;> omega
    · set s := (a + 4) + d * (2 * (a + 2)) + 2 * a + 3
      have hs : s < iffGateRowCount c a := by
        have hdm : d * (2 * (a + 2)) + 2 * a + 3 < (c - 1) * (2 * (a + 2)) := by
          calc d * (2 * (a + 2)) + 2 * a + 3
              < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
            _ = (d + 1) * (2 * (a + 2)) := by ring
            _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
        simp only [iffGateRowCount_eq]; omega
      have hrem_d : (s - (a + 4)) / (2 * (a + 2)) = d := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + (2 * a + 3) by omega, Nat.mul_comm d _,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hrem_u : (s - (a + 4)) % (2 * (a + 2)) = 2 * a + 3 := by
        rw [show s - (a + 4) = d * (2 * (a + 2)) + (2 * a + 3) by omega, Nat.mul_comm d _,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hbar := hsingle_row_bar ⟨base + s, by omega⟩ ⟨base + s, by omega⟩
        (gcol + 1) (by dsimp only; omega) (by omega) fun p hpk ↦ ?_
      · intro j
        have hrow_eq : (⟨base + (a + 4) + d * (2 * (a + 2)) + 2 * a + 3, by omega⟩ : Fin R) =
            ⟨base + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrow_eq, hbar j]
        constructor <;> rintro ⟨w, hw, h⟩ <;> exact ⟨w, hw, by omega⟩
      · have hpk_v : (parkOf p).val = base + s := congrArg Fin.val hpk
        have hpi := (hgate_park_rows p s hs hpk_v).2.2 (by omega)
        refine ⟨Fin.ext hpi, ?_⟩
        have hpv := hpark_eq p
        rw [hpi, reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs, hpk_v] at hpv
        simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show ¬ s < a + 2 by omega,
          show s ≠ a + 2 by omega, show s ≠ a + 3 by omega, hrem_d, hrem_u,
          show ¬ 2 * a + 3 < a + 1 by omega, show ¬ 2 * a + 3 < 2 * a + 3 by omega,
          ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        dsimp only [base, a, gcol, bs] at *; split_ifs at hpv; omega
  have hcol_filler_card : ∀ (t : ℕ) (ht : t < a + 2) (j : Fin C),
      2 * r * (bs + t) ≤ j.val → j.val < 2 * r * (bs + t + 1) →
      (T.filter fun p ↦ p.2 = j ∧ base + (a + 4) ≤ p.1.val ∧
        p.1.val < base + iffGateRowCount c a).card = c - 1 := by
    intro t ht j hj1 hj2
    have hj_off1 : gcol + 2 * r * t ≤ j.val := by
      have : 2 * r * (bs + t) = gcol + 2 * r * t := by ring
      omega
    have hj_off2 : j.val < gcol + 2 * r * t + 2 * r := by
      have : 2 * r * (bs + t + 1) = gcol + 2 * r * t + 2 * r := by ring
      omega
    have h2_ev : (gcol + 2 * r * t) % 2 = 0 := by
      have : gcol + 2 * r * t = 2 * (r * bs + r * t) := by dsimp only [gcol]; ring
      omega
    have h2_gcol : gcol % 2 = 0 := by
      have : gcol = 2 * (r * bs) := by dsimp only [gcol]; ring
      omega
    let u_f : ℕ := if j.val % 2 = 0 then (a + 1) + t
      else if t = 0 then 2 * a + 3 else t - 1
    suffices hcard : (T.filter fun p ↦ p.2 = j ∧ base + (a + 4) ≤ p.1.val ∧
        p.1.val < base + iffGateRowCount c a).card =
        (Finset.univ : Finset (Fin (c - 1))).card by
      simpa using hcard
    refine Finset.card_bij
      (fun p hp ↦ (⟨(p.1.val - base - (a + 4)) / (2 * (a + 2)), by
        have h := (Finset.mem_filter.mp hp).2
        simp only [iffGateRowCount_eq] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (c - 1) (2 * (a + 2))] at h; omega)⟩ :
          Fin (c - 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁; have h2 := Finset.mem_filter.mp hp₂
      have hd_eq := congrArg Fin.val heq; dsimp only at hd_eq
      have hu_eq : ∀ p : Square R C, p ∈ T → p.2 = j → base + (a + 4) ≤ p.1.val →
          p.1.val < base + iffGateRowCount c a →
          p.1.val = base + (a + 4) +
            ((p.1.val - base - (a + 4)) / (2 * (a + 2))) * (2 * (a + 2)) + u_f := by
        intro p hpT hpj hge hlt
        set d := (p.1.val - base - (a + 4)) / (2 * (a + 2))
        set u := (p.1.val - base - (a + 4)) % (2 * (a + 2))
        have hd : d < c - 1 := by
          simp only [iffGateRowCount_eq] at hlt
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (c - 1) (2 * (a + 2))] at hlt; omega)
        have hu : u < 2 * (a + 2) := Nat.mod_lt _ (by omega)
        have hdiv : d * (2 * (a + 2)) + u = p.1.val - base - (a + 4) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hfill_d := hfill_forced d hd
        have hp_eq : p = (⟨base + (a + 4) + d * (2 * (a + 2)) + u, by
            have := p.1.isLt; omega⟩, j) :=
          Prod.ext (Fin.ext (by dsimp; omega)) hpj
        rw [hp_eq] at hpT
        by_cases hu1 : u < a + 1
        · rcases (hfill_d.1 u hu1 j).mp hpT with ⟨w, hw, h⟩
          have hne_lt : ¬ u + 1 < t := by
            intro hlt'; have := Nat.mul_le_mul_left (2 * r) (show u + 2 ≤ t by omega)
            have : 2 * r * (u + 2) = 2 * r * (u + 1) + 2 * r := by ring
            omega
          have hne_gt : ¬ t < u + 1 := by
            intro hlt'; have := Nat.mul_le_mul_left (2 * r) (show t + 1 ≤ u + 1 by omega)
            have : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
            omega
          have hpar : j.val % 2 = 1 := by
            have h2u : (gcol + 2 * r * (u + 1)) % 2 = 0 := by
              have : gcol + 2 * r * (u + 1) = 2 * (r * bs + r * (u + 1)) := by
                dsimp only [gcol]; ring
              omega
            omega
          have htpos : t ≠ 0 := by omega
          dsimp only [u_f]
          simp only [show j.val % 2 ≠ 0 by omega, htpos, ↓reduceIte]
          change p.1.val = base + (a + 4) + d * (2 * (a + 2)) + (t - 1); omega
        · by_cases hu2 : u < 2 * a + 3
          · have htmp : (⟨base + (a + 4) + d * (2 * (a + 2)) + (a + 1) + (u - (a + 1)),
                by have := p.1.isLt; omega⟩, j) ∈ T := by
              convert hpT using 2; exact Fin.ext (by dsimp; omega)
            rcases (hfill_d.2.1 (u - (a + 1)) (by omega) j).mp htmp with ⟨w, hw, h⟩
            have hne_lt : ¬ u - (a + 1) < t := by
              intro hlt'
              have := Nat.mul_le_mul_left (2 * r) (show u - (a + 1) + 1 ≤ t by omega)
              have : 2 * r * (u - (a + 1) + 1) = 2 * r * (u - (a + 1)) + 2 * r := by ring
              omega
            have hne_gt : ¬ t < u - (a + 1) := by
              intro hlt'
              have := Nat.mul_le_mul_left (2 * r) (show t + 1 ≤ u - (a + 1) by omega)
              have : 2 * r * (t + 1) = 2 * r * t + 2 * r := by ring
              omega
            have hpar : j.val % 2 = 0 := by
              have h2u : (gcol + 2 * r * (u - (a + 1))) % 2 = 0 := by
                have : gcol + 2 * r * (u - (a + 1)) = 2 * (r * bs + r * (u - (a + 1))) := by
                  dsimp only [gcol]; ring
                omega
              omega
            dsimp only [u_f]; simp only [hpar, ↓reduceIte]
            change p.1.val = base + (a + 4) + d * (2 * (a + 2)) + (a + 1 + t); omega
          · have hu_last : u = 2 * a + 3 := by omega
            have htmp : (⟨base + (a + 4) + d * (2 * (a + 2)) + 2 * a + 3,
                by have := p.1.isLt; omega⟩, j) ∈ T := by
              convert hpT using 2; exact Fin.ext (by dsimp; omega)
            rcases (hfill_d.2.2 j).mp htmp with ⟨w, hw, h⟩
            have ht0 : t = 0 := by
              by_contra hne
              have := Nat.mul_le_mul_left (2 * r) (show 1 ≤ t by omega)
              omega
            have hpar : j.val % 2 = 1 := by omega
            dsimp only [u_f]
            simp only [show j.val % 2 ≠ 0 by omega, ht0, ↓reduceIte]
            change p.1.val = base + (a + 4) + d * (2 * (a + 2)) + (2 * a + 3); omega
      have hi1 := hu_eq p₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      have hi2 := hu_eq p₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      exact Prod.ext (Fin.ext (by rw [hi1, hi2, hd_eq])) (h1.2.1.trans h2.2.1.symm)
    · intro d _
      have hfill_d := hfill_forced d.val d.isLt
      have hu_f : u_f < 2 * (a + 2) := by dsimp [u_f]; split_ifs <;> omega
      have hdm : d.val * (2 * (a + 2)) + u_f < (c - 1) * (2 * (a + 2)) := by
        calc d.val * (2 * (a + 2)) + u_f < d.val * (2 * (a + 2)) + 2 * (a + 2) := by omega
          _ = (d.val + 1) * (2 * (a + 2)) := by ring
          _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ d.isLt
      have hi_lt : base + (a + 4) + d.val * (2 * (a + 2)) + u_f < R := by
        simp only [iffGateRowCount_eq] at hbase_le; omega
      refine ⟨(⟨base + (a + 4) + d.val * (2 * (a + 2)) + u_f, hi_lt⟩, j), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨?_, trivial, by omega, by simp only [iffGateRowCount_eq]; omega⟩
        dsimp only [u_f]
        split_ifs with hev ht0
        · have hmem_b := (hfill_d.2.1 t ht j).mpr
            ⟨(j.val - (gcol + 2 * r * t)) / 2, by omega, by omega⟩
          convert hmem_b using 2; exact Fin.ext (by dsimp; omega)
        · have hmem_b := (hfill_d.2.2 j).mpr
            ⟨(j.val - gcol) / 2,
             by subst ht0; simp only [mul_zero, add_zero] at hj_off1 hj_off2; omega,
             by subst ht0; simp only [mul_zero, add_zero] at hj_off1 hj_off2; omega⟩
          convert hmem_b using 2
        · have hmul_tm1 : 2 * r * (t - 1 + 1) = 2 * r * t := by congr 1; omega
          have hmem_b := (hfill_d.1 (t - 1) (by omega) j).mpr
            ⟨(j.val - (gcol + 2 * r * t)) / 2, by omega,
             by rw [hmul_tm1]; omega⟩
          convert hmem_b using 2
      · apply Fin.ext; dsimp
        rw [show base + (a + 4) + d.val * (2 * (a + 2)) + u_f - base - (a + 4) =
            d.val * (2 * (a + 2)) + u_f by omega, Nat.mul_comm d.val _,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu_f, add_zero]
  refine ⟨hgate_park_rows, hcol_filler_card, ?_⟩
  intro t ht j hj1 hj2 p₁ p₂ hp₁ hp₂ h21 h22 hn1 hn2
  by_contra hne
  let F := T.filter fun p ↦ p.2 = j ∧ base + (a + 4) ≤ p.1.val ∧
    p.1.val < base + iffGateRowCount c a
  have hsub_c : F ∪ {p₁, p₂} ⊆ T.filter fun p ↦ p.2 = j := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hF | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2.1⟩
    · exact Finset.mem_filter.mpr ⟨hp₁, h21⟩
    · exact Finset.mem_filter.mpr ⟨hp₂, h22⟩
  have hdisj : Disjoint F {p₁, p₂} := Finset.disjoint_right.mpr fun p hp hF ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hn1 (Finset.mem_filter.mp hF).2.2
    · exact hn2 (Finset.mem_filter.mp hF).2.2
  have hle_c := Finset.card_le_card hsub_c
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hcolCount j,
    hcol_filler_card t ht j hj1 hj2] at hle_c
  omega

private lemma iffGate_yellow_last_col {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hwf : (buildNonemptyReduced c r φ).IsWellFormed)
    {T : Finset (Square (4 * c * (3 * φ.length + (varList φ).length + 1))
        (4 * r * (3 * φ.length + (varList φ).length + 1)))}
    (hT : ((buildNonemptyReduced c r φ).toPuzzle c r hwf).IsValidSolution T)
    (vi : ℕ) (hvi : vi < (varList φ).length) :
    (⟨iffBaseRow c φ vi, iffBaseRow_lt hc h3 hvi⟩,
      ⟨2 * r * gateBlockStart φ vi + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T ∨
    (⟨iffBaseRow c φ vi + 1, by
        have hle := iffBaseRow_add_le hc h3 hvi
        have := varCount_pos_of_mem (List.getElem_mem hvi)
        dsimp only [iffGateRowCount] at hle; omega⟩,
      ⟨2 * r * gateBlockStart φ vi + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T := by
  let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
  let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
  let cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  let c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hR_eq : R = 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; dsimp only [R]; zify [hc1]; ring
  have hC_eq : C = c0 + 4 * r := by dsimp only [C, c0, cIFF]; ring
  let π := (buildNonemptyReduced c r φ).toPuzzle c r hwf
  let parkOf : Square R C → Fin R := π.parkOf
  have hcolCount : ∀ j : Fin C, (T.filter fun p ↦ p.2 = j).card = c := hT.colCount
  have hpark_eq : ∀ (p : Square R C), (parkOf p).val =
      ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
    buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
  obtain ⟨hsub_bot, hno_white_col, _, hsingle_row_bar⟩ := iffGate_stepA hc hr h3 hN hwf hT
  obtain ⟨hgate_park_rows, hcol_filler_card, _⟩ := iffGate_stepB hc hr h3 hN hwf hT vi hvi
  let a := varCount φ ((varList φ)[vi])
  let bs := gateBlockStart φ vi; let gcol := 2 * r * bs; let base := iffBaseRow c φ vi
  obtain ⟨(ha_pos : 0 < a), (h2r_le : gcol + 2 * r * (a + 2) ≤ cIFF),
      (h2r_one : 2 * r ≤ 2 * r * (a + 2))⟩ := iffGate_block_bounds (r := r) h3 hvi
  have hbase_le : base + iffGateRowCount c a ≤ R := iffBaseRow_add_le hc h3 hvi
  have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ base := by
    dsimp only [base]; simp only [iffBaseRow_eq]; omega
  let jlast : Fin C := ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩
  have hfilt_ne : ((T.filter fun p ↦ p.2 = jlast) \
      (T.filter fun p ↦ p.2 = jlast ∧ base + (a + 4) ≤ p.1.val ∧
        p.1.val < base + iffGateRowCount c a)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub_f : (T.filter fun p ↦ p.2 = jlast ∧ base + (a + 4) ≤ p.1.val ∧
        p.1.val < base + iffGateRowCount c a) ⊆ T.filter fun p ↦ p.2 = jlast :=
      fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [Finset.inter_eq_left.mpr hsub_f, hcolCount jlast,
      hcol_filler_card 0 (by omega) jlast
        (by dsimp only [jlast, gcol, bs]; rw [Nat.add_zero]; omega)
        (by dsimp only [jlast, gcol, bs]
            rw [show 2 * r * (gateBlockStart φ vi + 0 + 1) =
                2 * r * gateBlockStart φ vi + 2 * r by ring]
            omega)]
    omega
  obtain ⟨p, hp⟩ := hfilt_ne
  simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hp
  rcases hp with ⟨⟨hpT, hpj⟩, hnot_fill⟩
  have hpk4 : 4 * c ≤ (parkOf p).val :=
    hno_white_col p hpT (by rw [hpj]; dsimp [jlast, gcol]; omega)
  have hpk_base : (parkOf p).val = base := by
    have hpv := hpark_eq p
    by_cases h1 : p.1.val < 4 * c + 9 * φ.length
    · exfalso
      have hge1 : 4 * c ≤ p.1.val := (hsub_bot p hpk4).1
      set q := (p.1.val - 4 * c) / 9; set s := (p.1.val - 4 * c) % 9
      have hq : q < φ.length := by omega
      have hs : s < 9 := by omega
      have hspec := clauseSpec_bounds h3 hq
      rw [show p.1.val = 4 * c + 9 * q + s by omega, reducedRows_band1 φ hq hs] at hpv
      have hno_bridge : ∀ (s0 : ℕ) (L : ℕ), s = s0 → (s0 = 1 ∨ s0 = 4 ∨ s0 = 7) →
          L + (2 * r - 1) ≤ C →
          (∀ j' : Fin C, ((buildORGateRows r C cIFF (4 * c + 9 * q) q
              (clauseSpec φ q)).getD s0 []).getD j'.val 0 =
            4 * c + 9 * q + (if s0 = 1 then 3 else if s0 = 4 then 5 else 7) ↔
            L ≤ j'.val ∧ j'.val < L + (2 * r - 1)) →
          cIFF ≤ L → False := by
        intro s0 L hs0 hs0_cases hLC hbar_or hcIFFL
        have hR9 : 4 * c + 9 * q + 9 ≤ R := by omega
        let k_g : Fin R :=
          ⟨4 * c + 9 * q + (if s0 = 1 then 3 else if s0 = 4 then 5 else 7),
           by split_ifs <;> omega⟩
        have hgt := hsingle_row_bar ⟨4 * c + 9 * q + s0, by omega⟩ k_g L
          (by dsimp only [k_g]; split_ifs <;> omega) hLC (fun p' hp' ↦ ?_)
        · have hp_on : (⟨4 * c + 9 * q + s0, by omega⟩, jlast) ∈ T := by
            convert hpT using 2 <;> [exact Fin.ext (by dsimp; omega); exact hpj.symm]
          rcases (hgt jlast).mp hp_on with ⟨w, hw, h⟩
          dsimp [jlast, gcol] at h; omega
        · have hkg_val : (parkOf p').val =
              4 * c + 9 * q + (if s0 = 1 then 3 else if s0 = 4 then 5 else 7) :=
            congrArg Fin.val hp'
          have hb' := reducedRows_color_in_band hc hr h3 hN p'.1.isLt p'.2.isLt
            (hpark_eq p').symm (by split_ifs at hkg_val <;> omega)
          have hpr' := hb'.2.1 q hq (by split_ifs at hkg_val <;> omega)
            (by split_ifs at hkg_val <;> omega)
          set sp' := p'.1.val - (4 * c + 9 * q)
          have hsp' : sp' < 9 := by omega
          have hpv' := hpark_eq p'
          rw [show p'.1.val = 4 * c + 9 * q + sp' by omega,
            reducedRows_band1 φ hq hsp', hkg_val] at hpv'
          have hsp_eq : sp' = s0 := by
            have hsp9 : sp' = 0 ∨ sp' = 1 ∨ sp' = 2 ∨ sp' = 3 ∨ sp' = 4 ∨
                sp' = 5 ∨ sp' = 6 ∨ sp' = 7 ∨ sp' = 8 := by omega
            rcases hs0_cases with rfl | rfl | rfl <;>
              (simp only [Nat.reduceEqDiff, ↓reduceIte] at hpv'
               rcases hsp9 with hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' | hsp' <;>
               (try exact hsp') <;>
               (simp only [hsp', buildORGateRows_eq, getD_succ, getD_zero] at hpv'
                rw [getD_map_range _ p'.2.isLt] at hpv'
                try simp only [decide_eq_true_eq] at hpv'
                split_ifs at hpv' <;> omega))
          refine ⟨Fin.ext (by dsimp only [sp'] at hsp_eq ⊢; omega), ?_⟩
          rw [hsp_eq] at hpv'; exact (hbar_or p'.2).mp hpv'.symm
      have hnot_occ : ∀ t_l < 3, occBlock φ q t_l ≠ bs := by
        intro t_l ht_l heq
        have hown : blockOwnerIdx φ (occBlock φ q t_l) = vi := by
          rw [heq]; exact blockOwnerIdx_eq hvi (le_refl _) (by omega)
        have hidx_v : 3 * q + t_l < φ.vars.length := by
          rw [length_vars_of_exact3 h3]; omega
        have hv_eq : φ.vars[3 * q + t_l] = ((φ.getD q []).getD t_l (0, false)).1 := by
          rw [List.getD_eq_getElem _ _ hq]; exact vars_getElem_of_exact3 h3 hq ht_l
        have hvi' : (varList φ).idxOf ((φ.getD q []).getD t_l (0, false)).1 < (varList φ).length :=
          List.idxOf_lt_length_iff.mpr
            (mem_firstVars_iff.mpr (hv_eq ▸ List.getElem_mem hidx_v))
        have hget' :
            (varList φ)[(varList φ).idxOf ((φ.getD q []).getD t_l (0, false)).1]'hvi' =
            ((φ.getD q []).getD t_l (0, false)).1 := List.getElem_idxOf hvi'
        have hown' : blockOwnerIdx φ (occBlock φ q t_l) =
            (varList φ).idxOf ((φ.getD q []).getD t_l (0, false)).1 :=
          blockOwnerIdx_eq hvi' (by rw [occBlock_eq]; dsimp only; omega) (by
            rw [occBlock_eq]; dsimp only; rw [hget']
            have hk' : (φ.vars.take (3 * q + t_l)).count
                ((φ.getD q []).getD t_l (0, false)).1 <
                varCount φ ((φ.getD q []).getD t_l (0, false)).1 := by
              rw [varCount_eq]
              conv_rhs => rw [← List.take_append_drop (3 * q + t_l) φ.vars,
                List.count_append]
              have hpos : 0 < (φ.vars.drop (3 * q + t_l)).count
                  ((φ.getD q []).getD t_l (0, false)).1 := by
                rw [List.count_pos_iff, List.mem_iff_getElem]
                exact ⟨0, by simp [hidx_v], by simp [hv_eq]⟩
              omega
            omega)
        have hvi_eq := hown'.symm.trans hown
        rw [occBlock_eq] at heq; dsimp only at heq; rw [hvi_eq] at heq; omega
      have hspec_ne : (clauseSpec φ q).1.1 ≠ bs ∧ (clauseSpec φ q).2.1.1 ≠ bs ∧
          (clauseSpec φ q).2.2.1 ≠ bs := by
        have h0' := hnot_occ 0 (by omega)
        have h1' := hnot_occ 1 (by omega)
        have h2' := hnot_occ 2 (by omega)
        simp only [clauseSpec_eq, sortTriple_eq]
        split_ifs <;> exact ⟨by omega, by omega, by omega⟩
      have hblock_p : ∀ b : ℕ, b ≠ bs →
          ¬ (2 * r * b ≤ p.2.val ∧ p.2.val < 2 * r * (b + 1)) := by
        intro b hne ⟨hb1, hb2⟩
        rw [hpj] at hb1 hb2; dsimp [jlast, gcol] at hb1 hb2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_left (2 * r) (show b + 1 ≤ bs by omega); omega
        · have := Nat.mul_le_mul_left (2 * r) (show bs + 1 ≤ b by omega)
          have : 2 * r * (bs + 1) = 2 * r * bs + 2 * r := by ring
          omega
      have hnot_tooth : ∀ (b : ℕ) (odd : Bool), b ≠ bs →
          inTooth r b odd p.2.val = false := by
        intro b hodd hne
        rw [Bool.eq_false_iff]; intro ht'
        have hb' := inBlock_of_inTooth_aux ht'
        simp only [inBlock_eq, decide_eq_true_eq] at hb'
        exact hblock_p b hne hb'
      have hmul_q : cIFF + 6 * r * q + 6 * r ≤ c0 := by
        have : 6 * r * (q + 1) ≤ 6 * r * φ.length := Nat.mul_le_mul_left (6 * r) hq
        have : 6 * r * (q + 1) = 6 * r * q + 6 * r := by ring
        omega
      have hC_ge : c0 ≤ C := by dsimp only [C, c0]; omega
      have h2r_bs_le : gcol + 2 * r ≤ cIFF := by omega
      have hs9 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
          s = 8 := by omega
      rcases hs9 with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
      · simp only [hs_eq, buildORGateRows_eq, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv
        simp only [hnot_tooth _ _ hspec_ne.2.1, Bool.or_false] at hpv
        have hnb : inBlock r (clauseSpec φ q).1.1 p.2.val = false := by
          simp [inBlock_eq, hblock_p _ hspec_ne.1]
        simp [hnb] at hpv; omega
      · refine hno_bridge 1 (cIFF + 6 * r * q) hs_eq (Or.inl rfl) (by omega)
          (fun j' ↦ ?_) (by omega)
        simp only [buildORGateRows_eq, getD_succ, getD_zero, ↓reduceIte]
        rw [getD_map_range _ j'.isLt]; simp only [decide_eq_true_eq]
        have := Nat.mul_le_mul_left (2 * r)
          (show (clauseSpec φ q).2.1.1 + 1 ≤ totalIFFBlocks φ by omega)
        rw [← hcIFF_eq] at this
        split_ifs with h1 h2
        · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd ⟨by omega, by omega⟩ h2⟩
      · simp only [hs_eq, buildORGateRows_eq, getD_succ, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        rw [hpj] at hpv; dsimp only [jlast] at hpv; split_ifs at hpv <;> omega
      · simp only [hs_eq, buildORGateRows_eq, getD_succ, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv
        simp only [hnot_tooth _ _ hspec_ne.2.2, Bool.or_false] at hpv
        have hnb : inBlock r (clauseSpec φ q).2.1.1 p.2.val = false := by
          simp [inBlock_eq, hblock_p _ hspec_ne.2.1]
        simp [hnb] at hpv; omega
      · refine hno_bridge 4 (cIFF + 6 * r * q + 4 * r) hs_eq (Or.inr (Or.inl rfl))
          (by omega) (fun j' ↦ ?_) (by omega)
        simp only [buildORGateRows_eq, getD_succ, getD_zero, Nat.reduceEqDiff, ↓reduceIte]
        rw [getD_map_range _ j'.isLt]; simp only [decide_eq_true_eq]
        have := Nat.mul_le_mul_left (2 * r)
          (show (clauseSpec φ q).2.2.1 + 1 ≤ totalIFFBlocks φ by omega)
        rw [← hcIFF_eq] at this
        split_ifs with h1 h2
        · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd ⟨by omega, by omega⟩ h2⟩
      · simp only [hs_eq, buildORGateRows_eq, getD_succ, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        rw [hpj] at hpv; dsimp only [jlast] at hpv; split_ifs at hpv <;> omega
      · simp only [hs_eq, buildORGateRows_eq, getD_succ, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv
        simp only [hnot_tooth _ _ hspec_ne.1, hnot_tooth _ _ hspec_ne.2.1,
          hnot_tooth _ _ hspec_ne.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpv
        omega
      · refine hno_bridge 7 (cIFF + 6 * r * q + 2 * r + 1) hs_eq (Or.inr (Or.inr rfl))
          (by omega) (fun j' ↦ ?_) (by omega)
        simp only [buildORGateRows_eq, getD_succ, getD_zero, Nat.reduceEqDiff, ↓reduceIte]
        rw [getD_map_range _ j'.isLt]; simp only [decide_eq_true_eq]
        have := Nat.mul_le_mul_left (2 * r)
          (show (clauseSpec φ q).2.2.1 + 1 ≤ totalIFFBlocks φ by omega)
        rw [← hcIFF_eq] at this
        split_ifs with h1 h2
        · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd ⟨by omega, by omega⟩ h2⟩
      · simp only [hs_eq, buildORGateRows_eq, getD_succ, getD_zero] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        rw [hpj] at hpv; dsimp only [jlast] at hpv; split_ifs at hpv <;> omega
    · by_cases h2 : p.1.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
      · exfalso
        set t := p.1.val - (4 * c + 9 * φ.length); set dq := t / 6; set s := t % 6
        set d := dq / φ.length; set q := dq % φ.length
        have hdq : dq < (c - 1) * φ.length :=
          Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; omega)
        have hd : d < c - 1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm φ.length (c - 1)]; exact hdq)
        have hq : q < φ.length := Nat.mod_lt _ hN
        have hs : s < 6 := by omega
        have hdq_eq : d * φ.length + q = dq := by
          have := Nat.div_add_mod dq φ.length; rw [Nat.mul_comm] at this; exact this
        rw [show p.1.val = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s by rw [hdq_eq]; omega,
          reducedRows_band2 φ hd hq hs] at hpv
        have hs6 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        have h2r_bs_le : gcol + 2 * r ≤ cIFF := by omega
        rcases hs6 with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq <;>
          (simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero] at hpv
           rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
           rw [hpj] at hpv; dsimp only [jlast] at hpv; split_ifs at hpv <;> omega)
      · have hidx_lt : p.1.val - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
            ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
          have := p.1.isLt; omega
        obtain ⟨vi', hvi', s', hs', hdec'⟩ :=
          exists_flatMap_idx (varList φ)
            (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
        have hpi' : p.1.val = iffBaseRow c φ vi' + s' := by simp only [iffBaseRow_eq]; omega
        have hvi_eq : vi' = vi := by
          have hj_in' := reducedRows_band3_col_lt hc hr hvi' hs' p.2.isLt
            (by rw [← hpi', ← hpv]; exact hpk4)
          have hown' := blockOwnerIdx_eq (b := bs) hvi'
            (by
              rw [hpj] at hj_in'; dsimp [jlast, gcol] at hj_in'
              by_contra hlt'
              have := Nat.mul_le_mul_left (2 * r)
                (show bs + 1 ≤ gateBlockStart φ vi' by omega)
              have : 2 * r * (bs + 1) = 2 * r * bs + 2 * r := by ring
              omega)
            (by
              rw [hpj] at hj_in'; dsimp [jlast, gcol] at hj_in'
              by_contra hge'
              have := Nat.mul_le_mul_left (2 * r)
                (show gateBlockStart φ vi' + varCount φ ((varList φ)[vi']) + 2 ≤ bs by omega)
              omega)
          exact hown'.symm.trans (blockOwnerIdx_eq (b := bs) hvi (le_refl _) (by omega))
        subst hvi_eq
        have hs'_lt2 : s' < 2 := by
          by_contra hge2
          have hlt_a4 : s' < a + 4 := by
            by_contra hge_a4
            exact hnot_fill hpT hpj (by dsimp only [base, a] at *; omega)
              (by dsimp only [base, a] at *; omega)
          rw [hpi', reducedRows_band3 φ hvi hs', buildIFFGateRows_getD hs'] at hpv
          simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, ↓reduceIte] at hpv
          have h2r_a1 : 2 * r ≤ 2 * r * (a + 1) := Nat.le_mul_of_pos_right _ (by omega)
          split_ifs at hpv with hsa2 hse2 hse3
          · rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
            have := Nat.mul_le_mul_left (2 * r) (show 1 ≤ s' - 1 by omega)
            rw [hpj] at hpv; dsimp only [jlast, gcol, bs, a] at *; split_ifs at hpv <;> omega
          · rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
            rw [hpj] at hpv; dsimp only [jlast, gcol, bs, a] at *; split_ifs at hpv <;> omega
          · rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
            rw [hpj] at hpv; dsimp only [jlast, gcol, bs, a] at *; split_ifs at hpv <;> omega
          all_goals (dsimp only [a] at hlt_a4; omega)
        rw [hpi', reducedRows_band3 φ hvi hs', buildIFFGateRows_getD hs'] at hpv
        have h2r_a1 : 2 * r ≤ 2 * r * (a + 1) := Nat.le_mul_of_pos_right _ (by omega)
        rcases (show s' = 0 ∨ s' = 1 by omega) with rfl | rfl
        · simp only [↓reduceIte] at hpv
          rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
          rw [hpj] at hpv; dsimp [jlast, gcol, bs, base, a] at *
          split_ifs at hpv <;> omega
        · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hpv
          rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
          rw [hpj] at hpv; dsimp [jlast, gcol, bs, base, a] at *
          split_ifs at hpv <;> omega
  have hgr := hgate_park_rows p 0 (by simp only [iffGateRowCount_eq]; omega) hpk_base
  have hpv := hpark_eq p
  set sp := p.1.val - base
  have hsp : sp < iffGateRowCount c a := by dsimp only [base, a] at hgr ⊢; omega
  rw [show p.1.val = base + sp by omega, reducedRows_band3 φ hvi hsp,
    buildIFFGateRows_getD hsp, hpk_base] at hpv
  have hsp01 : sp = 0 ∨ sp = 1 := by
    by_contra hne
    simp only [show sp ≠ 0 by omega, show sp ≠ 1 by omega, ↓reduceIte] at hpv
    have hdiv_sp :
        (sp - (a + 4)) / (2 * (a + 2)) * (2 * (a + 2)) +
          (sp - (a + 4)) % (2 * (a + 2)) = sp - (a + 4) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hu_sp : (sp - (a + 4)) % (2 * (a + 2)) < 2 * (a + 2) := Nat.mod_lt _ (by omega)
    dsimp only [base, a, gcol, bs] at hdiv_sp hu_sp ⊢
    split_ifs at hpv <;>
      (rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
       dsimp only [base, a, gcol, bs] at *; split_ifs at hpv <;> omega)
  rcases hsp01 with h0 | h1
  · left; convert hpT using 2 <;> [exact Fin.ext (by dsimp; omega); exact hpj.symm]
  · right; convert hpT using 2 <;> [exact Fin.ext (by dsimp; omega); exact hpj.symm]

/-- In any valid solution `T` of `buildNonemptyReduced c r φ`, every IFF gate `vi` forces a
consistent variable parity across all `a` variable blocks: columns of the opposite parity
contain no tree in rows `< 4 * c + 9 * φ.length`. -/
lemma iffGate_var_forced {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hwf : (buildNonemptyReduced c r φ).IsWellFormed)
    {T : Finset (Square (4 * c * (3 * φ.length + (varList φ).length + 1))
        (4 * r * (3 * φ.length + (varList φ).length + 1)))}
    (hT : ((buildNonemptyReduced c r φ).toPuzzle c r hwf).IsValidSolution T)
    (vi : ℕ) (hvi : vi < (varList φ).length) :
    let a := varCount φ ((varList φ)[vi])
    let bs := gateBlockStart φ vi
    let val : Bool := decide ((⟨iffBaseRow c φ vi, iffBaseRow_lt hc h3 hvi⟩,
      ⟨2 * r * bs + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T)
    ∀ (t : ℕ), t < a → ∀ (j : Fin (4 * r * (3 * φ.length + (varList φ).length + 1))),
      2 * r * (bs + t + 1) ≤ j.val → j.val < 2 * r * (bs + t + 2) →
      decide (j.val % 2 = 1) = !val →
      ∀ (i : Fin (4 * c * (3 * φ.length + (varList φ).length + 1))),
        i.val < 4 * c + 9 * φ.length → (i, j) ∉ T := by
  let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
  let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
  let cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  have hcIFF_lt_C : cIFF < C := by
    have : C = cIFF + 6 * r * φ.length + 4 * r := by dsimp only [C, cIFF]; ring
    omega
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  let π := (buildNonemptyReduced c r φ).toPuzzle c r hwf
  let parkOf : Square R C → Fin R := π.parkOf
  have hparkCount : ∀ k : Fin R, (T.filter fun p ↦ parkOf p = k).card = r := hT.parkCount
  have hrowCount : ∀ i : Fin R, (T.filter fun p ↦ p.1 = i).card = r := hT.rowCount
  have hnoKingAdj : ∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q := hT.noKingAdj
  have hpark_eq : ∀ (p : Square R C), (parkOf p).val =
      ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
    buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
  have hno_white_row := (iffGate_stepA hc hr h3 hN hwf hT).2.2.1
  obtain ⟨hgate_park_rows, _, hcol_at_most_one⟩ := iffGate_stepB hc hr h3 hN hwf hT vi hvi
  have hyellow_last_col := iffGate_yellow_last_col hc hr h3 hN hwf hT vi hvi
  let a := varCount φ ((varList φ)[vi])
  let bs := gateBlockStart φ vi; let gcol := 2 * r * bs; let base := iffBaseRow c φ vi
  obtain ⟨(ha_pos : 0 < a), (h2r_le : gcol + 2 * r * (a + 2) ≤ cIFF),
      (h2r_one : 2 * r ≤ 2 * r * (a + 2))⟩ := iffGate_block_bounds (r := r) h3 hvi
  have h2r_step : ∀ t ≤ a + 1, gcol + 2 * r * (t + 1) ≤ gcol + 2 * r * (a + 2) :=
    fun t ht ↦ by
    have := Nat.mul_le_mul_left (2 * r) (show t + 1 ≤ a + 2 by omega); omega
  have h2r_pos : 0 < 2 * r * (a + 2) := Nat.mul_pos (by omega) (by omega)
  have hbase_le : base + iffGateRowCount c a ≤ R := iffBaseRow_add_le hc h3 hvi
  have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ base := by
    dsimp only [base]; simp only [iffBaseRow_eq]; omega
  have hvar_bar_info : ∀ (t : ℕ) (ht : t < a + 1),
      let i_t : Fin R := ⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩
      let L_t : ℕ := gcol + 2 * r * (t + 1)
      let S_t : Finset ℕ := (T.filter fun p ↦ p.1 = i_t).image fun p ↦ p.2.val
      S_t.card = r ∧
      (∀ j ∈ S_t, L_t ≤ j ∧ j < L_t + 2 * r) ∧
      (∀ j₁ ∈ S_t, ∀ j₂ ∈ S_t, j₁ ≠ j₂ → 2 ≤ max j₁ j₂ - min j₁ j₂) ∧
      (∀ j : Fin C, (i_t, j) ∈ T ↔ j.val ∈ S_t) := by
    intro t ht
    let i_t : Fin R := ⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩
    let L_t : ℕ := gcol + 2 * r * (t + 1)
    have hpark_sub :
        T.filter (fun p ↦ parkOf p = i_t) = T.filter (fun p ↦ p.1 = i_t) :=
      Finset.eq_of_subset_of_card_le
        (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          Fin.ext (by
            have hrow := (hgate_park_rows p (2 + t)
              (by simp only [iffGateRowCount_eq]; omega)
              (by rw [congrArg Fin.val (Finset.mem_filter.mp hp).2]
                  dsimp [i_t]; omega)).2.2 (by omega)
            dsimp [i_t, base]; omega)⟩)
        (by rw [hparkCount, hrowCount])
    have hrow_sub : ∀ p ∈ T, p.1 = i_t → L_t ≤ p.2.val ∧ p.2.val < L_t + 2 * r := by
      intro p hp hpi
      have hm : p ∈ T.filter fun p ↦ p.1 = i_t := Finset.mem_filter.mpr ⟨hp, hpi⟩
      rw [← hpark_sub] at hm
      have hpk : parkOf p = i_t := (Finset.mem_filter.mp hm).2
      have hpv := hpark_eq p
      rw [show p.1.val = base + (2 + t) by rw [congrArg Fin.val hpi]; dsimp [i_t]; omega,
        reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega),
        buildIFFGateRows_getD (by simp only [iffGateRowCount_eq]; omega),
        congrArg Fin.val hpk] at hpv
      by_cases hta : t < a
      · dsimp only [a] at hta
        simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega,
          show 2 + t < varCount φ (varList φ)[vi] + 2 by omega, ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        have hmul1 : 2 * r * (2 + t - 1) = 2 * r * (t + 1) := by congr 1; omega
        have hmul2 : 2 * r * (2 + t) = 2 * r * (t + 2) := by congr 1; omega
        have hmul_t : 2 * r * (t + 1) + 2 * r = 2 * r * (t + 2) := by ring
        split_ifs at hpv <;> (dsimp only [i_t, L_t, gcol, bs] at *; omega)
      · have hteq : t = a := by omega
        subst hteq
        dsimp only [a] at hpv ⊢
        rw [show 2 + varCount φ (varList φ)[vi] = varCount φ (varList φ)[vi] + 2 by omega] at hpv
        simp only [show varCount φ (varList φ)[vi] + 2 ≠ 0 by omega,
          show varCount φ (varList φ)[vi] + 2 ≠ 1 by omega, lt_irrefl, ↓reduceIte] at hpv
        rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
        have hmul_a : 2 * r * (varCount φ (varList φ)[vi] + 1) + 2 * r =
            2 * r * (varCount φ (varList φ)[vi] + 2) := by ring
        split_ifs at hpv <;> (dsimp only [i_t, L_t, gcol, bs, a] at *; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, hrowCount]
      intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        (Fin.ext heq)
    · intro j hj
      simp only [Finset.mem_image, Finset.mem_filter] at hj
      rcases hj with ⟨p, ⟨hp, hpi⟩, rfl⟩; exact hrow_sub p hp hpi
    · intro j₁ hj₁ j₂ hj₂ hne
      simp only [Finset.mem_image, Finset.mem_filter] at hj₁ hj₂
      rcases hj₁ with ⟨p₁, ⟨hp₁, hpi₁⟩, rfl⟩
      rcases hj₂ with ⟨p₂, ⟨hp₂, hpi₂⟩, rfl⟩
      have hp1' : (i_t, p₁.2) ∈ T := by
        have : p₁ = (i_t, p₁.2) := Prod.ext hpi₁ rfl; rwa [← this]
      have hp2' : (i_t, p₂.2) ∈ T := by
        have : p₂ = (i_t, p₂.2) := Prod.ext hpi₂ rfl; rwa [← this]
      exact validSolution_row_sep hT i_t hp1' hp2' hne
    · intro j; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hj; exact ⟨(i_t, j), ⟨hj, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpi⟩, hpj⟩
        have : p = (i_t, j) := Prod.ext hpi (Fin.ext hpj)
        rwa [← this]
  set val := decide ((⟨base, iffBaseRow_lt hc h3 hvi⟩,
    ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T)
  cases hval : val
  · have hbot_mem : (⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩,
        ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T := by
      rcases hyellow_last_col with htop | hbot
      · exfalso
        have htrue : val = true := by dsimp [val, base, gcol]; exact decide_eq_true htop
        rw [htrue] at hval; cases hval
      · exact hbot
    have hvar_odd : ∀ (t : ℕ) (ht : t < a), ∀ j : Fin C,
        (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T ↔
          ∃ s < r, j.val = gcol + 2 * r * (t + 1) + 2 * s + 1 := by
      intro t
      induction t with
      | zero =>
        intro ht
        obtain ⟨hc_, hsub_, hsep_, hiff_⟩ := hvar_bar_info 0 (by omega)
        have hnot : gcol + 2 * r * (0 + 1) ∉ (T.filter fun p ↦ p.1 =
            ⟨base + 2, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩).image
              (fun p ↦ p.2.val) := by
          intro hmem
          have h2r_0 := h2r_step 0 (by omega)
          have hmemT := (hiff_ ⟨gcol + 2 * r, by omega⟩).mpr (by simpa using hmem)
          have hnk := hnoKingAdj _ hbot_mem _ hmemT
          rw [isKingAdj_iff] at hnk
          exact hnk ⟨fun h ↦ by
            have := congrArg (fun p : Square R C ↦ p.1.val) h; dsimp at this; omega,
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        have hbf := bar2r_forced_odd hr hc_ hsub_ hsep_ hnot
        intro j; rw [hiff_ j]; exact hbf j.val
      | succ t ih =>
        intro ht
        have h2r_t1 := h2r_step (t + 1) (by omega)
        have h2r_t2 : gcol + 2 * r * (t + 2) ≤ gcol + 2 * r * (a + 2) := by
          simpa [Nat.add_assoc] using h2r_t1
        have hprev_last :
            (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩,
              ⟨gcol + 2 * r * (t + 2) - 1, by omega⟩) ∈ T :=
          (ih (by omega) _).mpr
            ⟨r - 1, by omega,
             by
               dsimp
               have : 2 * r * (t + 2) = 2 * r * (t + 1) + 2 * r := by ring
               omega⟩
        obtain ⟨hc_, hsub_, hsep_, hiff_⟩ := hvar_bar_info (t + 1) (by omega)
        have hnot : gcol + 2 * r * (t + 1 + 1) ∉ (T.filter fun p ↦ p.1 =
            ⟨base + 2 + (t + 1), by simp only [iffGateRowCount_eq] at hbase_le; omega⟩).image
              (fun p ↦ p.2.val) := by
          intro hmem
          have hmemT := (hiff_ ⟨gcol + 2 * r * (t + 2), by omega⟩).mpr (by simpa using hmem)
          have hnk := hnoKingAdj _ hprev_last _ hmemT
          rw [isKingAdj_iff] at hnk
          exact hnk ⟨fun h ↦ by
            have := congrArg (fun p : Square R C ↦ p.1.val) h; dsimp at this; omega,
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        have hbf := bar2r_forced_odd hr hc_ hsub_ hsep_ hnot
        intro j; rw [hiff_ j]; exact hbf j.val
    dsimp only; intro t ht j hj1 hj2 hpar i hi hmem
    change decide (j.val % 2 = 1) = !val at hpar
    rw [hval] at hpar
    simp only [Bool.not_false, decide_eq_true_eq] at hpar
    have hj_off1 : gcol + 2 * r * (t + 1) ≤ j.val := by
      dsimp only [gcol, bs]
      have : 2 * r * (gateBlockStart φ vi + t + 1) =
          2 * r * gateBlockStart φ vi + 2 * r * (t + 1) := by ring
      omega
    have hj_off2 : j.val < gcol + 2 * r * (t + 1) + 2 * r := by
      dsimp only [gcol, bs]
      have : 2 * r * (gateBlockStart φ vi + t + 2) =
          2 * r * gateBlockStart φ vi + 2 * r * (t + 1) + 2 * r := by ring
      omega
    have h2_ev : (gcol + 2 * r * (t + 1)) % 2 = 0 := by
      have : gcol + 2 * r * (t + 1) = 2 * (r * bs + r * (t + 1)) := by dsimp only [gcol]; ring
      omega
    have hmem_var :
        (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T :=
      (hvar_odd t ht j).mpr
        ⟨(j.val - (gcol + 2 * r * (t + 1))) / 2, by omega, by omega⟩
    have heq := hcol_at_most_one (t + 1) (by omega) j
      (by rw [show gateBlockStart φ vi + (t + 1) = gateBlockStart φ vi + t + 1 by omega]
          exact hj1)
      (by rw [show gateBlockStart φ vi + (t + 1) + 1 = gateBlockStart φ vi + t + 2 by omega]
          exact hj2)
      (i, j) (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j)
      hmem hmem_var rfl rfl (by dsimp only; omega) (by dsimp only [base, a] at *; omega)
    have := congrArg (fun p : Square R C ↦ p.1.val) heq; dsimp at this; omega
  · have htop_mem : (⟨base, iffBaseRow_lt hc h3 hvi⟩,
        ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈ T := by
      simpa [val] using hval
    have hX10_mem : (⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩,
        ⟨gcol + 2 * r * (a + 2) - 1, by omega⟩) ∈ T := by
      have hne : ((T.filter fun p ↦ p.1 =
          ⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩) \
          (T.filter fun p ↦ parkOf p = ⟨base, iffBaseRow_lt hc h3 hvi⟩)).Nonempty := by
        rw [← Finset.card_pos]
        have hcard_inter : ((T.filter fun p ↦ p.1 =
            ⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩) ∩
            (T.filter fun p ↦ parkOf p =
              ⟨base, iffBaseRow_lt hc h3 hvi⟩)).card ≤ r - 1 := by
          have hss : (T.filter fun p ↦ p.1 =
              ⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩) ∩
              (T.filter fun p ↦ parkOf p = ⟨base, iffBaseRow_lt hc h3 hvi⟩) ⊆
              (T.filter fun p ↦ parkOf p = ⟨base, iffBaseRow_lt hc h3 hvi⟩).erase
                (⟨base, iffBaseRow_lt hc h3 hvi⟩,
                  ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) := by
            intro p hp
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase] at hp ⊢
            refine ⟨?_, hp.2.1, hp.2.2⟩
            intro heq
            have := congrArg (fun p : Square R C ↦ p.1.val) heq; dsimp at this
            rw [congrArg Fin.val hp.1.2] at this; dsimp at this; omega
          have hmem_y : (⟨base, iffBaseRow_lt hc h3 hvi⟩,
              ⟨gcol + (2 * r - 1), gateBlockStart_last_lt hr h3 hvi⟩) ∈
              T.filter fun p ↦ parkOf p = ⟨base, iffBaseRow_lt hc h3 hvi⟩ := by
            refine Finset.mem_filter.mpr ⟨htop_mem, Fin.ext ?_⟩
            rw [hpark_eq]; dsimp only
            rw [show (base : ℕ) = iffBaseRow c φ vi + 0 by omega,
              reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega),
              buildIFFGateRows_getD (by simp only [iffGateRowCount_eq]; omega)]
            simp only [↓reduceIte]
            rw [getD_map_range _ (gateBlockStart_last_lt hr h3 hvi)]
            simp
          have hle := Finset.card_le_card hss
          rw [Finset.card_erase_of_mem hmem_y, hparkCount] at hle; exact hle
        rw [Finset.inter_comm] at hcard_inter
        rw [Finset.card_sdiff, hrowCount]; omega
      obtain ⟨p, hp⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hp
      rcases hp with ⟨⟨hpT, hpi⟩, hnot_y⟩
      have hpk4 : 4 * c ≤ (parkOf p).val :=
        hno_white_row p hpT (by rw [congrArg Fin.val hpi]; dsimp; omega)
      have hpv := hpark_eq p
      rw [congrArg Fin.val hpi,
        reducedRows_band3 φ hvi (by simp only [iffGateRowCount_eq]; omega),
        buildIFFGateRows_getD (by simp only [iffGateRowCount_eq]; omega)] at hpv
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hpv
      rw [getD_map_range _ p.2.isLt] at hpv; simp only [decide_eq_true_eq] at hpv
      split_ifs at hpv with h1 h2
      · exfalso; exact hnot_y hpT (Fin.ext hpv)
      · have hp_eq : p =
            (⟨base + 1, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩,
              ⟨gcol + 2 * r * (a + 2) - 1, by omega⟩) :=
          Prod.ext hpi (Fin.ext (by dsimp; omega))
        exact hp_eq ▸ hpT
      · exfalso; dsimp only [base] at *; omega
    have hvar_even : ∀ d ≤ a, ∀ j : Fin C,
        (⟨base + 2 + (a - d), by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T ↔
          ∃ s < r, j.val = gcol + 2 * r * (a - d + 1) + 2 * s := by
      intro d
      induction d with
      | zero =>
        intro _
        obtain ⟨hc_, hsub_, hsep_, hiff_⟩ := hvar_bar_info a (by omega)
        have hnot : gcol + 2 * r * (a + 1) + 2 * r - 1 ∉
            (T.filter fun p ↦ p.1 =
              ⟨base + 2 + a, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩).image
                (fun p ↦ p.2.val) := by
          intro hmem
          have hmul_a : gcol + 2 * r * (a + 1) + 2 * r - 1 = gcol + 2 * r * (a + 2) - 1 := by
            have : 2 * r * (a + 1) + 2 * r = 2 * r * (a + 2) := by ring
            omega
          have hmemT := (hiff_ ⟨gcol + 2 * r * (a + 2) - 1, by omega⟩).mpr
            (by simpa [hmul_a] using hmem)
          have heq := hcol_at_most_one (a + 1) (by omega)
            ⟨gcol + 2 * r * (a + 2) - 1, by omega⟩
            (by
              dsimp only [gcol, bs]
              have : 2 * r * (gateBlockStart φ vi + (a + 1)) =
                  2 * r * gateBlockStart φ vi + 2 * r * (a + 1) := by ring
              have : 2 * r * (a + 2) = 2 * r * (a + 1) + 2 * r := by ring
              omega)
            (by
              dsimp only [gcol, bs]
              have : 2 * r * (gateBlockStart φ vi + (a + 1) + 1) =
                  2 * r * gateBlockStart φ vi + 2 * r * (a + 2) := by ring
              omega)
            _ _ hX10_mem hmemT rfl rfl (by dsimp; omega) (by dsimp; omega)
          have := congrArg (fun p : Square R C ↦ p.1.val) heq; dsimp at this; omega
        have hbf := bar2r_forced_even hr hc_ hsub_ hsep_ hnot
        intro j; simpa using (hiff_ j).trans (hbf j.val)
      | succ d ih =>
        intro hd
        have h2r_ad := h2r_step (a - d) (by omega)
        have hprev_first :
            (⟨base + 2 + (a - d), by simp only [iffGateRowCount_eq] at hbase_le; omega⟩,
              ⟨gcol + 2 * r * (a - d + 1), by omega⟩) ∈ T :=
          (ih (by omega) _).mpr ⟨0, hr, by dsimp⟩
        obtain ⟨hc_, hsub_, hsep_, hiff_⟩ := hvar_bar_info (a - (d + 1)) (by omega)
        have hnot : gcol + 2 * r * (a - (d + 1) + 1) + 2 * r - 1 ∉
            (T.filter fun p ↦ p.1 =
              ⟨base + 2 + (a - (d + 1)),
                by simp only [iffGateRowCount_eq] at hbase_le; omega⟩).image
                (fun p ↦ p.2.val) := by
          intro hmem
          have hmul_eq : gcol + 2 * r * (a - (d + 1) + 1) + 2 * r - 1 =
              gcol + 2 * r * (a - d + 1) - 1 := by
            have hsub1 : a - (d + 1) + 1 + 1 = a - d + 1 := by omega
            have : 2 * r * (a - (d + 1) + 1) + 2 * r = 2 * r * (a - d + 1) := by
              rw [← hsub1]; ring
            omega
          have hmemT := (hiff_ ⟨gcol + 2 * r * (a - d + 1) - 1, by omega⟩).mpr
            (by simpa [hmul_eq] using hmem)
          have hnk := hnoKingAdj _ hprev_first _ hmemT
          rw [isKingAdj_iff] at hnk
          exact hnk ⟨fun h ↦ by
            have := congrArg (fun p : Square R C ↦ p.1.val) h; dsimp at this; omega,
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        have hbf := bar2r_forced_even hr hc_ hsub_ hsep_ hnot
        intro j; rw [hiff_ j]; exact hbf j.val
    dsimp only; intro t ht j hj1 hj2 hpar i hi hmem
    change decide (j.val % 2 = 1) = !val at hpar
    rw [hval] at hpar
    simp only [Bool.not_true, decide_eq_false_iff_not] at hpar
    have hj_off1 : gcol + 2 * r * (t + 1) ≤ j.val := by
      dsimp only [gcol, bs]
      have : 2 * r * (gateBlockStart φ vi + t + 1) =
          2 * r * gateBlockStart φ vi + 2 * r * (t + 1) := by ring
      omega
    have hj_off2 : j.val < gcol + 2 * r * (t + 1) + 2 * r := by
      dsimp only [gcol, bs]
      have : 2 * r * (gateBlockStart φ vi + t + 2) =
          2 * r * gateBlockStart φ vi + 2 * r * (t + 1) + 2 * r := by ring
      omega
    have h2_ev : (gcol + 2 * r * (t + 1)) % 2 = 0 := by
      have : gcol + 2 * r * (t + 1) = 2 * (r * bs + r * (t + 1)) := by dsimp only [gcol]; ring
      omega
    have hmem_var :
        (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j) ∈ T := by
      have hsub_t : a - (a - t) = t := by omega
      have := (hvar_even (a - t) (by omega) j).mpr
        ⟨(j.val - (gcol + 2 * r * (t + 1))) / 2, by omega, by rw [hsub_t]; omega⟩
      convert this using 2
      exact Fin.ext (by dsimp only; omega)
    have heq := hcol_at_most_one (t + 1) (by omega) j
      (by rw [show gateBlockStart φ vi + (t + 1) = gateBlockStart φ vi + t + 1 by omega]
          exact hj1)
      (by rw [show gateBlockStart φ vi + (t + 1) + 1 = gateBlockStart φ vi + t + 2 by omega]
          exact hj2)
      (i, j) (⟨base + 2 + t, by simp only [iffGateRowCount_eq] at hbase_le; omega⟩, j)
      hmem hmem_var rfl rfl (by dsimp only; omega) (by dsimp only [base, a] at *; omega)
    have := congrArg (fun p : Square R C ↦ p.1.val) heq; dsimp at this; omega

end Papers.arxiv_2411_02251
