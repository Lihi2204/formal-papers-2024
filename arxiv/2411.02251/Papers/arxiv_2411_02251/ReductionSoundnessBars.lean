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

public import Papers.arxiv_2411_02251.ReductionCompleteness

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Horizontal Bar-Forcing, Row/Column Bounds, and Non-White Accounting

Proves the horizontal bar-forcing lemmas (`bar_forced`, `bar2r_forced_odd`, `bar2r_forced_even`),
basic row/column bounds for `buildNonemptyReduced`, unsatisfiability of `unsatParksInstance`, and
Step A of the soundness proof (non-white column/row accounting and single-row bar forcing) for
Sections 5–6 of `arXiv:2411.02251`.

## Main results

- `Papers.arxiv_2411_02251.bar_forced`: any `r` non-adjacent columns in a `1 × (2r - 1)` bar
  are uniquely forced to the `r` even offsets.
- `Papers.arxiv_2411_02251.unsatParksInstance_not_solvable`: the fixed `2 × 2` puzzle
  `unsatParksInstance` is unsatisfiable for all `0 < c, 0 < r`.
- `Papers.arxiv_2411_02251.iffGate_stepA`: non-white column/row accounting and single-row
  bar forcing for any valid solution of `buildNonemptyReduced c r φ`.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

/-! ### Horizontal Bar-Forcing Lemmas -/

/-- Any `r` pairwise non-adjacent natural numbers inside `[L, L + (2 * r - 1))` must be
precisely `{L + 2 * s | s < r}`. -/
lemma bar_forced {r L : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hcard : S.card = r)
    (hsub : ∀ j ∈ S, L ≤ j ∧ j < L + (2 * r - 1))
    (hsep : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → 2 ≤ max j₁ j₂ - min j₁ j₂) :
    ∀ j, j ∈ S ↔ ∃ s < r, j = L + 2 * s := by
  have hbucket : ∀ s < r, ∃ j ∈ S, (j - L) / 2 = s := by
    have hbij : (S.image fun j ↦ (j - L) / 2) = Finset.range r := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro b hb
        simp only [Finset.mem_image] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have := hsub j hj
        rw [Finset.mem_range]; omega
      · rw [Finset.card_range, Finset.card_image_of_injOn]
        · omega
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          by_contra hne
          have := hsep j₁ hj₁ j₂ hj₂ hne
          have h1 := hsub j₁ hj₁; have h2 := hsub j₂ hj₂
          omega
    intro s hs
    have : s ∈ S.image (fun j ↦ (j - L) / 2) := by rw [hbij, Finset.mem_range]; exact hs
    simpa [Finset.mem_image] using this
  have hmem_even : ∀ d : ℕ, d < r → L + 2 * (r - 1 - d) ∈ S := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨j, hj, hbj⟩ := hbucket (r - 1) (by omega)
      have hj_b := hsub j hj
      have : j = L + 2 * (r - 1) := by omega
      simpa [this] using hj
    | succ d ih =>
      intro hd
      have hprev : L + 2 * (r - 1 - d) ∈ S := ih (by omega)
      obtain ⟨j, hj, hbj⟩ := hbucket (r - 1 - (d + 1)) (by omega)
      have hj_b := hsub j hj
      have hne_odd : j ≠ L + 2 * (r - 1 - (d + 1)) + 1 := by
        intro heq
        have hne : j ≠ L + 2 * (r - 1 - d) := by omega
        have := hsep j hj _ hprev hne; omega
      have : j = L + 2 * (r - 1 - (d + 1)) := by omega
      exact this ▸ hj
  have hall : ∀ s < r, L + 2 * s ∈ S := by
    intro s hs
    have := hmem_even (r - 1 - s) (by omega)
    simpa [show r - 1 - (r - 1 - s) = s by omega] using this
  have hset : S = (Finset.range r).image fun s ↦ L + 2 * s := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj
      rcases hj with ⟨s, hs, rfl⟩; exact hall s hs
    · rw [hcard, Finset.card_image_of_injOn, Finset.card_range]
      intro a _ b _ h; dsimp only at h; omega
  intro j
  rw [hset]; simp [Finset.mem_image, Finset.mem_range, eq_comm]

/-- A `1 × 2r` bar with `r` non-adjacent trees and leftmost square blocked is forced to all
odd offsets. -/
lemma bar2r_forced_odd {r L : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hcard : S.card = r)
    (hsub : ∀ j ∈ S, L ≤ j ∧ j < L + 2 * r)
    (hsep : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → 2 ≤ max j₁ j₂ - min j₁ j₂)
    (hnot : L ∉ S) :
    ∀ j, j ∈ S ↔ ∃ s < r, j = L + 2 * s + 1 := by
  have hsub' : ∀ j ∈ S, L + 1 ≤ j ∧ j < (L + 1) + (2 * r - 1) := by
    intro j hj
    have := hsub j hj
    have hne : j ≠ L := fun h ↦ hnot (h ▸ hj)
    omega
  intro j
  rw [bar_forced hr hcard hsub' hsep j]
  constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by omega⟩

/-- A `1 × 2r` bar with `r` non-adjacent trees and rightmost square blocked is forced to all
even offsets. -/
lemma bar2r_forced_even {r L : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hcard : S.card = r)
    (hsub : ∀ j ∈ S, L ≤ j ∧ j < L + 2 * r)
    (hsep : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → 2 ≤ max j₁ j₂ - min j₁ j₂)
    (hnot : L + 2 * r - 1 ∉ S) :
    ∀ j, j ∈ S ↔ ∃ s < r, j = L + 2 * s := by
  have hsub' : ∀ j ∈ S, L ≤ j ∧ j < L + (2 * r - 1) := by
    intro j hj
    have := hsub j hj
    have hne : j ≠ L + 2 * r - 1 := fun h ↦ hnot (h ▸ hj)
    omega
  exact bar_forced hr hcard hsub' hsep

/-- Helper extracting row-wise column-separation from `IsValidTreeConfig` / `IsValidSolution`. -/
lemma validSolution_row_sep {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)}
    (hT : π.IsValidSolution T) (i : Fin π.rows) {j₁ j₂ : Fin π.cols}
    (h1 : (i, j₁) ∈ T) (h2 : (i, j₂) ∈ T) (hne : j₁.val ≠ j₂.val) :
    2 ≤ max j₁.val j₂.val - min j₁.val j₂.val := by
  have hnk := hT.noKingAdj (i, j₁) h1 (i, j₂) h2
  rw [isKingAdj_iff] at hnk
  by_contra hlt
  apply hnk
  refine ⟨fun heq ↦ hne (congrArg (fun p ↦ p.2.val) heq),
    by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

/-- The fixed `2 × 2` puzzle `unsatParksInstance` is unsatisfiable for all positive `c, r`. -/
lemma unsatParksInstance_not_solvable {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    unsatParksInstance ∉ parksLanguage c r := by
  rintro ⟨hwf, hsol⟩
  obtain ⟨T, hT⟩ := ParksPuzzle.hasSolution_iff.mp hsol
  have hrows : (unsatParksInstance.toPuzzle c r hwf).rows = 2 := rfl
  have hcols : (unsatParksInstance.toPuzzle c r hwf).cols = 2 := rfl
  have hmin := IsValidTreeConfig.min_size hc hr (by omega) (by omega) hT.isValidTreeConfig
  omega

/-! ### Row/Column Bounds for Reduced Parks Instances -/

/-- Upper bound `iffBaseRow + iffGateRowCount ≤ R` for every variable index `vi`. -/
lemma iffBaseRow_add_le {c : ℕ} {φ : CNF ℕ} (hc : 0 < c)
    (h3 : ∀ cl ∈ φ, cl.length = 3) {vi : ℕ} (hvi : vi < (varList φ).length) :
    iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])) ≤
      4 * c * (3 * φ.length + (varList φ).length + 1) := by
  have hR_eq : 4 * c * (3 * φ.length + (varList φ).length + 1) =
      4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
        ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1]; ring
  rw [hR_eq]
  simp only [iffBaseRow_eq]
  have htake : (varList φ).take (vi + 1) = (varList φ).take vi ++ [(varList φ)[vi]] :=
    List.take_succ_eq_append_getElem hvi
  have hsplit : varList φ = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
    (List.take_append_drop _ _).symm
  conv_rhs =>
    rw [hsplit, List.map_append, List.sum_append, htake, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
  omega

/-- Strict bound `iffBaseRow < R` for every variable index `vi`. -/
lemma iffBaseRow_lt {c : ℕ} {φ : CNF ℕ} (hc : 0 < c)
    (h3 : ∀ cl ∈ φ, cl.length = 3) {vi : ℕ} (hvi : vi < (varList φ).length) :
    iffBaseRow c φ vi < 4 * c * (3 * φ.length + (varList φ).length + 1) := by
  have hle := iffBaseRow_add_le hc h3 hvi
  have ha_pos : 0 < varCount φ ((varList φ)[vi]) := varCount_pos_of_mem (List.getElem_mem hvi)
  simp only [iffGateRowCount_eq] at hle
  omega

/-- Strict bound `2 * r * gateBlockStart φ vi + (2 * r - 1) < C` for every variable index `vi`. -/
lemma gateBlockStart_last_lt {r : ℕ} {φ : CNF ℕ} (hr : 0 < r)
    (h3 : ∀ cl ∈ φ, cl.length = 3) {vi : ℕ} (hvi : vi < (varList φ).length) :
    2 * r * gateBlockStart φ vi + (2 * r - 1) <
      4 * r * (3 * φ.length + (varList φ).length + 1) := by
  have hle_b := gateBlockStart_add_le hvi
  have h2r_le : 2 * r * gateBlockStart φ vi +
      2 * r * (varCount φ ((varList φ)[vi]) + 2) ≤
      2 * r * (3 * φ.length + 2 * (varList φ).length) := by
    rw [← totalIFFBlocks_eq h3]
    calc 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2)
        = 2 * r * (gateBlockStart φ vi + (varCount φ ((varList φ)[vi]) + 2)) := by ring
      _ ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left (2 * r) hle_b
  have h1 : 2 * r ≤ 2 * r * (varCount φ ((varList φ)[vi]) + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hC : 2 * r * (3 * φ.length + 2 * (varList φ).length) ≤
      4 * r * (3 * φ.length + (varList φ).length + 1) := by
    have : 4 * r * (3 * φ.length + (varList φ).length + 1) =
        2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length + 4 * r := by ring
    omega
  omega

lemma inBlock_of_inTooth_aux {r b j : ℕ} {odd : Bool}
    (ht : inTooth r b odd j = true) : inBlock r b j = true := by
  simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
  rcases ht with ⟨u, hu, h⟩
  have hmul : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
  simp only [inBlock_eq, decide_eq_true_eq]
  split_ifs at h <;> omega

lemma reducedRows_band1_col_lt {c r : ℕ} {φ : CNF ℕ}
    (hc : 0 < c) (hr : 0 < r) (h3 : ∀ cl ∈ φ, cl.length = 3)
    {q s j : ℕ} (hq : q < φ.length) (hs : s < 9)
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hcol : 4 * c ≤ ((reducedRows c r φ).getD (4 * c + 9 * q + s) []).getD j 0) :
    j < 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length := by
  by_contra hge
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  have hspec := clauseSpec_bounds h3 hq
  have hmul_b0 : 2 * r * ((clauseSpec φ q).1.1 + 1) ≤ cIFF := by
    rw [show cIFF = 2 * r * totalIFFBlocks φ by rw [totalIFFBlocks_eq h3]]
    exact Nat.mul_le_mul_left (2 * r) (by omega)
  have hmul_b1 : 2 * r * ((clauseSpec φ q).2.1.1 + 1) ≤ cIFF := by
    rw [show cIFF = 2 * r * totalIFFBlocks φ by rw [totalIFFBlocks_eq h3]]
    exact Nat.mul_le_mul_left (2 * r) (by omega)
  have hmul_b2 : 2 * r * ((clauseSpec φ q).2.2.1 + 1) ≤ cIFF := by
    rw [show cIFF = 2 * r * totalIFFBlocks φ by rw [totalIFFBlocks_eq h3]]
    exact Nat.mul_le_mul_left (2 * r) (by omega)
  have hmul_q : cIFF + 6 * r * q + 6 * r ≤ cIFF + 6 * r * φ.length := by
    have : 6 * r * (q + 1) ≤ 6 * r * φ.length := Nat.mul_le_mul_left (6 * r) hq
    have : 6 * r * (q + 1) = 6 * r * q + 6 * r := by ring
    omega
  rw [reducedRows_band1 φ hq hs] at hcol
  have hs9 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
      s = 8 := by omega
  rcases hs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [buildORGateRows_eq, getD_zero, getD_map_range _ hj] at hcol
    split_ifs at hcol with hc'
    · rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
      · simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
      · have hb := inBlock_of_inTooth_aux ht
        simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
    · omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj] at hcol
    split_ifs at hcol with hc'
    · rcases Bool.or_eq_true _ _ |>.mp hc' with hb | ht
      · simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
      · have hb := inBlock_of_inTooth_aux ht
        simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
    · omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj] at hcol
    split_ifs at hcol with hc'
    · rcases Bool.or_eq_true _ _ |>.mp hc' with h01 | ht2
      · rcases Bool.or_eq_true _ _ |>.mp h01 with ht0 | ht1
        · have hb := inBlock_of_inTooth_aux ht0
          simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
        · have hb := inBlock_of_inTooth_aux ht1
          simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
      · have hb := inBlock_of_inTooth_aux ht2
        simp only [inBlock_eq, decide_eq_true_eq] at hb; omega
    · omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega

lemma reducedRows_band3_col_lt {c r : ℕ} {φ : CNF ℕ} (hc : 0 < c) (hr : 0 < r)
    {vi s j : ℕ} (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi])))
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hcol : 4 * c ≤ ((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0) :
    2 * r * gateBlockStart φ vi ≤ j ∧
      j < 2 * r * (gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2) := by
  set a := varCount φ ((varList φ)[vi])
  set gcol := 2 * r * gateBlockStart φ vi
  rw [reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs] at hcol
  have hmul : 2 * r * (gateBlockStart φ vi + a + 2) = gcol + 2 * r * (a + 2) := by ring
  have hstep : ∀ t ≤ a + 1, gcol + 2 * r * (t + 1) ≤ gcol + 2 * r * (a + 2) := fun t ht ↦ by
    have := Nat.mul_le_mul_left (2 * r) (show t + 1 ≤ a + 2 by omega); omega
  have h2r_0 : gcol + 2 * r ≤ gcol + 2 * r * (a + 2) := by
    have := hstep 0 (by omega); simpa using this
  have h2r_a1 : gcol + 2 * r * (a + 1) + 2 * r = gcol + 2 * r * (a + 2) := by ring
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte] at hcol
    rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
    split_ifs at hcol <;> omega
  · simp only [hs0, ↓reduceIte] at hcol
    by_cases hs1 : s = 1
    · simp only [hs1, ↓reduceIte] at hcol
      rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
      split_ifs at hcol <;> omega
    · simp only [hs1, ↓reduceIte] at hcol
      by_cases hsa2 : s < a + 2
      · simp only [hsa2, ↓reduceIte] at hcol
        rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
        have hstep_s := hstep (s - 1) (by omega)
        have hs1_eq : s - 1 + 1 = s := by omega
        rw [hs1_eq] at hstep_s
        split_ifs at hcol <;> omega
      · simp only [hsa2, ↓reduceIte] at hcol
        by_cases hse2 : s = a + 2
        · simp only [hse2, ↓reduceIte] at hcol
          rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
          split_ifs at hcol <;> omega
        · simp only [hse2, ↓reduceIte] at hcol
          by_cases hse3 : s = a + 3
          · simp only [hse3, ↓reduceIte] at hcol
            rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
            split_ifs at hcol <;> omega
          · simp only [hse3, ↓reduceIte] at hcol
            set rem := (s - (a + 4)) % (2 * (a + 2))
            by_cases hrem1 : rem < a + 1
            · simp only [hrem1, ↓reduceIte] at hcol
              rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
              have hstep_r := hstep (rem + 1) (by omega)
              have hrem2_eq : rem + 1 + 1 = rem + 2 := by omega
              rw [hrem2_eq] at hstep_r
              split_ifs at hcol <;> omega
            · simp only [hrem1, ↓reduceIte] at hcol
              by_cases hrem2 : rem < 2 * a + 3
              · simp only [hrem2, ↓reduceIte] at hcol
                rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
                have := hstep (rem - (a + 1)) (by omega)
                have h2r : 2 * r * (rem - (a + 1) + 1) =
                    2 * r * (rem - (a + 1)) + 2 * r := by ring
                split_ifs at hcol <;> omega
              · simp only [hrem2, ↓reduceIte] at hcol
                rw [getD_map_range _ hj] at hcol; simp only [decide_eq_true_eq] at hcol
                split_ifs at hcol <;> omega

/-! ### Step A: Non-White Column/Row Accounting and Single-Row Bar Forcing -/

/-- Step A of soundness: every non-white tree lies in `4c ≤ i` and `j < c0`, every tree in
`j < c0` or `4c ≤ i` is non-white, and any `1 × (2r - 1)` single-row park forces its row's
trees to the `r` even offsets. -/
lemma iffGate_stepA {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hwf : (buildNonemptyReduced c r φ).IsWellFormed)
    {T : Finset (Square (4 * c * (3 * φ.length + (varList φ).length + 1))
        (4 * r * (3 * φ.length + (varList φ).length + 1)))}
    (hT : ((buildNonemptyReduced c r φ).toPuzzle c r hwf).IsValidSolution T) :
    let c0 := 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length
    let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
    let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
    let parkOf : Square R C → Fin R := ((buildNonemptyReduced c r φ).toPuzzle c r hwf).parkOf
    (∀ p : Square R C, 4 * c ≤ (parkOf p).val → 4 * c ≤ p.1.val ∧ p.2.val < c0) ∧
    (∀ p ∈ T, p.2.val < c0 → 4 * c ≤ (parkOf p).val) ∧
    (∀ p ∈ T, 4 * c ≤ p.1.val → 4 * c ≤ (parkOf p).val) ∧
    (∀ (i₀ k : Fin R) (L : ℕ), 4 * c ≤ k.val → L + (2 * r - 1) ≤ C →
      (∀ p : Square R C, parkOf p = k → p.1 = i₀ ∧ L ≤ p.2.val ∧ p.2.val < L + (2 * r - 1)) →
      ∀ j : Fin C, (i₀, j) ∈ T ↔ ∃ s < r, j.val = L + 2 * s) := by
  let cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  let c0 := cIFF + 6 * r * φ.length
  let R := 4 * c * (3 * φ.length + (varList φ).length + 1)
  let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hR_eq : R = 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; dsimp only [R]; zify [hc1]; ring
  have hC_eq : C = c0 + 4 * r := by dsimp only [C, c0, cIFF]; ring
  let π := (buildNonemptyReduced c r φ).toPuzzle c r hwf
  let parkOf : Square R C → Fin R := π.parkOf
  have hparkCount : ∀ k : Fin R, (T.filter fun p ↦ parkOf p = k).card = r := hT.parkCount
  have hrowCount : ∀ i : Fin R, (T.filter fun p ↦ p.1 = i).card = r := hT.rowCount
  have hcolCount : ∀ j : Fin C, (T.filter fun p ↦ p.2 = j).card = c := hT.colCount
  have hpark_eq : ∀ (p : Square R C), (parkOf p).val =
      ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
    buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
  have hsub_bot : ∀ p : Square R C, 4 * c ≤ (parkOf p).val →
      4 * c ≤ p.1.val ∧ p.2.val < c0 := by
    intro p hp
    have hband := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
      (hpark_eq p).symm (by omega)
    have hrow_ge : 4 * c ≤ p.1.val := by
      by_cases hk2 : (parkOf p).val < 4 * c + 9 * φ.length
      · set q := ((parkOf p).val - 4 * c) / 9
        have := hband.2.1 q (by omega) (by omega) (by omega); omega
      · by_cases hk3 : (parkOf p).val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
        · set t := (parkOf p).val - (4 * c + 9 * φ.length); set dq := t / 6; set s := t % 6
          set d := dq / φ.length; set q := dq % φ.length
          have hdq : dq < (c - 1) * φ.length :=
            Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; omega)
          have hd : d < c - 1 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm φ.length (c - 1)]; exact hdq)
          have hq : q < φ.length := Nat.mod_lt _ hN
          have hdq_eq : d * φ.length + q = dq := by
            have := Nat.div_add_mod dq φ.length; rw [Nat.mul_comm] at this; exact this
          have hkeq : (parkOf p).val = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s := by
            rw [hdq_eq]; omega
          have := hband.2.2.1 d hd q hq s (by omega) hkeq; omega
        · have hidx_lt : (parkOf p).val - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
              ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
            have := (parkOf p).isLt; omega
          obtain ⟨vi', hvi', s, hs, hdec⟩ :=
            exists_flatMap_idx (varList φ)
              (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
          have := hband.2.2.2 vi' hvi' (by simp only [iffBaseRow_eq]; omega)
            (by simp only [iffBaseRow_eq]; omega)
          have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi' := by
            simp only [iffBaseRow_eq]; omega
          omega
    refine ⟨hrow_ge, ?_⟩
    have hpv := hpark_eq p
    by_cases h1 : p.1.val < 4 * c + 9 * φ.length
    · set q := (p.1.val - 4 * c) / 9; set s := (p.1.val - 4 * c) % 9
      have hq : q < φ.length := by omega
      have hs : s < 9 := by omega
      rw [show p.1.val = 4 * c + 9 * q + s by omega] at hpv
      exact reducedRows_band1_col_lt hc hr h3 hq hs p.2.isLt (hpv ▸ hp)
    · by_cases h2 : p.1.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
      · by_contra hge_c0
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
        have hmul_q : cIFF + 6 * r * q + 6 * r ≤ c0 := by
          have : 6 * r * (q + 1) ≤ 6 * r * φ.length := Nat.mul_le_mul_left (6 * r) hq
          have : 6 * r * (q + 1) = 6 * r * q + 6 * r := by ring
          omega
        rcases hs6 with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq <;>
          (simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero] at hpv
           rw [getD_map_range _ p.2.isLt] at hpv
           simp only [decide_eq_true_eq] at hpv
           dsimp only [cIFF, c0] at hmul_q hge_c0
           split_ifs at hpv <;> omega)
      · have hidx_lt : p.1.val - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
            ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
          have := p.1.isLt; omega
        obtain ⟨vi', hvi', s, hs, hdec⟩ :=
          exists_flatMap_idx (varList φ)
            (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
        have hle_b := gateBlockStart_add_le hvi'
        have hpi : p.1.val = iffBaseRow c φ vi' + s := by simp only [iffBaseRow_eq]; omega
        rw [hpi] at hpv
        have hcol_b := reducedRows_band3_col_lt hc hr hvi' hs p.2.isLt (hpv ▸ hp)
        have hmul_le : 2 * r * (gateBlockStart φ vi' + varCount φ ((varList φ)[vi']) + 2) ≤
            cIFF := by
          rw [hcIFF_eq]
          exact Nat.mul_le_mul_left (2 * r) (by omega)
        omega
  let T_ge4c := T.filter fun p ↦ 4 * c ≤ (parkOf p).val
  let T_col := T.filter fun p ↦ p.2.val < c0
  let T_row := T.filter fun p ↦ 4 * c ≤ p.1.val
  have hcard_ge4c : T_ge4c.card = (R - 4 * c) * r := by
    have hpart : T_ge4c = (Finset.univ.filter fun k : Fin R ↦ 4 * c ≤ k.val).biUnion
        fun k ↦ T.filter fun p ↦ parkOf p = k := by
      ext p
      simp only [T_ge4c, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hp, hk⟩ ↦ ⟨parkOf p, hk, hp, rfl⟩,
        fun ⟨_, hk, hp, heq⟩ ↦ ⟨hp, heq ▸ hk⟩⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hparkCount, Finset.sum_const, smul_eq_mul]
      congr 1
      suffices hbij : (Finset.univ.filter fun k : Fin R ↦ 4 * c ≤ k.val).card =
          (Finset.univ : Finset (Fin (R - 4 * c))).card by
        simpa using hbij
      refine Finset.card_bij (fun k _ ↦ ⟨k.val - 4 * c, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
        (fun u _ ↦ ⟨⟨4 * c + u.val, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by dsimp; omega)⟩)
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcard_col : T_col.card = c0 * c := by
    have hpart : T_col = (Finset.univ.filter fun j : Fin C ↦ j.val < c0).biUnion
        fun j ↦ T.filter fun p ↦ p.2 = j := by
      ext p
      simp only [T_col, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hp, hj⟩ ↦ ⟨p.2, hj, hp, rfl⟩,
        fun ⟨_, hj, hp, heq⟩ ↦ ⟨hp, heq ▸ hj⟩⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hcolCount, Finset.sum_const, smul_eq_mul]
      congr 1
      suffices hbij : (Finset.univ.filter fun j : Fin C ↦ j.val < c0).card =
          (Finset.univ : Finset (Fin c0)).card by
        simpa using hbij
      refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq ↦ by have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv)
        (fun u _ ↦ ⟨⟨u.val, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact u.isLt,
          Fin.ext rfl⟩)
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcard_row : T_row.card = (R - 4 * c) * r := by
    have hpart : T_row = (Finset.univ.filter fun i : Fin R ↦ 4 * c ≤ i.val).biUnion
        fun i ↦ T.filter fun p ↦ p.1 = i := by
      ext p
      simp only [T_row, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hp, hi⟩ ↦ ⟨p.1, hi, hp, rfl⟩,
        fun ⟨_, hi, hp, heq⟩ ↦ ⟨hp, heq ▸ hi⟩⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hrowCount, Finset.sum_const, smul_eq_mul]
      congr 1
      suffices hbij : (Finset.univ.filter fun i : Fin R ↦ 4 * c ≤ i.val).card =
          (Finset.univ : Finset (Fin (R - 4 * c))).card by
        simpa using hbij
      refine Finset.card_bij (fun i _ ↦ ⟨i.val - 4 * c, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
        (fun u _ ↦ ⟨⟨4 * c + u.val, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by dsimp; omega)⟩)
    · intro i₁ _ i₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcard_eq : (R - 4 * c) * r = c0 * c := by
    dsimp only [R, c0, cIFF]
    have hsub_r : 4 * c * (3 * φ.length + (varList φ).length + 1) - 4 * c =
        4 * c * (3 * φ.length + (varList φ).length) := by
      have : 4 * c * (3 * φ.length + (varList φ).length + 1) =
          4 * c * (3 * φ.length + (varList φ).length) + 4 * c := by ring
      omega
    rw [hsub_r]; ring
  have hge4c_eq_col : T_ge4c = T_col := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ by
      dsimp only [T_ge4c, T_col] at hp ⊢; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, (hsub_bot p hp.2).2⟩)
    (by rw [hcard_ge4c, hcard_col, hcard_eq])
  have hge4c_eq_row : T_ge4c = T_row := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ by
      dsimp only [T_ge4c, T_row] at hp ⊢; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, (hsub_bot p hp.2).1⟩)
    (by rw [hcard_ge4c, hcard_row])
  refine ⟨hsub_bot,
    fun p hp hj ↦ by
      have hm : p ∈ T_col := Finset.mem_filter.mpr ⟨hp, hj⟩
      rw [← hge4c_eq_col] at hm; exact (Finset.mem_filter.mp hm).2,
    fun p hp hi ↦ by
      have hm : p ∈ T_row := Finset.mem_filter.mpr ⟨hp, hi⟩
      rw [← hge4c_eq_row] at hm; exact (Finset.mem_filter.mp hm).2,
    ?_⟩
  intro i₀ k L hk4 hLC hpark_k
  let S : Finset ℕ := (T.filter fun p ↦ parkOf p = k).image fun p ↦ p.2.val
  have hS_sub : ∀ j ∈ S, L ≤ j ∧ j < L + (2 * r - 1) := by
    intro j hj
    simp only [S, Finset.mem_image, Finset.mem_filter] at hj
    rcases hj with ⟨p, ⟨_, hpk⟩, rfl⟩; exact (hpark_k p hpk).2
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injOn, hparkCount k]
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (hpark_k p₁ (Finset.mem_filter.mp hp₁).2).1
    have h2 := (hpark_k p₂ (Finset.mem_filter.mp hp₂).2).1
    exact Prod.ext (h1.trans h2.symm) (Fin.ext heq)
  have hS_sep : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → 2 ≤ max j₁ j₂ - min j₁ j₂ := by
    intro j₁ hj₁ j₂ hj₂ hne
    simp only [S, Finset.mem_image, Finset.mem_filter] at hj₁ hj₂
    rcases hj₁ with ⟨p₁, ⟨hp₁, hpk₁⟩, rfl⟩
    rcases hj₂ with ⟨p₂, ⟨hp₂, hpk₂⟩, rfl⟩
    have hi1 := (hpark_k p₁ hpk₁).1; have hi2 := (hpark_k p₂ hpk₂).1
    have hp1' : (i₀, p₁.2) ∈ T := by rwa [← hi1]
    have hp2' : (i₀, p₂.2) ∈ T := by rwa [← hi2]
    exact validSolution_row_sep hT i₀ hp1' hp2' hne
  have hS_eq := bar_forced hr hS_card hS_sub hS_sep
  have hrow_eq_park : T.filter (fun p ↦ parkOf p = k) = T.filter (fun p ↦ p.1 = i₀) :=
    Finset.eq_of_subset_of_card_le
      (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (hpark_k p (Finset.mem_filter.mp hp).2).1⟩)
      (by rw [hparkCount, hrowCount])
  intro j
  constructor
  · intro hj
    have hp_mem : (i₀, j) ∈ T.filter (fun p ↦ parkOf p = k) := by
      rw [hrow_eq_park]; exact Finset.mem_filter.mpr ⟨hj, rfl⟩
    exact (hS_eq j.val).mp (Finset.mem_image.mpr ⟨(i₀, j), hp_mem, rfl⟩)
  · intro hjs
    have hjS := (hS_eq j.val).mpr hjs
    simp only [S, Finset.mem_image] at hjS
    rcases hjS with ⟨p, hp, hpj⟩
    rw [hrow_eq_park] at hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, rfl⟩
    exact (Fin.ext hpj : p.2 = j) ▸ hpT

end Papers.arxiv_2411_02251
