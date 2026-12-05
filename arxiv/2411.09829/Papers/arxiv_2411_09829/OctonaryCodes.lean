module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2411_09829.LeftLCDCriteria

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Octonary Left `*-LCD` Generator Matrices from Table 1

This module formalizes the three generator matrices over `GF(8)` in Table 1 of
`main.tex` (`arXiv:2411.09829v1`, Section 3.1, lines 682–697)
inside `namespace Papers.«arxiv-2411.09829»`:

* **Table 1 Row 1 (`line 682–683`)**: `Matrix.octonary744GenMatrix`, proving row linear
  independence, dimension `4`, left `θ`-`*-LCD` property over a characteristic-`2` perfect field
  with `w³ + w + 1 = 0`, and the weight-`3` codeword `u = ![0, 1, 0, w]` showing minimum
  Hamming distance `≤ 3`.
* **Table 1 Row 4 (`line 691–694`)**: `Matrix.octonary1038GenMatrix`, proving row linear
  independence, dimension `3`, left `θ`-`*-LCD` property, and the weight-`6` codeword
  `u = ![1, 0, 1]` showing minimum Hamming distance `≤ 6`.
* **Table 1 Row 5 (`line 696–697`)**: `Matrix.octonary734GenMatrix`, proving row linear
  independence, dimension `3`, left `θ`-`*-LCD` property, and exact minimum Hamming distance `4`
  (`[7, 3, 4]_8`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* `Matrix.octonary744GenMatrix`, `Matrix.linearIndependent_row_octonary744GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary744`, `Matrix.isLeftStarLCD_starRowSpan_octonary744`,
  `Matrix.hammingMinDist_starRowSpan_octonary744_le_three`.
* `Matrix.octonary1038GenMatrix`, `Matrix.linearIndependent_row_octonary1038GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary1038`, `Matrix.isLeftStarLCD_starRowSpan_octonary1038`,
  `Matrix.hammingMinDist_starRowSpan_octonary1038_le_six`.
* `Matrix.octonary734GenMatrix`, `Matrix.linearIndependent_row_octonary734GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary734`, `Matrix.isLeftStarLCD_starRowSpan_octonary734`,
  `Matrix.hammingMinDist_starRowSpan_octonary734`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3.1,
lines 682–697):
* Table 1 Row 1 (`line 682–683`): `Matrix.octonary744GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary744`, `Matrix.isLeftStarLCD_starRowSpan_octonary744`,
  `Matrix.hammingMinDist_starRowSpan_octonary744_le_three`.
* Table 1 Row 4 (`line 691–694`): `Matrix.octonary1038GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary1038`, `Matrix.isLeftStarLCD_starRowSpan_octonary1038`,
  `Matrix.hammingMinDist_starRowSpan_octonary1038_le_six`.
* Table 1 Row 5 (`line 696–697`): `Matrix.octonary734GenMatrix`,
  `Matrix.finrank_starRowSpan_octonary734`, `Matrix.hammingMinDist_starRowSpan_octonary734`,
  `Matrix.isLeftStarLCD_starRowSpan_octonary734`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Generator matrices and dimensions -/

section GeneratorMatrices

variable {F : Type*} [Field F]

private theorem linearIndependent_row_of_pivots {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (piv : Fin k → Fin n) (hpiv : ∀ i j : Fin k, M i (piv j) = if i = j then 1 else 0) :
    LinearIndependent F M.row := by
  rw [← Matrix.vecMul_injective_iff]
  intro u v huv
  ext j
  have hj := congrFun huv (piv j)
  simpa [vecMul, dotProduct, hpiv] using hj

private theorem finrank_starRowSpan_of_pivots {k n : ℕ} (θ : F ≃+* F) {G : Matrix (Fin k) (Fin n) F}
    (piv : Fin k → Fin n) (hpiv : ∀ i j : Fin k, G i (piv j) = if i = j then 1 else 0) :
    Module.finrank F (starRowSpan θ G) = k := by
  have hli : LinearIndependent F ((rowAutAddEquiv θ).symm G).row := by
    refine linearIndependent_row_of_pivots piv fun i j ↦ ?_
    rw [rowAutAddEquiv_symm_apply, hpiv]
    split_ifs <;> simp
  rw [starRowSpan_eq_generatedBy, finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- Table 1 Row 1 (`main.tex` lines 682–683): `4 × 7` generator matrix over `GF(8)`. -/
def octonary744GenMatrix (w : F) : Matrix (Fin 4) (Fin 7) F :=
  Matrix.of ![![1, 0, 0, 0, w ^ 5, w ^ 2, 1],
              ![0, 1, 0, 0, w ^ 2, w ^ 2, 1],
              ![0, 0, 1, 0, w ^ 4, w ^ 6, w ^ 6],
              ![0, 0, 0, 1, w ^ 6, 1, w ^ 6]]

theorem linearIndependent_row_octonary744GenMatrix (w : F) :
    LinearIndependent F (octonary744GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `4` of `starRowSpan θ (octonary744GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_octonary744 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (octonary744GenMatrix w)) = 4 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Table 1 Row 4 (`main.tex` lines 691–694): `3 × 10` generator matrix over `GF(8)`. -/
def octonary1038GenMatrix (w : F) : Matrix (Fin 3) (Fin 10) F :=
  Matrix.of ![![1, 0, 0, w ^ 2, w ^ 2, w ^ 3, w ^ 5, w ^ 6, w ^ 4, w],
              ![0, 1, 0, w ^ 5, w ^ 4, w ^ 2, w, w ^ 4, w ^ 3, w ^ 6],
              ![0, 0, 1, w, w ^ 5, w ^ 6, w ^ 6, w ^ 4, w, w ^ 4]]

theorem linearIndependent_row_octonary1038GenMatrix (w : F) :
    LinearIndependent F (octonary1038GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `3` of `starRowSpan θ (octonary1038GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_octonary1038 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (octonary1038GenMatrix w)) = 3 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Table 1 Row 5 (`main.tex` lines 696–697): `3 × 7` generator matrix for `[7, 3, 4]_8`. -/
def octonary734GenMatrix (w : F) : Matrix (Fin 3) (Fin 7) F :=
  Matrix.of ![![1, 0, 0, w ^ 3, w ^ 3, w ^ 2, w ^ 6],
              ![0, 1, 0, w ^ 4, w ^ 5, 1, w ^ 2],
              ![0, 0, 1, w ^ 4, w ^ 4, w ^ 4, w ^ 4]]

theorem linearIndependent_row_octonary734GenMatrix (w : F) :
    LinearIndependent F (octonary734GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `3` of `starRowSpan θ (octonary734GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_octonary734 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (octonary734GenMatrix w)) = 3 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

end GeneratorMatrices

/-! ### Left `*-LCD` and minimum-distance theorems over `GF(8)` -/

section OctonaryCodes

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem frobeniusEquiv_two_symm_of_cube {w : F} (hw : w ^ 3 + w + 1 = 0) :
    (frobeniusEquiv F 2).symm w = w ^ 2 + w := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  apply (frobeniusEquiv F 2 : F ≃+* F).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
  linear_combination -w * hw - (w ^ 3 - w) * h2

private theorem frobeniusEquiv_two_zpow_neg_step (m : ℤ) (y : F) :
    ((frobeniusEquiv F 2) ^ (m - 1 : ℤ)) y =
      (frobeniusEquiv F 2).symm (((frobeniusEquiv F 2) ^ m) y) := by
  rw [sub_eq_add_neg, zpow_add, zpow_mul_comm, zpow_neg_one]
  rfl

private theorem frobeniusEquiv_two_zpow_apply (x : F) :
    ((frobeniusEquiv F 2) ^ (-1 : ℤ)) x = (frobeniusEquiv F 2).symm x ∧
    ((frobeniusEquiv F 2) ^ (-2 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x) ∧
    ((frobeniusEquiv F 2) ^ (-3 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)) ∧
    ((frobeniusEquiv F 2) ^ (-4 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x))) ∧
    ((frobeniusEquiv F 2) ^ (-5 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)))) ∧
    ((frobeniusEquiv F 2) ^ (-6 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x))))) ∧
    ((frobeniusEquiv F 2) ^ (-7 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)))))) ∧
    ((frobeniusEquiv F 2) ^ (-8 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x))))))) ∧
    ((frobeniusEquiv F 2) ^ (-9 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
            ((frobeniusEquiv F 2).symm x)))))))) := by
  have h1 : ((frobeniusEquiv F 2) ^ (-1 : ℤ)) x = (frobeniusEquiv F 2).symm x := by
    rw [zpow_neg_one]; rfl
  have h2 := frobeniusEquiv_two_zpow_neg_step (-1) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h2; rw [h1] at h2
  have h3 := frobeniusEquiv_two_zpow_neg_step (-2) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h3; rw [h2] at h3
  have h4 := frobeniusEquiv_two_zpow_neg_step (-3) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h4; rw [h3] at h4
  have h5 := frobeniusEquiv_two_zpow_neg_step (-4) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h5; rw [h4] at h5
  have h6 := frobeniusEquiv_two_zpow_neg_step (-5) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h6; rw [h5] at h6
  have h7 := frobeniusEquiv_two_zpow_neg_step (-6) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h7; rw [h6] at h7
  have h8 := frobeniusEquiv_two_zpow_neg_step (-7) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h8; rw [h7] at h8
  have h9 := frobeniusEquiv_two_zpow_neg_step (-8) x
  norm_num only [Int.reduceSub, Int.reduceNeg] at h9; rw [h8] at h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

omit [CharP F 2] [PerfectRing F 2] in
private theorem vecStarMul_fin3 {n : ℕ} (θ : F ≃+* F) (u : Fin 3 → F)
    (G : Matrix (Fin 3) (Fin n) F) (j : Fin n) :
    vecStarMul θ u G j =
      u 0 * G 0 j + u 1 * θ.symm (G 1 j) + u 2 * θ.symm (θ.symm (G 2 j)) := by
  have h2 (y : F) : (θ ^ (2 : ℕ)).symm y = θ.symm (θ.symm y) := by rw [pow_two]; rfl
  rw [vecStarMul_apply, Fin.sum_univ_three]
  simp [h2, add_assoc]

omit [CharP F 2] [PerfectRing F 2] in
private theorem isLeftStarLCD_starRowSpan_fin3_of_orth {n : ℕ} (θ : F ≃+* F)
    (G : Matrix (Fin 3) (Fin n) F)
    (h : ∀ u : Fin 3 → F,
      autStarDot θ (vecStarMul θ u G) (vecStarMul θ ![1, 0, 0] G) = 0 →
      autStarDot θ (vecStarMul θ u G) (vecStarMul θ ![0, 1, 0] G) = 0 →
      autStarDot θ (vecStarMul θ u G) (vecStarMul θ ![0, 0, 1] G) = 0 →
      u = 0) :
    Submodule.IsLeftStarLCD θ (starRowSpan θ G) := by
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have hu := h u
    (horth _ (mem_starRowSpan.mpr ⟨![1, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 1, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 1], rfl⟩))
  rw [hu, zero_vecStarMul]

omit [CharP F 2] [PerfectRing F 2] in
private theorem vecStarMul_fin4 {n : ℕ} (θ : F ≃+* F) (u : Fin 4 → F)
    (G : Matrix (Fin 4) (Fin n) F) (j : Fin n) :
    vecStarMul θ u G j =
      u 0 * G 0 j + u 1 * θ.symm (G 1 j) + u 2 * θ.symm (θ.symm (G 2 j)) +
        u 3 * θ.symm (θ.symm (θ.symm (G 3 j))) := by
  have h2 (y : F) : (θ ^ (2 : ℕ)).symm y = θ.symm (θ.symm y) := by rw [pow_two]; rfl
  have h3 (y : F) : (θ ^ (3 : ℕ)).symm y = θ.symm (θ.symm (θ.symm y)) := by rw [pow_three]; rfl
  rw [vecStarMul_apply, Fin.sum_univ_four]
  simp [h2, h3, add_assoc]

private theorem vecStarMul_octonary744 {w : F} (hw : w ^ 3 + w + 1 = 0) (u : Fin 4 → F) :
    vecStarMul (frobeniusEquiv F 2) u (octonary744GenMatrix w) =
      ![u 0, u 1, u 2, u 3,
        u 0 * w ^ 5 + u 1 * w + u 2 * w + u 3 * w ^ 6,
        u 0 * w ^ 2 + u 1 * w + u 2 * w ^ 5 + u 3,
        u 0 + u 1 + u 2 * w ^ 5 + u 3 * w ^ 6] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 + w := frobeniusEquiv_two_symm_of_cube hw
  ext j
  rw [vecStarMul_fin4]
  fin_cases j
  · change u 0 * 1 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0)) = u 0; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 1 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0)) = u 1; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 1) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0)) = u 2; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 1)) = u 3; grind
  · change u 0 * w ^ 5 + u 1 * (frobeniusEquiv F 2).symm (w ^ 2) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6))) =
        u 0 * w ^ 5 + u 1 * w + u 2 * w + u 3 * w ^ 6; grind
  · change u 0 * w ^ 2 + u 1 * (frobeniusEquiv F 2).symm (w ^ 2) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6)) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 1)) =
        u 0 * w ^ 2 + u 1 * w + u 2 * w ^ 5 + u 3; grind
  · change u 0 * 1 + u 1 * (frobeniusEquiv F 2).symm 1 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6)) +
        u 3 * (frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6))) =
        u 0 + u 1 + u 2 * w ^ 5 + u 3 * w ^ 6; grind

private theorem vecStarMul_octonary1038 {w : F} (hw : w ^ 3 + w + 1 = 0) (u : Fin 3 → F) :
    vecStarMul (frobeniusEquiv F 2) u (octonary1038GenMatrix w) =
      ![u 0, u 1, u 2,
        u 0 * w ^ 2 + u 1 * w ^ 6 + u 2 * w ^ 2,
        u 0 * w ^ 2 + u 1 * w ^ 2 + u 2 * w ^ 3,
        u 0 * w ^ 3 + u 1 * w + u 2 * w ^ 5,
        u 0 * w ^ 5 + u 1 * w ^ 4 + u 2 * w ^ 5,
        u 0 * w ^ 6 + u 1 * w ^ 2 + u 2 * w,
        u 0 * w ^ 4 + u 1 * w ^ 5 + u 2 * w ^ 2,
        u 0 * w + u 1 * w ^ 3 + u 2 * w] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 + w := frobeniusEquiv_two_symm_of_cube hw
  ext j
  rw [vecStarMul_fin3]
  fin_cases j
  · change u 0 * 1 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) = u 0; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 1 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) = u 1; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 1) = u 2; grind
  · change u 0 * w ^ 2 + u 1 * (frobeniusEquiv F 2).symm (w ^ 5) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w) =
        u 0 * w ^ 2 + u 1 * w ^ 6 + u 2 * w ^ 2; grind
  · change u 0 * w ^ 2 + u 1 * (frobeniusEquiv F 2).symm (w ^ 4) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 5)) =
        u 0 * w ^ 2 + u 1 * w ^ 2 + u 2 * w ^ 3; grind
  · change u 0 * w ^ 3 + u 1 * (frobeniusEquiv F 2).symm (w ^ 2) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6)) =
        u 0 * w ^ 3 + u 1 * w + u 2 * w ^ 5; grind
  · change u 0 * w ^ 5 + u 1 * (frobeniusEquiv F 2).symm w +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 6)) =
        u 0 * w ^ 5 + u 1 * w ^ 4 + u 2 * w ^ 5; grind
  · change u 0 * w ^ 6 + u 1 * (frobeniusEquiv F 2).symm (w ^ 4) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w ^ 6 + u 1 * w ^ 2 + u 2 * w; grind
  · change u 0 * w ^ 4 + u 1 * (frobeniusEquiv F 2).symm (w ^ 3) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w) =
        u 0 * w ^ 4 + u 1 * w ^ 5 + u 2 * w ^ 2; grind
  · change u 0 * w + u 1 * (frobeniusEquiv F 2).symm (w ^ 6) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w + u 1 * w ^ 3 + u 2 * w; grind

private theorem vecStarMul_octonary734 {w : F} (hw : w ^ 3 + w + 1 = 0) (u : Fin 3 → F) :
    vecStarMul (frobeniusEquiv F 2) u (octonary734GenMatrix w) =
      ![u 0, u 1, u 2,
        u 0 * w ^ 3 + u 1 * w ^ 2 + u 2 * w,
        u 0 * w ^ 3 + u 1 * w ^ 6 + u 2 * w,
        u 0 * w ^ 2 + u 1 + u 2 * w,
        u 0 * w ^ 6 + u 1 * w + u 2 * w] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 + w := frobeniusEquiv_two_symm_of_cube hw
  ext j
  rw [vecStarMul_fin3]
  fin_cases j
  · change u 0 * 1 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) = u 0; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 1 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 0) = u 1; grind
  · change u 0 * 0 + u 1 * (frobeniusEquiv F 2).symm 0 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm 1) = u 2; grind
  · change u 0 * w ^ 3 + u 1 * (frobeniusEquiv F 2).symm (w ^ 4) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w ^ 3 + u 1 * w ^ 2 + u 2 * w; grind
  · change u 0 * w ^ 3 + u 1 * (frobeniusEquiv F 2).symm (w ^ 5) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w ^ 3 + u 1 * w ^ 6 + u 2 * w; grind
  · change u 0 * w ^ 2 + u 1 * (frobeniusEquiv F 2).symm 1 +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w ^ 2 + u 1 + u 2 * w; grind
  · change u 0 * w ^ 6 + u 1 * (frobeniusEquiv F 2).symm (w ^ 2) +
        u 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (w ^ 4)) =
        u 0 * w ^ 6 + u 1 * w + u 2 * w; grind

private theorem autStarDot_frobenius_fin7 (a b : Fin 7 → F) :
    autStarDot (frobeniusEquiv F 2) a b =
      a 0 * b 0 +
      a 1 * (frobeniusEquiv F 2).symm (b 1) +
      a 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 2)) +
      a 3 * (frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 3))) +
      a 4 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 4)))) +
      a 5 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 5))))) +
      a 6 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm (b 6)))))) := by
  have hz := frobeniusEquiv_two_zpow_apply (F := F)
  rw [autStarDot_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num only [Fin.val_zero, Fin.val_succ, Fin.succ_mk, Nat.zero_add, Nat.reduceAdd,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, neg_zero, zpow_zero, RingAut.one_apply]
  simp only [hz, add_assoc]
  rfl

private theorem autStarDot_frobenius_fin10 (a b : Fin 10 → F) :
    autStarDot (frobeniusEquiv F 2) a b =
      a 0 * b 0 +
      a 1 * (frobeniusEquiv F 2).symm (b 1) +
      a 2 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 2)) +
      a 3 * (frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 3))) +
      a 4 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 4)))) +
      a 5 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 5))))) +
      a 6 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm (b 6)))))) +
      a 7 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 7))))))) +
      a 8 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm (b 8)))))))) +
      a 9 * (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
            ((frobeniusEquiv F 2).symm (b 9))))))))) := by
  have hz := frobeniusEquiv_two_zpow_apply (F := F)
  rw [autStarDot_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num only [Fin.val_zero, Fin.val_succ, Fin.succ_mk, Nat.zero_add, Nat.reduceAdd,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, neg_zero, zpow_zero, RingAut.one_apply]
  simp only [hz, add_assoc]
  rfl

/-- Over a characteristic-`2` perfect field `F` with `w³ + w + 1 = 0`, the message `![0, 1, 0, w]`
produces a nonzero codeword of Hamming weight `3` in
`starRowSpan (frobeniusEquiv F 2) (octonary744GenMatrix w)`. -/
theorem hammingMinDist_starRowSpan_octonary744_le_three [DecidableEq F] {w : F}
    (hw : w ^ 3 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (octonary744GenMatrix w) :
      Set (Fin 7 → F)).hammingMinDist ≤ 3 := by
  let θ := frobeniusEquiv F 2
  let c : Fin 7 → F := vecStarMul θ ![0, 1, 0, w] (octonary744GenMatrix w)
  have hc_mem : c ∈ starRowSpan θ (octonary744GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, 1, 0, w], rfl⟩
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc_eq : c = ![0, 1, 0, w, w + 1, 0, 0] := by
    ext j
    rw [show c = _ from vecStarMul_octonary744 hw ![0, 1, 0, w]]
    fin_cases j <;>
      dsimp only [cons_val_zero, cons_val_one, cons_val] <;>
      first | rfl | grind
  have hc_ne : c ≠ 0 := by
    intro h0; rw [hc_eq] at h0; exact one_ne_zero (α := F) (congrFun h0 1)
  have hwt : hammingNorm c ≤ 3 := by
    rw [hc_eq, hammingNorm]
    refine le_trans (Finset.card_le_card (t := {1, 3, 4}) ?_) (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    fin_cases j <;> simp_all
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan θ (octonary744GenMatrix w)).zero_mem hc_mem hc_ne)

/-- Over a characteristic-`2` perfect field `F` with `w³ + w + 1 = 0`,
`starRowSpan (frobeniusEquiv F 2) (octonary1038GenMatrix w)` contains a nonzero codeword of
Hamming weight `6` (`u = ![1, 0, 1]`). -/
theorem hammingMinDist_starRowSpan_octonary1038_le_six [DecidableEq F] {w : F}
    (hw : w ^ 3 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (octonary1038GenMatrix w) :
      Set (Fin 10 → F)).hammingMinDist ≤ 6 := by
  let θ := frobeniusEquiv F 2
  let c : Fin 10 → F := vecStarMul θ ![1, 0, 1] (octonary1038GenMatrix w)
  have hc_mem : c ∈ starRowSpan θ (octonary1038GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![1, 0, 1], rfl⟩
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc0 : c 0 = 1 := by
    rw [show c = _ from vecStarMul_octonary1038 hw ![1, 0, 1]]; rfl
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (hc0 ▸ congrFun h0 0)
  have hwt : hammingNorm c ≤ 6 := by
    rw [hammingNorm]
    refine le_trans (Finset.card_le_card (t := {0, 2, 4, 5, 7, 8}) ?_) (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [show c = _ from vecStarMul_octonary1038 hw ![1, 0, 1]] at hj
    fin_cases j <;> simp_all <;> grind
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan θ (octonary1038GenMatrix w)).zero_mem hc_mem hc_ne)

private theorem frobeniusEquiv_two_symm_cube_cycle {w : F} (hw : w ^ 3 + w + 1 = 0) :
    (frobeniusEquiv F 2).symm w = w ^ 2 + w ∧
    (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w) = w ^ 2 ∧
    (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w)) = w := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h1 : (frobeniusEquiv F 2).symm w = w ^ 2 + w := frobeniusEquiv_two_symm_of_cube hw
  have h2w : (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w) = w ^ 2 := by
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, h1, frobeniusEquiv_def]
    linear_combination -w * hw + (w ^ 2 + w) * h2
  have h3w :
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm w)) = w := by
    rw [h2w]
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
  exact ⟨h1, h2w, h3w⟩

omit [PerfectRing F 2] in
private theorem cube_poly_powers {w : F} (hw : w ^ 3 + w + 1 = 0) :
    w ^ 3 = w + 1 ∧ w ^ 4 = w ^ 2 + w ∧ w ^ 5 = w ^ 2 + w + 1 ∧
    w ^ 6 = w ^ 2 + 1 ∧ w ^ 7 = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hw3 : w ^ 3 = w + 1 := by linear_combination hw - (w + 1) * h2
  have hw4 : w ^ 4 = w ^ 2 + w := by linear_combination w * hw - (w ^ 2 + w) * h2
  have hw5 : w ^ 5 = w ^ 2 + w + 1 := by
    linear_combination (w ^ 2 + 1) * hw - (w ^ 3 + w ^ 2 + w + 1) * h2
  have hw6 : w ^ 6 = w ^ 2 + 1 := by
    linear_combination (w ^ 3 + w + 1) * hw - (w ^ 4 + w ^ 3 + w ^ 2 + w + 1) * h2
  have hw7 : w ^ 7 = 1 := by
    linear_combination (w ^ 4 + w ^ 2 + w + 1) * hw - (w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) * h2
  exact ⟨hw3, hw4, hw5, hw6, hw7⟩

/-- Table 1 Row 1 (`main.tex` line 682–683): over a characteristic-`2` perfect field `F` with
`w³ + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (octonary744GenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_octonary744 {w : F} (hw : w ^ 3 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (octonary744GenMatrix w)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : F) = 1 := by linear_combination h2
  have h4 : (4 : F) = 0 := by linear_combination 2 * h2
  obtain ⟨hw3, hw4, hw5, hw6, hw7⟩ := cube_poly_powers hw
  have hw14 : w ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 from rfl, pow_mul, hw7, one_pow]
  have hw21 : w ^ 21 = 1 := by rw [show (21 : ℕ) = 7 * 3 from rfl, pow_mul, hw7, one_pow]
  have hw28 : w ^ 28 = 1 := by rw [show (28 : ℕ) = 7 * 4 from rfl, pow_mul, hw7, one_pow]
  have hw30 : w ^ 30 = w ^ 2 := by rw [show (30 : ℕ) = 28 + 2 from rfl, pow_add, hw28, one_mul]
  have hw29 : w ^ 29 = w := by rw [show (29 : ℕ) = 28 + 1 from rfl, pow_add, hw28, one_mul, pow_one]
  have hw26 : w ^ 26 = w ^ 5 := by rw [show (26 : ℕ) = 21 + 5 from rfl, pow_add, hw21, one_mul]
  have hw25 : w ^ 25 = w ^ 4 := by rw [show (25 : ℕ) = 21 + 4 from rfl, pow_add, hw21, one_mul]
  have hw15 : w ^ 15 = w := by rw [show (15 : ℕ) = 14 + 1 from rfl, pow_add, hw14, one_mul, pow_one]
  have hw12 : w ^ 12 = w ^ 5 := by rw [show (12 : ℕ) = 7 + 5 from rfl, pow_add, hw7, one_mul]
  have hw11 : w ^ 11 = w ^ 4 := by rw [show (11 : ℕ) = 7 + 4 from rfl, pow_add, hw7, one_mul]
  have hw10 : w ^ 10 = w ^ 3 := by rw [show (10 : ℕ) = 7 + 3 from rfl, pow_add, hw7, one_mul]
  have hw9 : w ^ 9 = w ^ 2 := by rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add, hw7, one_mul]
  obtain ⟨hinv1, hinv2, hinv3⟩ := frobeniusEquiv_two_symm_cube_cycle hw
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have h0 := horth (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0, 0] (octonary744GenMatrix w))
    (mem_starRowSpan.mpr ⟨![1, 0, 0, 0], rfl⟩)
  have h1 := horth (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0] (octonary744GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 1, 0, 0], rfl⟩)
  have h2_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1, 0] (octonary744GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 0, 1, 0], rfl⟩)
  have h3_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1] (octonary744GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 0, 0, 1], rfl⟩)
  rw [vecStarMul_octonary744 hw, vecStarMul_octonary744 hw,
    autStarDot_frobenius_fin7] at h0 h1 h2_eq h3_eq
  simp only [cons_val_zero, cons_val_one, cons_val] at h0 h1 h2_eq h3_eq
  simp only [map_mul, map_pow, map_add, map_one, map_zero] at h0 h1 h2_eq h3_eq
  simp only [hinv3] at h0 h1 h2_eq h3_eq
  simp only [hinv2] at h0 h1 h2_eq h3_eq
  simp only [hinv1] at h0 h1 h2_eq h3_eq
  simp only [hw4.symm] at h0 h1 h2_eq h3_eq
  ring_nf at h0 h1 h2_eq h3_eq
  simp only [hw30, hw29, hw26, hw25, hw21, hw15, hw12, hw11, hw10, hw9, hw7] at h0 h1 h2_eq h3_eq
  simp only [hw6, hw5, hw4, hw3] at h0 h1 h2_eq h3_eq
  ring_nf at h0 h1 h2_eq h3_eq
  simp only [h2, h3, h4, mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2_eq h3_eq
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp <;> grind
  rw [hu, zero_vecStarMul]

/-- Table 1 Row 4 (`main.tex` line 691–694): over a characteristic-`2` perfect field `F` with
`w³ + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (octonary1038GenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_octonary1038 {w : F} (hw : w ^ 3 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (octonary1038GenMatrix w)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : F) = 1 := by linear_combination h2
  have h4 : (4 : F) = 0 := by linear_combination 2 * h2
  have h5 : (5 : F) = 1 := by linear_combination 2 * h2
  have h6 : (6 : F) = 0 := by linear_combination 3 * h2
  obtain ⟨hw3, hw4, hw5, hw6, hw7⟩ := cube_poly_powers hw
  have hw14 : w ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 from rfl, pow_mul, hw7, one_pow]
  have hw21 : w ^ 21 = 1 := by rw [show (21 : ℕ) = 7 * 3 from rfl, pow_mul, hw7, one_pow]
  have hw28 : w ^ 28 = 1 := by rw [show (28 : ℕ) = 7 * 4 from rfl, pow_mul, hw7, one_pow]
  have hw35 : w ^ 35 = 1 := by rw [show (35 : ℕ) = 7 * 5 from rfl, pow_mul, hw7, one_pow]
  have hw38 : w ^ 38 = w ^ 3 := by rw [show (38 : ℕ) = 35 + 3 from rfl, pow_add, hw35, one_mul]
  have hw34 : w ^ 34 = w ^ 6 := by rw [show (34 : ℕ) = 28 + 6 from rfl, pow_add, hw28, one_mul]
  have hw33 : w ^ 33 = w ^ 5 := by rw [show (33 : ℕ) = 28 + 5 from rfl, pow_add, hw28, one_mul]
  have hw30 : w ^ 30 = w ^ 2 := by rw [show (30 : ℕ) = 28 + 2 from rfl, pow_add, hw28, one_mul]
  have hw26 : w ^ 26 = w ^ 5 := by rw [show (26 : ℕ) = 21 + 5 from rfl, pow_add, hw21, one_mul]
  have hw25 : w ^ 25 = w ^ 4 := by rw [show (25 : ℕ) = 21 + 4 from rfl, pow_add, hw21, one_mul]
  have hw19 : w ^ 19 = w ^ 5 := by rw [show (19 : ℕ) = 14 + 5 from rfl, pow_add, hw14, one_mul]
  have hw18 : w ^ 18 = w ^ 4 := by rw [show (18 : ℕ) = 14 + 4 from rfl, pow_add, hw14, one_mul]
  have hw17 : w ^ 17 = w ^ 3 := by rw [show (17 : ℕ) = 14 + 3 from rfl, pow_add, hw14, one_mul]
  have hw16 : w ^ 16 = w ^ 2 := by rw [show (16 : ℕ) = 14 + 2 from rfl, pow_add, hw14, one_mul]
  have hw15 : w ^ 15 = w := by rw [show (15 : ℕ) = 14 + 1 from rfl, pow_add, hw14, one_mul, pow_one]
  have hw13 : w ^ 13 = w ^ 6 := by rw [show (13 : ℕ) = 7 + 6 from rfl, pow_add, hw7, one_mul]
  have hw12 : w ^ 12 = w ^ 5 := by rw [show (12 : ℕ) = 7 + 5 from rfl, pow_add, hw7, one_mul]
  have hw11 : w ^ 11 = w ^ 4 := by rw [show (11 : ℕ) = 7 + 4 from rfl, pow_add, hw7, one_mul]
  have hw10 : w ^ 10 = w ^ 3 := by rw [show (10 : ℕ) = 7 + 3 from rfl, pow_add, hw7, one_mul]
  have hw9 : w ^ 9 = w ^ 2 := by rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add, hw7, one_mul]
  have hw8 : w ^ 8 = w := by rw [show (8 : ℕ) = 7 + 1 from rfl, pow_add, hw7, one_mul, pow_one]
  obtain ⟨hinv1, hinv2, hinv3⟩ := frobeniusEquiv_two_symm_cube_cycle hw
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have h0 := horth (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0] (octonary1038GenMatrix w))
    (mem_starRowSpan.mpr ⟨![1, 0, 0], rfl⟩)
  have h1 := horth (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0] (octonary1038GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 1, 0], rfl⟩)
  have h2_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1] (octonary1038GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 0, 1], rfl⟩)
  have h3_eq := horth (vecStarMul (frobeniusEquiv F 2) ![w ^ 2, 0, 0] (octonary1038GenMatrix w))
    (mem_starRowSpan.mpr ⟨![w ^ 2, 0, 0], rfl⟩)
  rw [vecStarMul_octonary1038 hw, vecStarMul_octonary1038 hw,
    autStarDot_frobenius_fin10] at h0 h1 h2_eq h3_eq
  simp only [cons_val_zero, cons_val_one, cons_val] at h0 h1 h2_eq h3_eq
  simp only [map_mul, map_pow, map_add, map_one, map_zero] at h0 h1 h2_eq h3_eq
  simp only [hinv3] at h0 h1 h2_eq h3_eq
  simp only [hinv2] at h0 h1 h2_eq h3_eq
  simp only [hinv1] at h0 h1 h2_eq h3_eq
  simp only [hw4.symm] at h0 h1 h2_eq h3_eq
  ring_nf at h0 h1 h2_eq h3_eq
  simp only [hw38, hw34, hw33, hw30, hw26, hw25, hw19, hw18, hw17, hw16, hw15, hw14, hw13,
    hw12, hw11, hw10, hw9, hw8, hw7] at h0 h1 h2_eq h3_eq
  simp only [hw6, hw5, hw4, hw3] at h0 h1 h2_eq h3_eq
  ring_nf at h0 h1 h2_eq h3_eq
  simp only [h2, h3, h4, h5, h6, mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2_eq h3_eq
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp <;> grind
  rw [hu, zero_vecStarMul]

/-- Table 1 Row 5 (`main.tex` line 696–697): over a characteristic-`2` perfect field `F` with
`w³ + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_octonary734 {w : F} (hw : w ^ 3 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨_, hw4, _, _, hw7⟩ := cube_poly_powers hw
  have hw14 : w ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 from rfl, pow_mul, hw7, one_pow]
  have hw15 : w ^ 15 = w := by rw [show (15 : ℕ) = 14 + 1 from rfl, pow_add, hw14, one_mul, pow_one]
  have hw13 : w ^ 13 = w ^ 6 := by rw [show (13 : ℕ) = 7 + 6 from rfl, pow_add, hw7, one_mul]
  have hw12 : w ^ 12 = w ^ 5 := by rw [show (12 : ℕ) = 7 + 5 from rfl, pow_add, hw7, one_mul]
  have hw10 : w ^ 10 = w ^ 3 := by rw [show (10 : ℕ) = 7 + 3 from rfl, pow_add, hw7, one_mul]
  obtain ⟨hinv1, hinv2, hinv3⟩ := frobeniusEquiv_two_symm_cube_cycle hw
  refine isLeftStarLCD_starRowSpan_fin3_of_orth _ _ fun u h0 h1 h2_eq ↦ ?_
  rw [vecStarMul_octonary734 hw, vecStarMul_octonary734 hw,
    autStarDot_frobenius_fin7] at h0 h1 h2_eq
  simp only [cons_val_zero, cons_val_one, cons_val] at h0 h1 h2_eq
  simp only [map_mul, map_pow, map_add, map_one, map_zero] at h0 h1 h2_eq
  simp only [hinv3] at h0 h1 h2_eq
  simp only [hinv2] at h0 h1 h2_eq
  simp only [hinv1] at h0 h1 h2_eq
  simp only [hw4.symm] at h0 h1 h2_eq
  ring_nf at h0 h1 h2_eq
  simp only [hw15, hw13, hw12, hw10, hw7] at h0 h1 h2_eq
  ring_nf at h0 h1 h2_eq
  ext i
  fin_cases i <;> simp <;> grind

omit [PerfectRing F 2] in
private theorem octonary734_nondegenerate_support [DecidableEq F] {w : F} (hw : w ^ 3 + w + 1 = 0)
    (u0 u1 u2 : F) (hne : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0) :
    let c : Fin 7 → F := ![u0, u1, u2,
      u0 * w ^ 3 + u1 * w ^ 2 + u2 * w,
      u0 * w ^ 3 + u1 * w ^ 6 + u2 * w,
      u0 * w ^ 2 + u1 + u2 * w,
      u0 * w ^ 6 + u1 * w + u2 * w]
    4 ≤ (Finset.univ.filter fun j : Fin 7 ↦ c j ≠ 0).card := by
  intro c
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hcard4 (s : Finset (Fin 7)) (hs : ∀ j ∈ s, c j ≠ 0) (hs4 : 4 ≤ s.card) :
      4 ≤ (Finset.univ.filter fun j : Fin 7 ↦ c j ≠ 0).card :=
    hs4.trans (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs j hj⟩)
  by_cases a0 : u0 = 0 <;> by_cases a1 : u1 = 0 <;> by_cases a2 : u2 = 0
  · exfalso; rcases hne with h | h | h <;> contradiction
  · refine hcard4 {2, 3, 4, 5} (fun j hj ↦ ?_) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · refine hcard4 {1, 3, 4, 5} (fun j hj ↦ ?_) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · by_cases hc3z : u0 * w ^ 3 + u1 * w ^ 2 + u2 * w = 0
    · refine hcard4 {1, 2, 4, 5} (fun j hj ↦ ?_) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
    · by_cases hc4z : u0 * w ^ 3 + u1 * w ^ 6 + u2 * w = 0
      · refine hcard4 {1, 2, 3, 5} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
      · refine hcard4 {1, 2, 3, 4} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · refine hcard4 {0, 3, 4, 5} (fun j hj ↦ ?_) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · by_cases hc3z : u0 * w ^ 3 + u1 * w ^ 2 + u2 * w = 0
    · refine hcard4 {0, 2, 5, 6} (fun j hj ↦ ?_) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
    · by_cases hc5z : u0 * w ^ 2 + u1 + u2 * w = 0
      · refine hcard4 {0, 2, 3, 6} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
      · refine hcard4 {0, 2, 3, 5} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · by_cases hc3z : u0 * w ^ 3 + u1 * w ^ 2 + u2 * w = 0
    · refine hcard4 {0, 1, 4, 5} (fun j hj ↦ ?_) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
    · by_cases hc4z : u0 * w ^ 3 + u1 * w ^ 6 + u2 * w = 0
      · refine hcard4 {0, 1, 3, 5} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
      · refine hcard4 {0, 1, 3, 4} (fun j hj ↦ ?_) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
  · by_cases hc3z : u0 * w ^ 3 + u1 * w ^ 2 + u2 * w = 0
    · refine hcard4 {0, 1, 2, 4} (fun j hj ↦ ?_) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind
    · refine hcard4 {0, 1, 2, 3} (fun j hj ↦ ?_) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp only [c, cons_val] <;> grind

/-- Table 1 Row 5 (`main.tex` line 696–697): over a characteristic-`2` perfect field `F` with
`w³ + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w)` has exact minimum
Hamming distance `4` (`[7, 3, 4]_8`). -/
theorem hammingMinDist_starRowSpan_octonary734 [DecidableEq F] {w : F}
    (hw : w ^ 3 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w) :
      Set (Fin 7 → F)).hammingMinDist = 4 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hcw := vecStarMul_octonary734 hw
  let c : Fin 7 → F := vecStarMul (frobeniusEquiv F 2) ![1, 0, w ^ 2] (octonary734GenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![1, 0, w ^ 2], rfl⟩
  have hc_eq : c = ![1, 0, w ^ 2, 0, 0, w ^ 2 + w ^ 3, w ^ 6 + w ^ 3] := by
    ext j
    rw [show c = _ from hcw ![1, 0, w ^ 2]]
    fin_cases j <;>
      dsimp only [cons_val_zero, cons_val_one, cons_val] <;>
      first | rfl | grind
  have hc_ne : c ≠ 0 := by
    intro h0; rw [hc_eq] at h0; exact one_ne_zero (α := F) (congrFun h0 0)
  have hwt_c : hammingNorm c = 4 := by
    rw [hc_eq, hammingNorm]
    refine le_antisymm ?_ ?_
    · refine le_trans (Finset.card_le_card (t := {0, 2, 5, 6}) ?_) (by decide)
      intro j hj; rw [Finset.mem_filter] at hj; fin_cases j <;> simp_all
    · refine le_trans (by decide) (Finset.card_le_card (s := {0, 2, 5, 6}) ?_)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl | rfl
      · simp
      · simp [pow_ne_zero 2 hw0]
      · simp only [cons_val]
        intro h5
        have : w ^ 3 = 0 := by grind
        exact pow_ne_zero 3 hw0 this
      · simp only [cons_val]
        intro h6
        have : w ^ 3 = 0 := by grind
        exact pow_ne_zero 3 hw0 this
  apply le_antisymm
  · exact hwt_c.le.trans' (Set.hammingMinDist_le_hammingNorm
      (starRowSpan (frobeniusEquiv F 2) (octonary734GenMatrix w)).zero_mem hc_mem hc_ne)
  · rw [Set.hammingMinDist_def]
    refine le_csInf ⟨4, 0, (starRowSpan _ _).zero_mem, c, hc_mem, hc_ne.symm, ?_⟩ ?_
    · rw [hammingDist_zero_left, hwt_c]
    · rintro d ⟨x, hx, y, hy, hxy, rfl⟩
      obtain ⟨u, hu⟩ := mem_starRowSpan.mp (Submodule.sub_mem _ hy hx)
      rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← hu, hcw, hammingNorm]
      refine octonary734_nondegenerate_support hw (u 0) (u 1) (u 2) ?_
      by_contra! hall
      have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hall]
      rw [hu_zero, zero_vecStarMul] at hu
      exact hxy (sub_eq_zero.mp hu.symm).symm

end OctonaryCodes

end Matrix

end Papers.arxiv_2411_09829
