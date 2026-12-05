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
public import Papers.arxiv_2411_09829.OctonaryCodes
public import Papers.arxiv_2411_09829.QuaternaryCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Generator Matrices and Left `*-LCD` Codes over `GF(4)`, `GF(9)`, and `GF(16)`

This module formalizes the remaining explicit generator matrices in Tables 1 and 2 of
`main.tex` (`arXiv:2411.09829v1`, Section 3.1, lines 699–755)
inside `namespace Papers.«arxiv-2411.09829»` (complementing `QuaternaryCodes` and `OctonaryCodes`):

* **Table 1 (`GF(4)`, lines 699–705)**:
  * Row 6 (`line 699–701`): `Matrix.quaternary1164GenMatrix`, proving row linear independence,
    dimension `6`, left `θ`-`*-LCD` property (`Matrix.isLeftStarLCD_starRowSpan_quaternary1164`),
    and exact minimum Hamming distance `4` (`[11, 6, 4]_4`).
  * Row 7 (`line 703–705`): `Matrix.quaternary1153AltGenMatrix`, proving row linear independence
    via pivot columns `0, 1, 2, 3, 6`, dimension `5`, left `θ`-`*-LCD` property, and the
    weight-`3` codeword `u = ![0, 0, 0, 1, w ^ 2]`.
* **Table 2 (`GF(9)` and `GF(16)`, lines 711–755)**:
  * Row 1 (`line 717–723`): `Matrix.nonary19512GenMatrix` (`5 × 19`, pivot columns `0, 1, 2, 3, 5`).
  * Row 2 (`line 726–731`): `Matrix.nonary19313GenMatrix` (`3 × 19`).
  * Row 3 (`line 734–741`): `Matrix.nonary195GenMatrix` (`5 × 19`, parameterizing the printed
    `w^w` entry at `(3, 10)` by `c310 : F`).
  * Row 4 (`line 744–751`): `Matrix.sedecimal17610GenMatrix` (`6 × 17`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* Generator matrices, row linear independence, and dimensions (`namespace Matrix`):
  `Matrix.quaternary1164GenMatrix`, `Matrix.linearIndependent_row_quaternary1164GenMatrix`,
  `Matrix.quaternary1153AltGenMatrix`, `Matrix.linearIndependent_row_quaternary1153AltGenMatrix`,
  `Matrix.nonary19512GenMatrix`, `Matrix.linearIndependent_row_nonary19512GenMatrix`,
  `Matrix.nonary19313GenMatrix`, `Matrix.linearIndependent_row_nonary19313GenMatrix`,
  `Matrix.nonary195GenMatrix`, `Matrix.linearIndependent_row_nonary195GenMatrix`,
  `Matrix.sedecimal17610GenMatrix`, `Matrix.linearIndependent_row_sedecimal17610GenMatrix`,
  `Matrix.finrank_starRowSpan_of_pivots`, `Matrix.finrank_starRowSpan_quaternary1164`,
  `Matrix.finrank_starRowSpan_quaternary1153Alt`, `Matrix.finrank_starRowSpan_nonary19512`,
  `Matrix.finrank_starRowSpan_nonary19313`, `Matrix.finrank_starRowSpan_nonary195`,
  `Matrix.finrank_starRowSpan_sedecimal17610`.
* Left `*-LCD` and minimum-distance theorems over `GF(4)` (`namespace Matrix`):
  `Matrix.isLeftStarLCD_starRowSpan_quaternary1164`,
  `Matrix.hammingMinDist_starRowSpan_quaternary1164`,
  `Matrix.isLeftStarLCD_starRowSpan_quaternary1153Alt`,
  `Matrix.hammingMinDist_starRowSpan_quaternary1153Alt_le_three`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3.1,
lines 699–755):
* Table 1 Row 6 (`line 699–701`): `Matrix.quaternary1164GenMatrix`,
  `Matrix.finrank_starRowSpan_quaternary1164`, `Matrix.hammingMinDist_starRowSpan_quaternary1164`,
  `Matrix.isLeftStarLCD_starRowSpan_quaternary1164`.
* Table 1 Row 7 (`line 703–705`): `Matrix.quaternary1153AltGenMatrix`,
  `Matrix.finrank_starRowSpan_quaternary1153Alt`,
  `Matrix.isLeftStarLCD_starRowSpan_quaternary1153Alt`,
  `Matrix.hammingMinDist_starRowSpan_quaternary1153Alt_le_three`.
* Table 2 Rows 1–4 (`lines 717–751`): `Matrix.nonary19512GenMatrix`,
  `Matrix.nonary19313GenMatrix`, `Matrix.nonary195GenMatrix`, `Matrix.sedecimal17610GenMatrix`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Helpers for pivot-column row independence and Table 1–2 generator matrices -/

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

private theorem linearIndependent_row_of_echelon_pivots {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (piv : Fin k → Fin n) (hpiv : ∀ i j : Fin k, j < i → M i (piv j) = 0)
    (hdiag : ∀ i : Fin k, M i (piv i) ≠ 0) :
    LinearIndependent F M.row := by
  rw [← Matrix.vecMul_injective_iff]
  intro u v huv
  have hsub (w : Fin k → F) (m : Fin k) :
      ∑ i : Fin k, w i * M i (piv m) =
        w m * M m (piv m) + ∑ i ∈ Finset.univ.filter (· < m), w i * M i (piv m) := by
    have hzero :
        ∀ i ∈ Finset.univ, i ∉ Finset.univ.filter (· ≤ m) → w i * M i (piv m) = 0 := by
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [hpiv i m hi, mul_zero]
    have hm_mem : m ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_rfl⟩
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero, ← Finset.add_sum_erase _ _ hm_mem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  ext j
  rcases j with ⟨j, hj_lt⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hj := congrFun huv (piv ⟨j, hj_lt⟩)
    change ∑ i : Fin k, u i * M i (piv ⟨j, hj_lt⟩) =
      ∑ i : Fin k, v i * M i (piv ⟨j, hj_lt⟩) at hj
    rw [hsub u ⟨j, hj_lt⟩, hsub v ⟨j, hj_lt⟩] at hj
    have hpref : ∑ i ∈ Finset.univ.filter (· < (⟨j, hj_lt⟩ : Fin k)), u i * M i (piv ⟨j, hj_lt⟩) =
        ∑ i ∈ Finset.univ.filter (· < (⟨j, hj_lt⟩ : Fin k)), v i * M i (piv ⟨j, hj_lt⟩) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ih i.1 (Finset.mem_filter.mp hi).2 i.2]
    rw [hpref, add_right_cancel_iff] at hj
    exact mul_right_cancel₀ (hdiag ⟨j, hj_lt⟩) hj

/-- Table 1 Row 6 (`main.tex` lines 699–701): `6 × 11` generator matrix for `[11, 6, 4]_4`. -/
def quaternary1164GenMatrix (w : F) : Matrix (Fin 6) (Fin 11) F :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, w ^ 2, 1, 1, w ^ 2, w],
              ![0, 1, 0, 0, 0, 0, w ^ 2, w, 0, w, 0],
              ![0, 0, 1, 0, 0, 0, 0, 1, w ^ 2, w ^ 2, 1],
              ![0, 0, 0, 1, 0, 0, 0, 0, w, w ^ 2, 1],
              ![0, 0, 0, 0, 1, 0, w ^ 2, 0, 0, 1, w ^ 2],
              ![0, 0, 0, 0, 0, 1, w ^ 2, w ^ 2, w, 1, w ^ 2]]

theorem linearIndependent_row_quaternary1164GenMatrix (w : F) :
    LinearIndependent F (quaternary1164GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Table 1 Row 7 (`main.tex` lines 703–705): `5 × 11` generator matrix over `GF(4)`. -/
def quaternary1153AltGenMatrix (w : F) : Matrix (Fin 5) (Fin 11) F :=
  Matrix.of ![![1, 0, 0, 0, 0, w, 1, w ^ 2, 0, 0, 0],
              ![0, 1, 0, 0, 0, w ^ 2, 0, 1, w ^ 2, w ^ 2, 0],
              ![0, 0, 1, 0, 0, 0, 0, w, 1, w, 1],
              ![0, 0, 0, 1, 0, 0, 0, w, 0, w ^ 2, w ^ 2],
              ![0, 0, 0, 0, 0, 0, 1, 1, 0, w, w ^ 2]]

theorem linearIndependent_row_quaternary1153AltGenMatrix (w : F) :
    LinearIndependent F (quaternary1153AltGenMatrix w).row := by
  refine linearIndependent_row_of_echelon_pivots (![0, 1, 2, 3, 6] : Fin 5 → Fin 11)
    (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp [quaternary1153AltGenMatrix] at hij ⊢
  · fin_cases i <;> simp [quaternary1153AltGenMatrix]

/-- Table 2 Row 1 (`main.tex` lines 717–723): `5 × 19` generator matrix over `GF(9)`. -/
def nonary19512GenMatrix (w : F) : Matrix (Fin 5) (Fin 19) F :=
  Matrix.of
    ![![1, 0, 0, 0, w ^ 7, 0, w, w ^ 5, w, 2, w ^ 3, w ^ 3, w ^ 3, w ^ 3, 0, 1, w ^ 2, w ^ 3, 1],
      ![0, 1, 0, 0, w ^ 6, 0, w ^ 2, w ^ 3, w ^ 2, 0, w ^ 6, w ^ 2, w, 1, w ^ 5, w ^ 3, 0, 2, 1],
      ![0, 0, 1, 0, 1, 0, 2, w ^ 3, 0, w ^ 5, w ^ 3, 0, w ^ 3, 1, 2, w ^ 6, w ^ 6, w ^ 5, w ^ 5],
      ![0, 0, 0, 1, w ^ 5, 0, w ^ 3, w ^ 2, w, w ^ 3, 1, w ^ 2, w ^ 7, w ^ 2, w ^ 3, 2, w ^ 5,
        w ^ 3, w ^ 7],
      ![0, 0, 0, 0, 0, 1, w ^ 7, 2, w ^ 2, w ^ 3, 1, w ^ 7, w ^ 5, w ^ 5, w, w ^ 6, w ^ 7, w, w]]

/-- Explicit matrix-literal unfolding of `Matrix.nonary19512GenMatrix`. -/
theorem nonary19512GenMatrix_def (w : F) :
    nonary19512GenMatrix w =
      Matrix.of
        ![![1, 0, 0, 0, w ^ 7, 0, w, w ^ 5, w, 2, w ^ 3, w ^ 3, w ^ 3, w ^ 3, 0, 1, w ^ 2,
            w ^ 3, 1],
          ![0, 1, 0, 0, w ^ 6, 0, w ^ 2, w ^ 3, w ^ 2, 0, w ^ 6, w ^ 2, w, 1, w ^ 5, w ^ 3, 0,
            2, 1],
          ![0, 0, 1, 0, 1, 0, 2, w ^ 3, 0, w ^ 5, w ^ 3, 0, w ^ 3, 1, 2, w ^ 6, w ^ 6, w ^ 5,
            w ^ 5],
          ![0, 0, 0, 1, w ^ 5, 0, w ^ 3, w ^ 2, w, w ^ 3, 1, w ^ 2, w ^ 7, w ^ 2, w ^ 3, 2, w ^ 5,
            w ^ 3, w ^ 7],
          ![0, 0, 0, 0, 0, 1, w ^ 7, 2, w ^ 2, w ^ 3, 1, w ^ 7, w ^ 5, w ^ 5, w, w ^ 6, w ^ 7, w,
            w]] := by rfl

theorem linearIndependent_row_nonary19512GenMatrix (w : F) :
    LinearIndependent F (nonary19512GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (![0, 1, 2, 3, 5] : Fin 5 → Fin 19) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [nonary19512GenMatrix]

/-- Table 2 Row 2 (`main.tex` lines 726–731): `3 × 19` generator matrix over `GF(9)`. -/
def nonary19313GenMatrix (w : F) : Matrix (Fin 3) (Fin 19) F :=
  Matrix.of
    ![![1, 0, 0, 0, w ^ 7, 0, w, w ^ 5, w, 2, w ^ 3, w ^ 3, w ^ 3, w ^ 3, 0, 1, w ^ 2, w ^ 3, 1],
      ![0, 1, 0, 0, w ^ 2, 0, w ^ 6, w, w ^ 6, 0, w ^ 2, w ^ 6, w ^ 3, 1, w ^ 7, w, 0, 2, 1],
      ![0, 0, 1, 0, 0, 1, 0, 2, w ^ 3, 0, w ^ 5, w ^ 3, 0, w ^ 3, 1, 2, w ^ 6, w ^ 5, w ^ 5]]

/-- Explicit matrix-literal unfolding of `Matrix.nonary19313GenMatrix`. -/
theorem nonary19313GenMatrix_def (w : F) :
    nonary19313GenMatrix w =
      Matrix.of
        ![![1, 0, 0, 0, w ^ 7, 0, w, w ^ 5, w, 2, w ^ 3, w ^ 3, w ^ 3, w ^ 3, 0, 1, w ^ 2,
            w ^ 3, 1],
          ![0, 1, 0, 0, w ^ 2, 0, w ^ 6, w, w ^ 6, 0, w ^ 2, w ^ 6, w ^ 3, 1, w ^ 7, w, 0, 2, 1],
          ![0, 0, 1, 0, 0, 1, 0, 2, w ^ 3, 0, w ^ 5, w ^ 3, 0, w ^ 3, 1, 2, w ^ 6, w ^ 5,
            w ^ 5]] := by rfl

theorem linearIndependent_row_nonary19313GenMatrix (w : F) :
    LinearIndependent F (nonary19313GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Table 2 Row 3 (`main.tex` lines 734–741): `5 × 19` generator matrix over `GF(9)`, with the
printed `w^w` entry at `(3, 10)` parameterized by `c310 : F`. -/
def nonary195GenMatrix (w c310 : F) : Matrix (Fin 5) (Fin 19) F :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 1, w ^ 7, 2, w ^ 2, w ^ 3, 1, w ^ 7, w ^ 5, w ^ 5, w, w ^ 6, w ^ 7, w, w],
      ![0, 1, 0, 0, w ^ 5, 0, w ^ 3, w ^ 7, w ^ 3, 2, w, w, w, w, 0, 1, w ^ 6, w, 1],
      ![0, 0, 1, 0, w ^ 2, 0, w ^ 2, w ^ 3, w ^ 2, 0, w ^ 6, w ^ 2, w, 1, w ^ 5, w ^ 3, 0, 2, 1],
      ![0, 0, 0, 1, 1, 0, 2, w, 0, w ^ 7, c310, 0, w ^ 2, 1, 2, w ^ 2, w ^ 2, w ^ 7, w ^ 7],
      ![0, 0, 0, 0, w ^ 5, 0, w ^ 3, w ^ 2, w, w ^ 3, 1, w ^ 2, w ^ 7, w ^ 2, w ^ 3, 2, w ^ 5,
        w ^ 3, w ^ 7]]

/-- Explicit matrix-literal unfolding of `Matrix.nonary195GenMatrix`. -/
theorem nonary195GenMatrix_def (w c310 : F) :
    nonary195GenMatrix w c310 =
      Matrix.of
        ![![1, 0, 0, 0, 0, 1, w ^ 7, 2, w ^ 2, w ^ 3, 1, w ^ 7, w ^ 5, w ^ 5, w, w ^ 6, w ^ 7,
            w, w],
          ![0, 1, 0, 0, w ^ 5, 0, w ^ 3, w ^ 7, w ^ 3, 2, w, w, w, w, 0, 1, w ^ 6, w, 1],
          ![0, 0, 1, 0, w ^ 2, 0, w ^ 2, w ^ 3, w ^ 2, 0, w ^ 6, w ^ 2, w, 1, w ^ 5, w ^ 3, 0,
            2, 1],
          ![0, 0, 0, 1, 1, 0, 2, w, 0, w ^ 7, c310, 0, w ^ 2, 1, 2, w ^ 2, w ^ 2, w ^ 7, w ^ 7],
          ![0, 0, 0, 0, w ^ 5, 0, w ^ 3, w ^ 2, w, w ^ 3, 1, w ^ 2, w ^ 7, w ^ 2, w ^ 3, 2, w ^ 5,
            w ^ 3, w ^ 7]] := by rfl

theorem linearIndependent_row_nonary195GenMatrix {w : F} (hw : w ≠ 0) (c310 : F) :
    LinearIndependent F (nonary195GenMatrix w c310).row := by
  refine linearIndependent_row_of_echelon_pivots (fun j ↦ Fin.castLE (by decide) j)
    (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp [nonary195GenMatrix] at hij ⊢
  · fin_cases i <;> simp [nonary195GenMatrix, pow_ne_zero 5 hw]

/-- Table 2 Row 4 (`main.tex` lines 744–751): `6 × 17` generator matrix over `GF(16)`. -/
def sedecimal17610GenMatrix (w : F) : Matrix (Fin 6) (Fin 17) F :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, w ^ 10, w ^ 4, w ^ 6, w ^ 4, w ^ 13, w, w ^ 9, w ^ 13, w ^ 5, 1],
      ![0, 1, 0, 0, 0, 0, w ^ 12, w ^ 10, w ^ 9, w ^ 11, w ^ 11, w ^ 12, w ^ 2, w ^ 13, w ^ 12,
        w ^ 12, w ^ 12],
      ![0, 0, 1, 0, 0, 0, w ^ 14, w ^ 7, w ^ 8, w ^ 9, w ^ 10, w, w ^ 10, w ^ 5, w ^ 12, 1, w],
      ![0, 0, 0, 1, 0, 0, w ^ 3, w ^ 3, w ^ 9, w ^ 12, w ^ 6, w ^ 3, w ^ 2, w ^ 3, 1, w ^ 3, 1],
      ![0, 0, 0, 0, 1, 0, w ^ 5, w ^ 2, w ^ 12, w ^ 5, w ^ 10, w ^ 12, w ^ 4, w ^ 6, w ^ 9,
        w ^ 10, w ^ 12],
      ![0, 0, 0, 0, 0, 1, w ^ 10, 1, w ^ 10, w ^ 5, w ^ 10, 1, w ^ 10, 1, w ^ 5, 1, 1]]

/-- Explicit matrix-literal unfolding of `Matrix.sedecimal17610GenMatrix`. -/
theorem sedecimal17610GenMatrix_def (w : F) :
    sedecimal17610GenMatrix w =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, w ^ 10, w ^ 4, w ^ 6, w ^ 4, w ^ 13, w, w ^ 9, w ^ 13, w ^ 5, 1],
          ![0, 1, 0, 0, 0, 0, w ^ 12, w ^ 10, w ^ 9, w ^ 11, w ^ 11, w ^ 12, w ^ 2, w ^ 13, w ^ 12,
            w ^ 12, w ^ 12],
          ![0, 0, 1, 0, 0, 0, w ^ 14, w ^ 7, w ^ 8, w ^ 9, w ^ 10, w, w ^ 10, w ^ 5, w ^ 12, 1, w],
          ![0, 0, 0, 1, 0, 0, w ^ 3, w ^ 3, w ^ 9, w ^ 12, w ^ 6, w ^ 3, w ^ 2, w ^ 3, 1, w ^ 3, 1],
          ![0, 0, 0, 0, 1, 0, w ^ 5, w ^ 2, w ^ 12, w ^ 5, w ^ 10, w ^ 12, w ^ 4, w ^ 6, w ^ 9,
            w ^ 10, w ^ 12],
          ![0, 0, 0, 0, 0, 1, w ^ 10, 1, w ^ 10, w ^ 5, w ^ 10, 1, w ^ 10, 1, w ^ 5, 1,
            1]] := by rfl

theorem linearIndependent_row_sedecimal17610GenMatrix (w : F) :
    LinearIndependent F (sedecimal17610GenMatrix w).row := by
  refine linearIndependent_row_of_pivots (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `k` of `starRowSpan θ G` for any `k × n` matrix `G` with unit pivot columns
over a field `F`. -/
theorem finrank_starRowSpan_of_pivots {k n : ℕ} (θ : F ≃+* F) {G : Matrix (Fin k) (Fin n) F}
    (piv : Fin k → Fin n) (hpiv : ∀ i j : Fin k, G i (piv j) = if i = j then 1 else 0) :
    Module.finrank F (starRowSpan θ G) = k := by
  have hli : LinearIndependent F ((rowAutAddEquiv θ).symm G).row := by
    refine linearIndependent_row_of_pivots piv fun i j ↦ ?_
    rw [rowAutAddEquiv_symm_apply, hpiv]
    split_ifs <;> simp
  rw [starRowSpan_eq_generatedBy, finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- Dimension `6` of `starRowSpan θ (quaternary1164GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_quaternary1164 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (quaternary1164GenMatrix w)) = 6 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `5` of `starRowSpan θ (quaternary1153AltGenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_quaternary1153Alt (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (quaternary1153AltGenMatrix w)) = 5 := by
  have hli : LinearIndependent F ((rowAutAddEquiv θ).symm (quaternary1153AltGenMatrix w)).row := by
    refine linearIndependent_row_of_echelon_pivots (![0, 1, 2, 3, 6] : Fin 5 → Fin 11)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · rw [rowAutAddEquiv_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [quaternary1153AltGenMatrix] at hij ⊢
    · rw [rowAutAddEquiv_symm_apply]
      fin_cases i <;> simp [quaternary1153AltGenMatrix]
  rw [starRowSpan_eq_generatedBy, finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- Dimension `5` of `starRowSpan θ (nonary19512GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_nonary19512 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (nonary19512GenMatrix w)) = 5 := by
  refine finrank_starRowSpan_of_pivots θ (![0, 1, 2, 3, 5] : Fin 5 → Fin 19) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [nonary19512GenMatrix]

/-- Dimension `3` of `starRowSpan θ (nonary19313GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_nonary19313 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (nonary19313GenMatrix w)) = 3 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Dimension `5` of `starRowSpan θ (nonary195GenMatrix w c310)` over any field `F` for
`w ≠ 0`. -/
theorem finrank_starRowSpan_nonary195 (θ : F ≃+* F) {w : F} (hw : w ≠ 0) (c310 : F) :
    Module.finrank F (starRowSpan θ (nonary195GenMatrix w c310)) = 5 := by
  have hli : LinearIndependent F ((rowAutAddEquiv θ).symm (nonary195GenMatrix w c310)).row := by
    refine linearIndependent_row_of_echelon_pivots (fun j ↦ Fin.castLE (by decide) j)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · rw [rowAutAddEquiv_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [nonary195GenMatrix] at hij ⊢
    · rw [rowAutAddEquiv_symm_apply]
      fin_cases i
      · simp [nonary195GenMatrix]
      · simp [nonary195GenMatrix]
      · simp [nonary195GenMatrix]
      · simp [nonary195GenMatrix]
      · simp [nonary195GenMatrix, hw]
  rw [starRowSpan_eq_generatedBy, finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]

/-- Dimension `6` of `starRowSpan θ (sedecimal17610GenMatrix w)` over any field `F`. -/
theorem finrank_starRowSpan_sedecimal17610 (θ : F ≃+* F) (w : F) :
    Module.finrank F (starRowSpan θ (sedecimal17610GenMatrix w)) = 6 := by
  refine finrank_starRowSpan_of_pivots θ (fun j ↦ Fin.castLE (by decide) j) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

end GeneratorMatrices

/-! ### Left `*-LCD` and minimum-distance theorems over `GF(4)` -/

section QuaternaryTableCodes

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem frobeniusEquiv_two_zpow_neg_step (m : ℤ) (y : F) :
    ((frobeniusEquiv F 2) ^ (m - 1 : ℤ)) y =
      (frobeniusEquiv F 2).symm (((frobeniusEquiv F 2) ^ m) y) := by
  rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
  have hmul : ((frobeniusEquiv F 2) ^ m) * (frobeniusEquiv F 2).symm =
      (frobeniusEquiv F 2).symm * ((frobeniusEquiv F 2) ^ m) := by
    change ((frobeniusEquiv F 2) ^ m) * ((frobeniusEquiv F 2) ^ (-1 : ℤ)) =
      ((frobeniusEquiv F 2) ^ (-1 : ℤ)) * ((frobeniusEquiv F 2) ^ m)
    exact zpow_mul_comm (frobeniusEquiv F 2) m (-1)
  exact DFunLike.congr_fun hmul y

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
            ((frobeniusEquiv F 2).symm x)))))))) ∧
    ((frobeniusEquiv F 2) ^ (-10 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
            ((frobeniusEquiv F 2).symm x))))))))) := by
  have h1 : ((frobeniusEquiv F 2) ^ (-1 : ℤ)) x = (frobeniusEquiv F 2).symm x := by
    rw [zpow_neg_one]; rfl
  have h2 : ((frobeniusEquiv F 2) ^ (-2 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h1] using frobeniusEquiv_two_zpow_neg_step (-1) x
  have h3 : ((frobeniusEquiv F 2) ^ (-3 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h2] using frobeniusEquiv_two_zpow_neg_step (-2) x
  have h4 : ((frobeniusEquiv F 2) ^ (-4 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h3] using frobeniusEquiv_two_zpow_neg_step (-3) x
  have h5 : ((frobeniusEquiv F 2) ^ (-5 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h4] using frobeniusEquiv_two_zpow_neg_step (-4) x
  have h6 : ((frobeniusEquiv F 2) ^ (-6 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm x))))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h5] using frobeniusEquiv_two_zpow_neg_step (-5) x
  have h7 : ((frobeniusEquiv F 2) ^ (-7 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x)))))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h6] using frobeniusEquiv_two_zpow_neg_step (-6) x
  have h8 : ((frobeniusEquiv F 2) ^ (-8 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm x))))))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h7] using frobeniusEquiv_two_zpow_neg_step (-7) x
  have h9 : ((frobeniusEquiv F 2) ^ (-9 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
            ((frobeniusEquiv F 2).symm x)))))))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h8] using frobeniusEquiv_two_zpow_neg_step (-8) x
  have h10 : ((frobeniusEquiv F 2) ^ (-10 : ℤ)) x =
      (frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
        ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
          ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm ((frobeniusEquiv F 2).symm
            ((frobeniusEquiv F 2).symm x))))))))) := by
    simpa only [Int.reduceSub, Int.reduceNeg, h9] using frobeniusEquiv_two_zpow_neg_step (-9) x
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem frobeniusEquiv_two_symm_of_quad {w : F} (hw : w ^ 2 + w + 1 = 0) :
    (frobeniusEquiv F 2).symm w = w ^ 2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  apply (frobeniusEquiv F 2 : F ≃+* F).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
  grind

private theorem frobeniusEquiv_two_symm_sq_of_quad {w : F} (hw : w ^ 2 + w + 1 = 0) :
    (frobeniusEquiv F 2).symm (w ^ 2) = w := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [map_pow, frobeniusEquiv_two_symm_of_quad hw]
  grind

omit [CharP F 2] [PerfectRing F 2] in
private theorem vecStarMul_fin5 {n : ℕ} (θ : F ≃+* F) (u : Fin 5 → F)
    (G : Matrix (Fin 5) (Fin n) F) (j : Fin n) :
    vecStarMul θ u G j =
      u 0 * G 0 j + u 1 * θ.symm (G 1 j) + u 2 * θ.symm (θ.symm (G 2 j)) +
        u 3 * θ.symm (θ.symm (θ.symm (G 3 j))) +
        u 4 * θ.symm (θ.symm (θ.symm (θ.symm (G 4 j)))) := by
  have h2 (y : F) : (θ ^ (2 : ℕ)).symm y = θ.symm (θ.symm y) := by rw [pow_two]; rfl
  have h3 (y : F) : (θ ^ (3 : ℕ)).symm y = θ.symm (θ.symm (θ.symm y)) := by
    rw [pow_succ]; exact congrArg θ.symm (h2 y)
  have h4 (y : F) : (θ ^ (4 : ℕ)).symm y = θ.symm (θ.symm (θ.symm (θ.symm y))) := by
    rw [pow_succ]; exact congrArg θ.symm (h3 y)
  rw [vecStarMul_apply, Fin.sum_univ_five]
  simp [h2, h3, h4, add_assoc]

omit [CharP F 2] [PerfectRing F 2] in
private theorem vecStarMul_fin6 {n : ℕ} (θ : F ≃+* F) (u : Fin 6 → F)
    (G : Matrix (Fin 6) (Fin n) F) (j : Fin n) :
    vecStarMul θ u G j =
      u 0 * G 0 j + u 1 * θ.symm (G 1 j) + u 2 * θ.symm (θ.symm (G 2 j)) +
        u 3 * θ.symm (θ.symm (θ.symm (G 3 j))) +
        u 4 * θ.symm (θ.symm (θ.symm (θ.symm (G 4 j)))) +
        u 5 * θ.symm (θ.symm (θ.symm (θ.symm (θ.symm (G 5 j))))) := by
  have h2 (y : F) : (θ ^ (2 : ℕ)).symm y = θ.symm (θ.symm y) := by rw [pow_two]; rfl
  have h3 (y : F) : (θ ^ (3 : ℕ)).symm y = θ.symm (θ.symm (θ.symm y)) := by
    rw [pow_succ]; exact congrArg θ.symm (h2 y)
  have h4 (y : F) : (θ ^ (4 : ℕ)).symm y = θ.symm (θ.symm (θ.symm (θ.symm y))) := by
    rw [pow_succ]; exact congrArg θ.symm (h3 y)
  have h5 (y : F) : (θ ^ (5 : ℕ)).symm y = θ.symm (θ.symm (θ.symm (θ.symm (θ.symm y)))) := by
    rw [pow_succ]; exact congrArg θ.symm (h4 y)
  rw [vecStarMul_apply, Fin.sum_univ_six]
  simp [h2, h3, h4, h5, add_assoc]

omit [CharP F 2] [PerfectRing F 2] in
private theorem autStarDot_fin11 (θ : F ≃+* F) (x y : Fin 11 → F) :
    autStarDot θ x y =
      x 0 * y 0 + x 1 * (θ ^ (-1 : ℤ)) (y 1) + x 2 * (θ ^ (-2 : ℤ)) (y 2) +
        x 3 * (θ ^ (-3 : ℤ)) (y 3) + x 4 * (θ ^ (-4 : ℤ)) (y 4) + x 5 * (θ ^ (-5 : ℤ)) (y 5) +
        x 6 * (θ ^ (-6 : ℤ)) (y 6) + x 7 * (θ ^ (-7 : ℤ)) (y 7) + x 8 * (θ ^ (-8 : ℤ)) (y 8) +
        x 9 * (θ ^ (-9 : ℤ)) (y 9) + x 10 * (θ ^ (-10 : ℤ)) (y 10) := by
  rw [autStarDot_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, neg_zero, zpow_zero, RingAut.one_apply,
    add_zero, add_assoc]
  norm_num

private def quaternary1164Tail (w u0 u1 u2 u3 u4 u5 : F) : Fin 5 → F :=
  ![u0 * w ^ 2 + u1 * w + u4 * w ^ 2 + u5 * w,
    u0 + u1 * w ^ 2 + u2 + u5 * w,
    u0 + u2 * w ^ 2 + u3 * w ^ 2 + u5 * w ^ 2,
    u0 * w ^ 2 + u1 * w ^ 2 + u2 * w ^ 2 + u3 * w + u4 + u5,
    u0 * w + u2 + u3 + u4 * w ^ 2 + u5 * w]

private def quaternary1164Word (w u0 u1 u2 u3 u4 u5 : F) : Fin 11 → F :=
  ![u0, u1, u2, u3, u4, u5,
    quaternary1164Tail w u0 u1 u2 u3 u4 u5 0,
    quaternary1164Tail w u0 u1 u2 u3 u4 u5 1,
    quaternary1164Tail w u0 u1 u2 u3 u4 u5 2,
    quaternary1164Tail w u0 u1 u2 u3 u4 u5 3,
    quaternary1164Tail w u0 u1 u2 u3 u4 u5 4]

private theorem vecStarMul_quaternary1164 {w : F} (hw : w ^ 2 + w + 1 = 0) (u : Fin 6 → F) :
    vecStarMul (frobeniusEquiv F 2) u (quaternary1164GenMatrix w) =
      quaternary1164Word w (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 := frobeniusEquiv_two_symm_of_quad hw
  have hinv_w2 : (frobeniusEquiv F 2).symm (w ^ 2) = w := frobeniusEquiv_two_symm_sq_of_quad hw
  ext j
  rw [vecStarMul_fin6]
  fin_cases j <;> simp [quaternary1164GenMatrix, quaternary1164Word, quaternary1164Tail,
    hinv_w, hinv_w2]

private theorem vecStarMul_quaternary1153Alt {w : F} (hw : w ^ 2 + w + 1 = 0) (u : Fin 5 → F) :
    vecStarMul (frobeniusEquiv F 2) u (quaternary1153AltGenMatrix w) =
      ![u 0, u 1, u 2, u 3, 0,
        u 0 * w + u 1 * w,
        u 0 + u 4,
        u 0 * w ^ 2 + u 1 + u 2 * w + u 3 * w ^ 2 + u 4,
        u 1 * w + u 2,
        u 1 * w + u 2 * w + u 3 * w + u 4 * w,
        u 2 + u 3 * w + u 4 * w ^ 2] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 := frobeniusEquiv_two_symm_of_quad hw
  have hinv_w2 : (frobeniusEquiv F 2).symm (w ^ 2) = w := frobeniusEquiv_two_symm_sq_of_quad hw
  ext j
  rw [vecStarMul_fin5]
  fin_cases j <;> simp [quaternary1153AltGenMatrix, hinv_w, hinv_w2]

/-- Table 1 Row 6 (`main.tex` line 699–701): over a characteristic-`2` perfect field `F` with
`w² + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (quaternary1164GenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD (and its left `*`-dual in Row 7 is likewise left `*`-LCD). -/
theorem isLeftStarLCD_starRowSpan_quaternary1164 {w : F} (hw : w ^ 2 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (quaternary1164GenMatrix w)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 := frobeniusEquiv_two_symm_of_quad hw
  have hinv_w2 : (frobeniusEquiv F 2).symm (w ^ 2) = w := frobeniusEquiv_two_symm_sq_of_quad hw
  have hz := frobeniusEquiv_two_zpow_apply (F := F)
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have h0 := horth (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0, 0, 0, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![1, 0, 0, 0, 0, 0], rfl⟩)
  have h1 := horth (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0, 0], rfl⟩)
  have h2_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1, 0, 0, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 1, 0, 0, 0], rfl⟩)
  have h3_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0, 0], rfl⟩)
  have h4_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 1, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 1, 0], rfl⟩)
  have h5_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 0, 1]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 0, 1], rfl⟩)
  have h1w := horth (vecStarMul (frobeniusEquiv F 2) ![0, w, 0, 0, 0, 0]
    (quaternary1164GenMatrix w)) (mem_starRowSpan.mpr ⟨![0, w, 0, 0, 0, 0], rfl⟩)
  simp only [autStarDot_fin11, vecStarMul_quaternary1164 hw, quaternary1164Word,
    quaternary1164Tail, cons_val, hz, map_mul, hinv_w, hinv_w2,
    map_one, map_zero, one_mul, zero_mul, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1 h2_eq h3_eq h4_eq h5_eq h1w
  clear hz
  have hu3 : u 3 = u 0 * w + u 1 * w + u 2 * w ^ 2 := by grind
  have hu5 : u 5 = u 0 * w + u 2 * w ^ 2 := by grind
  have hu4 : u 4 = u 1 := by grind
  have hu2 : u 2 = u 1 * w := by grind
  have hu1 : u 1 = u 0 * w ^ 2 := by grind
  have hu0 : u 0 = 0 := by grind
  have hu1' : u 1 = 0 := by grind
  have hu2' : u 2 = 0 := by grind
  have hu3' : u 3 = 0 := by grind
  have hu4' : u 4 = 0 := by grind
  have hu5' : u 5 = 0 := by grind
  have hu : u = 0 := by
    ext i
    fin_cases i
    · exact hu0
    · exact hu1'
    · exact hu2'
    · exact hu3'
    · exact hu4'
    · exact hu5'
  rw [hu, zero_vecStarMul]

omit [PerfectRing F 2] in
private theorem quaternary1164_two_support_pair_lo {w : F} (hw : w ^ 2 + w + 1 = 0)
    (u0 u1 u2 u3 u4 u5 : F) (i1 i2 : Fin 6) (hi1 : i1 ≤ 2) (hi : i1 ≠ i2)
    (hother : ∀ i : Fin 6, i ≠ i1 → i ≠ i2 → (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i = 0)
    (hnz1 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i1 ≠ 0)
    (hnz2 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i2 ≠ 0) :
    ∃ p1 p2 : Fin 5, p1 ≠ p2 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p1 ≠ 0 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p2 ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hu_nz : ∀ i : Fin 6, (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i ≠ 0 →
      (i = 0 ∧ u0 ≠ 0) ∨ (i = 1 ∧ u1 ≠ 0) ∨ (i = 2 ∧ u2 ≠ 0) ∨
      (i = 3 ∧ u3 ≠ 0) ∨ (i = 4 ∧ u4 ≠ 0) ∨ (i = 5 ∧ u5 ≠ 0) := by
    intro i hi'
    fin_cases i
    · exact Or.inl ⟨rfl, hi'⟩
    · exact Or.inr (Or.inl ⟨rfl, hi'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi'⟩))))
  have hnz1' := hu_nz i1 hnz1
  have hnz2' := hu_nz i2 hnz2
  have ho0 := hother 0; have ho1 := hother 1; have ho2 := hother 2
  have ho3 := hother 3; have ho4 := hother 4; have ho5 := hother 5
  fin_cases i1 <;> fin_cases i2
  all_goals
    first
    | exact absurd rfl hi
    | exact absurd hi1 (by decide)
    | (simp only [cons_val] at ho0 ho1 ho2 ho3 ho4 ho5
       try specialize ho0 (by decide) (by decide)
       try specialize ho1 (by decide) (by decide)
       try specialize ho2 (by decide) (by decide)
       try specialize ho3 (by decide) (by decide)
       try specialize ho4 (by decide) (by decide)
       try specialize ho5 (by decide) (by decide)
       by_cases h0 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 0 = 0 <;>
         by_cases h1 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 1 = 0 <;>
         by_cases h2' : quaternary1164Tail w u0 u1 u2 u3 u4 u5 2 = 0 <;>
         by_cases h3 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 3 = 0 <;>
         by_cases h4 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 4 = 0
       all_goals
         first
         | exact ⟨0, 1, by decide, h0, h1⟩
         | exact ⟨0, 2, by decide, h0, h2'⟩
         | exact ⟨0, 3, by decide, h0, h3⟩
         | exact ⟨0, 4, by decide, h0, h4⟩
         | exact ⟨1, 2, by decide, h1, h2'⟩
         | exact ⟨1, 3, by decide, h1, h3⟩
         | exact ⟨1, 4, by decide, h1, h4⟩
         | exact ⟨2, 3, by decide, h2', h3⟩
         | exact ⟨2, 4, by decide, h2', h4⟩
         | exact ⟨3, 4, by decide, h3, h4⟩
         | (exfalso; simp only [quaternary1164Tail, cons_val] at h0 h1 h2' h3 h4; grind))

omit [PerfectRing F 2] in
private theorem quaternary1164_two_support_pair_hi {w : F} (hw : w ^ 2 + w + 1 = 0)
    (u0 u1 u2 u3 u4 u5 : F) (i1 i2 : Fin 6) (hi1 : 3 ≤ i1) (hi : i1 ≠ i2)
    (hother : ∀ i : Fin 6, i ≠ i1 → i ≠ i2 → (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i = 0)
    (hnz1 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i1 ≠ 0)
    (hnz2 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i2 ≠ 0) :
    ∃ p1 p2 : Fin 5, p1 ≠ p2 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p1 ≠ 0 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p2 ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hu_nz : ∀ i : Fin 6, (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i ≠ 0 →
      (i = 0 ∧ u0 ≠ 0) ∨ (i = 1 ∧ u1 ≠ 0) ∨ (i = 2 ∧ u2 ≠ 0) ∨
      (i = 3 ∧ u3 ≠ 0) ∨ (i = 4 ∧ u4 ≠ 0) ∨ (i = 5 ∧ u5 ≠ 0) := by
    intro i hi'
    fin_cases i
    · exact Or.inl ⟨rfl, hi'⟩
    · exact Or.inr (Or.inl ⟨rfl, hi'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi'⟩))))
  have hnz1' := hu_nz i1 hnz1
  have hnz2' := hu_nz i2 hnz2
  have ho0 := hother 0; have ho1 := hother 1; have ho2 := hother 2
  have ho3 := hother 3; have ho4 := hother 4; have ho5 := hother 5
  fin_cases i1 <;> fin_cases i2
  all_goals
    first
    | exact absurd rfl hi
    | exact absurd hi1 (by decide)
    | (simp only [cons_val] at ho0 ho1 ho2 ho3 ho4 ho5
       try specialize ho0 (by decide) (by decide)
       try specialize ho1 (by decide) (by decide)
       try specialize ho2 (by decide) (by decide)
       try specialize ho3 (by decide) (by decide)
       try specialize ho4 (by decide) (by decide)
       try specialize ho5 (by decide) (by decide)
       by_cases h0 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 0 = 0 <;>
         by_cases h1 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 1 = 0 <;>
         by_cases h2' : quaternary1164Tail w u0 u1 u2 u3 u4 u5 2 = 0 <;>
         by_cases h3 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 3 = 0 <;>
         by_cases h4 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 4 = 0
       all_goals
         first
         | exact ⟨0, 1, by decide, h0, h1⟩
         | exact ⟨0, 2, by decide, h0, h2'⟩
         | exact ⟨0, 3, by decide, h0, h3⟩
         | exact ⟨0, 4, by decide, h0, h4⟩
         | exact ⟨1, 2, by decide, h1, h2'⟩
         | exact ⟨1, 3, by decide, h1, h3⟩
         | exact ⟨1, 4, by decide, h1, h4⟩
         | exact ⟨2, 3, by decide, h2', h3⟩
         | exact ⟨2, 4, by decide, h2', h4⟩
         | exact ⟨3, 4, by decide, h3, h4⟩
         | (exfalso; simp only [quaternary1164Tail, cons_val] at h0 h1 h2' h3 h4; grind))

omit [PerfectRing F 2] in
private theorem quaternary1164_two_support_pair {w : F} (hw : w ^ 2 + w + 1 = 0)
    (u0 u1 u2 u3 u4 u5 : F) (i1 i2 : Fin 6) (hi : i1 ≠ i2)
    (hother : ∀ i : Fin 6, i ≠ i1 → i ≠ i2 → (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i = 0)
    (hnz1 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i1 ≠ 0)
    (hnz2 : (![u0, u1, u2, u3, u4, u5] : Fin 6 → F) i2 ≠ 0) :
    ∃ p1 p2 : Fin 5, p1 ≠ p2 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p1 ≠ 0 ∧
      quaternary1164Tail w u0 u1 u2 u3 u4 u5 p2 ≠ 0 := by
  rcases le_or_gt i1 2 with hlo | hhi
  · exact quaternary1164_two_support_pair_lo hw u0 u1 u2 u3 u4 u5 i1 i2 hlo hi hother hnz1 hnz2
  · exact quaternary1164_two_support_pair_hi hw u0 u1 u2 u3 u4 u5 i1 i2 hhi hi hother hnz1 hnz2

omit [PerfectRing F 2] in
private theorem quaternary1164_tail_zero_of_three_zero {w : F} (hw : w ^ 2 + w + 1 = 0)
    (u0 u1 u2 u3 u4 u5 : F)
    (h6 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 0 = 0)
    (h7 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 1 = 0)
    (h8 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 2 = 0)
    (h9 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 3 = 0)
    (h10 : quaternary1164Tail w u0 u1 u2 u3 u4 u5 4 = 0)
    (hzero3 : (u0 = 0 ∧ u1 = 0 ∧ u2 = 0) ∨ (u0 = 0 ∧ u1 = 0 ∧ u3 = 0) ∨
      (u0 = 0 ∧ u1 = 0 ∧ u4 = 0) ∨ (u0 = 0 ∧ u1 = 0 ∧ u5 = 0) ∨
      (u0 = 0 ∧ u2 = 0 ∧ u3 = 0) ∨ (u0 = 0 ∧ u2 = 0 ∧ u4 = 0) ∨
      (u0 = 0 ∧ u2 = 0 ∧ u5 = 0) ∨ (u0 = 0 ∧ u3 = 0 ∧ u4 = 0) ∨
      (u0 = 0 ∧ u3 = 0 ∧ u5 = 0) ∨ (u0 = 0 ∧ u4 = 0 ∧ u5 = 0) ∨
      (u1 = 0 ∧ u2 = 0 ∧ u3 = 0) ∨ (u1 = 0 ∧ u2 = 0 ∧ u4 = 0) ∨
      (u1 = 0 ∧ u2 = 0 ∧ u5 = 0) ∨ (u1 = 0 ∧ u3 = 0 ∧ u4 = 0) ∨
      (u1 = 0 ∧ u3 = 0 ∧ u5 = 0) ∨ (u1 = 0 ∧ u4 = 0 ∧ u5 = 0) ∨
      (u2 = 0 ∧ u3 = 0 ∧ u4 = 0) ∨ (u2 = 0 ∧ u3 = 0 ∧ u5 = 0) ∨
      (u2 = 0 ∧ u4 = 0 ∧ u5 = 0) ∨ (u3 = 0 ∧ u4 = 0 ∧ u5 = 0)) :
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [quaternary1164Tail, cons_val] at h6 h7 h8 h9 h10
  have h6w := congrArg (w * ·) h6; simp only [mul_zero] at h6w
  have h7w := congrArg (w * ·) h7; simp only [mul_zero] at h7w
  have h8w := congrArg (w * ·) h8; simp only [mul_zero] at h8w
  have h9w := congrArg (w * ·) h9; simp only [mul_zero] at h9w
  have h10w := congrArg (w * ·) h10; simp only [mul_zero] at h10w
  rcases hzero3 with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ |
    ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ |
    ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ |
    ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ |
    ⟨z1, z2, z3⟩
  all_goals
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

omit [PerfectRing F 2] in
private theorem quaternary1164_support_of_tail_ne_zero [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 1 = 0) (u0 u1 u2 u3 u4 u5 : F)
    (hne : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0 ∨ u4 ≠ 0 ∨ u5 ≠ 0)
    (htail : ¬ (
      quaternary1164Word w u0 u1 u2 u3 u4 u5 6 = 0 ∧
      quaternary1164Word w u0 u1 u2 u3 u4 u5 7 = 0 ∧
      quaternary1164Word w u0 u1 u2 u3 u4 u5 8 = 0 ∧
      quaternary1164Word w u0 u1 u2 u3 u4 u5 9 = 0 ∧
      quaternary1164Word w u0 u1 u2 u3 u4 u5 10 = 0)) :
    4 ≤ (Finset.univ.filter fun j : Fin 11 ↦
      quaternary1164Word w u0 u1 u2 u3 u4 u5 j ≠ 0).card := by
  let c := quaternary1164Word w u0 u1 u2 u3 u4 u5
  change 4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ c j ≠ 0).card
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  by_contra! hlt3
  have hsub_le (s : Finset (Fin 11)) (hs : ∀ j ∈ s, c j ≠ 0) : s.card ≤ 3 :=
    (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs j hj⟩).trans
      (Nat.lt_succ_iff.mp hlt3)
  let uvec : Fin 6 → F := ![u0, u1, u2, u3, u4, u5]
  have hnz_tail : ∃ jt ∈ ({6, 7, 8, 9, 10} : Finset (Fin 11)), c jt ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htail ⟨hall 6 (by simp), hall 7 (by simp), hall 8 (by simp),
      hall 9 (by simp), hall 10 (by simp)⟩
  obtain ⟨jt, hjt_mem, hjt_ne⟩ := hnz_tail
  clear htail
  have hhead_le2 : (Finset.univ.filter fun i : Fin 6 ↦ uvec i ≠ 0).card ≤ 2 := by
    have hdisj : Disjoint
        ((Finset.univ.filter fun i : Fin 6 ↦ uvec i ≠ 0).image
          fun i : Fin 6 ↦ (Fin.castLE (by decide) i : Fin 11))
        {jt} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hjt_mem <;>
        rcases hjt_mem with rfl | rfl | rfl | rfl | rfl <;> contradiction
    have hcard := hsub_le
      (((Finset.univ.filter fun i : Fin 6 ↦ uvec i ≠ 0).image
          fun i : Fin 6 ↦ (Fin.castLE (by decide) i : Fin 11)) ∪ {jt})
      fun j hj ↦ by
        rcases Finset.mem_union.mp hj with hj1 | hj2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj1
          have hc_eq : c (Fin.castLE (by decide) i) = uvec i := by
            fin_cases i <;> rfl
          rw [hc_eq]
          exact (Finset.mem_filter.mp hi).2
        · rw [Finset.mem_singleton.mp hj2]
          exact hjt_ne
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_singleton] at hcard
    omega
  have hnot3 (i1 i2 i3 : Fin 6) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
      (nz1 : uvec i1 ≠ 0) (nz2 : uvec i2 ≠ 0) (nz3 : uvec i3 ≠ 0) : False := by
    have hsub :
        ({i1, i2, i3} : Finset (Fin 6)) ⊆ Finset.univ.filter fun i : Fin 6 ↦ uvec i ≠ 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl <;> assumption
    have hc3 : ({i1, i2, i3} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have := (Finset.card_le_card hsub).trans hhead_le2
    omega
  have hpair_of_two (i1 i2 : Fin 6) (hi : i1 ≠ i2)
      (hother : ∀ i : Fin 6, i ≠ i1 → i ≠ i2 → uvec i = 0)
      (hnz1 : uvec i1 ≠ 0) (hnz2 : uvec i2 ≠ 0) : False := by
    obtain ⟨p1, p2, hpne, hnzp1, hnzp2⟩ :=
      quaternary1164_two_support_pair hw u0 u1 u2 u3 u4 u5 i1 i2 hi hother hnz1 hnz2
    let q1 : Fin 11 := Fin.natAdd 6 p1
    let q2 : Fin 11 := Fin.natAdd 6 p2
    have hq1_eq : c q1 = quaternary1164Tail w u0 u1 u2 u3 u4 u5 p1 := by
      fin_cases p1 <;> rfl
    have hq2_eq : c q2 = quaternary1164Tail w u0 u1 u2 u3 u4 u5 p2 := by
      fin_cases p2 <;> rfl
    have h4 := hsub_le {Fin.castLE (by decide) i1, Fin.castLE (by decide) i2, q1, q2}
      fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · have : c (Fin.castLE (by decide) i1) = uvec i1 := by fin_cases i1 <;> rfl
          rwa [this]
        · have : c (Fin.castLE (by decide) i2) = uvec i2 := by fin_cases i2 <;> rfl
          rwa [this]
        · rw [hq1_eq]; exact hnzp1
        · rw [hq2_eq]; exact hnzp2
    have hcard4 :
        ({Fin.castLE (by decide) i1, Fin.castLE (by decide) i2, q1, q2} :
          Finset (Fin 11)).card = 4 := by
      have h12 : (Fin.castLE (by decide) i1 : Fin 11) ≠ Fin.castLE (by decide) i2 :=
        fun h ↦ hi (Fin.castLE_injective _ h)
      have h1q1 : (Fin.castLE (by decide) i1 : Fin 11) ≠ q1 := by
        intro h; have := congrArg Fin.val h; simp [q1] at this; omega
      have h1q2 : (Fin.castLE (by decide) i1 : Fin 11) ≠ q2 := by
        intro h; have := congrArg Fin.val h; simp [q2] at this; omega
      have h2q1 : (Fin.castLE (by decide) i2 : Fin 11) ≠ q1 := by
        intro h; have := congrArg Fin.val h; simp [q1] at this; omega
      have h2q2 : (Fin.castLE (by decide) i2 : Fin 11) ≠ q2 := by
        intro h; have := congrArg Fin.val h; simp [q2] at this; omega
      have hq12 : q1 ≠ q2 := fun h ↦ hpne (Fin.ext (by
        have := congrArg Fin.val h; dsimp [q1, q2] at this; omega))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hq12]
      · simp [h2q1, h2q2]
      · simp [h12, h1q1, h1q2]
    omega
  have hother_vec (i1 i2 : Fin 6)
      (h0 : i1 = 0 ∨ i2 = 0 ∨ u0 = 0) (h1 : i1 = 1 ∨ i2 = 1 ∨ u1 = 0)
      (h2 : i1 = 2 ∨ i2 = 2 ∨ u2 = 0) (h3 : i1 = 3 ∨ i2 = 3 ∨ u3 = 0)
      (h4 : i1 = 4 ∨ i2 = 4 ∨ u4 = 0) (h5 : i1 = 5 ∨ i2 = 5 ∨ u5 = 0) :
      ∀ i : Fin 6, i ≠ i1 → i ≠ i2 → uvec i = 0 := by
    intro i hi1 hi2
    fin_cases i
    · rcases h0 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
    · rcases h1 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
    · rcases h2 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
    · rcases h3 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
    · rcases h4 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
    · rcases h5 with rfl | rfl | h
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · exact h
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  by_cases a0 : u0 = 0 <;> by_cases a1 : u1 = 0 <;> by_cases a2 : u2 = 0 <;>
    by_cases a3 : u3 = 0 <;> by_cases a4 : u4 = 0 <;> by_cases a5 : u5 = 0
  all_goals
    try first
    | exact hnot3 0 1 2 (by decide) (by decide) (by decide) a0 a1 a2
    | exact hnot3 0 1 3 (by decide) (by decide) (by decide) a0 a1 a3
    | exact hnot3 0 1 4 (by decide) (by decide) (by decide) a0 a1 a4
    | exact hnot3 0 1 5 (by decide) (by decide) (by decide) a0 a1 a5
    | exact hnot3 0 2 3 (by decide) (by decide) (by decide) a0 a2 a3
    | exact hnot3 0 2 4 (by decide) (by decide) (by decide) a0 a2 a4
    | exact hnot3 0 2 5 (by decide) (by decide) (by decide) a0 a2 a5
    | exact hnot3 0 3 4 (by decide) (by decide) (by decide) a0 a3 a4
    | exact hnot3 0 3 5 (by decide) (by decide) (by decide) a0 a3 a5
    | exact hnot3 0 4 5 (by decide) (by decide) (by decide) a0 a4 a5
    | exact hnot3 1 2 3 (by decide) (by decide) (by decide) a1 a2 a3
    | exact hnot3 1 2 4 (by decide) (by decide) (by decide) a1 a2 a4
    | exact hnot3 1 2 5 (by decide) (by decide) (by decide) a1 a2 a5
    | exact hnot3 1 3 4 (by decide) (by decide) (by decide) a1 a3 a4
    | exact hnot3 1 3 5 (by decide) (by decide) (by decide) a1 a3 a5
    | exact hnot3 1 4 5 (by decide) (by decide) (by decide) a1 a4 a5
    | exact hnot3 2 3 4 (by decide) (by decide) (by decide) a2 a3 a4
    | exact hnot3 2 3 5 (by decide) (by decide) (by decide) a2 a3 a5
    | exact hnot3 2 4 5 (by decide) (by decide) (by decide) a2 a4 a5
    | exact hnot3 3 4 5 (by decide) (by decide) (by decide) a3 a4 a5
  · exfalso; rcases hne with h | h | h | h | h | h <;> contradiction
  · have := hsub_le {5, 6, 7, 8, 9, 10} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, hw0, pow_ne_zero 2 hw0])
    simp at this
  · have := hsub_le {4, 6, 9, 10} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, pow_ne_zero 2 hw0])
    simp at this
  · exact hpair_of_two 4 5 (by decide) (hother_vec 4 5 (.inr (.inr a0)) (.inr (.inr a1))
      (.inr (.inr a2)) (.inr (.inr a3)) (.inl rfl) (.inr (.inl rfl))) a4 a5
  · have := hsub_le {3, 8, 9, 10} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, hw0, pow_ne_zero 2 hw0])
    simp at this
  · exact hpair_of_two 3 5 (by decide) (hother_vec 3 5 (.inr (.inr a0)) (.inr (.inr a1))
      (.inr (.inr a2)) (.inl rfl) (.inr (.inr a4)) (.inr (.inl rfl))) a3 a5
  · exact hpair_of_two 3 4 (by decide) (hother_vec 3 4 (.inr (.inr a0)) (.inr (.inr a1))
      (.inr (.inr a2)) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr a5))) a3 a4
  · have := hsub_le {2, 7, 8, 9, 10} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, pow_ne_zero 2 hw0])
    simp at this
  · exact hpair_of_two 2 5 (by decide) (hother_vec 2 5 (.inr (.inr a0)) (.inr (.inr a1))
      (.inl rfl) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inl rfl))) a2 a5
  · exact hpair_of_two 2 4 (by decide) (hother_vec 2 4 (.inr (.inr a0)) (.inr (.inr a1))
      (.inl rfl) (.inr (.inr a3)) (.inr (.inl rfl)) (.inr (.inr a5))) a2 a4
  · exact hpair_of_two 2 3 (by decide) (hother_vec 2 3 (.inr (.inr a0)) (.inr (.inr a1))
      (.inl rfl) (.inr (.inl rfl)) (.inr (.inr a4)) (.inr (.inr a5))) a2 a3
  · have := hsub_le {1, 6, 7, 9} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, hw0, pow_ne_zero 2 hw0])
    simp at this
  · exact hpair_of_two 1 5 (by decide) (hother_vec 1 5 (.inr (.inr a0)) (.inl rfl)
      (.inr (.inr a2)) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inl rfl))) a1 a5
  · exact hpair_of_two 1 4 (by decide) (hother_vec 1 4 (.inr (.inr a0)) (.inl rfl)
      (.inr (.inr a2)) (.inr (.inr a3)) (.inr (.inl rfl)) (.inr (.inr a5))) a1 a4
  · exact hpair_of_two 1 3 (by decide) (hother_vec 1 3 (.inr (.inr a0)) (.inl rfl)
      (.inr (.inr a2)) (.inr (.inl rfl)) (.inr (.inr a4)) (.inr (.inr a5))) a1 a3
  · exact hpair_of_two 1 2 (by decide) (hother_vec 1 2 (.inr (.inr a0)) (.inl rfl)
      (.inr (.inl rfl)) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inr a5))) a1 a2
  · have := hsub_le {0, 6, 7, 8, 9, 10} (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [c, quaternary1164Word, quaternary1164Tail, cons_val,
          a0, a1, a2, a3, a4, a5, hw0, pow_ne_zero 2 hw0])
    simp at this
  · exact hpair_of_two 0 5 (by decide) (hother_vec 0 5 (.inl rfl) (.inr (.inr a1))
      (.inr (.inr a2)) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inl rfl))) a0 a5
  · exact hpair_of_two 0 4 (by decide) (hother_vec 0 4 (.inl rfl) (.inr (.inr a1))
      (.inr (.inr a2)) (.inr (.inr a3)) (.inr (.inl rfl)) (.inr (.inr a5))) a0 a4
  · exact hpair_of_two 0 3 (by decide) (hother_vec 0 3 (.inl rfl) (.inr (.inr a1))
      (.inr (.inr a2)) (.inr (.inl rfl)) (.inr (.inr a4)) (.inr (.inr a5))) a0 a3
  · exact hpair_of_two 0 2 (by decide) (hother_vec 0 2 (.inl rfl) (.inr (.inr a1))
      (.inr (.inl rfl)) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inr a5))) a0 a2
  · exact hpair_of_two 0 1 (by decide) (hother_vec 0 1 (.inl rfl) (.inr (.inl rfl))
      (.inr (.inr a2)) (.inr (.inr a3)) (.inr (.inr a4)) (.inr (.inr a5))) a0 a1

omit [PerfectRing F 2] in
private theorem quaternary1164_nondegenerate_support [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 1 = 0) (u0 u1 u2 u3 u4 u5 : F)
    (hne : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0 ∨ u4 ≠ 0 ∨ u5 ≠ 0) :
    4 ≤ (Finset.univ.filter fun j : Fin 11 ↦
      quaternary1164Word w u0 u1 u2 u3 u4 u5 j ≠ 0).card := by
  let c := quaternary1164Word w u0 u1 u2 u3 u4 u5
  change 4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ c j ≠ 0).card
  by_cases htail : c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0
  · by_contra! hlt3
    have hsub_le (s : Finset (Fin 11)) (hs : ∀ j ∈ s, c j ≠ 0) : s.card ≤ 3 :=
      (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs j hj⟩).trans
        (Nat.lt_succ_iff.mp hlt3)
    let uvec : Fin 6 → F := ![u0, u1, u2, u3, u4, u5]
    have hnot4 (i1 i2 i3 i4 : Fin 6)
        (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
        (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
        (nz1 : uvec i1 ≠ 0) (nz2 : uvec i2 ≠ 0) (nz3 : uvec i3 ≠ 0) (nz4 : uvec i4 ≠ 0) :
        False := by
      let q1 : Fin 11 := Fin.castLE (by decide) i1
      let q2 : Fin 11 := Fin.castLE (by decide) i2
      let q3 : Fin 11 := Fin.castLE (by decide) i3
      let q4 : Fin 11 := Fin.castLE (by decide) i4
      have h4 := hsub_le {q1, q2, q3, q4} fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · have : c q1 = uvec i1 := by fin_cases i1 <;> rfl
          rwa [this]
        · have : c q2 = uvec i2 := by fin_cases i2 <;> rfl
          rwa [this]
        · have : c q3 = uvec i3 := by fin_cases i3 <;> rfl
          rwa [this]
        · have : c q4 = uvec i4 := by fin_cases i4 <;> rfl
          rwa [this]
      have hcard4 : ({q1, q2, q3, q4} : Finset (Fin 11)).card = 4 := by
        have hq12 : q1 ≠ q2 := fun h ↦ h12 (Fin.castLE_injective _ h)
        have hq13 : q1 ≠ q3 := fun h ↦ h13 (Fin.castLE_injective _ h)
        have hq14 : q1 ≠ q4 := fun h ↦ h14 (Fin.castLE_injective _ h)
        have hq23 : q2 ≠ q3 := fun h ↦ h23 (Fin.castLE_injective _ h)
        have hq24 : q2 ≠ q4 := fun h ↦ h24 (Fin.castLE_injective _ h)
        have hq34 : q3 ≠ q4 := fun h ↦ h34 (Fin.castLE_injective _ h)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hq34]
        · simp [hq23, hq24]
        · simp [hq12, hq13, hq14]
      omega
    simp only [c, quaternary1164Word, cons_val] at htail
    rcases htail with ⟨h6, h7, h8, h9, h10⟩
    have hall0 : u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 := by
      refine quaternary1164_tail_zero_of_three_zero hw u0 u1 u2 u3 u4 u5 h6 h7 h8 h9 h10 ?_
      by_cases a0 : u0 = 0 <;> by_cases a1 : u1 = 0 <;> by_cases a2 : u2 = 0 <;>
        by_cases a3 : u3 = 0 <;> by_cases a4 : u4 = 0 <;> by_cases a5 : u5 = 0
      all_goals
        first
        | exact absurd hne (by push Not; exact ⟨a0, a1, a2, a3, a4, a5⟩)
        | exact Or.inl ⟨a0, a1, a2⟩
        | exact Or.inr (Or.inl ⟨a0, a1, a3⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨a0, a1, a4⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a1, a5⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a2, a3⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a2, a4⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a2, a5⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a3, a4⟩)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨a0, a3, a5⟩))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨a0, a4, a5⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨a1, a2, a3⟩))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨a1, a2, a4⟩)))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨a1, a2, a5⟩))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a3, a4⟩)))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a3, a5⟩))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a4, a5⟩)))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a2, a3, a4⟩))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨a2, a3, a5⟩)))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨a2, a4, a5⟩))))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨a3, a4, a5⟩))))))))))))))))))
        | exact absurd hne (by
            exfalso
            first
            | exact hnot4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a2 a3
            | exact hnot4 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a2 a4
            | exact hnot4 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a2 a5
            | exact hnot4 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a3 a4
            | exact hnot4 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a3 a5
            | exact hnot4 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a1 a4 a5
            | exact hnot4 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a2 a3 a4
            | exact hnot4 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a2 a3 a5
            | exact hnot4 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a2 a4 a5
            | exact hnot4 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a0 a3 a4 a5
            | exact hnot4 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a1 a2 a3 a4
            | exact hnot4 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a1 a2 a3 a5
            | exact hnot4 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a1 a2 a4 a5
            | exact hnot4 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a1 a3 a4 a5
            | exact hnot4 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) a2 a3 a4 a5)
    rcases hall0 with ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩
    rcases hne with h | h | h | h | h | h <;> exact absurd (by assumption) h
  · exact quaternary1164_support_of_tail_ne_zero hw u0 u1 u2 u3 u4 u5 hne htail

/-- Table 1 Row 6 (`main.tex` line 699–701): over a characteristic-`2` perfect field `F` with
`w² + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (quaternary1164GenMatrix w)` has exact
minimum Hamming distance `4` (`[11, 6, 4]_4`). -/
theorem hammingMinDist_starRowSpan_quaternary1164 [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (quaternary1164GenMatrix w) :
      Set (Fin 11 → F)).hammingMinDist = 4 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hrow1 : vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0] (quaternary1164GenMatrix w) =
      ![0, 1, 0, 0, 0, 0, w, w ^ 2, 0, w ^ 2, 0] := by
    rw [vecStarMul_quaternary1164 hw]
    ext j
    fin_cases j <;> simp [quaternary1164Word, quaternary1164Tail]
  have hrow1_ne :
      vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0] (quaternary1164GenMatrix w) ≠ 0 := by
    intro h0; rw [hrow1] at h0; exact one_ne_zero (α := F) (congrFun h0 1)
  have hrow1_wt :
      hammingNorm
        (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0] (quaternary1164GenMatrix w)) = 4 := by
    rw [hrow1, hammingNorm]
    refine le_antisymm ?_ ?_
    · refine le_trans (Finset.card_le_card (t := {1, 6, 7, 9}) ?_) (by decide)
      intro j hj; rw [Finset.mem_filter] at hj; fin_cases j <;> simp_all
    · refine le_trans (by decide) (Finset.card_le_card (s := {1, 6, 7, 9}) ?_)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl | rfl <;> simp [hw0, pow_ne_zero 2 hw0]
  apply le_antisymm
  · exact hrow1_wt.le.trans' (Set.hammingMinDist_le_hammingNorm
      (starRowSpan (frobeniusEquiv F 2) (quaternary1164GenMatrix w)).zero_mem
      (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0, 0], rfl⟩) hrow1_ne)
  · rw [Set.hammingMinDist_def]
    refine le_csInf ⟨4, ⟨0, (starRowSpan _ _).zero_mem, _,
        mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0, 0], rfl⟩, hrow1_ne.symm, ?_⟩⟩ ?_
    · rw [hammingDist_zero_left, hrow1_wt]
    · rintro d ⟨x, hx, y, hy, hxy, rfl⟩
      obtain ⟨u, hu⟩ := mem_starRowSpan.mp (Submodule.sub_mem _ hx hy)
      have hdist : hammingDist x y = hammingNorm (x - y) := by
        rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_neg_add]
      rw [hdist, ← hu]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 ∨ u 3 ≠ 0 ∨ u 4 ≠ 0 ∨ u 5 ≠ 0 := by
        by_contra! hall
        have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hall]
        rw [hu_zero, zero_vecStarMul] at hu
        exact hxy (sub_eq_zero.mp hu.symm)
      rw [vecStarMul_quaternary1164 hw u, hammingNorm]
      exact quaternary1164_nondegenerate_support hw (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) hne

/-- Table 1 Row 7 (`main.tex` line 703–705): over a characteristic-`2` perfect field `F` with
`w² + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_quaternary1153Alt {w : F} (hw : w ^ 2 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinv_w : (frobeniusEquiv F 2).symm w = w ^ 2 := frobeniusEquiv_two_symm_of_quad hw
  have hinv_w2 : (frobeniusEquiv F 2).symm (w ^ 2) = w := frobeniusEquiv_two_symm_sq_of_quad hw
  have hz := frobeniusEquiv_two_zpow_apply (F := F)
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have h0 := horth (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0, 0, 0]
    (quaternary1153AltGenMatrix w)) (mem_starRowSpan.mpr ⟨![1, 0, 0, 0, 0], rfl⟩)
  have h1 := horth (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0]
    (quaternary1153AltGenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0], rfl⟩)
  have h2_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1, 0, 0]
    (quaternary1153AltGenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 1, 0, 0], rfl⟩)
  have h3_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0]
    (quaternary1153AltGenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0], rfl⟩)
  have h4_eq := horth (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 1]
    (quaternary1153AltGenMatrix w)) (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 1], rfl⟩)
  simp only [autStarDot_fin11, vecStarMul_quaternary1153Alt hw, cons_val, hz, hinv_w, hinv_w2,
    map_one, map_zero, one_mul, zero_mul, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1 h2_eq h3_eq h4_eq
  have hu2_eq : u 2 = u 0 := by grind
  have hu3_eq : u 3 = w ^ 2 * u 1 := by grind
  have hu4_eq : u 4 = w * u 1 := by grind
  have hu1 : u 1 = 0 := by grind
  have hu4 : u 4 = 0 := by grind
  have hu3 : u 3 = 0 := by grind
  have hu0 : u 0 = 0 := by grind
  have hu2 : u 2 = 0 := by grind
  have hu : u = 0 := by
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
    · exact hu4
  rw [hu, zero_vecStarMul]

/-- Table 1 Row 7 (`main.tex` line 703–705): over a characteristic-`2` perfect field `F` with
`w² + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w)` contains the
nonzero codeword
`vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, w ^ 2] (quaternary1153AltGenMatrix w)` of Hamming
weight `3`. -/
theorem hammingMinDist_starRowSpan_quaternary1153Alt_le_three [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w) :
      Set (Fin 11 → F)).hammingMinDist ≤ 3 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let c : Fin 11 → F :=
    vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, w ^ 2] (quaternary1153AltGenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, 0, 0, 1, w ^ 2], rfl⟩
  have hc_eq : c = ![0, 0, 0, 1, 0, 0, w ^ 2, 0, 0, w ^ 2, 0] := by
    dsimp only [c]
    rw [vecStarMul_quaternary1153Alt hw]
    ext j
    fin_cases j
    · change 0 = 0; rfl
    · change 0 = 0; rfl
    · change 0 = 0; rfl
    · change 1 = 1; rfl
    · change 0 = 0; rfl
    · change 0 * w + 0 * w = 0; grind
    · change 0 + w ^ 2 = w ^ 2; grind
    · change 0 * w ^ 2 + 0 + 0 * w + 1 * w ^ 2 + w ^ 2 = 0; grind
    · change 0 * w + 0 = 0; grind
    · change 0 * w + 0 * w + 1 * w + w ^ 2 * w = w ^ 2; grind
    · change 0 + 1 * w + w ^ 2 * w ^ 2 = 0; grind
  have hc3 : c 3 = 1 := by rw [hc_eq]; simp only [cons_val]
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (hc3 ▸ congrFun h0 3)
  have hwt : hammingNorm c ≤ 3 := by
    rw [hammingNorm, hc_eq]
    refine le_trans (Finset.card_le_card (t := {3, 6, 9}) ?_) (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    fin_cases j <;> simp_all
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan (frobeniusEquiv F 2) (quaternary1153AltGenMatrix w)).zero_mem hc_mem hc_ne)

end QuaternaryTableCodes

end Matrix

end Papers.arxiv_2411_09829
