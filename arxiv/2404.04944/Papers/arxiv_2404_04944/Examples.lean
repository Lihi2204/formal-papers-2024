module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2404_04944.Defs

import Mathlib.Tactic.FinCases

/-!
# Explicit Examples of Minors and $U$-Invariant Polynomials (`arXiv:2404.04944`)

This module verifies the explicit matrix-minor and $U$-invariant polynomial examples from Section 2
of A. N. Panov, *"Fields of $U$-invariants of matrix tuples"*, for `5 × 5` and `3 × 3` matrices
over an arbitrary commutative ring `R`, using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_04944

/-! ### `5 × 5` minor examples -/

/-- Explicit `3 × 3` determinant formula for `minorM X 2 3` on a `5 × 5` matrix `X`. -/
theorem example_n5_M34 {R : Type*} [CommRing R] (X : Matrix (Fin 5) (Fin 5) R) :
    minorM X 2 3 =
      Matrix.det ![![X 2 0, X 2 1, X 2 3], ![X 3 0, X 3 1, X 3 3], ![X 4 0, X 4 1, X 4 3]] := by
  rw [minorM_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit `2 × 2` determinant formula for `minorM X 3 4` on a `5 × 5` matrix `X`. -/
theorem example_n5_M45 {R : Type*} [CommRing R] (X : Matrix (Fin 5) (Fin 5) R) :
    minorM X 3 4 = Matrix.det ![![X 3 0, X 3 4], ![X 4 0, X 4 4]] := by
  rw [minorM_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit entry formula for `minorM X 4 2` on a `5 × 5` matrix `X`. -/
theorem example_n5_M53 {R : Type*} [CommRing R] (X : Matrix (Fin 5) (Fin 5) R) :
    minorM X 4 2 = X 4 2 := by
  rw [minorM_def]
  change (X.submatrix (mRow (4 : Fin 5)) (mCol (4 : Fin 5) (2 : Fin 5)) :
    Matrix (Fin 1) (Fin 1) R).det = X 4 2
  rw [Matrix.det_fin_one]
  simp

/-- Explicit `3 × 3` determinant formula for `minorN Y 1 2` on a `5 × 5` matrix `Y`. -/
theorem example_n5_N23 {R : Type*} [CommRing R] (Y : Matrix (Fin 5) (Fin 5) R) :
    minorN Y 1 2 =
      Matrix.det ![![Y 1 0, Y 1 1, Y 1 2], ![Y 3 0, Y 3 1, Y 3 2], ![Y 4 0, Y 4 1, Y 4 2]] := by
  rw [minorN_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit `2 × 2` determinant formula for `minorN Y 0 3` on a `5 × 5` matrix `Y`. -/
theorem example_n5_N14 {R : Type*} [CommRing R] (Y : Matrix (Fin 5) (Fin 5) R) :
    minorN Y 0 3 = Matrix.det ![![Y 0 0, Y 0 1], ![Y 4 0, Y 4 1]] := by
  rw [minorN_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit entry formula for `minorN Y 2 4` on a `5 × 5` matrix `Y`. -/
theorem example_n5_N35 {R : Type*} [CommRing R] (Y : Matrix (Fin 5) (Fin 5) R) :
    minorN Y 2 4 = Y 2 0 := by
  rw [minorN_def]
  change (Y.submatrix (nRow (2 : Fin 5) (4 : Fin 5)) (nCol (4 : Fin 5)) :
    Matrix (Fin 1) (Fin 1) R).det = Y 2 0
  rw [Matrix.det_fin_one]
  simp

/-! ### `3 × 3` corner-minor and invariant-polynomial examples -/

/-- Explicit entry formula for the lower-left `1 × 1` corner minor `cornerMinor X 2` of a
`3 × 3` matrix `X`. -/
theorem example_n3_D3 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    cornerMinor X 2 = X 2 0 := by
  rw [cornerMinor_def]
  change (X.submatrix (mRow (2 : Fin 3)) (nCol (2 : Fin 3)) :
    Matrix (Fin 1) (Fin 1) R).det = X 2 0
  rw [Matrix.det_fin_one]
  simp

/-- Explicit `2 × 2` determinant formula for the corner minor `cornerMinor X 1` of a
`3 × 3` matrix `X`. -/
theorem example_n3_D2 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    cornerMinor X 1 = Matrix.det ![![X 1 0, X 1 1], ![X 2 0, X 2 1]] := by
  rw [cornerMinor_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit determinant identity `cornerMinor X 0 = X.det` for a `3 × 3` matrix `X`. -/
theorem example_n3_D1 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    cornerMinor X 0 = X.det := by
  rw [cornerMinor_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma n3_minorM_row2 {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) (j : Fin 3) :
    minorM X 2 j = X 2 j := by
  rw [minorM_def]
  change (X.submatrix (mRow (2 : Fin 3)) (mCol (2 : Fin 3) j) :
    Matrix (Fin 1) (Fin 1) R).det = X 2 j
  rw [Matrix.det_fin_one]
  simp

private lemma n3_minorN_col2 {R : Type*} [CommRing R]
    (Y : Matrix (Fin 3) (Fin 3) R) (j : Fin 3) :
    minorN Y j 2 = Y j 0 := by
  rw [minorN_def]
  change (Y.submatrix (nRow j (2 : Fin 3)) (nCol (2 : Fin 3)) :
    Matrix (Fin 1) (Fin 1) R).det = Y j 0
  rw [Matrix.det_fin_one]
  simp

private lemma n3_minorN_01 {R : Type*} [CommRing R] (Y : Matrix (Fin 3) (Fin 3) R) :
    minorN Y 0 1 = Matrix.det ![![Y 0 0, Y 0 1], ![Y 2 0, Y 2 1]] := by
  rw [minorN_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma n3_minorN_11 {R : Type*} [CommRing R] (Y : Matrix (Fin 3) (Fin 3) R) :
    minorN Y 1 1 = Matrix.det ![![Y 1 0, Y 1 1], ![Y 2 0, Y 2 1]] := by
  rw [minorN_self, example_n3_D2]

private lemma n3_minorM_11 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    minorM X 1 1 = Matrix.det ![![X 1 0, X 1 1], ![X 2 0, X 2 1]] := by
  have h : minorM X 1 (Fin.rev 1) = cornerMinor X 1 := minorM_rev_self X 1
  have hrev : Fin.rev (1 : Fin 3) = 1 := by decide
  rw [hrev] at h
  rw [h, example_n3_D2]

private lemma n3_minorM_12 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    minorM X 1 2 = Matrix.det ![![X 1 0, X 1 2], ![X 2 0, X 2 2]] := by
  rw [minorM_def]
  apply congrArg Matrix.det
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma fin3_filter_0_1 :
    Finset.univ.filter (fun j : Fin 3 ↦ Fin.rev (2 : Fin 3) ≤ j ∧ j ≤ 1) = {0, 1} := by
  decide

private lemma fin3_filter_0_2 :
    Finset.univ.filter (fun j : Fin 3 ↦ Fin.rev (2 : Fin 3) ≤ j ∧ j ≤ 2) = {0, 1, 2} := by
  decide

private lemma fin3_filter_1_2 :
    Finset.univ.filter (fun j : Fin 3 ↦ Fin.rev (1 : Fin 3) ≤ j ∧ j ≤ 2) = {1, 2} := by
  decide

/-- Explicit bilinear expansion of `invPolyP X Y 2 1` for `3 × 3` matrices `X` and `Y`. -/
theorem example_n3_P32 {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    invPolyP X Y 2 1 =
      X 2 0 * Matrix.det ![![Y 0 0, Y 0 1], ![Y 2 0, Y 2 1]] +
      X 2 1 * Matrix.det ![![Y 1 0, Y 1 1], ![Y 2 0, Y 2 1]] := by
  rw [invPolyP_def, fin3_filter_0_1]
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [n3_minorM_row2, n3_minorM_row2, n3_minorN_01, n3_minorN_11]

/-- Explicit bilinear expansion of `invPolyP X Y 2 2` for `3 × 3` matrices `X` and `Y`. -/
theorem example_n3_P33 {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    invPolyP X Y 2 2 = X 2 0 * Y 0 0 + X 2 1 * Y 1 0 + X 2 2 * Y 2 0 := by
  rw [invPolyP_def, fin3_filter_0_2]
  rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [n3_minorM_row2, n3_minorM_row2, n3_minorM_row2,
    n3_minorN_col2, n3_minorN_col2, n3_minorN_col2, add_assoc]

/-- Explicit bilinear expansion of `invPolyP X Y 1 2` for `3 × 3` matrices `X` and `Y`. -/
theorem example_n3_P23 {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    invPolyP X Y 1 2 =
      Matrix.det ![![X 1 0, X 1 1], ![X 2 0, X 2 1]] * Y 1 0 +
      Matrix.det ![![X 1 0, X 1 2], ![X 2 0, X 2 2]] * Y 2 0 := by
  rw [invPolyP_def, fin3_filter_1_2]
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [n3_minorM_11, n3_minorM_12, n3_minorN_col2, n3_minorN_col2]

end Papers.arxiv_2404_04944
