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
public import Papers.arxiv_2411_09829.ScalarProducts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Quaternary Left `*-LCD` Codes over Fields of Order Four

Over any field `F` of order `4` with root `ω` of `X² + X + 1 = 0` and non-trivial involutive
Frobenius automorphism `θ = frobeniusEquiv F 2` (`z ↦ z²`), this module formalizes the concrete
quaternary `[7, 4, 3]_4` left `θ`-`*-LCD` code `F^4 * G` generated under `Matrix.starRowSpan θ`
by the `4 × 7` matrix `Matrix.quaternary743GenMatrix ω`, together with its untwisted systematic
basis matrix `Matrix.quaternary743BasisMatrix ω`, its `3 × 7` systematic parity-check matrix
`Matrix.quaternary743ParityMatrix ω`, and the repaired `3 × 7` Euclidean dual generator matrix
`Matrix.quaternary734DualGenMatrix ω` for `(quaternary743GenMatrix ω).generatedBy`.

We prove over any 4-element field `F` that:
* `θ = frobeniusEquiv F 2` is non-trivial (`θ ≠ RingEquiv.refl F`) and involutive;
* `(rowAutAddEquiv θ).symm (quaternary743GenMatrix ω) = quaternary743BasisMatrix ω`, so
  `quaternary743StarCode θ ω` has generator matrix `quaternary743BasisMatrix ω` and parity-check
  matrix `quaternary743ParityMatrix ω`;
* `quaternary743StarCode θ ω` has dimension `4`, cardinality `256`, and exact minimum Hamming
  distance `3` (proved via the parity-check column criterion with zero codeword enumeration);
* the `*`-Gram matrix `autStarMul θ G (rowAutAddEquiv θ G)ᵀ` has determinant `ω ≠ 0` and is a
  unit in the standard matrix ring `Matrix (Fin 4) (Fin 4) F`, whereas its untwisted preimage
  `(rowAutAddEquiv θ).symm (autStarMul θ G (rowAutAddEquiv θ G)ᵀ)` is singular, so the `*`-Gram
  matrix is not a unit in `AddEquiv.MulTransport (rowAutAddEquiv θ)`;
* `quaternary743StarCode θ ω` is left `θ`-`*-LCD` (`Submodule.IsLeftStarLCD θ`), fails to be
  right `θ`-`*-LCD` (`¬ Submodule.IsRightStarLCD θ`), and fails to be classically Euclidean LCD
  (`¬ Submodule.IsLCD`);
* all properties are instantiated unconditionally on `GaloisField 2 2` in
  `Matrix.quaternary743_galoisField_benchmark`.

## Main declarations

* Non-triviality of Frobenius on fields of order four (`namespace TauCeti.FiniteField`):
  `frobeniusEquiv_ne_refl_of_natCard_eq_four`.
* Generator, untwisted basis, systematic parity-check, and repaired dual matrices
  (`namespace Matrix`):
  `Matrix.quaternary743GenMatrix`, `Matrix.map_quaternary743GenMatrix`,
  `Matrix.linearIndependent_row_quaternary743GenMatrix`,
  `Matrix.quaternary743StarCode`, `Matrix.mem_quaternary743StarCode`,
  `Matrix.quaternary743BasisMatrix`, `Matrix.map_quaternary743BasisMatrix`,
  `Matrix.linearIndependent_row_quaternary743BasisMatrix`,
  `Matrix.vecMul_quaternary743BasisMatrix`,
  `Matrix.quaternary743ParityMatrix`, `Matrix.map_quaternary743ParityMatrix`,
  `Matrix.quaternary743ParityMatrix_mul_transpose_quaternary743BasisMatrix`,
  `Matrix.generatedBy_quaternary743BasisMatrix_eq_checkedBy`,
  `Matrix.quaternary734DualGenMatrix`, `Matrix.map_quaternary734DualGenMatrix`,
  `Matrix.linearIndependent_row_quaternary734DualGenMatrix`,
  `Matrix.quaternary734DualGenMatrix_mul_transpose_quaternary743GenMatrix`,
  `Matrix.isParityCheckMatrix_quaternary734DualGenMatrix`,
  `Matrix.generatedBy_quaternary734DualGenMatrix_eq_euclideanDual`,
  `Matrix.printedQuaternary734Row3Matrix_mul_transpose_ne_zero`.
* Parameters `[7, 4, 3]_4`, `*`-Gram matrix properties, left vs right `*-LCD`, and
  `GaloisField 2 2` benchmark (`namespace Matrix`):
  `Matrix.rowAutAddEquiv_symm_quaternary743GenMatrix`,
  `Matrix.rowAutAddEquiv_quaternary743GenMatrix`,
  `Matrix.quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix`,
  `Matrix.isParityCheckMatrix_quaternary743ParityMatrix`,
  `Matrix.finrank_quaternary743StarCode`, `Matrix.natCard_quaternary743StarCode`,
  `Matrix.hammingMinDist_quaternary743StarCode`,
  `Matrix.autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.det_autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.isUnit_autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.rowAutAddEquiv_symm_autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.not_isUnit_mulTransport_autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.isLeftStarLCD_quaternary743StarCode`,
  `Matrix.not_isRightStarLCD_quaternary743StarCode`,
  `Matrix.not_isLCD_quaternary743StarCode`,
  `Matrix.quaternary743_galoisField_benchmark`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3.1,
lines 674–689):
* Table 1 row 2 (`line 685`, `[7, 4, 3]_4` left `*-LCD` code over `GF(4)`):
  `Matrix.quaternary743GenMatrix`, `Matrix.quaternary743StarCode`,
  `Matrix.quaternary743BasisMatrix`, `Matrix.quaternary743ParityMatrix`,
  `Matrix.finrank_quaternary743StarCode`, `Matrix.hammingMinDist_quaternary743StarCode`,
  `Matrix.isUnit_autStarMul_quaternary743GenMatrix_transpose`,
  `Matrix.isLeftStarLCD_quaternary743StarCode`,
  `Matrix.not_isRightStarLCD_quaternary743StarCode`,
  `Matrix.quaternary743_galoisField_benchmark`.
* Table 1 row 3 (`line 688`, `[7, 3, 4]_4` dual matrix over `GF(4)`):
  `Matrix.quaternary734DualGenMatrix`,
  `Matrix.isParityCheckMatrix_quaternary734DualGenMatrix`,
  `Matrix.generatedBy_quaternary734DualGenMatrix_eq_euclideanDual`,
  `Matrix.printedQuaternary734Row3Matrix_mul_transpose_ne_zero`.

-/

public section

namespace Papers.arxiv_2411_09829

open scoped _root_.Matrix

/-! ### Non-triviality of Frobenius on fields of order four -/

section FiniteField

/-- On any field `F` of characteristic `2` and cardinality `4`, the Frobenius automorphism
`frobeniusEquiv F 2` (`z ↦ z²`) is distinct from the identity ring automorphism. -/
theorem frobeniusEquiv_ne_refl_of_natCard_eq_four {F : Type*} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) :
    frobeniusEquiv F 2 ≠ RingEquiv.refl F := by
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  intro h
  have hω_eq : (frobeniusEquiv F 2) ω = (RingEquiv.refl F) ω := congrArg (fun e ↦ e ω) h
  rw [frobeniusEquiv_def, RingEquiv.refl_apply] at hω_eq
  exact one_ne_zero (α := F) (by linear_combination hω - hω_eq - ω * h2)

end FiniteField

namespace Matrix

open _root_.Matrix

/-! ### Generator, untwisted basis, parity-check, and repaired dual matrices -/

section Matrices

variable {F : Type*} [Field F]

private theorem linearIndependent_row_of_left_id {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (h : k ≤ n) (hid : ∀ i j : Fin k, M i (Fin.castLE h j) = if i = j then 1 else 0) :
    LinearIndependent F M.row := by
  rw [← Matrix.vecMul_injective_iff]
  intro u v huv
  ext j
  have hj := congrFun huv (Fin.castLE h j)
  simpa [vecMul, dotProduct, hid] using hj

/-- The `4 × 7` quaternary generator matrix over `F` parameterized by `ω : F`:
`![![1, 0, 0, 0, ω², 0, ω²], ![0, 1, 0, 0, 1, 1, 0],`
`![0, 0, 1, 0, ω², ω, ω²], ![0, 0, 0, 1, 0, ω², 1]]`. -/
def quaternary743GenMatrix (ω : F) : Matrix (Fin 4) (Fin 7) F :=
  Matrix.of ![![1, 0, 0, 0, ω ^ 2, 0, ω ^ 2],
              ![0, 1, 0, 0, 1, 1, 0],
              ![0, 0, 1, 0, ω ^ 2, ω, ω ^ 2],
              ![0, 0, 0, 1, 0, ω ^ 2, 1]]

/-- Explicit matrix-literal unfolding of `Matrix.quaternary743GenMatrix`. -/
theorem quaternary743GenMatrix_def (ω : F) :
    quaternary743GenMatrix ω =
      Matrix.of ![![1, 0, 0, 0, ω ^ 2, 0, ω ^ 2],
                  ![0, 1, 0, 0, 1, 1, 0],
                  ![0, 0, 1, 0, ω ^ 2, ω, ω ^ 2],
                  ![0, 0, 0, 1, 0, ω ^ 2, 1]] := by rfl

/-- Applying a field homomorphism entrywise to `Matrix.quaternary743GenMatrix ω` maps `ω` to
`f ω`. -/
@[simp]
theorem map_quaternary743GenMatrix {K : Type*} [Field K] (f : F →+* K) (ω : F) :
    (quaternary743GenMatrix ω).map f = quaternary743GenMatrix (f ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternary743GenMatrix_def]

/-- The rows of `Matrix.quaternary743GenMatrix ω` are linearly independent over `F` for every
`ω : F`, witnessed by the `4 × 4` identity block in columns `0, 1, 2, 3`. -/
theorem linearIndependent_row_quaternary743GenMatrix (ω : F) :
    LinearIndependent F (quaternary743GenMatrix ω).row := by
  refine linearIndependent_row_of_left_id (by decide) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The length-`7` `*`-generated linear code `F^4 * quaternary743GenMatrix ω` associated with a
field automorphism `θ : F ≃+* F` and parameter `ω : F`. -/
def quaternary743StarCode (θ : F ≃+* F) (ω : F) : Submodule F (Fin 7 → F) :=
  starRowSpan θ (quaternary743GenMatrix ω)

/-- Definitional unfolding of `Matrix.quaternary743StarCode`. -/
theorem quaternary743StarCode_def (θ : F ≃+* F) (ω : F) :
    quaternary743StarCode θ ω = starRowSpan θ (quaternary743GenMatrix ω) := by rfl

@[simp, grind =]
theorem mem_quaternary743StarCode {θ : F ≃+* F} {ω : F} {x : Fin 7 → F} :
    x ∈ quaternary743StarCode θ ω ↔
      ∃ u : Fin 4 → F, vecStarMul θ u (quaternary743GenMatrix ω) = x := by
  rw [quaternary743StarCode_def, mem_starRowSpan]

/-- The untwisted systematic `[I_4 | P]` basis matrix over `F` obtained from
`Matrix.quaternary743GenMatrix ω` after applying `(rowAutAddEquiv (frobeniusEquiv F 2)).symm`
over a field of order `4` (replacing `(3, 5)` entry `ω²` by `ω`). -/
def quaternary743BasisMatrix (ω : F) : Matrix (Fin 4) (Fin 7) F :=
  Matrix.of ![![1, 0, 0, 0, ω ^ 2, 0, ω ^ 2],
              ![0, 1, 0, 0, 1, 1, 0],
              ![0, 0, 1, 0, ω ^ 2, ω, ω ^ 2],
              ![0, 0, 0, 1, 0, ω, 1]]

/-- Explicit matrix-literal unfolding of `Matrix.quaternary743BasisMatrix`. -/
theorem quaternary743BasisMatrix_def (ω : F) :
    quaternary743BasisMatrix ω =
      Matrix.of ![![1, 0, 0, 0, ω ^ 2, 0, ω ^ 2],
                  ![0, 1, 0, 0, 1, 1, 0],
                  ![0, 0, 1, 0, ω ^ 2, ω, ω ^ 2],
                  ![0, 0, 0, 1, 0, ω, 1]] := by rfl

/-- Applying a field homomorphism entrywise to `Matrix.quaternary743BasisMatrix ω` maps `ω` to
`f ω`. -/
@[simp]
theorem map_quaternary743BasisMatrix {K : Type*} [Field K] (f : F →+* K) (ω : F) :
    (quaternary743BasisMatrix ω).map f = quaternary743BasisMatrix (f ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternary743BasisMatrix_def]

/-- The rows of `Matrix.quaternary743BasisMatrix ω` are linearly independent over `F` for every
`ω : F`. -/
theorem linearIndependent_row_quaternary743BasisMatrix (ω : F) :
    LinearIndependent F (quaternary743BasisMatrix ω).row := by
  refine linearIndependent_row_of_left_id (by decide) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Systematic encoding formula for `u ᵥ* quaternary743BasisMatrix ω`. -/
theorem vecMul_quaternary743BasisMatrix (ω : F) (u : Fin 4 → F) :
    u ᵥ* quaternary743BasisMatrix ω =
      ![u 0, u 1, u 2, u 3,
        ω ^ 2 * u 0 + u 1 + ω ^ 2 * u 2,
        u 1 + ω * u 2 + ω * u 3,
        ω ^ 2 * u 0 + ω ^ 2 * u 2 + u 3] := by
  ext j
  fin_cases j <;>
    simp [quaternary743BasisMatrix_def, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- The `3 × 7` systematic parity-check matrix `[Pᵀ | I_3]` associated with
`Matrix.quaternary743BasisMatrix ω` in characteristic `2`. -/
def quaternary743ParityMatrix (ω : F) : Matrix (Fin 3) (Fin 7) F :=
  Matrix.of ![![ω ^ 2, 1, ω ^ 2, 0, 1, 0, 0],
              ![0, 1, ω, ω, 0, 1, 0],
              ![ω ^ 2, 0, ω ^ 2, 1, 0, 0, 1]]

/-- Explicit matrix-literal unfolding of `Matrix.quaternary743ParityMatrix`. -/
theorem quaternary743ParityMatrix_def (ω : F) :
    quaternary743ParityMatrix ω =
      Matrix.of ![![ω ^ 2, 1, ω ^ 2, 0, 1, 0, 0],
                  ![0, 1, ω, ω, 0, 1, 0],
                  ![ω ^ 2, 0, ω ^ 2, 1, 0, 0, 1]] := by rfl

/-- Applying a field homomorphism entrywise to `Matrix.quaternary743ParityMatrix ω` maps `ω` to
`f ω`. -/
@[simp]
theorem map_quaternary743ParityMatrix {K : Type*} [Field K] (f : F →+* K) (ω : F) :
    (quaternary743ParityMatrix ω).map f = quaternary743ParityMatrix (f ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternary743ParityMatrix_def]

/-- Over any field `F` of characteristic `2`, `Matrix.quaternary743ParityMatrix ω` is orthogonal
to the rows of `Matrix.quaternary743BasisMatrix ω`. -/
theorem quaternary743ParityMatrix_mul_transpose_quaternary743BasisMatrix [CharP F 2] (ω : F) :
    quaternary743ParityMatrix ω * (quaternary743BasisMatrix ω)ᵀ = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternary743ParityMatrix_def, quaternary743BasisMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> grind

/-- Over any field `F` of characteristic `2`, the row space of `Matrix.quaternary743BasisMatrix ω`
coincides with the kernel code checked by `Matrix.quaternary743ParityMatrix ω`. -/
theorem generatedBy_quaternary743BasisMatrix_eq_checkedBy [CharP F 2] (ω : F) :
    (quaternary743BasisMatrix ω).generatedBy = (quaternary743ParityMatrix ω).checkedBy := by
  apply le_antisymm
  · rw [generatedBy_le_checkedBy_iff]
    exact quaternary743ParityMatrix_mul_transpose_quaternary743BasisMatrix ω
  · intro x hx
    rw [mem_checkedBy_iff] at hx
    rw [mem_generatedBy_iff]
    refine ⟨![x 0, x 1, x 2, x 3], ?_⟩
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hx0 : (quaternary743ParityMatrix ω *ᵥ x) 0 = 0 := congrFun hx 0
    have hx1 : (quaternary743ParityMatrix ω *ᵥ x) 1 = 0 := congrFun hx 1
    have hx2 : (quaternary743ParityMatrix ω *ᵥ x) 2 = 0 := congrFun hx 2
    simp [quaternary743ParityMatrix_def, mulVec, dotProduct, Fin.sum_univ_seven] at hx0 hx1 hx2
    rw [vecMul_quaternary743BasisMatrix]
    ext j
    fin_cases j <;> simp <;> grind

/-- The repaired `3 × 7` systematic generator matrix `[I_3 | Q]` for the Euclidean dual of
`(quaternary743GenMatrix ω).generatedBy` over a field of characteristic `2` when
`ω² + ω + 1 = 0`. -/
def quaternary734DualGenMatrix (ω : F) : Matrix (Fin 3) (Fin 7) F :=
  Matrix.of ![![1, 0, 0, ω ^ 2, ω ^ 2, ω ^ 2, 1],
              ![0, 1, 0, 1, 1, 0, 1],
              ![0, 0, 1, 1, ω ^ 2, ω ^ 2, ω ^ 2]]

/-- Explicit matrix-literal unfolding of `Matrix.quaternary734DualGenMatrix`. -/
theorem quaternary734DualGenMatrix_def (ω : F) :
    quaternary734DualGenMatrix ω =
      Matrix.of ![![1, 0, 0, ω ^ 2, ω ^ 2, ω ^ 2, 1],
                  ![0, 1, 0, 1, 1, 0, 1],
                  ![0, 0, 1, 1, ω ^ 2, ω ^ 2, ω ^ 2]] := by rfl

/-- Applying a field homomorphism entrywise to `Matrix.quaternary734DualGenMatrix ω` maps `ω` to
`f ω`. -/
@[simp]
theorem map_quaternary734DualGenMatrix {K : Type*} [Field K] (f : F →+* K) (ω : F) :
    (quaternary734DualGenMatrix ω).map f = quaternary734DualGenMatrix (f ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternary734DualGenMatrix_def]

/-- The rows of `Matrix.quaternary734DualGenMatrix ω` are linearly independent over `F` for every
`ω : F`. -/
theorem linearIndependent_row_quaternary734DualGenMatrix (ω : F) :
    LinearIndependent F (quaternary734DualGenMatrix ω).row := by
  refine linearIndependent_row_of_left_id (by decide) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Over any field `F` of characteristic `2` with `ω² + ω + 1 = 0`,
`Matrix.quaternary734DualGenMatrix ω` is orthogonal to the rows of
`Matrix.quaternary743GenMatrix ω`. -/
theorem quaternary734DualGenMatrix_mul_transpose_quaternary743GenMatrix [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    quaternary734DualGenMatrix ω * (quaternary743GenMatrix ω)ᵀ = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternary734DualGenMatrix_def, quaternary743GenMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> grind

/-- Over any field `F` of characteristic `2` with `ω² + ω + 1 = 0`,
`Matrix.quaternary734DualGenMatrix ω` is a parity-check matrix for
`(quaternary743GenMatrix ω).generatedBy`. -/
theorem isParityCheckMatrix_quaternary734DualGenMatrix [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.LinearCode.IsParityCheckMatrix
      (quaternary743GenMatrix ω).generatedBy (quaternary734DualGenMatrix ω) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def]
  have hle : (quaternary743GenMatrix ω).generatedBy ≤ (quaternary734DualGenMatrix ω).checkedBy :=
    generatedBy_le_checkedBy_iff.mpr
      (quaternary734DualGenMatrix_mul_transpose_quaternary743GenMatrix hω)
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [finrank_checkedBy, finrank_generatedBy,
    (linearIndependent_row_quaternary734DualGenMatrix ω).rank_matrix,
    (linearIndependent_row_quaternary743GenMatrix ω).rank_matrix,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- Over any field `F` of characteristic `2` with `ω² + ω + 1 = 0`,
`Matrix.quaternary734DualGenMatrix ω` generates the Euclidean dual of
`(quaternary743GenMatrix ω).generatedBy`. -/
theorem generatedBy_quaternary734DualGenMatrix_eq_euclideanDual [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (quaternary734DualGenMatrix ω).generatedBy =
      (quaternary743GenMatrix ω).generatedBy.euclideanDual := by
  have hpc := isParityCheckMatrix_quaternary734DualGenMatrix hω
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    TauCeti.LinearCode.isGeneratorMatrix_def] at hpc
  exact hpc

/-- With `0` instead of `1` at `0`-indexed entry `(2, 2)`, the un-repaired `3 × 7` matrix is not
orthogonal to the rows of `Matrix.quaternary743GenMatrix ω` over any field of characteristic `2`
with `ω² + ω + 1 = 0`. -/
theorem printedQuaternary734Row3Matrix_mul_transpose_ne_zero [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    Matrix.of ![![1, 0, 0, ω ^ 2, ω ^ 2, ω ^ 2, 1],
                ![0, 1, 0, 1, 1, 0, 1],
                ![0, 0, 0, 1, ω ^ 2, ω ^ 2, ω ^ 2]] * (quaternary743GenMatrix ω)ᵀ ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  intro h0
  have hentry := congrArg (fun M ↦ M 2 2) h0
  simp [quaternary743GenMatrix_def, Matrix.mul_apply, Fin.sum_univ_seven] at hentry
  exact one_ne_zero (α := F) (by grind)

private theorem col_quaternary743ParityMatrix_ne_zero {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (i : Fin 7) : (quaternary743ParityMatrix ω).col i ≠ 0 := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  intro h
  fin_cases i
  all_goals
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Fin.reduceFinMk, Fin.isValue, col_apply, quaternary743ParityMatrix_def, of_apply,
      cons_val_zero, cons_val_one, cons_val, Pi.zero_apply] at h0 h1 h2
    grind

private theorem not_smul_col_quaternary743ParityMatrix {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {i j : Fin 7} (hij : i ≠ j) :
    ¬ ∃ a : F, a • (quaternary743ParityMatrix ω).col i = (quaternary743ParityMatrix ω).col j := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  rintro ⟨a, ha⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij
  all_goals
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp only [Fin.reduceFinMk, Fin.isValue, col_apply, quaternary743ParityMatrix_def, of_apply,
      cons_val_zero, cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    grind

end Matrices

/-! ### Parameters `[7, 4, 3]_4`, `*`-Gram invertibility, and left vs right `*-LCD` -/

section FourElementField

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

private theorem frobeniusEquiv_zpow_two (hF : Nat.card F = 4) :
    (frobeniusEquiv F 2) ^ (2 : ℤ) = 1 := by
  ext x
  exact TauCeti.FiniteField.frobeniusEquiv_involutive hF x

private theorem frobeniusEquiv_zpow_apply (hF : Nat.card F = 4) (z : ℤ) (x : F) :
    ((frobeniusEquiv F 2) ^ z) x = if Even z then x else x ^ 2 := by
  have hsq : (frobeniusEquiv F 2) ^ (2 : ℤ) = 1 := frobeniusEquiv_zpow_two hF
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · have heven : Even z := Int.even_iff.mpr hz
    have hdiv : z = (2 : ℤ) * (z / 2) := by omega
    simp only [heven, ↓reduceIte]
    rw [hdiv, zpow_mul, hsq, one_zpow]
    rfl
  · have hnot : ¬ Even z := by rw [Int.even_iff]; omega
    have hdiv : z = (2 : ℤ) * (z / 2) + 1 := by omega
    simp only [hnot, ↓reduceIte]
    rw [hdiv, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    exact frobeniusEquiv_def F 2 x

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, applying
`(rowAutAddEquiv (frobeniusEquiv F 2)).symm` to `Matrix.quaternary743GenMatrix ω` yields
`Matrix.quaternary743BasisMatrix ω`. -/
theorem rowAutAddEquiv_symm_quaternary743GenMatrix (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (rowAutAddEquiv (frobeniusEquiv F 2)).symm (quaternary743GenMatrix ω) =
      quaternary743BasisMatrix ω := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j
  rw [rowAutAddEquiv_symm_apply, frobeniusEquiv_zpow_apply hF]
  fin_cases i <;> fin_cases j <;>
    simp [quaternary743GenMatrix_def, quaternary743BasisMatrix_def]; grind

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, applying
`rowAutAddEquiv (frobeniusEquiv F 2)` to `Matrix.quaternary743GenMatrix ω` yields
`Matrix.quaternary743BasisMatrix ω`. -/
theorem rowAutAddEquiv_quaternary743GenMatrix (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω) =
      quaternary743BasisMatrix ω := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j
  rw [rowAutAddEquiv_apply, frobeniusEquiv_zpow_apply hF]
  fin_cases i <;> fin_cases j <;>
    simp [quaternary743GenMatrix_def, quaternary743BasisMatrix_def]; grind

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` equals `(quaternary743BasisMatrix ω).generatedBy`. -/
theorem quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    quaternary743StarCode (frobeniusEquiv F 2) ω = (quaternary743BasisMatrix ω).generatedBy := by
  rw [quaternary743StarCode_def, starRowSpan_eq_generatedBy,
    rowAutAddEquiv_symm_quaternary743GenMatrix hF hω]

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, `Matrix.quaternary743ParityMatrix ω` is
a parity-check matrix for `quaternary743StarCode (frobeniusEquiv F 2) ω`. -/
theorem isParityCheckMatrix_quaternary743ParityMatrix (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.LinearCode.IsParityCheckMatrix
      (quaternary743StarCode (frobeniusEquiv F 2) ω) (quaternary743ParityMatrix ω) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def,
    quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω,
    generatedBy_quaternary743BasisMatrix_eq_checkedBy]

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` has dimension `4`. -/
theorem finrank_quaternary743StarCode (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Module.finrank F (quaternary743StarCode (frobeniusEquiv F 2) ω) = 4 := by
  rw [quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω, finrank_generatedBy,
    (linearIndependent_row_quaternary743BasisMatrix ω).rank_matrix, Fintype.card_fin]

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` has `256` codewords. -/
theorem natCard_quaternary743StarCode (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Nat.card (quaternary743StarCode (frobeniusEquiv F 2) ω) = 256 := by
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_quaternary743StarCode hF hω, hF]
  decide

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` has exact minimum Hamming distance `3`. -/
theorem hammingMinDist_quaternary743StarCode [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (quaternary743StarCode (frobeniusEquiv F 2) ω : Set (Fin 7 → F)).hammingMinDist = 3 := by
  have hrow1_mem : (quaternary743BasisMatrix ω).row 1 ∈
      quaternary743StarCode (frobeniusEquiv F 2) ω := by
    rw [quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω]
    exact row_mem_generatedBy (quaternary743BasisMatrix ω) 1
  have hrow1_eq : (quaternary743BasisMatrix ω).row 1 = ![0, 1, 0, 0, 1, 1, 0] := by
    ext j; fin_cases j <;> rfl
  have hrow1_ne : (quaternary743BasisMatrix ω).row 1 ≠ 0 := by
    intro h0
    rw [hrow1_eq] at h0
    exact one_ne_zero (α := F) (congrFun h0 1)
  have hflt : (Finset.univ.filter fun j : Fin 7 ↦
      (![0, 1, 0, 0, 1, 1, 0] : Fin 7 → F) j ≠ 0) = {1, 4, 5} := by
    ext j; fin_cases j <;> simp
  have hrow1_wt : hammingNorm ((quaternary743BasisMatrix ω).row 1) = 3 := by
    rw [hrow1_eq]
    change (Finset.univ.filter fun j : Fin 7 ↦
      (![0, 1, 0, 0, 1, 1, 0] : Fin 7 → F) j ≠ 0).card = 3
    rw [hflt]
    decide
  have hle : (quaternary743StarCode (frobeniusEquiv F 2) ω : Set (Fin 7 → F)).hammingMinDist ≤ 3 :=
    hrow1_wt ▸ Set.hammingMinDist_le_hammingNorm
      (quaternary743StarCode (frobeniusEquiv F 2) ω).zero_mem hrow1_mem hrow1_ne
  have hC_ne_bot : quaternary743StarCode (frobeniusEquiv F 2) ω ≠ ⊥ := by
    intro hbot
    exact hrow1_ne ((Submodule.mem_bot F).mp (hbot ▸ hrow1_mem))
  have hge : 3 ≤ (quaternary743StarCode (frobeniusEquiv F 2) ω : Set (Fin 7 → F)).hammingMinDist :=
    (TauCeti.LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hC_ne_bot
      (isParityCheckMatrix_quaternary743ParityMatrix hF hω)).mpr
      ⟨col_quaternary743ParityMatrix_ne_zero hω,
        fun _ _ hij ↦ not_smul_col_quaternary743ParityMatrix hω hij⟩
  exact le_antisymm hle hge

/-- Explicit `4 × 4` matrix formula for the `*`-Gram matrix
`autStarMul θ (quaternary743GenMatrix ω) (rowAutAddEquiv θ (quaternary743GenMatrix ω))ᵀ` over a
field `F` of order `4` with `ω² + ω + 1 = 0` and `θ = frobeniusEquiv F 2`. -/
theorem autStarMul_quaternary743GenMatrix_transpose (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    autStarMul (frobeniusEquiv F 2) (quaternary743GenMatrix ω)
        (rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω))ᵀ =
      Matrix.of ![![1, ω ^ 2, 0, ω ^ 2],
                  ![ω, 1, 0, ω],
                  ![0, 1, 0, ω],
                  ![ω, ω ^ 2, ω ^ 2, 1]] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [rowAutAddEquiv_quaternary743GenMatrix hF hω]
  ext i j
  rw [autStarMul_apply, Fin.sum_univ_seven]
  simp_rw [frobeniusEquiv_zpow_apply hF]
  fin_cases i <;> fin_cases j <;>
    simp [quaternary743GenMatrix_def, quaternary743BasisMatrix_def] <;> grind

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, the standard determinant of
`autStarMul θ (quaternary743GenMatrix ω) (rowAutAddEquiv θ (quaternary743GenMatrix ω))ᵀ` equals
`ω`. -/
theorem det_autStarMul_quaternary743GenMatrix_transpose (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (autStarMul (frobeniusEquiv F 2) (quaternary743GenMatrix ω)
      (rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω))ᵀ).det = ω := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [autStarMul_quaternary743GenMatrix_transpose hF hω, det_succ_column_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, det_succ_column_zero, Fin.succAbove]
  grind

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, the `*`-Gram matrix
`autStarMul θ (quaternary743GenMatrix ω) (rowAutAddEquiv θ (quaternary743GenMatrix ω))ᵀ` is a
unit in the standard matrix ring `Matrix (Fin 4) (Fin 4) F`. -/
theorem isUnit_autStarMul_quaternary743GenMatrix_transpose (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    IsUnit (autStarMul (frobeniusEquiv F 2) (quaternary743GenMatrix ω)
      (rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω))ᵀ) := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  rw [isUnit_iff_isUnit_det, det_autStarMul_quaternary743GenMatrix_transpose hF hω,
    isUnit_iff_ne_zero]
  exact hω0

/-- Explicit `4 × 4` formula for the untwisted preimage
`(rowAutAddEquiv θ).symm (autStarMul θ G (rowAutAddEquiv θ G)ᵀ)` over a field `F` of order `4`
with `ω² + ω + 1 = 0`. -/
theorem rowAutAddEquiv_symm_autStarMul_quaternary743GenMatrix_transpose (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (rowAutAddEquiv (frobeniusEquiv F 2)).symm
        (autStarMul (frobeniusEquiv F 2) (quaternary743GenMatrix ω)
          (rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω))ᵀ) =
      Matrix.of ![![1, ω ^ 2, 0, ω ^ 2],
                  ![ω ^ 2, 1, 0, ω ^ 2],
                  ![0, 1, 0, ω],
                  ![ω ^ 2, ω, ω, 1]] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [autStarMul_quaternary743GenMatrix_transpose hF hω]
  ext i j
  rw [rowAutAddEquiv_symm_apply, frobeniusEquiv_zpow_apply hF]
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`, the `*`-Gram matrix
`autStarMul θ (quaternary743GenMatrix ω) (rowAutAddEquiv θ (quaternary743GenMatrix ω))ᵀ` is not a
unit in `AddEquiv.MulTransport (rowAutAddEquiv (frobeniusEquiv F 2))`, since its untwisted
preimage annihilates the nonzero message vector `![1, ω, 1, 0]`. -/
theorem not_isUnit_mulTransport_autStarMul_quaternary743GenMatrix_transpose (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    ¬ IsUnit (AddEquiv.MulTransport.ofVal
      (autStarMul (frobeniusEquiv F 2) (quaternary743GenMatrix ω)
        (rowAutAddEquiv (frobeniusEquiv F 2) (quaternary743GenMatrix ω))ᵀ) :
      AddEquiv.MulTransport (rowAutAddEquiv (frobeniusEquiv F 2))) := by
  rw [isUnit_mulTransport_rowAutAddEquiv_iff,
    rowAutAddEquiv_symm_autStarMul_quaternary743GenMatrix_transpose hF hω]
  rintro ⟨u, hu⟩
  let S : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of ![![1, ω ^ 2, 0, ω ^ 2],
                ![ω ^ 2, 1, 0, ω ^ 2],
                ![0, 1, 0, ω],
                ![ω ^ 2, ω, ω, 1]]
  change (u : Matrix (Fin 4) (Fin 4) F) = S at hu
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hker : ![1, ω, 1, 0] ᵥ* S = 0 := by
    ext j
    fin_cases j <;> simp [S, vecMul, dotProduct, Fin.sum_univ_four] <;> grind
  have hid : (![1, ω, 1, 0] : Fin 4 → F) = 0 := by
    calc (![1, ω, 1, 0] : Fin 4 → F)
        = ![1, ω, 1, 0] ᵥ* (1 : Matrix (Fin 4) (Fin 4) F) := (vecMul_one _).symm
      _ = ![1, ω, 1, 0] ᵥ* ((u : Matrix (Fin 4) (Fin 4) F) * ↑u⁻¹) := by rw [Units.mul_inv]
      _ = (![1, ω, 1, 0] ᵥ* S) ᵥ* (↑u⁻¹ : Matrix (Fin 4) (Fin 4) F) := by rw [hu, vecMul_vecMul]
      _ = 0 := by rw [hker, zero_vecMul]
  exact one_ne_zero (α := F) (by simpa using congrFun hid 0)

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` is left `(frobeniusEquiv F 2)`-`*-LCD`. -/
theorem isLeftStarLCD_quaternary743StarCode (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (quaternary743StarCode (frobeniusEquiv F 2) ω) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let B := quaternary743BasisMatrix ω
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  rw [quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω] at hx horth
  obtain ⟨u, rfl⟩ := mem_generatedBy_iff.mp hx
  have h0 := horth (B.row 0) (row_mem_generatedBy B 0)
  have h1 := horth (B.row 1) (row_mem_generatedBy B 1)
  have h2_eq := horth (B.row 2) (row_mem_generatedBy B 2)
  have h1ω := horth (ω • B.row 1) (Submodule.smul_mem _ ω (row_mem_generatedBy B 1))
  rw [vecMul_quaternary743BasisMatrix, autStarDot_eq_sum, Fin.sum_univ_seven] at h0 h1 h2_eq h1ω
  simp_rw [frobeniusEquiv_zpow_apply hF] at h0 h1 h2_eq h1ω
  have he4 : Even (4 : ℤ) := by decide
  have ho5 : ¬ Even (5 : ℤ) := by decide
  have he6 : Even (6 : ℤ) := by decide
  simp [B, quaternary743BasisMatrix_def, he4, ho5, he6] at h0 h1 h2_eq h1ω
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp <;> grind
  rw [hu, zero_vecMul]

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` is not right `(frobeniusEquiv F 2)`-`*-LCD`:
the nonzero codeword `![ω², 1, ω², 0, 1, 0, 0]` belongs to its right `*`-orthogonal. -/
theorem not_isRightStarLCD_quaternary743StarCode (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ¬ Submodule.IsRightStarLCD (frobeniusEquiv F 2)
        (quaternary743StarCode (frobeniusEquiv F 2) ω) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [Submodule.isRightStarLCD_iff_forall,
    quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω]
  intro hLCD
  let w : Fin 7 → F := ![ω ^ 2, 1, ω ^ 2, 0] ᵥ* quaternary743BasisMatrix ω
  have hw_mem : w ∈ (quaternary743BasisMatrix ω).generatedBy :=
    mem_generatedBy_iff.mpr ⟨![ω ^ 2, 1, ω ^ 2, 0], rfl⟩
  have hw_orth : ∀ c ∈ (quaternary743BasisMatrix ω).generatedBy,
      autStarDot (frobeniusEquiv F 2) c w = 0 := by
    intro c hc
    obtain ⟨u, rfl⟩ := mem_generatedBy_iff.mp hc
    rw [autStarDot_eq_sum, Fin.sum_univ_seven]
    simp_rw [frobeniusEquiv_zpow_apply hF]
    simp [w, vecMul_quaternary743BasisMatrix]
    grind
  have hw0 := hLCD w hw_mem hw_orth
  have hw1 : w 1 = 0 := congrFun hw0 1
  simp only [w, vecMul_quaternary743BasisMatrix, Fin.isValue, cons_val_one, cons_val_zero] at hw1
  exact one_ne_zero hw1

/-- Over a field `F` of order `4` with `ω² + ω + 1 = 0`,
`quaternary743StarCode (frobeniusEquiv F 2) ω` is not classically Euclidean LCD (`¬ IsLCD`). -/
theorem not_isLCD_quaternary743StarCode (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ¬ (quaternary743StarCode (frobeniusEquiv F 2) ω).IsLCD := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [Submodule.isLCD_iff_forall,
    quaternary743StarCode_eq_generatedBy_quaternary743BasisMatrix hF hω]
  intro hLCD
  let w : Fin 7 → F := ![ω ^ 2, 1, ω ^ 2, 0] ᵥ* quaternary743BasisMatrix ω
  have hw_mem : w ∈ (quaternary743BasisMatrix ω).generatedBy :=
    mem_generatedBy_iff.mpr ⟨![ω ^ 2, 1, ω ^ 2, 0], rfl⟩
  have hw_orth : ∀ c ∈ (quaternary743BasisMatrix ω).generatedBy, c ⬝ᵥ w = 0 := by
    intro c hc
    obtain ⟨u, rfl⟩ := mem_generatedBy_iff.mp hc
    rw [dotProduct, Fin.sum_univ_seven]
    simp [w, vecMul_quaternary743BasisMatrix]
    grind
  have hw0 := hLCD w hw_mem hw_orth
  have hw1 : w 1 = 0 := congrFun hw0 1
  simp only [w, vecMul_quaternary743BasisMatrix, Fin.isValue, cons_val_one, cons_val_zero] at hw1
  exact one_ne_zero hw1

end FourElementField

/-! ### Unconditional `GaloisField 2 2` non-vacuity benchmark -/

/-- Unconditional intended-domain benchmark over `GaloisField 2 2` with the non-trivial Frobenius
automorphism `θ = frobeniusEquiv (GaloisField 2 2) 2`: there exists a `4 × 7` generator matrix `G`
with linearly independent rows whose `*`-generated code `starRowSpan θ G` is a `[7, 4, 3]_4` code
that is left `θ`-`*-LCD`, is neither right `θ`-`*-LCD` nor classically Euclidean LCD, and whose
`*`-Gram matrix `autStarMul θ G (rowAutAddEquiv θ G)ᵀ` is invertible in the standard matrix ring
while failing to be invertible in the `*`-transported matrix ring. -/
theorem quaternary743_galoisField_benchmark :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    let θ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ G : Matrix (Fin 4) (Fin 7) (GaloisField 2 2),
      θ ≠ RingEquiv.refl (GaloisField 2 2) ∧
      LinearIndependent (GaloisField 2 2) G.row ∧
      Module.finrank (GaloisField 2 2) (starRowSpan θ G) = 4 ∧
      (starRowSpan θ G : Set (Fin 7 → GaloisField 2 2)).hammingMinDist = 3 ∧
      Submodule.IsLeftStarLCD θ (starRowSpan θ G) ∧
      ¬ Submodule.IsRightStarLCD θ (starRowSpan θ G) ∧
      ¬ (starRowSpan θ G).IsLCD ∧
      IsUnit (autStarMul θ G (rowAutAddEquiv θ G)ᵀ) ∧
      ¬ IsUnit (AddEquiv.MulTransport.ofVal (autStarMul θ G (rowAutAddEquiv θ G)ᵀ) :
        AddEquiv.MulTransport (rowAutAddEquiv θ)) := by
  classical
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  refine ⟨quaternary743GenMatrix ω,
    frobeniusEquiv_ne_refl_of_natCard_eq_four hcard,
    linearIndependent_row_quaternary743GenMatrix ω, ?_, ?_, ?_, ?_, ?_,
    isUnit_autStarMul_quaternary743GenMatrix_transpose hcard hω,
    not_isUnit_mulTransport_autStarMul_quaternary743GenMatrix_transpose hcard hω⟩
  · rw [← quaternary743StarCode_def]
    exact finrank_quaternary743StarCode hcard hω
  · rw [← quaternary743StarCode_def]
    exact hammingMinDist_quaternary743StarCode hcard hω
  · rw [← quaternary743StarCode_def]
    exact isLeftStarLCD_quaternary743StarCode hcard hω
  · rw [← quaternary743StarCode_def]
    exact not_isRightStarLCD_quaternary743StarCode hcard hω
  · rw [← quaternary743StarCode_def]
    exact not_isLCD_quaternary743StarCode hcard hω

end Matrix

end Papers.arxiv_2411_09829
