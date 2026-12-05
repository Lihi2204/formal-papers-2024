module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Low-Rank Woodbury Pencil Inversion and Spectral Column Compression

Formalization of the Section 5 introduction (`\label{sec:applications}`, lines 832–1004) of
Jonas Schulze and Jens Saak,
*A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences*, `arXiv:2406.13477v1`, under standard Lean axioms:

1. **Sherman–Morrison–Woodbury pencil inversion**: low-rank updated pencils `(A + α • E) + U * Vᵀ`
   and `M + U * D * Vᵀ`, bidirectional invertibility equivalences, Woodbury inverses, and
   complexification for complex shifts `α : ℂ`.
2. **Low-rank arithmetic & spectral column compression**: block-diagonal sums and differences,
   symmetry and Hermiticity preservation, rank bounds, `needsSizeCompression`,
   `compressionThreshold`, retained eigenvalues (`symmEigenvalues`, `compressedY`,
   `retainedEigenvectors`, `compressedZ`), exact reconstruction for `τ ≤ 0`, and Frobenius
   truncation bounds.
3. **Concrete `Fin 2` spectral compression witness**: `compressionWitnessY` and
   `compressionWitness_fin_two`.

## Main declarations

- `lowRankUpdatedPencil`, `isUnit_add_mul_mul_transpose_iff`, `isUnit_add_mul_mul_transpose`,
  `woodbury_inv_add_mul_mul_transpose`, `isUnit_add_mul_transpose_iff`,
  `woodbury_inv_add_mul_transpose`, `isUnit_lowRankUpdatedPencil_iff`,
  `inv_lowRankUpdatedPencil`, `lowRankUpdatedPencil_map_ofReal_eq`,
  `isUnit_lowRankUpdatedPencil_complex_iff`, `inv_lowRankUpdatedPencil_complex`.
- `lowRank_add_lowRank`, `lowRank_sub_lowRank`, `lowRank_add_lowRank_conjTranspose`,
  `lowRank_sub_lowRank_conjTranspose`, `isSymm_mul_mul_transpose`, `isSymm_lowRank_add_lowRank`,
  `isSymm_lowRank_sub_lowRank`, `isHermitian_lowRank_add_lowRank_conjTranspose`,
  `isHermitian_lowRank_sub_lowRank_conjTranspose`, `rank_mul_mul_transpose_le`,
  `rank_lowRank_add_lowRank_le`, `rank_lowRank_sub_lowRank_le`, `needsSizeCompression`,
  `symmEigenvalues`, `symmEigenvectorUnitary`, `compressionThreshold`,
  `spectrum_map_ofReal_of_isSymm`, `toReal_spectralRadius_map_ofReal_eq`, `CompressedIdx`,
  `compressedY`, `retainedEigenvectors`, `compressedZ`, `range_eigenvalues_compressedY`,
  `spectrum_compressedY`, `compressedZ_mul_compressedY_mul_transpose_of_nonpos`,
  `frobenius_norm_sq_sub_compressed_eq`, `frobenius_norm_sub_compressed_le`,
  `frobenius_norm_qr_sub_compressed_le`.
- `compressionWitnessY`, `compressionWitness_fin_two`.

## Source correspondence

`content.tex`, Section `\label{sec:applications}` (lines 832–1004):
`\label{eq:application:increment}` (947–970) and low-rank arithmetic and spectral column
compression (972–1004).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_13477

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Sherman–Morrison–Woodbury Low-Rank Updated Pencil Inversion -/

section WoodburyPencil

variable {n r R : Type*}

/-- Low-rank updated shifted pencil `(A + α • E) + U * Vᵀ` in ADI increment solves. -/
def lowRankUpdatedPencil [Mul R] [AddCommMonoid R] [SMul R R] [Fintype r]
    (A E : Matrix n n R) (α : R) (U V : Matrix n r R) : Matrix n n R := (A + α • E) + U * Vᵀ
theorem lowRankUpdatedPencil_def [Mul R] [AddCommMonoid R] [SMul R R] [Fintype r]
    (A E : Matrix n n R) (α : R) (U V : Matrix n r R) :
    lowRankUpdatedPencil A E α U V = (A + α • E) + U * Vᵀ := rfl
@[simp, grind =] theorem lowRankUpdatedPencil_apply [CommSemiring R] [Fintype r]
    (A E : Matrix n n R) (α : R) (U V : Matrix n r R) (i j : n) :
    lowRankUpdatedPencil A E α U V i j = A i j + α * E i j + ∑ k : r, U i k * V j k := by
  simp [lowRankUpdatedPencil_def, Matrix.mul_apply]
@[simp, grind =] theorem lowRankUpdatedPencil_zero_left [CommRing R] [Fintype r]
    (A E : Matrix n n R) (α : R) (V : Matrix n r R) :
    lowRankUpdatedPencil A E α 0 V = A + α • E := by simp [lowRankUpdatedPencil_def]
@[simp, grind =] theorem lowRankUpdatedPencil_zero_right [CommRing R] [Fintype r]
    (A E : Matrix n n R) (α : R) (U : Matrix n r R) :
    lowRankUpdatedPencil A E α U 0 = A + α • E := by simp [lowRankUpdatedPencil_def]

variable [CommRing R] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- Bidirectional generalized Woodbury invertibility equivalence for `M + U * D * Vᵀ`. -/
theorem isUnit_add_mul_mul_transpose_iff {M : Matrix n n R} (U V : Matrix n r R)
    {D : Matrix r r R} (hM : IsUnit M) (hD : IsUnit D) :
    IsUnit (M + U * D * Vᵀ) ↔ IsUnit (D⁻¹ + Vᵀ * M⁻¹ * U) := isUnit_add_mul_mul_iff U Vᵀ hM hD

/-- Woodbury invertibility for `M + U * D * Vᵀ`. -/
theorem isUnit_add_mul_mul_transpose {M : Matrix n n R} {U V : Matrix n r R} {D : Matrix r r R}
    (hM : IsUnit M) (hD : IsUnit D) (hCap : IsUnit (D⁻¹ + Vᵀ * M⁻¹ * U)) :
    IsUnit (M + U * D * Vᵀ) := (isUnit_add_mul_mul_transpose_iff U V hM hD).mpr hCap

/-- Generalized Sherman–Morrison–Woodbury inversion formula for `M + U * D * Vᵀ`. -/
theorem woodbury_inv_add_mul_mul_transpose {M : Matrix n n R} {U V : Matrix n r R}
    {D : Matrix r r R} (hM : IsUnit M) (hD : IsUnit D) (hCap : IsUnit (D⁻¹ + Vᵀ * M⁻¹ * U)) :
    (M + U * D * Vᵀ)⁻¹ = M⁻¹ - M⁻¹ * U * (D⁻¹ + Vᵀ * M⁻¹ * U)⁻¹ * Vᵀ * M⁻¹ :=
  add_mul_mul_inv_eq_sub M U D Vᵀ hM hD hCap

/-- Bidirectional Woodbury invertibility equivalence for `M + U * Vᵀ`. -/
theorem isUnit_add_mul_transpose_iff {M : Matrix n n R} (U V : Matrix n r R) (hM : IsUnit M) :
    IsUnit (M + U * Vᵀ) ↔ IsUnit ((1 : Matrix r r R) + Vᵀ * M⁻¹ * U) := isUnit_add_mul_iff U Vᵀ hM

/-- Woodbury inversion formula for `M + U * Vᵀ`. -/
theorem woodbury_inv_add_mul_transpose {M : Matrix n n R} {U V : Matrix n r R}
    (hM : IsUnit M) (hCap : IsUnit ((1 : Matrix r r R) + Vᵀ * M⁻¹ * U)) :
    (M + U * Vᵀ)⁻¹ = M⁻¹ - M⁻¹ * U * ((1 : Matrix r r R) + Vᵀ * M⁻¹ * U)⁻¹ * Vᵀ * M⁻¹ :=
  woodbury_inv_add_mul hM hCap

/-- Shifted-pencil Woodbury invertibility equivalence for `(A + α • E) + U * Vᵀ`. -/
theorem isUnit_lowRankUpdatedPencil_iff (A E : Matrix n n R) (α : R) (U V : Matrix n r R)
    (hP : IsUnit (A + α • E)) :
    IsUnit (lowRankUpdatedPencil A E α U V) ↔
      IsUnit ((1 : Matrix r r R) + Vᵀ * (A + α • E)⁻¹ * U) := by
  rw [lowRankUpdatedPencil_def]; exact isUnit_add_mul_transpose_iff U V hP

/-- Shifted-pencil Sherman–Morrison–Woodbury inversion formula for `(A + α • E) + U * Vᵀ`. -/
theorem inv_lowRankUpdatedPencil {A E : Matrix n n R} {α : R} {U V : Matrix n r R}
    (hP : IsUnit (A + α • E)) (hCap : IsUnit ((1 : Matrix r r R) + Vᵀ * (A + α • E)⁻¹ * U)) :
    (lowRankUpdatedPencil A E α U V)⁻¹ =
      (A + α • E)⁻¹ - (A + α • E)⁻¹ * U * ((1 : Matrix r r R) + Vᵀ * (A + α • E)⁻¹ * U)⁻¹ *
        Vᵀ * (A + α • E)⁻¹ := by
  rw [lowRankUpdatedPencil_def]; exact woodbury_inv_add_mul_transpose hP hCap

end WoodburyPencil

section WoodburyComplexPencil

variable {n r : Type*}

/-- Complexification of a real low-rank updated pencil with complex shift `α : ℂ`. -/
theorem lowRankUpdatedPencil_map_ofReal_eq [Fintype r]
    (A E : Matrix n n ℝ) (α : ℂ) (U V : Matrix n r ℝ) :
    lowRankUpdatedPencil (A.map Complex.ofReal) (E.map Complex.ofReal) α
        (U.map Complex.ofReal) (V.map Complex.ofReal) =
      (A.map Complex.ofReal + α • E.map Complex.ofReal) + (U * Vᵀ).map Complex.ofReal := by
  rw [lowRankUpdatedPencil_def, ← transpose_map]; congr 1; ext i j; simp [Matrix.mul_apply]

variable [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- Complex-shifted Woodbury invertibility for real matrices `A, E, U, V` and `α : ℂ`. -/
theorem isUnit_lowRankUpdatedPencil_complex_iff (A E : Matrix n n ℝ) (α : ℂ)
    (U V : Matrix n r ℝ) (hP : IsUnit (A.map Complex.ofReal + α • E.map Complex.ofReal)) :
    IsUnit (lowRankUpdatedPencil (A.map Complex.ofReal) (E.map Complex.ofReal) α
        (U.map Complex.ofReal) (V.map Complex.ofReal)) ↔
      IsUnit ((1 : Matrix r r ℂ) + (V.map Complex.ofReal)ᵀ *
        (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ * U.map Complex.ofReal) :=
  isUnit_lowRankUpdatedPencil_iff _ _ α _ _ hP

/-- Complex-shifted Woodbury inversion formula for real matrices `A, E, U, V` and `α : ℂ`. -/
theorem inv_lowRankUpdatedPencil_complex {A E : Matrix n n ℝ} {α : ℂ} {U V : Matrix n r ℝ}
    (hP : IsUnit (A.map Complex.ofReal + α • E.map Complex.ofReal))
    (hCap : IsUnit ((1 : Matrix r r ℂ) + (V.map Complex.ofReal)ᵀ *
      (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ * U.map Complex.ofReal)) :
    (lowRankUpdatedPencil (A.map Complex.ofReal) (E.map Complex.ofReal) α
        (U.map Complex.ofReal) (V.map Complex.ofReal))⁻¹ =
      (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ -
        (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ * U.map Complex.ofReal *
          ((1 : Matrix r r ℂ) + (V.map Complex.ofReal)ᵀ *
            (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ * U.map Complex.ofReal)⁻¹ *
          (V.map Complex.ofReal)ᵀ * (A.map Complex.ofReal + α • E.map Complex.ofReal)⁻¹ :=
  inv_lowRankUpdatedPencil hP hCap

end WoodburyComplexPencil

/-! ### 2. Low-Rank Addition/Subtraction and Spectral Column Compression -/

section LowRankArithmetic

variable {n z z₁ z₂ R : Type*}

/-- Block-diagonal factorization of `Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ`. -/
theorem lowRank_add_lowRank [CommRing R] [Fintype z₁] [Fintype z₂]
    (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R) (Y₂ : Matrix z₂ z₂ R) :
    Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ = fromCols Z₁ Z₂ * fromBlocks Y₁ 0 0 Y₂ * (fromCols Z₁ Z₂)ᵀ := by
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add,
    transpose_fromCols, fromCols_mul_fromRows, Matrix.mul_assoc, Matrix.mul_assoc]
/-- Block-diagonal factorization of `Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ`. -/
theorem lowRank_sub_lowRank [CommRing R] [Fintype z₁] [Fintype z₂]
    (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R) (Y₂ : Matrix z₂ z₂ R) :
    Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ =
      fromCols Z₁ Z₂ * fromBlocks Y₁ 0 0 (-Y₂) * (fromCols Z₁ Z₂)ᵀ := by
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add,
    transpose_fromCols, fromCols_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg,
    Matrix.mul_assoc, Matrix.mul_assoc]
/-- Block-diagonal factorization of `Z₁ * Y₁ * Z₁ᴴ + Z₂ * Y₂ * Z₂ᴴ`. -/
theorem lowRank_add_lowRank_conjTranspose [Ring R] [StarRing R] [Fintype z₁] [Fintype z₂]
    (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R) (Y₂ : Matrix z₂ z₂ R) :
    Z₁ * Y₁ * Z₁ᴴ + Z₂ * Y₂ * Z₂ᴴ = fromCols Z₁ Z₂ * fromBlocks Y₁ 0 0 Y₂ * (fromCols Z₁ Z₂)ᴴ := by
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    Matrix.mul_assoc, Matrix.mul_assoc]
/-- Block-diagonal factorization of `Z₁ * Y₁ * Z₁ᴴ - Z₂ * Y₂ * Z₂ᴴ`. -/
theorem lowRank_sub_lowRank_conjTranspose [Ring R] [StarRing R] [Fintype z₁] [Fintype z₂]
    (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R) (Y₂ : Matrix z₂ z₂ R) :
    Z₁ * Y₁ * Z₁ᴴ - Z₂ * Y₂ * Z₂ᴴ =
      fromCols Z₁ Z₂ * fromBlocks Y₁ 0 0 (-Y₂) * (fromCols Z₁ Z₂)ᴴ := by
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc, Matrix.mul_assoc]
/-- Symmetry preservation for factored matrices `Z * Y * Zᵀ`. -/
theorem isSymm_mul_mul_transpose [CommSemiring R] [Fintype z]
    (Z : Matrix n z R) {Y : Matrix z z R} (hY : Y.IsSymm) : (Z * Y * Zᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]
/-- Symmetry preservation for `Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ`. -/
theorem isSymm_lowRank_add_lowRank [CommSemiring R] [Fintype z₁] [Fintype z₂] (Z₁ : Matrix n z₁ R)
    {Y₁ : Matrix z₁ z₁ R} (hY₁ : Y₁.IsSymm) (Z₂ : Matrix n z₂ R) {Y₂ : Matrix z₂ z₂ R}
    (hY₂ : Y₂.IsSymm) : (Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ).IsSymm :=
  (isSymm_mul_mul_transpose Z₁ hY₁).add (isSymm_mul_mul_transpose Z₂ hY₂)
/-- Symmetry preservation for `Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ`. -/
theorem isSymm_lowRank_sub_lowRank [CommRing R] [Fintype z₁] [Fintype z₂] (Z₁ : Matrix n z₁ R)
    {Y₁ : Matrix z₁ z₁ R} (hY₁ : Y₁.IsSymm) (Z₂ : Matrix n z₂ R) {Y₂ : Matrix z₂ z₂ R}
    (hY₂ : Y₂.IsSymm) : (Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ).IsSymm :=
  (isSymm_mul_mul_transpose Z₁ hY₁).sub (isSymm_mul_mul_transpose Z₂ hY₂)
/-- Hermiticity preservation for `Z₁ * Y₁ * Z₁ᴴ + Z₂ * Y₂ * Z₂ᴴ`. -/
theorem isHermitian_lowRank_add_lowRank_conjTranspose [Semiring R] [StarRing R] [Fintype z₁]
    [Fintype z₂] (Z₁ : Matrix n z₁ R) {Y₁ : Matrix z₁ z₁ R} (hY₁ : Y₁.IsHermitian)
    (Z₂ : Matrix n z₂ R) {Y₂ : Matrix z₂ z₂ R} (hY₂ : Y₂.IsHermitian) :
    (Z₁ * Y₁ * Z₁ᴴ + Z₂ * Y₂ * Z₂ᴴ).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose Z₁ hY₁).add (isHermitian_mul_mul_conjTranspose Z₂ hY₂)
/-- Hermiticity preservation for `Z₁ * Y₁ * Z₁ᴴ - Z₂ * Y₂ * Z₂ᴴ`. -/
theorem isHermitian_lowRank_sub_lowRank_conjTranspose [Ring R] [StarRing R] [Fintype z₁]
    [Fintype z₂] (Z₁ : Matrix n z₁ R) {Y₁ : Matrix z₁ z₁ R} (hY₁ : Y₁.IsHermitian)
    (Z₂ : Matrix n z₂ R) {Y₂ : Matrix z₂ z₂ R} (hY₂ : Y₂.IsHermitian) :
    (Z₁ * Y₁ * Z₁ᴴ - Z₂ * Y₂ * Z₂ᴴ).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose Z₁ hY₁).sub (isHermitian_mul_mul_conjTranspose Z₂ hY₂)
/-- Rank bound `(Z * Y * Zᵀ).rank ≤ Fintype.card z`. -/
theorem rank_mul_mul_transpose_le [CommSemiring R] [StrongRankCondition R] [Fintype n] [Fintype z]
    (Z : Matrix n z R) (Y : Matrix z z R) : (Z * Y * Zᵀ).rank ≤ Fintype.card z :=
  ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans (rank_le_card_width Z)
/-- Rank bound `(Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ).rank ≤ Fintype.card z₁ + Fintype.card z₂`. -/
theorem rank_lowRank_add_lowRank_le [CommRing R] [StrongRankCondition R] [Fintype n]
    [Fintype z₁] [Fintype z₂] (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R)
    (Y₂ : Matrix z₂ z₂ R) :
    (Z₁ * Y₁ * Z₁ᵀ + Z₂ * Y₂ * Z₂ᵀ).rank ≤ Fintype.card z₁ + Fintype.card z₂ := by
  rw [lowRank_add_lowRank]; simpa only [Fintype.card_sum] using
    rank_mul_mul_transpose_le (fromCols Z₁ Z₂) (fromBlocks Y₁ 0 0 Y₂)
/-- Rank bound `(Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ).rank ≤ Fintype.card z₁ + Fintype.card z₂`. -/
theorem rank_lowRank_sub_lowRank_le [CommRing R] [StrongRankCondition R] [Fintype n]
    [Fintype z₁] [Fintype z₂] (Z₁ : Matrix n z₁ R) (Y₁ : Matrix z₁ z₁ R) (Z₂ : Matrix n z₂ R)
    (Y₂ : Matrix z₂ z₂ R) :
    (Z₁ * Y₁ * Z₁ᵀ - Z₂ * Y₂ * Z₂ᵀ).rank ≤ Fintype.card z₁ + Fintype.card z₂ := by
  rw [lowRank_sub_lowRank]; simpa only [Fintype.card_sum] using
    rank_mul_mul_transpose_le (fromCols Z₁ Z₂) (fromBlocks Y₁ 0 0 (-Y₂))

/-- Column-compression trigger predicate: `0.5 * card n ≤ card k`. -/
def needsSizeCompression (n k : Type*) [Fintype n] [Fintype k] : Prop :=
  (0.5 : ℝ) * (Fintype.card n : ℝ) ≤ (Fintype.card k : ℝ)
theorem needsSizeCompression_def (n k : Type*) [Fintype n] [Fintype k] :
    needsSizeCompression n k = ((0.5 : ℝ) * (Fintype.card n : ℝ) ≤ (Fintype.card k : ℝ)) := rfl
@[simp, grind =] theorem needsSizeCompression_iff (n k : Type*) [Fintype n] [Fintype k] :
    needsSizeCompression n k ↔ Fintype.card n ≤ 2 * Fintype.card k := by
  rw [needsSizeCompression_def]
  constructor <;> intro h
  · exact_mod_cast (by push_cast; linarith : (Fintype.card n : ℝ) ≤ (2 * Fintype.card k : ℕ))
  · have h' : (Fintype.card n : ℝ) ≤ (2 * Fintype.card k : ℕ) := by exact_mod_cast h
    push_cast at h'; linarith

end LowRankArithmetic

section SpectralCompression

variable {n k : Type*} [Fintype k]

/-- Spectral column-compression threshold `max 1 ρ(Y) * card k * u_mach`. -/
def compressionThreshold (Y : Matrix k k ℝ) (u_mach : ℝ) : ℝ :=
  max 1 (spectralRadius ℂ (Y.map Complex.ofReal)).toReal * (Fintype.card k : ℝ) * u_mach
theorem compressionThreshold_def (Y : Matrix k k ℝ) (u_mach : ℝ) :
    compressionThreshold Y u_mach =
      max 1 (spectralRadius ℂ (Y.map Complex.ofReal)).toReal * (Fintype.card k : ℝ) * u_mach := rfl

/-- Nonnegativity of `compressionThreshold` when `0 ≤ u_mach`. -/
theorem compressionThreshold_nonneg (Y : Matrix k k ℝ) {u_mach : ℝ} (hu : 0 ≤ u_mach) :
    0 ≤ compressionThreshold Y u_mach :=
  mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (Nat.cast_nonneg _)) hu

variable [DecidableEq k]

/-- Eigenvalues of a real symmetric matrix `Y : Matrix k k ℝ`. -/
def symmEigenvalues {Y : Matrix k k ℝ} (hY : Y.IsSymm) : k → ℝ :=
  (isHermitian_iff_isSymm.mpr hY).eigenvalues
theorem symmEigenvalues_def {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    symmEigenvalues hY = (isHermitian_iff_isSymm.mpr hY).eigenvalues := rfl

/-- Orthonormal eigenvector matrix of a real symmetric matrix `Y : Matrix k k ℝ`. -/
def symmEigenvectorUnitary {Y : Matrix k k ℝ} (hY : Y.IsSymm) : Matrix.unitaryGroup k ℝ :=
  (isHermitian_iff_isSymm.mpr hY).eigenvectorUnitary
theorem symmEigenvectorUnitary_def {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    symmEigenvectorUnitary hY = (isHermitian_iff_isSymm.mpr hY).eigenvectorUnitary := rfl

private lemma isSymm_spectral_eq {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    Y = (symmEigenvectorUnitary hY : Matrix k k ℝ) * diagonal (symmEigenvalues hY) *
        (symmEigenvectorUnitary hY : Matrix k k ℝ)ᵀ ∧
      (symmEigenvectorUnitary hY : Matrix k k ℝ) *
        (symmEigenvectorUnitary hY : Matrix k k ℝ)ᵀ = 1 ∧
      (symmEigenvectorUnitary hY : Matrix k k ℝ)ᵀ *
        (symmEigenvectorUnitary hY : Matrix k k ℝ) = 1 := by
  let hYr : Y.IsHermitian := isHermitian_iff_isSymm.mpr hY
  have hU1 := Unitary.coe_mul_star_self hYr.eigenvectorUnitary
  have hU2 := Unitary.coe_star_mul_self hYr.eigenvectorUnitary
  rw [Unitary.coe_star] at hU1
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU1 hU2
  have hspec := hYr.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hspec
  exact ⟨hspec, hU1, hU2⟩

private lemma spectrum_diagonal_field {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (d : ι → K) : spectrum K (diagonal d) = Set.range d := by
  ext μ; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, smul_one_eq_diagonal, diagonal_sub,
    isUnit_diagonal, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, not_forall, not_not, sub_eq_zero, Set.mem_range, eq_comm]

/-- Complex spectrum of a real symmetric matrix `Y` as
`Complex.ofReal '' Set.range (symmEigenvalues hY)`. -/
theorem spectrum_map_ofReal_of_isSymm {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    spectrum ℂ (Y.map Complex.ofReal) = Complex.ofReal '' Set.range (symmEigenvalues hY) := by
  obtain ⟨hspecY, hU1, hU2⟩ := isSymm_spectral_eq hY
  let Uc : Matrix k k ℂ := (symmEigenvectorUnitary hY : Matrix k k ℝ).map Complex.ofReal
  have hUc1 : Uc * Ucᵀ = 1 := by
    have hm := congrArg (Matrix.map · Complex.ofRealHom) hU1
    rwa [Matrix.map_mul, transpose_map,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] at hm
  have hUc2 : Ucᵀ * Uc = 1 := by
    have hm := congrArg (Matrix.map · Complex.ofRealHom) hU2
    rwa [Matrix.map_mul, transpose_map,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] at hm
  have hYc : Y.map Complex.ofReal =
      Uc * diagonal (Complex.ofReal ∘ symmEigenvalues hY) * Ucᵀ := by
    have hm := congrArg (Matrix.map · Complex.ofRealHom) hspecY
    rwa [Matrix.map_mul, Matrix.map_mul, transpose_map,
      diagonal_map (map_zero Complex.ofRealHom)] at hm
  let u : (Matrix k k ℂ)ˣ := ⟨Uc, Ucᵀ, hUc1, hUc2⟩
  have hspec_eq : spectrum ℂ (Y.map Complex.ofReal) =
      spectrum ℂ (diagonal (Complex.ofReal ∘ symmEigenvalues hY)) := by
    ext μ; simp only [spectrum.mem_iff, hYc, Algebra.algebraMap_eq_smul_one]
    have hconj : μ • (1 : Matrix k k ℂ) - (u : Matrix k k ℂ) *
        diagonal (Complex.ofReal ∘ symmEigenvalues hY) *
          ((u⁻¹ : (Matrix k k ℂ)ˣ) : Matrix k k ℂ) =
        (u : Matrix k k ℂ) * (μ • (1 : Matrix k k ℂ) -
          diagonal (Complex.ofReal ∘ symmEigenvalues hY)) *
          ((u⁻¹ : (Matrix k k ℂ)ˣ) : Matrix k k ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    change ¬IsUnit (μ • (1 : Matrix k k ℂ) - (u : Matrix k k ℂ) *
      diagonal (Complex.ofReal ∘ symmEigenvalues hY) *
        ((u⁻¹ : (Matrix k k ℂ)ˣ) : Matrix k k ℂ)) ↔ _
    rw [hconj, Matrix.mul_assoc, u.isUnit.mul_left_iff, u⁻¹.isUnit.mul_right_iff]
  rw [hspec_eq, spectrum_diagonal_field, Set.range_comp]

/-- Real spectral radius `(spectralRadius ℂ (Y.map Complex.ofReal)).toReal` equals the
supremum of `|μ|` over all eigenvalues `μ` of a nonempty real symmetric matrix `Y`. -/
theorem toReal_spectralRadius_map_ofReal_eq [Nonempty k] {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    (spectralRadius ℂ (Y.map Complex.ofReal)).toReal =
      sSup ((fun x : ℝ ↦ |x|) '' Set.range (symmEigenvalues hY)) := by
  let S : Set ℝ := (fun x : ℝ ↦ |x|) '' Set.range (symmEigenvalues hY)
  have hS_ne : S.Nonempty := (Set.range_nonempty _).image _
  have hS_bdd : BddAbove S := ((Set.finite_range _).image _).bddAbove
  have hle_ofReal : spectralRadius ℂ (Y.map Complex.ofReal) ≤ ENNReal.ofReal (sSup S) := by
    rw [spectralRadius_eq_of_unital, spectrum_map_ofReal_of_isSymm hY]
    refine iSup₂_le fun μ ⟨_, ⟨i, rfl⟩, hμ⟩ ↦ ?_
    rw [← hμ, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨symmEigenvalues hY i, ⟨i, rfl⟩, rfl⟩)
  have hne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ofReal
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal
    (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _) hle_ofReal) ?_
  refine csSup_le hS_ne fun r ⟨_, ⟨i, rfl⟩, hr⟩ ↦ ?_
  rw [← hr]
  have hmem : (symmEigenvalues hY i : ℂ) ∈ spectrum ℂ (Y.map Complex.ofReal) := by
    rw [spectrum_map_ofReal_of_isSymm hY]; exact ⟨symmEigenvalues hY i, ⟨i, rfl⟩, rfl⟩
  have hle_spec : (‖(symmEigenvalues hY i : ℂ)‖₊ : ENNReal) ≤
      spectralRadius ℂ (Y.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (Y.map Complex.ofReal)) ↦
      (‖μ‖₊ : ENNReal)) (symmEigenvalues hY i : ℂ) hmem
  simpa only [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] using
    ENNReal.toReal_mono hne_top hle_spec

/-- Explicit eigenvalue-supremum formula for `compressionThreshold`. -/
theorem compressionThreshold_eq_of_isSymm [Nonempty k] {Y : Matrix k k ℝ} (hY : Y.IsSymm)
    (u_mach : ℝ) :
    compressionThreshold Y u_mach =
      max 1 (sSup ((fun x : ℝ ↦ |x|) '' Set.range (symmEigenvalues hY))) * (Fintype.card k : ℝ) *
        u_mach := by rw [compressionThreshold_def, toReal_spectralRadius_map_ofReal_eq hY]

/-- Retained index subtype `{i : k // τ ≤ |symmEigenvalues hY i|}` for spectral column
compression. -/
abbrev CompressedIdx {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) : Type _ :=
  {i : k // τ ≤ |symmEigenvalues hY i|}
instance instFintypeCompressedIdx {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    Fintype (CompressedIdx hY τ) := Fintype.ofFinite _

/-- Compressed diagonal inner factor retaining eigenvalues with `τ ≤ |μ|`. -/
def compressedY {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    Matrix (CompressedIdx hY τ) (CompressedIdx hY τ) ℝ :=
  diagonal (fun i : CompressedIdx hY τ ↦ symmEigenvalues hY i.1)
theorem compressedY_def {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    compressedY hY τ = diagonal (fun i : CompressedIdx hY τ ↦ symmEigenvalues hY i.1) := rfl
@[simp, grind =] theorem compressedY_apply {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ)
    (i j : CompressedIdx hY τ) :
    compressedY hY τ i j = if i = j then symmEigenvalues hY i.1 else 0 := by
  rw [compressedY_def, diagonal_apply]

/-- Symmetry of `compressedY`. -/
theorem isSymm_compressedY {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    (compressedY hY τ).IsSymm := isSymm_diagonal _

/-- Orthonormal eigenvector submatrix restricting `symmEigenvectorUnitary hY` to retained
indices. -/
def retainedEigenvectors {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    Matrix k (CompressedIdx hY τ) ℝ :=
  (symmEigenvectorUnitary hY : Matrix k k ℝ).submatrix id Subtype.val
theorem retainedEigenvectors_def {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    retainedEigenvectors hY τ =
      (symmEigenvectorUnitary hY : Matrix k k ℝ).submatrix id Subtype.val := rfl
@[simp, grind =] theorem retainedEigenvectors_apply {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ)
    (i : k) (j : CompressedIdx hY τ) :
    retainedEigenvectors hY τ i j = (symmEigenvectorUnitary hY : Matrix k k ℝ) i j.1 := rfl

/-- Compressed outer factor `Z * retainedEigenvectors hY τ`. -/
def compressedZ (Z : Matrix n k ℝ) {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    Matrix n (CompressedIdx hY τ) ℝ := Z * retainedEigenvectors hY τ
theorem compressedZ_def (Z : Matrix n k ℝ) {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    compressedZ Z hY τ = Z * retainedEigenvectors hY τ := rfl

/-- Symmetry of `compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ`. -/
theorem isSymm_compressedZ_mul_compressedY_mul_transpose (Z : Matrix n k ℝ)
    {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    (compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ).IsSymm :=
  isSymm_mul_mul_transpose (compressedZ Z hY τ) (isSymm_compressedY hY τ)

/-- Exact real spectrum identity:
`spectrum ℝ (compressedY hY τ) = {μ ∈ spectrum ℝ Y | τ ≤ |μ|}`. -/
theorem spectrum_compressedY {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    spectrum ℝ (compressedY hY τ) = {μ ∈ spectrum ℝ Y | τ ≤ |μ|} := by
  have hspecY : spectrum ℝ Y = Set.range (symmEigenvalues hY) :=
    (isHermitian_iff_isSymm.mpr hY).spectrum_real_eq_range_eigenvalues
  rw [compressedY_def, spectrum_diagonal_field, hspecY]; ext μ
  simp only [Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, h⟩, h ▸ hi⟩, fun ⟨⟨i, h⟩, hi⟩ ↦ ⟨i, h.symm ▸ hi, h⟩⟩

/-- Exact eigenvalue set identity:
`Set.range (symmEigenvalues (isSymm_compressedY hY τ)) =
{μ ∈ Set.range (symmEigenvalues hY) | τ ≤ |μ|}`. -/
theorem range_eigenvalues_compressedY {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    Set.range (symmEigenvalues (isSymm_compressedY hY τ)) =
      {μ ∈ Set.range (symmEigenvalues hY) | τ ≤ |μ|} := by
  have hspecC : spectrum ℝ (compressedY hY τ) =
      Set.range (symmEigenvalues (isSymm_compressedY hY τ)) :=
    (isHermitian_iff_isSymm.mpr (isSymm_compressedY hY τ)).spectrum_real_eq_range_eigenvalues
  have hspecY : spectrum ℝ Y = Set.range (symmEigenvalues hY) :=
    (isHermitian_iff_isSymm.mpr hY).spectrum_real_eq_range_eigenvalues
  rw [← hspecC, ← hspecY]; exact spectrum_compressedY hY τ

/-- Rank bound for the compressed representation. -/
theorem rank_compressedZ_mul_compressedY_mul_transpose_le [Fintype n] (Z : Matrix n k ℝ)
    {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    (compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ).rank ≤
      Fintype.card (CompressedIdx hY τ) := rank_mul_mul_transpose_le _ _

private lemma retainedEigenvectors_mul_compressedY_mul_transpose {Y : Matrix k k ℝ}
    (hY : Y.IsSymm) (τ : ℝ) :
    Y - retainedEigenvectors hY τ * compressedY hY τ * (retainedEigenvectors hY τ)ᵀ =
      (symmEigenvectorUnitary hY : Matrix k k ℝ) *
        diagonal (fun i : k ↦ if τ ≤ |symmEigenvalues hY i| then 0 else symmEigenvalues hY i) *
        (symmEigenvectorUnitary hY : Matrix k k ℝ)ᵀ := by
  classical
  obtain ⟨hspecY, _, _⟩ := isSymm_spectral_eq hY
  let U : Matrix k k ℝ := (symmEigenvectorUnitary hY : Matrix k k ℝ)
  have hret : retainedEigenvectors hY τ * compressedY hY τ * (retainedEigenvectors hY τ)ᵀ =
      U * diagonal (fun i : k ↦ if τ ≤ |symmEigenvalues hY i| then symmEigenvalues hY i else 0) *
        Uᵀ := by
    ext i j
    simp only [Matrix.mul_apply, retainedEigenvectors_apply, compressedY_apply, transpose_apply, U]
    have hL : (∑ x : CompressedIdx hY τ, (∑ x_1 : CompressedIdx hY τ,
        U i x_1.1 * (if x_1 = x then symmEigenvalues hY x_1.1 else 0)) * U j x.1) =
        ∑ x : CompressedIdx hY τ, U i x.1 * symmEigenvalues hY x.1 * U j x.1 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [mul_ite]
    have hR : (∑ x : k, (∑ x_1 : k, U i x_1 * diagonal (fun a ↦
        if τ ≤ |symmEigenvalues hY a| then symmEigenvalues hY a else 0) x_1 x) * U j x) =
        ∑ a : k, if τ ≤ |symmEigenvalues hY a| then
          U i a * symmEigenvalues hY a * U j a else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp only [diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]; split_ifs <;> ring
    have hsub : (∑ x : CompressedIdx hY τ, U i x.1 * symmEigenvalues hY x.1 * U j x.1) =
        ∑ x ∈ Finset.univ.filter (fun a : k ↦ τ ≤ |symmEigenvalues hY a|),
          U i x * symmEigenvalues hY x * U j x :=
      Finset.sum_nbij (fun x : CompressedIdx hY τ ↦ x.1)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hL, hR, hsub, Finset.sum_filter]
  conv_lhs => arg 1; rw [hspecY]
  rw [hret, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]; split_ifs <;> ring

/-- Exact reconstruction at nonpositive threshold `τ ≤ 0`. -/
theorem compressedZ_mul_compressedY_mul_transpose_of_nonpos (Z : Matrix n k ℝ)
    {Y : Matrix k k ℝ} (hY : Y.IsSymm) {τ : ℝ} (hτ : τ ≤ 0) :
    compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ = Z * Y * Zᵀ := by
  have hdiff : Y - retainedEigenvectors hY τ * compressedY hY τ * (retainedEigenvectors hY τ)ᵀ =
      0 := by
    rw [retainedEigenvectors_mul_compressedY_mul_transpose]
    have hdiag : diagonal (fun i : k ↦
        if τ ≤ |symmEigenvalues hY i| then 0 else symmEigenvalues hY i) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hτ.trans (abs_nonneg _)]
    rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
  conv_rhs => rw [eq_of_sub_eq_zero hdiff]
  rw [compressedZ_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Exact squared Frobenius truncation error when `Zᵀ * Z = 1`. -/
theorem frobenius_norm_sq_sub_compressed_eq [Fintype n] {Z : Matrix n k ℝ} (hZ : Zᵀ * Z = 1)
    {Y : Matrix k k ℝ} (hY : Y.IsSymm) (τ : ℝ) :
    ‖Z * Y * Zᵀ - compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ‖ ^ 2 =
      ∑ i : k, if τ ≤ |symmEigenvalues hY i| then 0 else symmEigenvalues hY i ^ 2 := by
  obtain ⟨_, _, hU⟩ := isSymm_spectral_eq hY
  let U : Matrix k k ℝ := (symmEigenvectorUnitary hY : Matrix k k ℝ)
  let μ : k → ℝ := fun i ↦ if τ ≤ |symmEigenvalues hY i| then 0 else symmEigenvalues hY i
  let Q : Matrix n k ℝ := Z * U
  have hQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = Uᵀ * (Zᵀ * Z) * U := by simp only [Q, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hZ, Matrix.mul_one, hU]
  have hE : Z * Y * Zᵀ - compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ =
      Q * diagonal μ * Qᵀ := by
    have hcomp : compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ =
        Z * (retainedEigenvectors hY τ * compressedY hY τ * (retainedEigenvectors hY τ)ᵀ) * Zᵀ := by
      rw [compressedZ_def, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hcomp, ← Matrix.sub_mul, ← Matrix.mul_sub,
      retainedEigenvectors_mul_compressedY_mul_transpose hY τ]
    simp only [Q, U, μ, transpose_mul, Matrix.mul_assoc]
  let E : Matrix n n ℝ := Q * diagonal μ * Qᵀ
  have hsq : ‖E‖ ^ 2 = (Eᵀ * E).trace := by
    rw [← real_inner_self_eq_norm_sq E, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  have hEtE : Eᵀ * E = Q * diagonal (fun i : k ↦ μ i ^ 2) * Qᵀ := by
    rw [(isSymm_mul_mul_transpose Q (isSymm_diagonal μ)).eq]
    calc (Q * diagonal μ * Qᵀ) * (Q * diagonal μ * Qᵀ)
        = Q * diagonal μ * (Qᵀ * Q) * diagonal μ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i : k ↦ μ i ^ 2) * Qᵀ := by
          rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc, diagonal_mul_diagonal, sq]
  rw [hE]; change ‖E‖ ^ 2 = _
  rw [hsq, hEtE, trace_mul_cycle, hQ, Matrix.one_mul, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; split_ifs <;> simp

/-- Frobenius truncation error bound for `Zᵀ * Z = 1` and `0 ≤ τ`. -/
theorem frobenius_norm_sub_compressed_le [Fintype n] {Z : Matrix n k ℝ} (hZ : Zᵀ * Z = 1)
    {Y : Matrix k k ℝ} (hY : Y.IsSymm) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖Z * Y * Zᵀ - compressedZ Z hY τ * compressedY hY τ * (compressedZ Z hY τ)ᵀ‖ ≤
      Real.sqrt (Fintype.card k : ℝ) * τ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hτ)).mp ?_
  rw [frobenius_norm_sq_sub_compressed_eq hZ hY τ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : k, (if τ ≤ |symmEigenvalues hY i| then 0 else symmEigenvalues hY i ^ 2)
      ≤ ∑ _i : k, τ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi
        · exact sq_nonneg τ
        · rw [← sq_abs (symmEigenvalues hY i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge hi).le 2
    _ = (Fintype.card k : ℝ) * τ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq k] in
/-- QR-factored Frobenius truncation error bound for `Z = Q * R` with `Qᵀ * Q = 1`. -/
theorem frobenius_norm_qr_sub_compressed_le {r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Q : Matrix n r ℝ} (hQ : Qᵀ * Q = 1) (R : Matrix r k ℝ) (Y : Matrix k k ℝ)
    (hYR : (R * Y * Rᵀ).IsSymm) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(Q * R) * Y * (Q * R)ᵀ -
        compressedZ Q hYR τ * compressedY hYR τ * (compressedZ Q hYR τ)ᵀ‖ ≤
      Real.sqrt (Fintype.card r : ℝ) * τ := by
  have hassoc : (Q * R) * Y * (Q * R)ᵀ = Q * (R * Y * Rᵀ) * Qᵀ := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hassoc]; exact frobenius_norm_sub_compressed_le hQ hYR hτ

end SpectralCompression

/-! ### 3. Concrete Non-Degenerate `Fin 2` Compression Witness -/

section CompressionWitness

/-- Non-diagonal symmetric `2 × 2` matrix `[[5/2, 3/2], [3/2, 5/2]]` with eigenvalues `{1, 4}`. -/
def compressionWitnessY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (5 / 2 : ℝ) else 3 / 2

open Polynomial in
/-- Concrete `Fin 2` spectral compression witness verifying threshold evaluation, exact retained
eigenvalues `{4}`, strict rank drop, and Frobenius truncation error bound at `τ = 2`. -/
theorem compressionWitness_fin_two :
    let Y := compressionWitnessY
    ∃ hY : Y.IsSymm, Y 0 1 ≠ 0 ∧ compressionThreshold Y (1 / 4) = 2 ∧
      Set.range (symmEigenvalues (isSymm_compressedY hY 2)) = {4} ∧
      Fintype.card (CompressedIdx hY 2) < Fintype.card (Fin 2) ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * Y * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ -
          compressedZ (1 : Matrix (Fin 2) (Fin 2) ℝ) hY 2 * compressedY hY 2 *
            (compressedZ (1 : Matrix (Fin 2) (Fin 2) ℝ) hY 2)ᵀ‖ ≤
        Real.sqrt (Fintype.card (Fin 2) : ℝ) * 2 := by
  classical
  let Y := compressionWitnessY
  have hY : Y.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, compressionWitnessY]
  have hYr : Y.IsHermitian := isHermitian_iff_isSymm.mpr hY
  have hchar : Y.charpoly = (X - C 1) * (X - C 4) := by
    rw [Matrix.charpoly_fin_two, trace_fin_two, det_fin_two]
    simp only [Y, compressionWitnessY, Matrix.of_apply, ↓reduceIte]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]
    rw [show (5 / 2 : ℝ) + 5 / 2 = 5 by norm_num,
      show (5 / 2 : ℝ) * (5 / 2) - 3 / 2 * (3 / 2) = 4 by norm_num]
    simp only [map_ofNat, map_one]; ring
  have hroots : Multiset.map (symmEigenvalues hY) Finset.univ.val = {1, 4} := by
    have hr := hYr.roots_charpoly_eq_eigenvalues
    rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 4)),
      roots_X_sub_C, roots_X_sub_C] at hr
    simpa [symmEigenvalues_def, Function.comp_def, RCLike.ofReal_real_eq_id] using hr.symm
  have hrange : Set.range (symmEigenvalues hY) = {1, 4} := by
    ext μ; constructor
    · rintro ⟨i, rfl⟩
      have hm : symmEigenvalues hY i ∈ ({1, 4} : Multiset ℝ) := by
        rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ i))
      simpa using hm
    · intro hμ
      have hm : μ ∈ Multiset.map (symmEigenvalues hY) Finset.univ.val := by
        rw [hroots]; simpa using hμ
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm; exact ⟨i, hi⟩
  have hsSup : sSup ((fun x : ℝ ↦ |x|) '' Set.range (symmEigenvalues hY)) = 4 := by
    rw [hrange, Set.image_pair]; norm_num [csSup_pair]
  have hthresh : compressionThreshold Y (1 / 4) = 2 := by
    rw [compressionThreshold_eq_of_isSymm hY (1 / 4), hsSup, Fintype.card_fin]; norm_num
  have hcomp_range : Set.range (symmEigenvalues (isSymm_compressedY hY 2)) = {4} := by
    rw [range_eigenvalues_compressedY hY 2, hrange]
    ext μ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hμ⟩ ↦ h.elim (fun h1 ↦ by exfalso; rw [h1] at hμ; norm_num at hμ) id,
      fun h ↦ ⟨Or.inr h, by rw [h]; norm_num⟩⟩
  have hcard_lt : Fintype.card (CompressedIdx hY 2) < Fintype.card (Fin 2) := by
    obtain ⟨i₀, hi₀⟩ := show (1 : ℝ) ∈ Set.range (symmEigenvalues hY) by rw [hrange]; simp
    exact Fintype.card_subtype_lt (by rw [hi₀]; norm_num)
  refine ⟨hY, by simp [compressionWitnessY], hthresh, hcomp_range, hcard_lt, ?_⟩
  exact frobenius_norm_sub_compressed_le (by simp) hY (τ := 2) (by norm_num)

end CompressionWitness

end Papers.arxiv_2406_13477
