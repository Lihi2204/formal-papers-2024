module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, James R. Maddison, and
   John W. Pearson, "Automatic Differentiation for All-at-once Systems Arising in Certain
   PDE-Constrained Optimization Problems", arXiv:2408.17312 (v1, Control_Class.tex),
   https://arxiv.org/abs/2408.17312. Original paper copyright (c) 2024 Santolo Leveque,
   James R. Maddison, and John W. Pearson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Block-Triangular Saddle-Point Preconditioners, Matching Strategy, and PCD Schur Approximation

Lean 4 formalization of the block-triangular saddle-point preconditioners, Pearson–Wathen matching
strategy, and incompressible block pressure–convection–diffusion (PCD) Schur complement
approximation from Santolo Leveque, James R. Maddison, and John W. Pearson, *"Automatic
Differentiation for All-at-once Systems Arising in Certain PDE-Constrained Optimization Problems"*,
`arXiv:2408.17312v1` (`Control_Class.tex`, lines 407–438 and Section 3.3, lines 591–783).

## Main declarations

- **All-at-once system & block-triangular preconditioners**: `allAtOnceMatrix`,
  `negSchurComplement`, `idealBlockPrecond`, `perturbedSchurComplement`, `approxBlockPrecond`,
  `allAtOnceMatrix_eq_ldu`, `det_allAtOnceMatrix`,
  `isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement`, `isUnit_approxBlockPrecond_iff`,
  `approxBlockPrecond_inv`, `isUnit_idealBlockPrecond`, `idealBlockPrecond_inv`,
  `idealBlockPrecond_inv_mul_allAtOnceMatrix`, `approxBlockPrecond_inv_mul_allAtOnceMatrix`,
  `idealPrecond_sub_one_sq_eq_zero`, `charpoly_idealPrecond_eq`,
  `spectrum_idealPrecond_eq_singleton_one`, `spectrum_idealPrecond_real`,
  `spectrum_idealPrecond_complex`, `minpoly_natDegree_idealPrecond_le_two`,
  `minpoly_natDegree_idealPrecond_eq_two_iff`, `gmresIterate_idealPrecond_two`,
  `gmresIterate_idealPrecond_of_two_le`, `restartedGmresIterate_idealPrecond_ten_two`,
  `restartedGmresIterate_idealPrecond_ten_one_cycle`,
  `restartedGmresIterate_idealPrecond_ten_of_two_le`.
- **Pearson–Wathen matching strategy & spectral enclosures**: `matchingSchur`, `IsMatchingFactor`,
  `matchingMixedTerm`, `matchingSchur_eq_add_matchingMixedTerm`, `principalSqrtMatchingFactor`,
  `isMatchingFactor_principalSqrtMatchingFactor`, `factorMatchingFactor`,
  `isMatchingFactor_factorMatchingFactor`, `proportionalMatchingFactor`,
  `isMatchingFactor_proportionalMatchingFactor`,
  `principalSqrtMatchingFactor_smul_eq_proportionalMatchingFactor`,
  `matchingMixedTerm_proportionalMatchingFactor`, `dotProduct_matchingSchur_le_two_mul`,
  `posDef_matchingSchur_of_isUnit`, `mem_spectrum_complex_matchingSchur_lower`,
  `eigenvalue_le_matchingSchur_lower`, `mem_spectrum_real_matchingSchur_lower`,
  `exists_matchingSchur_eigenvalue_gt`, `posDef_matchingSchur_of_posSemidef_mixedTerm`,
  `isUnit_matchingSchur_of_posSemidef_mixedTerm`, `mem_spectrum_complex_matchingSchur_Icc`,
  `eigenvalue_mem_Icc_matchingSchur`, `mem_spectrum_real_matchingSchur_Icc`,
  `mem_spectrum_complex_matchingSchur_Ico`, `eigenvalue_mem_Ico_matchingSchur`,
  `mem_spectrum_real_matchingSchur_Ico`, `mem_spectrum_complex_matchingSchur_proportional_Icc`,
  `mem_spectrum_real_matchingSchur_proportional_Icc`,
  `mem_spectrum_complex_matchingSchur_proportional_Ico`,
  `mem_spectrum_real_matchingSchur_proportional_Ico`.
- **Jacobi / Chebyshev `(1,1)`-block smoothing, PCD approximation, and witness**: `posDef_diagPart`,
  `isUnit_diagPart_of_posDef`, `splittingIterMatrix_jacobi_eq`,
  `inv_mulVec_sub_chebyshev_jacobi_smoother`, `pcdSchurApprox`, `isUnit_pcdSchurApprox`,
  `pcdSchurApprox_inv`, `pcdSchurApprox_kronecker`, `isUnit_incompressibleBlockPrecond`,
  `exists_matching_pcd_fin_two_witness`.
## Source correspondence

- Formalizes `Control_Class.tex` (`arXiv:2408.17312v1`, main compiled body):
- Eq. (8) (lines 410–430): `allAtOnceMatrix`,
  `allAtOnceMatrix_same_eq_stabilizedSaddleMatrix`.
- Section 3.3 and Eq. (9) (lines 591–636): `negSchurComplement`,
  `idealBlockPrecond`, `allAtOnceMatrix_eq_ldu`, `det_allAtOnceMatrix`,
  `isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement`,
  `idealBlockPrecond_inv_mul_allAtOnceMatrix`, `idealPrecond_sub_one_sq_eq_zero`,
  `charpoly_idealPrecond_eq`, `spectrum_idealPrecond_real`, `spectrum_idealPrecond_complex`,
  `minpoly_natDegree_idealPrecond_le_two`, `minpoly_natDegree_idealPrecond_eq_two_iff`,
  `gmresIterate_idealPrecond_two`.
- Eq. (10) (lines 645–663): `perturbedSchurComplement`, `approxBlockPrecond`,
  `isUnit_approxBlockPrecond_iff`, `approxBlockPrecond_inv`,
  `approxBlockPrecond_inv_mul_allAtOnceMatrix`, `restartedGmresIterate_idealPrecond_ten_two`,
  `restartedGmresIterate_idealPrecond_ten_one_cycle`.
- Eqs. (11), (12), and (13) (lines 677–744):
  `matchingSchur`, `IsMatchingFactor`, `matchingMixedTerm`,
  `matchingSchur_eq_add_matchingMixedTerm`, `principalSqrtMatchingFactor`,
  `isMatchingFactor_principalSqrtMatchingFactor`, `factorMatchingFactor`,
  `isMatchingFactor_factorMatchingFactor`, `proportionalMatchingFactor`,
  `isMatchingFactor_proportionalMatchingFactor`, `dotProduct_matchingSchur_le_two_mul`,
  `mem_spectrum_complex_matchingSchur_lower`, `exists_matchingSchur_eigenvalue_gt`,
  `mem_spectrum_complex_matchingSchur_Icc`, `mem_spectrum_complex_matchingSchur_Ico`, and
  proportional specializations.
- Chebyshev/Jacobi `(1,1)`-block smoothing (lines 745–747): `posDef_diagPart`,
  `inv_mulVec_sub_chebyshev_jacobi_smoother`.
- Eq. (14) (lines 749–783): `pcdSchurApprox`, `isUnit_pcdSchurApprox`,
  `pcdSchurApprox_inv`, `pcdSchurApprox_kronecker`, `isUnit_incompressibleBlockPrecond`.
-/

public section

namespace Papers.arxiv_2408_17312

open Filter Polynomial
open scoped Kronecker Matrix MatrixOrder

/-! ### 1. General All-at-Once Block System and Block-Triangular Preconditioners -/

section BlockDefs
variable {n m R : Type*}

/-- General all-at-once $2 \times 2$ block matrix `[[A, B₁ᵀ], [B₂, -C]]` for discretized KKT
optimality conditions. -/
@[nolint defsWithUnderscore]
def allAtOnceMatrix [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks A B₁ᵀ B₂ (-C)

/-- Definitional unfolding of `allAtOnceMatrix`. -/
theorem allAtOnceMatrix_def [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    allAtOnceMatrix A B₁ B₂ C = Matrix.fromBlocks A B₁ᵀ B₂ (-C) := by rfl

@[simp, grind =] theorem allAtOnceMatrix_apply₁₁ [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i j : n) :
    allAtOnceMatrix A B₁ B₂ C (Sum.inl i) (Sum.inl j) = A i j := by rfl
@[simp, grind =] theorem allAtOnceMatrix_apply₁₂ [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i : n) (j : m) :
    allAtOnceMatrix A B₁ B₂ C (Sum.inl i) (Sum.inr j) = B₁ j i := by rfl
@[simp, grind =] theorem allAtOnceMatrix_apply₂₁ [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i : m) (j : n) :
    allAtOnceMatrix A B₁ B₂ C (Sum.inr i) (Sum.inl j) = B₂ i j := by rfl
@[simp, grind =] theorem allAtOnceMatrix_apply₂₂ [Neg R] (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i j : m) :
    allAtOnceMatrix A B₁ B₂ C (Sum.inr i) (Sum.inr j) = -C i j := by rfl

/-- Symmetric case `B₁ = B₂ = B`: `allAtOnceMatrix A B B C = Matrix.stabilizedSaddleMatrix A B C`.
-/
theorem allAtOnceMatrix_same_eq_stabilizedSaddleMatrix [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (C : Matrix m m R) :
    allAtOnceMatrix A B B C = Matrix.stabilizedSaddleMatrix A B C := by
  rw [allAtOnceMatrix_def, Matrix.stabilizedSaddleMatrix_def]

/-- Approximate block lower-triangular preconditioner `[[ATilde, 0], [B₂, -STilde]]`. -/
@[nolint defsWithUnderscore]
def approxBlockPrecond [Zero R] [Neg R] (ATilde : Matrix n n R) (B₂ : Matrix m n R)
    (STilde : Matrix m m R) : Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks ATilde 0 B₂ (-STilde)

/-- Definitional unfolding of `approxBlockPrecond`. -/
theorem approxBlockPrecond_def [Zero R] [Neg R] (ATilde : Matrix n n R) (B₂ : Matrix m n R)
    (STilde : Matrix m m R) :
    approxBlockPrecond ATilde B₂ STilde = Matrix.fromBlocks ATilde 0 B₂ (-STilde) := by rfl

@[simp, grind =] theorem approxBlockPrecond_apply₁₁ [Zero R] [Neg R] (ATilde : Matrix n n R)
    (B₂ : Matrix m n R) (STilde : Matrix m m R) (i j : n) :
    approxBlockPrecond ATilde B₂ STilde (Sum.inl i) (Sum.inl j) = ATilde i j := by rfl
@[simp, grind =] theorem approxBlockPrecond_apply₁₂ [Zero R] [Neg R] (ATilde : Matrix n n R)
    (B₂ : Matrix m n R) (STilde : Matrix m m R) (i : n) (j : m) :
    approxBlockPrecond ATilde B₂ STilde (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem approxBlockPrecond_apply₂₁ [Zero R] [Neg R] (ATilde : Matrix n n R)
    (B₂ : Matrix m n R) (STilde : Matrix m m R) (i : m) (j : n) :
    approxBlockPrecond ATilde B₂ STilde (Sum.inr i) (Sum.inl j) = B₂ i j := by rfl
@[simp, grind =] theorem approxBlockPrecond_apply₂₂ [Zero R] [Neg R] (ATilde : Matrix n n R)
    (B₂ : Matrix m n R) (STilde : Matrix m m R) (i j : m) :
    approxBlockPrecond ATilde B₂ STilde (Sum.inr i) (Sum.inr j) = -STilde i j := by rfl

end BlockDefs

section SchurAndIdealDefs
variable {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Negative Schur complement `S = C + B₂ * A⁻¹ * B₁ᵀ` of `allAtOnceMatrix A B₁ B₂ C`. -/
@[nolint defsWithUnderscore]
noncomputable def negSchurComplement (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) : Matrix m m R := C + B₂ * A⁻¹ * B₁ᵀ

/-- Definitional unfolding of `negSchurComplement`. -/
theorem negSchurComplement_def (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    negSchurComplement A B₁ B₂ C = C + B₂ * A⁻¹ * B₁ᵀ := by rfl

/-- Symmetric case `B₁ = B₂ = B`: `negSchurComplement A B B C = Matrix.stabilizedSchur A B C`. -/
theorem negSchurComplement_same_eq_stabilizedSchur (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix m m R) : negSchurComplement A B B C = Matrix.stabilizedSchur A B C := by
  rw [negSchurComplement_def, Matrix.stabilizedSchur_def, add_comm]

/-- Perturbed negative Schur complement `C + B₂ * ATilde⁻¹ * B₁ᵀ` for an approximation `ATilde`. -/
@[nolint defsWithUnderscore]
noncomputable def perturbedSchurComplement (ATilde : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) : Matrix m m R := C + B₂ * ATilde⁻¹ * B₁ᵀ

/-- Definitional unfolding of `perturbedSchurComplement`. -/
theorem perturbedSchurComplement_def (ATilde : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) : perturbedSchurComplement ATilde B₁ B₂ C = C + B₂ * ATilde⁻¹ * B₁ᵀ := by rfl

/-- `perturbedSchurComplement ATilde B₁ B₂ C` equals `negSchurComplement ATilde B₁ B₂ C`. -/
theorem perturbedSchurComplement_eq_negSchurComplement (ATilde : Matrix n n R)
    (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    perturbedSchurComplement ATilde B₁ B₂ C = negSchurComplement ATilde B₁ B₂ C := by rfl

/-- Ideal block lower-triangular preconditioner `[[A, 0], [B₂, -negSchurComplement A B₁ B₂ C]]`. -/
@[nolint defsWithUnderscore]
noncomputable def idealBlockPrecond (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks A 0 B₂ (-negSchurComplement A B₁ B₂ C)

/-- Definitional unfolding of `idealBlockPrecond`. -/
theorem idealBlockPrecond_def (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    idealBlockPrecond A B₁ B₂ C = Matrix.fromBlocks A 0 B₂ (-negSchurComplement A B₁ B₂ C) := by rfl

@[simp, grind =] theorem idealBlockPrecond_apply₁₁ (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i j : n) :
    idealBlockPrecond A B₁ B₂ C (Sum.inl i) (Sum.inl j) = A i j := by rfl
@[simp, grind =] theorem idealBlockPrecond_apply₁₂ (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i : n) (j : m) :
    idealBlockPrecond A B₁ B₂ C (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem idealBlockPrecond_apply₂₁ (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i : m) (j : n) :
    idealBlockPrecond A B₁ B₂ C (Sum.inr i) (Sum.inl j) = B₂ i j := by rfl
@[simp, grind =] theorem idealBlockPrecond_apply₂₂ (A : Matrix n n R) (B₁ B₂ : Matrix m n R)
    (C : Matrix m m R) (i j : m) :
    idealBlockPrecond A B₁ B₂ C (Sum.inr i) (Sum.inr j) = -negSchurComplement A B₁ B₂ C i j := by
  rfl

/-- Specializing `approxBlockPrecond` to `A` and `negSchurComplement` gives `idealBlockPrecond`. -/
theorem approxBlockPrecond_ideal (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    approxBlockPrecond A B₂ (negSchurComplement A B₁ B₂ C) = idealBlockPrecond A B₁ B₂ C := by rfl

end SchurAndIdealDefs

section BlockPrecondCommRing
variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]

private lemma isUnit_neg_iff {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I R} :
    IsUnit (-M) ↔ IsUnit M :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩

/-- Explicit block LDU factorization of `allAtOnceMatrix A B₁ B₂ C` when `A` is invertible. -/
theorem allAtOnceMatrix_eq_ldu {A : Matrix n n R} (B₁ B₂ : Matrix m n R) (C : Matrix m m R)
    (hA : IsUnit A) :
    allAtOnceMatrix A B₁ B₂ C =
      Matrix.fromBlocks 1 0 (B₂ * A⁻¹) 1 *
        Matrix.fromBlocks A 0 0 (-negSchurComplement A B₁ B₂ C) *
        Matrix.fromBlocks 1 (A⁻¹ * B₁ᵀ) 0 1 := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  rw [allAtOnceMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc]
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, by rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul],
    by rw [hA_inv, Matrix.mul_one], ?_⟩
  rw [← Matrix.mul_assoc A⁻¹ A, hA_inv, Matrix.one_mul, negSchurComplement_def, neg_add,
    ← Matrix.mul_assoc, add_comm (-C), add_neg_cancel_left]

/-- Determinant formula for `allAtOnceMatrix A B₁ B₂ C` when `A` is invertible. -/
theorem det_allAtOnceMatrix {A : Matrix n n R} (B₁ B₂ : Matrix m n R) (C : Matrix m m R)
    (hA : IsUnit A) :
    (allAtOnceMatrix A B₁ B₂ C).det = A.det * (-negSchurComplement A B₁ B₂ C).det := by
  rw [allAtOnceMatrix_eq_ldu B₁ B₂ C hA, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one]

/-- When `A` is invertible, `allAtOnceMatrix A B₁ B₂ C` is invertible iff `negSchurComplement` is.
-/
theorem isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement {A : Matrix n n R}
    (B₁ B₂ : Matrix m n R) (C : Matrix m m R) (hA : IsUnit A) :
    IsUnit (allAtOnceMatrix A B₁ B₂ C) ↔ IsUnit (negSchurComplement A B₁ B₂ C) := by
  rw [allAtOnceMatrix_eq_ldu B₁ B₂ C hA]
  have hL : IsUnit (Matrix.fromBlocks (1 : Matrix n n R) 0 (B₂ * A⁻¹) (1 : Matrix m m R)) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hU : IsUnit (Matrix.fromBlocks (1 : Matrix n n R) (A⁻¹ * B₁ᵀ) 0 (1 : Matrix m m R)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hL, hU, true_and, and_true, Matrix.isUnit_fromBlocks_zero₁₂, hA, isUnit_neg_iff]

/-- `approxBlockPrecond ATilde B₂ STilde` is invertible iff `ATilde` and `STilde` are invertible. -/
theorem isUnit_approxBlockPrecond_iff (ATilde : Matrix n n R) (B₂ : Matrix m n R)
    (STilde : Matrix m m R) :
    IsUnit (approxBlockPrecond ATilde B₂ STilde) ↔ IsUnit ATilde ∧ IsUnit STilde := by
  rw [approxBlockPrecond_def, Matrix.isUnit_fromBlocks_zero₁₂, isUnit_neg_iff]

/-- Explicit inverse formula for `approxBlockPrecond ATilde B₂ STilde` when `ATilde` and `STilde`
are invertible. -/
theorem approxBlockPrecond_inv {ATilde : Matrix n n R} (B₂ : Matrix m n R) {STilde : Matrix m m R}
    (hATilde : IsUnit ATilde) (hSTilde : IsUnit STilde) :
    (approxBlockPrecond ATilde B₂ STilde)⁻¹ =
      Matrix.fromBlocks ATilde⁻¹ 0 (STilde⁻¹ * B₂ * ATilde⁻¹) (-STilde⁻¹) := by
  have hAdet : IsUnit ATilde.det := ATilde.isUnit_iff_isUnit_det.mp hATilde
  have hSdet : IsUnit STilde.det := STilde.isUnit_iff_isUnit_det.mp hSTilde
  refine Matrix.inv_eq_left_inv ?_
  rw [approxBlockPrecond_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.nonsing_inv_mul _ hAdet,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, Matrix.nonsing_inv_mul _ hSdet,
    Matrix.mul_assoc]
  rw [Matrix.mul_one, add_neg_cancel, Matrix.fromBlocks_one]

/-- `idealBlockPrecond A B₁ B₂ C` is invertible iff `A` and `negSchurComplement A B₁ B₂ C` are. -/
theorem isUnit_idealBlockPrecond_iff (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    IsUnit (idealBlockPrecond A B₁ B₂ C) ↔ IsUnit A ∧ IsUnit (negSchurComplement A B₁ B₂ C) := by
  rw [← approxBlockPrecond_ideal, isUnit_approxBlockPrecond_iff]

/-- Invertibility of `idealBlockPrecond A B₁ B₂ C` when `A` and `negSchurComplement` are units. -/
theorem isUnit_idealBlockPrecond {A : Matrix n n R} {B₁ B₂ : Matrix m n R} {C : Matrix m m R}
    (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    IsUnit (idealBlockPrecond A B₁ B₂ C) :=
  (isUnit_idealBlockPrecond_iff A B₁ B₂ C).mpr ⟨hA, hS⟩

/-- Explicit inverse formula for `idealBlockPrecond A B₁ B₂ C`. -/
theorem idealBlockPrecond_inv {A : Matrix n n R} {B₁ B₂ : Matrix m n R} {C : Matrix m m R}
    (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    (idealBlockPrecond A B₁ B₂ C)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 ((negSchurComplement A B₁ B₂ C)⁻¹ * B₂ * A⁻¹)
        (-(negSchurComplement A B₁ B₂ C)⁻¹) := by
  rw [← approxBlockPrecond_ideal]; exact approxBlockPrecond_inv B₂ hA hS

/-- Action of `(approxBlockPrecond ATilde B₂ STilde)⁻¹` on `allAtOnceMatrix A B₁ B₂ C`. -/
theorem approxBlockPrecond_inv_mul_allAtOnceMatrix {A ATilde : Matrix n n R}
    (B₁ B₂ : Matrix m n R) (C : Matrix m m R) {STilde : Matrix m m R}
    (hATilde : IsUnit ATilde) (hSTilde : IsUnit STilde) :
    (approxBlockPrecond ATilde B₂ STilde)⁻¹ * allAtOnceMatrix A B₁ B₂ C =
      Matrix.fromBlocks (ATilde⁻¹ * A) (ATilde⁻¹ * B₁ᵀ)
        (STilde⁻¹ * B₂ * (ATilde⁻¹ * A - 1))
        (STilde⁻¹ * perturbedSchurComplement ATilde B₁ B₂ C) := by
  rw [approxBlockPrecond_inv B₂ hATilde hSTilde, allAtOnceMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, perturbedSchurComplement_def, Matrix.mul_add]
  rw [Matrix.fromBlocks_inj]
  exact ⟨rfl, by simp, by abel, add_comm _ _⟩

/-- **Exact preconditioned operator**: `(idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C`
equals `Matrix.fromBlocks 1 (A⁻¹ * B₁ᵀ) 0 1` when `A` and `negSchurComplement A B₁ B₂ C` are units.
-/
theorem idealBlockPrecond_inv_mul_allAtOnceMatrix {A : Matrix n n R} {B₁ B₂ : Matrix m n R}
    {C : Matrix m m R} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    (idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C =
      Matrix.fromBlocks (1 : Matrix n n R) (A⁻¹ * B₁ᵀ) 0 (1 : Matrix m m R) := by
  rw [← approxBlockPrecond_ideal, approxBlockPrecond_inv_mul_allAtOnceMatrix B₁ B₂ C hA hS,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), sub_self, Matrix.mul_zero,
    perturbedSchurComplement_eq_negSchurComplement,
    Matrix.nonsing_inv_mul _ ((negSchurComplement A B₁ B₂ C).isUnit_iff_isUnit_det.mp hS)]

/-- **Unipotent nilpotency**: `((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C - 1) ^ 2
= 0`. -/
theorem idealPrecond_sub_one_sq_eq_zero {A : Matrix n n R} {B₁ B₂ : Matrix m n R}
    {C : Matrix m m R} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C - 1) ^ 2 = 0 := by
  have hsub : Matrix.fromBlocks (1 : Matrix n n R) (A⁻¹ * B₁ᵀ) 0 (1 : Matrix m m R) - 1 =
      Matrix.fromBlocks 0 (A⁻¹ * B₁ᵀ) 0 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [idealBlockPrecond_inv_mul_allAtOnceMatrix hA hS, hsub, sq, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.fromBlocks_zero]

/-- Characteristic polynomial of `(idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C`. -/
theorem charpoly_idealPrecond_eq {A : Matrix n n R} {B₁ B₂ : Matrix m n R} {C : Matrix m m R}
    (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C).charpoly =
      (X - 1) ^ (Fintype.card n + Fintype.card m) := by
  rw [idealBlockPrecond_inv_mul_allAtOnceMatrix hA hS, Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_one, Matrix.charpoly_one, pow_add]

end BlockPrecondCommRing

section BlockPrecondField
variable {n m K : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Field K]

/-- **Spectrum = `{1}` over any field**: for nonempty `n ⊕ m`, the spectrum of
`(idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C` over `K` is `{1}`. -/
theorem spectrum_idealPrecond_eq_singleton_one [Nonempty (n ⊕ m)] {A : Matrix n n K}
    {B₁ B₂ : Matrix m n K} {C : Matrix m m K} (hA : IsUnit A)
    (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    spectrum K ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C) = {1} := by
  have hpos : Fintype.card n + Fintype.card m ≠ 0 := Fintype.card_sum (α := n) (β := m) ▸
    Fintype.card_ne_zero
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_idealPrecond_eq hA hS, Polynomial.IsRoot,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    pow_eq_zero_iff hpos, sub_eq_zero, Set.mem_singleton_iff]

/-- **Minimal polynomial degree ≤ 2**: over any field `K`, the minimal polynomial of
`(idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C` has degree at most `2`. -/
theorem minpoly_natDegree_idealPrecond_le_two {A : Matrix n n K} {B₁ B₂ : Matrix m n K}
    {C : Matrix m m K} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    (minpoly K ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C)).natDegree ≤ 2 :=
  Matrix.minpoly_natDegree_le_two_of_sub_one_sq_eq_zero (idealPrecond_sub_one_sq_eq_zero hA hS)

/-- **Exact minimal polynomial degree characterization**: over any field `K`,
`(minpoly K ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C)).natDegree = 2 ↔ B₁ ≠ 0`.
-/
theorem minpoly_natDegree_idealPrecond_eq_two_iff {A : Matrix n n K} {B₁ B₂ : Matrix m n K}
    {C : Matrix m m K} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    (minpoly K ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C)).natDegree = 2 ↔
      B₁ ≠ 0 := by
  set M := (idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hM_ne_one : M ≠ 1 ↔ B₁ ≠ 0 := by
    rw [show M = Matrix.fromBlocks (1 : Matrix n n K) (A⁻¹ * B₁ᵀ) 0 (1 : Matrix m m K) from
      idealBlockPrecond_inv_mul_allAtOnceMatrix hA hS, ← Matrix.fromBlocks_one, ne_eq,
      Matrix.fromBlocks_inj]
    simp only [true_and, and_true, not_iff_not]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.transpose_zero, Matrix.mul_zero]⟩
    have hBt : B₁ᵀ = 0 := by
      have hmul := congrArg (A * ·) h
      rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul,
        Matrix.mul_zero] at hmul
    rw [← Matrix.transpose_transpose B₁, hBt, Matrix.transpose_zero]
  refine ⟨fun hdeg hB0 ↦ ?_, fun hBne ↦
    Matrix.minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one
      (idealPrecond_sub_one_sq_eq_zero hA hS) (hM_ne_one.mpr hBne)⟩
  rw [not_not.mp (mt hM_ne_one.mp (not_not.mpr hB0))] at hdeg
  rcases isEmpty_or_nonempty (n ⊕ m) with hemp | hne
  · have h10 : (1 : Matrix (n ⊕ m) (n ⊕ m) K) = 0 := Subsingleton.elim _ _
    have hdeg0 : (minpoly K (1 : Matrix (n ⊕ m) (n ⊕ m) K)).degree ≤ (1 : K[X]).degree :=
      minpoly.degree_le_of_ne_zero K _ one_ne_zero (by rw [map_one]; exact h10)
    have hnat0 := Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_le_natDegree hdeg0).trans_eq Polynomial.natDegree_one)
    omega
  · rw [Matrix.minpoly_natDegree_one] at hdeg; omega

end BlockPrecondField

section BlockPrecondRealComplex
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Real spectrum = `{1}`** for nonempty `n ⊕ m`. -/
theorem spectrum_idealPrecond_real [Nonempty (n ⊕ m)] {A : Matrix n n ℝ}
    {B₁ B₂ : Matrix m n ℝ} {C : Matrix m m ℝ} (hA : IsUnit A)
    (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    spectrum ℝ ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C) = {1} :=
  spectrum_idealPrecond_eq_singleton_one hA hS

/-- **Complexified spectrum = `{1}`** over `ℂ` for nonempty `n ⊕ m`. -/
theorem spectrum_idealPrecond_complex [Nonempty (n ⊕ m)] {A : Matrix n n ℝ}
    {B₁ B₂ : Matrix m n ℝ} {C : Matrix m m ℝ} (hA : IsUnit A)
    (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    spectrum ℂ
      (((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C).map Complex.ofReal) =
      {1} := by
  have hpos : Fintype.card n + Fintype.card m ≠ 0 := Fintype.card_sum (α := n) (β := m) ▸
    Fintype.card_ne_zero
  set M := (idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C
  have hchar : (M.map Complex.ofReal).charpoly =
      (X - 1 : ℂ[X]) ^ (Fintype.card n + Fintype.card m) := by
    rw [show M.map Complex.ofReal = M.map (Complex.ofRealHom : ℝ →+* ℂ) from rfl,
      Matrix.charpoly_map, charpoly_idealPrecond_eq hA hS]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, pow_eq_zero_iff hpos,
    sub_eq_zero, Set.mem_singleton_iff]

private lemma isUnit_idealPrecond_mul {A : Matrix n n ℝ} {B₁ B₂ : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C)) :
    IsUnit ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C) :=
  (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_idealBlockPrecond hA hS)).mul
    ((isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement B₁ B₂ C hA).mpr hS)

private lemma idealPrecond_inv_mul_inv_toEuclideanLin {A : Matrix n n ℝ} {B₁ B₂ : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (v : EuclideanSpace ℝ (n ⊕ m)) :
    ((idealBlockPrecond A B₁ B₂ C)⁻¹ * allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin
        ((idealBlockPrecond A B₁ B₂ C)⁻¹.toEuclideanLin v) =
      (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin v := by
  set P := idealBlockPrecond A B₁ B₂ C
  set Aall := allAtOnceMatrix A B₁ B₂ C
  set M := P⁻¹ * Aall
  have hM : IsUnit M := isUnit_idealPrecond_mul hA hS
  have hinv_eq : M⁻¹ * P⁻¹ = Aall⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [Matrix.mul_assoc, show P⁻¹ * Aall = M from rfl,
      Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv_eq]

private lemma gmresIterate_eq_self_of_toEuclideanLin_eq {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {b x : EuclideanSpace ℝ I} (hx : M.toEuclideanLin x = b) (k : ℕ) :
    M.gmresIterate b x k = x := by
  rw [Matrix.gmresIterate_def, hx, sub_self, map_zero, map_zero, add_zero]

/-- **Exact 2-step GMRES convergence**: over `ℝ`, for every right-hand side `b` and initial guess
`x₀`, step `2` of left-preconditioned GMRES with `idealBlockPrecond A B₁ B₂ C` attains the exact
solution `(allAtOnceMatrix A B₁ B₂ C)⁻¹ b`. -/
theorem gmresIterate_idealPrecond_two {A : Matrix n n ℝ} {B₁ B₂ : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (b : n ⊕ m → ℝ) (x₀ : EuclideanSpace ℝ (n ⊕ m)) :
    let P := idealBlockPrecond A B₁ B₂ C
    let M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
    let rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    M.gmresIterate rhs x₀ 2 = (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  dsimp only
  have h2 := Matrix.gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero (isUnit_idealPrecond_mul hA hS)
    (idealPrecond_sub_one_sq_eq_zero hA hS)
    ((idealBlockPrecond A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) x₀
  rw [h2.2, idealPrecond_inv_mul_inv_toEuclideanLin hA hS]

/-- **Exact GMRES convergence for all `k ≥ 2`** with `idealBlockPrecond A B₁ B₂ C`. -/
theorem gmresIterate_idealPrecond_of_two_le {A : Matrix n n ℝ} {B₁ B₂ : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (b : n ⊕ m → ℝ) (x₀ : EuclideanSpace ℝ (n ⊕ m)) {k : ℕ} (hk : 2 ≤ k) :
    let P := idealBlockPrecond A B₁ B₂ C
    let M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
    let rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    M.gmresIterate rhs x₀ k = (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  dsimp only
  have hk_sol := Matrix.gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le
    (isUnit_idealPrecond_mul hA hS) ((minpoly_natDegree_idealPrecond_le_two hA hS).trans hk)
    ((idealBlockPrecond A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) x₀
  rw [hk_sol.2, idealPrecond_inv_mul_inv_toEuclideanLin hA hS]

/-- **Exact step-2 restarted GMRES(10) convergence** with `idealBlockPrecond A B₁ B₂ C`. -/
theorem restartedGmresIterate_idealPrecond_ten_two {A : Matrix n n ℝ} {B₁ B₂ : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : IsUnit A) (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (b : n ⊕ m → ℝ) (x₀ : EuclideanSpace ℝ (n ⊕ m)) :
    let P := idealBlockPrecond A B₁ B₂ C
    let M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
    let rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    M.restartedGmresIterate rhs x₀ 10 2 =
      (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  dsimp only
  rw [Matrix.restartedGmresIterate_eq_gmresIterate_of_le _ _ _ (by decide : 2 ≤ 10)]
  exact gmresIterate_idealPrecond_two hA hS b x₀

/-- **Exact 1-cycle restarted GMRES(10) convergence** (`10` steps) with `idealBlockPrecond`. -/
theorem restartedGmresIterate_idealPrecond_ten_one_cycle {A : Matrix n n ℝ}
    {B₁ B₂ : Matrix m n ℝ} {C : Matrix m m ℝ} (hA : IsUnit A)
    (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (b : n ⊕ m → ℝ) (x₀ : EuclideanSpace ℝ (n ⊕ m)) :
    let P := idealBlockPrecond A B₁ B₂ C
    let M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
    let rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    M.restartedGmresIterate rhs x₀ 10 10 =
      (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  dsimp only
  rw [Matrix.restartedGmresIterate_eq_gmresIterate_of_le _ _ _ (by decide : 10 ≤ 10)]
  exact gmresIterate_idealPrecond_of_two_le hA hS b x₀ (by decide : 2 ≤ 10)

/-- **Exact restarted GMRES(10) convergence for all `k ≥ 2`** with `idealBlockPrecond`. -/
theorem restartedGmresIterate_idealPrecond_ten_of_two_le {A : Matrix n n ℝ}
    {B₁ B₂ : Matrix m n ℝ} {C : Matrix m m ℝ} (hA : IsUnit A)
    (hS : IsUnit (negSchurComplement A B₁ B₂ C))
    (b : n ⊕ m → ℝ) (x₀ : EuclideanSpace ℝ (n ⊕ m)) {k : ℕ} (hk : 2 ≤ k) :
    let P := idealBlockPrecond A B₁ B₂ C
    let M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
    let rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    M.restartedGmresIterate rhs x₀ 10 k =
      (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  dsimp only
  set P := idealBlockPrecond A B₁ B₂ C
  set M := P⁻¹ * allAtOnceMatrix A B₁ B₂ C
  set rhs := P⁻¹.toEuclideanLin (WithLp.toLp 2 b)
  set xstar := (allAtOnceMatrix A B₁ B₂ C)⁻¹.toEuclideanLin (WithLp.toLp 2 b)
  have hM : IsUnit M := isUnit_idealPrecond_mul hA hS
  have hMxstar : M.toEuclideanLin xstar = rhs := by
    have hx := idealPrecond_inv_mul_inv_toEuclideanLin hA hS (WithLp.toLp 2 b)
    change M⁻¹.toEuclideanLin rhs = xstar at hx
    rw [← hx]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hcyc : ∀ q : ℕ, 1 ≤ q → M.gmresCycleIterate rhs x₀ 10 q = xstar := by
    intro q hq
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    induction q' with
    | zero =>
      rw [Matrix.gmresCycleIterate_one]
      exact gmresIterate_idealPrecond_of_two_le hA hS b x₀ (by decide : 2 ≤ 10)
    | succ q' ih =>
      rw [Matrix.gmresCycleIterate_succ, ih (Nat.succ_pos q')]
      exact gmresIterate_eq_self_of_toEuclideanLin_eq hMxstar 10
  by_cases hle : k ≤ 10
  · rw [Matrix.restartedGmresIterate_eq_gmresIterate_of_le _ _ _ hle]
    exact gmresIterate_idealPrecond_of_two_le hA hS b x₀ hk
  · rw [Matrix.restartedGmresIterate_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hcyc (k / 10) (Nat.div_pos (by omega) (by decide))]
    exact gmresIterate_eq_self_of_toEuclideanLin_eq hMxstar (k % 10)

end BlockPrecondRealComplex

/-! ### 2. Pearson–Wathen Matching Strategy and Spectral Enclosures -/

section MatchingStrategyDefs
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Schur complement matching approximation `Shat = (B + Λhat) * A⁻¹ * (B + Λhat)ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def matchingSchur (A : Matrix n n ℝ) (B Λhat : Matrix m n ℝ) : Matrix m m ℝ :=
  (B + Λhat) * A⁻¹ * (B + Λhat)ᵀ

/-- Definitional unfolding of `matchingSchur`. -/
theorem matchingSchur_def (A : Matrix n n ℝ) (B Λhat : Matrix m n ℝ) :
    matchingSchur A B Λhat = (B + Λhat) * A⁻¹ * (B + Λhat)ᵀ := by rfl

/-- Symmetry of `matchingSchur A B Λhat` whenever `A` is symmetric. -/
theorem isSymm_matchingSchur {A : Matrix n n ℝ} (hA : A.IsSymm) (B Λhat : Matrix m n ℝ) :
    (matchingSchur A B Λhat).IsSymm := by
  rw [Matrix.IsSymm, matchingSchur_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hA.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `matchingSchur A B Λhat` when `A` is positive definite. -/
theorem posSemidef_matchingSchur {A : Matrix n n ℝ} (hA : A.PosDef)
    (B Λhat : Matrix m n ℝ) : (matchingSchur A B Λhat).PosSemidef := by
  rw [matchingSchur_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.inv.posSemidef.mul_mul_conjTranspose_same (B + Λhat)

/-- Matching factor condition `Λhat * A⁻¹ * Λhatᵀ = C` ensuring `matchingSchur` captures `C`. -/
@[nolint defsWithUnderscore]
def IsMatchingFactor (A : Matrix n n ℝ) (C : Matrix m m ℝ) (Λhat : Matrix m n ℝ) : Prop :=
  Λhat * A⁻¹ * Λhatᵀ = C

/-- Definitional unfolding of `IsMatchingFactor`. -/
theorem isMatchingFactor_def (A : Matrix n n ℝ) (C : Matrix m m ℝ) (Λhat : Matrix m n ℝ) :
    IsMatchingFactor A C Λhat ↔ Λhat * A⁻¹ * Λhatᵀ = C := Iff.rfl

@[simp, grind =] theorem isMatchingFactor_iff {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    {Λhat : Matrix m n ℝ} : IsMatchingFactor A C Λhat ↔ Λhat * A⁻¹ * Λhatᵀ = C := Iff.rfl

/-- Mixed cross term `Λhat * A⁻¹ * Bᵀ + B * A⁻¹ * Λhatᵀ` in the expansion of `matchingSchur`. -/
@[nolint defsWithUnderscore]
noncomputable def matchingMixedTerm (A : Matrix n n ℝ) (B Λhat : Matrix m n ℝ) : Matrix m m ℝ :=
  Λhat * A⁻¹ * Bᵀ + B * A⁻¹ * Λhatᵀ

/-- Definitional unfolding of `matchingMixedTerm`. -/
theorem matchingMixedTerm_def (A : Matrix n n ℝ) (B Λhat : Matrix m n ℝ) :
    matchingMixedTerm A B Λhat = Λhat * A⁻¹ * Bᵀ + B * A⁻¹ * Λhatᵀ := by rfl

/-- Symmetry of `matchingMixedTerm A B Λhat` whenever `A` is symmetric. -/
theorem isSymm_matchingMixedTerm {A : Matrix n n ℝ} (hA : A.IsSymm) (B Λhat : Matrix m n ℝ) :
    (matchingMixedTerm A B Λhat).IsSymm := by
  rw [Matrix.IsSymm, matchingMixedTerm_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hA.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, add_comm]

/-- **Key matching expansion**: under `IsMatchingFactor A C Λhat`,
`matchingSchur A B Λhat = (C + B * A⁻¹ * Bᵀ) + matchingMixedTerm A B Λhat`. -/
theorem matchingSchur_eq_add_matchingMixedTerm {A : Matrix n n ℝ} {B Λhat : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hΛ : IsMatchingFactor A C Λhat) :
    matchingSchur A B Λhat = (C + B * A⁻¹ * Bᵀ) + matchingMixedTerm A B Λhat := by
  rw [matchingSchur_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, ← hΛ, matchingMixedTerm_def]
  abel

end MatchingStrategyDefs

section MatchingRealizations

/-- Proportional-block realization `Λhat = (1 / √β) • A` when `C = (1 / β) • A`. -/
@[nolint defsWithUnderscore]
noncomputable def proportionalMatchingFactor {n : Type*} (A : Matrix n n ℝ) (β : ℝ) :
    Matrix n n ℝ := (1 / Real.sqrt β) • A

/-- Definitional unfolding of `proportionalMatchingFactor`. -/
theorem proportionalMatchingFactor_def {n : Type*} (A : Matrix n n ℝ) (β : ℝ) :
    proportionalMatchingFactor A β = (1 / Real.sqrt β) • A := by rfl

/-- Cholesky / factor realization `Λhat = LC * LAᵀ` of the matching factor. -/
@[nolint defsWithUnderscore]
def factorMatchingFactor {n : Type*} [Fintype n] (LA LC : Matrix n n ℝ) : Matrix n n ℝ :=
  LC * LAᵀ

/-- Definitional unfolding of `factorMatchingFactor`. -/
theorem factorMatchingFactor_def {n : Type*} [Fintype n] (LA LC : Matrix n n ℝ) :
    factorMatchingFactor LA LC = LC * LAᵀ := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Principal square-root realization `Λhat = CFC.sqrt C * CFC.sqrt A` of the matching factor. -/
@[nolint defsWithUnderscore]
noncomputable def principalSqrtMatchingFactor (A C : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt C * CFC.sqrt A

/-- Definitional unfolding of `principalSqrtMatchingFactor`. -/
theorem principalSqrtMatchingFactor_def (A C : Matrix n n ℝ) :
    principalSqrtMatchingFactor A C = CFC.sqrt C * CFC.sqrt A := by rfl

/-- For any positive-definite real matrices `A` and `C` (even non-commuting),
`principalSqrtMatchingFactor A C` satisfies `IsMatchingFactor A C`. -/
theorem isMatchingFactor_principalSqrtMatchingFactor {A C : Matrix n n ℝ}
    (hA : A.PosDef) (hC : C.PosDef) :
    IsMatchingFactor A C (principalSqrtMatchingFactor A C) := by
  have hsqrtA_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [isMatchingFactor_def, principalSqrtMatchingFactor_def, Matrix.transpose_mul, hsqrtA_symm,
    ← hA.invSqrt_mul_invSqrt]
  calc
    (CFC.sqrt C * CFC.sqrt A) * (hA.invSqrt * hA.invSqrt) * (CFC.sqrt A * (CFC.sqrt C)ᵀ)
        = CFC.sqrt C * ((CFC.sqrt A * hA.invSqrt) * (hA.invSqrt * CFC.sqrt A)) *
            (CFC.sqrt C)ᵀ := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt C * (CFC.sqrt C)ᵀ := by
          rw [hA.sqrt_mul_invSqrt, hA.invSqrt_mul_sqrt, Matrix.mul_one, Matrix.mul_one]
    _ = C := hC.posSemidef.sqrt_mul_transpose_sqrt

/-- If `LA` is invertible, `A = LA * LAᵀ`, and `C = LC * LCᵀ`, then `factorMatchingFactor LA LC`
satisfies `IsMatchingFactor A C`. -/
theorem isMatchingFactor_factorMatchingFactor {A C LA LC : Matrix n n ℝ}
    (hLA : IsUnit LA) (hA : A = LA * LAᵀ) (hC : C = LC * LCᵀ) :
    IsMatchingFactor A C (factorMatchingFactor LA LC) := by
  have hLA_det : IsUnit LA.det := LA.isUnit_iff_isUnit_det.mp hLA
  have hLAt_det : IsUnit LAᵀ.det := by simpa only [Matrix.det_transpose] using hLA_det
  rw [isMatchingFactor_def, factorMatchingFactor_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, show A⁻¹ = (LAᵀ)⁻¹ * LA⁻¹ by rw [hA, Matrix.mul_inv_rev]]
  calc
    (LC * LAᵀ) * ((LAᵀ)⁻¹ * LA⁻¹) * (LA * LCᵀ)
        = LC * ((LAᵀ * (LAᵀ)⁻¹) * (LA⁻¹ * LA)) * LCᵀ := by simp only [Matrix.mul_assoc]
    _ = LC * LCᵀ := by
          rw [Matrix.mul_nonsing_inv _ hLAt_det, Matrix.nonsing_inv_mul _ hLA_det,
            Matrix.mul_one, Matrix.mul_one]
    _ = C := hC.symm

/-- For `A.PosDef` and `0 < β`, `IsMatchingFactor A ((1 / β) • A) (proportionalMatchingFactor A β)`.
-/
theorem isMatchingFactor_proportionalMatchingFactor {A : Matrix n n ℝ}
    (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    IsMatchingFactor A ((1 / β) • A) (proportionalMatchingFactor A β) := by
  have hsq : (1 / Real.sqrt β) * (1 / Real.sqrt β) = 1 / β := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hβ.le]
  rw [isMatchingFactor_def, proportionalMatchingFactor_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq,
    hA.isHermitian.isSymm.eq, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.mul_one]

/-- For `A.PosDef` and `0 < β`, `principalSqrtMatchingFactor A ((1 / β) • A)` equals
`proportionalMatchingFactor A β`. -/
theorem principalSqrtMatchingFactor_smul_eq_proportionalMatchingFactor
    {A : Matrix n n ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    principalSqrtMatchingFactor A ((1 / β) • A) = proportionalMatchingFactor A β := by
  have hsqrt_nonneg : 0 ≤ (1 / Real.sqrt β) • CFC.sqrt A :=
    Matrix.nonneg_iff_posSemidef.mpr <|
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).smul (one_div_nonneg.mpr (Real.sqrt_nonneg β))
  have hsq : ((1 / Real.sqrt β) • CFC.sqrt A) * ((1 / Real.sqrt β) • CFC.sqrt A) =
      (1 / β) • A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt hβ.le, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [principalSqrtMatchingFactor_def, CFC.sqrt_unique hsq hsqrt_nonneg, Matrix.smul_mul,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, proportionalMatchingFactor_def]

/-- Exact formula `matchingMixedTerm A B (proportionalMatchingFactor A β) = (1 / √β) • (Bᵀ + B)`.
-/
theorem matchingMixedTerm_proportionalMatchingFactor {A : Matrix n n ℝ}
    (hA : A.PosDef) (B : Matrix n n ℝ) (β : ℝ) :
    matchingMixedTerm A B (proportionalMatchingFactor A β) = (1 / Real.sqrt β) • (Bᵀ + B) := by
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  rw [matchingMixedTerm_def, proportionalMatchingFactor_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv A hAdet,
    Matrix.one_mul, hA.isHermitian.isSymm.eq, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one, ← smul_add]

end MatchingRealizations

section MatchingSpectralBounds
variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma posSemidef_mul_inv_mul_transpose {A : Matrix n n ℝ} (hA : A.PosDef)
    (M : Matrix m n ℝ) : (M * A⁻¹ * Mᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.inv.posSemidef.mul_mul_conjTranspose_same M

private lemma isSymm_schur_sum {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (B : Matrix m n ℝ) : (C + B * A⁻¹ * Bᵀ).IsSymm :=
  (hC.add_posSemidef (posSemidef_mul_inv_mul_transpose hA B)).isHermitian.isSymm

private lemma complexQuadForm_add [Fintype m] (M₁ M₂ : Matrix m m ℝ) (x : m → ℂ) :
    Matrix.complexQuadForm (M₁ + M₂) x =
      Matrix.complexQuadForm M₁ x + Matrix.complexQuadForm M₂ x := by
  rw [Matrix.complexQuadForm_def, Matrix.complexQuadForm_def, Matrix.complexQuadForm_def]
  have hmap : (M₁ + M₂).map Complex.ofReal = M₁.map Complex.ofReal + M₂.map Complex.ofReal := by
    ext i j; simp
  rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma mem_spectrum_complex_inv_mul_eq_rayleigh [Fintype m] [DecidableEq m]
    {Shat S : Matrix m m ℝ} (hShat : Shat.PosDef) (hS : S.IsSymm) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((Shat⁻¹ * S).map Complex.ofReal)) :
    ∃ v : m → ℂ, v ≠ 0 ∧
      μ.im = 0 ∧ μ.re = Matrix.complexQuadForm S v / Matrix.complexQuadForm Shat v := by
  obtain ⟨v, hv, hmul⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hShatC_det : IsUnit (Shat.map Complex.ofReal).det :=
    (Shat.map Complex.ofReal).isUnit_iff_isUnit_det.mp
      (Matrix.isUnit_map_ofReal_iff.mpr hShat.isUnit)
  have hmap : (Shat⁻¹ * S).map Complex.ofReal =
      (Shat.map Complex.ofReal)⁻¹ * (S.map Complex.ofReal) := by
    rw [Matrix.inv_map_ofReal hShat.isUnit]; ext i j; simp [Matrix.mul_apply]
  rw [hmap] at hmul
  have hgen : (S.map Complex.ofReal) *ᵥ v = μ • ((Shat.map Complex.ofReal) *ᵥ v) := by
    have h1 := congrArg ((Shat.map Complex.ofReal) *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hShatC_det,
      Matrix.one_mul, Matrix.mulVec_smul] at h1
  have hdot := congrArg (star v ⬝ᵥ ·) hgen
  rw [dotProduct_smul, smul_eq_mul, hS.star_dotProduct_map_ofReal_mulVec_eq_ofReal v,
    hShat.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal v] at hdot
  have hden_ne : (Matrix.complexQuadForm Shat v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hShat.complexQuadForm_pos hv).ne'
  have hμ_eq : μ = ((Matrix.complexQuadForm S v / Matrix.complexQuadForm Shat v : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]; exact (eq_div_iff hden_ne).mpr hdot.symm
  exact ⟨v, hv, by rw [hμ_eq, Complex.ofReal_im], by rw [hμ_eq, Complex.ofReal_re]⟩

private lemma real_eigenvector_rayleigh [Fintype m] [DecidableEq m]
    {Shat S : Matrix m m ℝ} (hShat : Shat.PosDef) {μ : ℝ} {v : m → ℝ} (hv : v ≠ 0)
    (hμ : (Shat⁻¹ * S) *ᵥ v = μ • v) :
    0 < v ⬝ᵥ (Shat *ᵥ v) ∧ μ = (v ⬝ᵥ (S *ᵥ v)) / (v ⬝ᵥ (Shat *ᵥ v)) := by
  have hdet : IsUnit Shat.det := Shat.isUnit_iff_isUnit_det.mp hShat.isUnit
  have hgen : S *ᵥ v = μ • (Shat *ᵥ v) := by
    have h1 := congrArg (Shat *ᵥ ·) hμ
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, Matrix.mulVec_smul] at h1
  have hpos : 0 < v ⬝ᵥ (Shat *ᵥ v) := by
    simpa only [star_trivial] using hShat.dotProduct_mulVec_pos hv
  have hdot := congrArg (v ⬝ᵥ ·) hgen
  rw [dotProduct_smul, smul_eq_mul] at hdot
  exact ⟨hpos, (eq_div_iff hpos.ne').mpr hdot.symm⟩

/-- **Unconditional matching quadratic-form inequality**: when `A.PosDef` and
`IsMatchingFactor A C Λhat` hold, for every `x : m → ℝ` (with zero invertibility assumption on
`matchingSchur`), `x ⬝ᵥ (matchingSchur A B Λhat *ᵥ x) ≤ 2 * (x ⬝ᵥ ((C + B * A⁻¹ * Bᵀ) *ᵥ x))`. -/
theorem dotProduct_matchingSchur_le_two_mul [Fintype m] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {Λhat : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hΛ : IsMatchingFactor A C Λhat) (x : m → ℝ) :
    x ⬝ᵥ (matchingSchur A B Λhat *ᵥ x) ≤ 2 * (x ⬝ᵥ ((C + B * A⁻¹ * Bᵀ) *ᵥ x)) := by
  have hnonneg : 0 ≤ x ⬝ᵥ (((B - Λhat) * A⁻¹ * (B - Λhat)ᵀ) *ᵥ x) := by
    simpa only [star_trivial] using
      (posSemidef_mul_inv_mul_transpose hA (B - Λhat)).dotProduct_mulVec_nonneg x
  have hid : matchingSchur A B Λhat + (B - Λhat) * A⁻¹ * (B - Λhat)ᵀ =
      (2 : ℝ) • (C + B * A⁻¹ * Bᵀ) := by
    have hexp : (B - Λhat) * A⁻¹ * (B - Λhat)ᵀ =
        (C + B * A⁻¹ * Bᵀ) - matchingMixedTerm A B Λhat := by
      rw [sub_eq_add_neg, Matrix.transpose_add, Matrix.transpose_neg, Matrix.add_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_neg, neg_neg, ← hΛ, matchingMixedTerm_def]
      abel
    rw [matchingSchur_eq_add_matchingMixedTerm hΛ, hexp, add_assoc, add_sub_cancel, two_smul]
  have hsum : x ⬝ᵥ (matchingSchur A B Λhat *ᵥ x) +
      x ⬝ᵥ (((B - Λhat) * A⁻¹ * (B - Λhat)ᵀ) *ᵥ x) =
      2 * (x ⬝ᵥ ((C + B * A⁻¹ * Bᵀ) *ᵥ x)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hid, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  linarith

/-- If `A.PosDef` and `IsUnit (matchingSchur A B Λhat)`, then `(matchingSchur A B Λhat).PosDef`. -/
theorem posDef_matchingSchur_of_isUnit [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.PosDef) {B Λhat : Matrix m n ℝ} (hUnit : IsUnit (matchingSchur A B Λhat)) :
    (matchingSchur A B Λhat).PosDef :=
  (posSemidef_matchingSchur hA B Λhat).posDef_iff_isUnit.mpr hUnit

/-- **Universal complex eigenvalue lower bound `1 / 2`** for `Shat⁻¹ * (C + B * A⁻¹ * Bᵀ)`. -/
theorem mem_spectrum_complex_matchingSchur_lower [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hUnit : IsUnit (matchingSchur A B Λhat)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)).map Complex.ofReal)) :
    μ.im = 0 ∧ (1 / 2 : ℝ) ≤ μ.re := by
  have hShat_pd := posDef_matchingSchur_of_isUnit hA hUnit
  have hS_symm := isSymm_schur_sum hA hC B
  obtain ⟨v, hv, him, hre⟩ := mem_spectrum_complex_inv_mul_eq_rayleigh hShat_pd hS_symm hμ
  refine ⟨him, ?_⟩
  rw [hre, le_div_iff₀ (hShat_pd.complexQuadForm_pos hv),
    hShat_pd.isHermitian.isSymm.complexQuadForm_eq_re_im_sum v,
    hS_symm.complexQuadForm_eq_re_im_sum v]
  linarith [dotProduct_matchingSchur_le_two_mul hA B hΛ (fun i ↦ (v i).re),
    dotProduct_matchingSchur_le_two_mul hA B hΛ (fun i ↦ (v i).im)]

/-- **Universal real eigenpair lower bound `1 / 2`** for `Shat⁻¹ * (C + B * A⁻¹ * Bᵀ)`. -/
theorem eigenvalue_le_matchingSchur_lower [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B Λhat : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hΛ : IsMatchingFactor A C Λhat) (hUnit : IsUnit (matchingSchur A B Λhat))
    {μ : ℝ} {v : m → ℝ} (hv : v ≠ 0)
    (hμ : ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)) *ᵥ v = μ • v) :
    (1 / 2 : ℝ) ≤ μ := by
  obtain ⟨hpos, hray⟩ :=
    real_eigenvector_rayleigh (posDef_matchingSchur_of_isUnit hA hUnit) hv hμ
  rw [hray, le_div_iff₀ hpos]
  linarith [dotProduct_matchingSchur_le_two_mul hA B hΛ v]

/-- **Universal real spectrum lower bound `1 / 2`** for `Shat⁻¹ * (C + B * A⁻¹ * Bᵀ)`. -/
theorem mem_spectrum_real_matchingSchur_lower [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B Λhat : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hΛ : IsMatchingFactor A C Λhat) (hUnit : IsUnit (matchingSchur A B Λhat)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ))) :
    (1 / 2 : ℝ) ≤ μ := by
  obtain ⟨v, hv, hmul⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact eigenvalue_le_matchingSchur_lower hA hΛ hUnit hv hmul

/-- **Sharpness of missing upper bound without mixed-term positivity**: for every nonempty `n` and
`M : ℝ`, there exist `A.PosDef`, `C.PosDef`, and `B` with invertible `matchingSchur` such that
`(matchingSchur A B (principalSqrtMatchingFactor A C))⁻¹ * (C + B * A⁻¹ * Bᵀ)` has a real
eigenvalue `μ > M`. -/
theorem exists_matchingSchur_eigenvalue_gt [Nonempty n] (M : ℝ) :
    ∃ (A C B : Matrix n n ℝ) (μ : ℝ) (v : n → ℝ),
      A.PosDef ∧ C.PosDef ∧ IsUnit (matchingSchur A B (principalSqrtMatchingFactor A C)) ∧
        M < μ ∧ μ ∈ spectrum ℝ
          ((matchingSchur A B (principalSqrtMatchingFactor A C))⁻¹ * (C + B * A⁻¹ * Bᵀ)) ∧
        v ≠ 0 ∧
        ((matchingSchur A B (principalSqrtMatchingFactor A C))⁻¹ * (C + B * A⁻¹ * Bᵀ)) *ᵥ v =
          μ • v := by
  let K : ℝ := max M 1 + 1
  have hK_ge : (2 : ℝ) ≤ K := by dsimp [K]; linarith [le_max_right M 1]
  have hK_gt : M < K := by dsimp [K]; linarith [le_max_left M 1]
  let δ : ℝ := 1 / K
  have hδ_pos : 0 < δ := one_div_pos.mpr (by linarith)
  let c : ℝ := δ - 1
  let B : Matrix n n ℝ := c • 1
  have hΛ : principalSqrtMatchingFactor (1 : Matrix n n ℝ) 1 = 1 := by
    rw [principalSqrtMatchingFactor_def, CFC.sqrt_one, Matrix.mul_one]
  have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hShat : matchingSchur 1 B (principalSqrtMatchingFactor 1 1) =
      (δ ^ 2) • (1 : Matrix n n ℝ) := by
    rw [matchingSchur_def, hΛ, h1inv]
    have hsum : B + 1 = δ • (1 : Matrix n n ℝ) := by
      dsimp only [B, c]; rw [sub_smul, one_smul, sub_add_cancel]
    rw [hsum, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hUnit : IsUnit (matchingSchur 1 B (principalSqrtMatchingFactor 1 1)) := by
    rw [hShat]; exact (Matrix.PosDef.one.smul hδ2_pos).isUnit
  have hShat_inv : (matchingSchur 1 B (principalSqrtMatchingFactor 1 1))⁻¹ =
      (δ ^ 2)⁻¹ • (1 : Matrix n n ℝ) := by
    rw [hShat]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδ2_pos.ne', one_smul,
      Matrix.one_mul]
  have hS : (1 : Matrix n n ℝ) + B * (1 : Matrix n n ℝ)⁻¹ * Bᵀ =
      (1 + c ^ 2) • (1 : Matrix n n ℝ) := by
    rw [h1inv]; dsimp only [B]
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq, add_smul, one_smul]
  let μ : ℝ := (1 + c ^ 2) / δ ^ 2
  have hT_eq : (matchingSchur 1 B (principalSqrtMatchingFactor 1 1))⁻¹ *
      (1 + B * (1 : Matrix n n ℝ)⁻¹ * Bᵀ) = μ • (1 : Matrix n n ℝ) := by
    rw [hShat_inv, hS, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1; dsimp only [μ]; ring
  have hM_lt : M < μ := by
    have hK_lt_sq : K < K ^ 2 := by nlinarith
    have h1_div : (1 : ℝ) / δ ^ 2 = K ^ 2 := by dsimp only [δ]; field_simp
    have hle : K ^ 2 ≤ μ := by
      rw [← h1_div]; dsimp only [μ]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg c)) hδ2_pos.le
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let v : n → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h0 ↦ by have hval := congrFun h0 i₀; simp [v] at hval
  have hmul : ((matchingSchur 1 B (principalSqrtMatchingFactor 1 1))⁻¹ *
      (1 + B * (1 : Matrix n n ℝ)⁻¹ * Bᵀ)) *ᵥ v = μ • v := by
    rw [hT_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact ⟨1, 1, B, μ, v, Matrix.PosDef.one, Matrix.PosDef.one, hUnit, hM_lt,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hmul⟩, hv, hmul⟩

/-- **Positivity of matching Schur complement under mixed-term positivity** (no `IsUnit` needed). -/
theorem posDef_matchingSchur_of_posSemidef_mixedTerm {A : Matrix n n ℝ}
    (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef) {B Λhat : Matrix m n ℝ}
    (hΛ : IsMatchingFactor A C Λhat) (hmix : (matchingMixedTerm A B Λhat).PosSemidef) :
    (matchingSchur A B Λhat).PosDef := by
  rw [matchingSchur_eq_add_matchingMixedTerm hΛ]
  exact (hC.add_posSemidef (posSemidef_mul_inv_mul_transpose hA B)).add_posSemidef hmix

/-- Invertibility of `matchingSchur A B Λhat` under `(matchingMixedTerm A B Λhat).PosSemidef`. -/
theorem isUnit_matchingSchur_of_posSemidef_mixedTerm [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosSemidef) :
    IsUnit (matchingSchur A B Λhat) :=
  (posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ hmix).isUnit

/-- **Complete complex spectral enclosure in `[1 / 2, 1]`** under `PosSemidef` mixed term. -/
theorem mem_spectrum_complex_matchingSchur_Icc [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosSemidef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hShat_pd := posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ hmix
  obtain ⟨v, hv, him, hre⟩ :=
    mem_spectrum_complex_inv_mul_eq_rayleigh hShat_pd (isSymm_schur_sum hA hC B) hμ
  have hsplit : Matrix.complexQuadForm (matchingSchur A B Λhat) v =
      Matrix.complexQuadForm (C + B * A⁻¹ * Bᵀ) v +
        Matrix.complexQuadForm (matchingMixedTerm A B Λhat) v := by
    rw [matchingSchur_eq_add_matchingMixedTerm hΛ, complexQuadForm_add]
  refine ⟨him, (mem_spectrum_complex_matchingSchur_lower hA hC hΛ hShat_pd.isUnit hμ).2, ?_⟩
  rw [hre, div_le_one (hShat_pd.complexQuadForm_pos hv)]
  linarith [hmix.complexQuadForm_nonneg v]

/-- **Real eigenpair enclosure in `[1 / 2, 1]`** under `(matchingMixedTerm A B Λhat).PosSemidef`. -/
theorem eigenvalue_mem_Icc_matchingSchur [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosSemidef) {μ : ℝ} {v : m → ℝ} (hv : v ≠ 0)
    (hμ : ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)) *ᵥ v = μ • v) :
    μ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hShat_pd := posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ hmix
  obtain ⟨hpos, hray⟩ := real_eigenvector_rayleigh hShat_pd hv hμ
  have hsplit : v ⬝ᵥ (matchingSchur A B Λhat *ᵥ v) =
      v ⬝ᵥ ((C + B * A⁻¹ * Bᵀ) *ᵥ v) + v ⬝ᵥ (matchingMixedTerm A B Λhat *ᵥ v) := by
    rw [matchingSchur_eq_add_matchingMixedTerm hΛ, Matrix.add_mulVec, dotProduct_add]
  have hmix_nn : 0 ≤ v ⬝ᵥ (matchingMixedTerm A B Λhat *ᵥ v) := by
    simpa only [star_trivial] using hmix.dotProduct_mulVec_nonneg v
  refine ⟨eigenvalue_le_matchingSchur_lower hA hΛ hShat_pd.isUnit hv hμ, ?_⟩
  rw [hray, div_le_one hpos]; linarith

/-- **Real spectrum enclosure in `[1 / 2, 1]`** under `(matchingMixedTerm A B Λhat).PosSemidef`. -/
theorem mem_spectrum_real_matchingSchur_Icc [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosSemidef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ))) :
    μ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨v, hv, hmul⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact eigenvalue_mem_Icc_matchingSchur hA hC hΛ hmix hv hmul

/-- **Strict complex spectral enclosure in `[1 / 2, 1)`** under `PosDef` mixed term. -/
theorem mem_spectrum_complex_matchingSchur_Ico [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hShat_pd := posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ hmix.posSemidef
  obtain ⟨v, hv, him, hre⟩ :=
    mem_spectrum_complex_inv_mul_eq_rayleigh hShat_pd (isSymm_schur_sum hA hC B) hμ
  have hsplit : Matrix.complexQuadForm (matchingSchur A B Λhat) v =
      Matrix.complexQuadForm (C + B * A⁻¹ * Bᵀ) v +
        Matrix.complexQuadForm (matchingMixedTerm A B Λhat) v := by
    rw [matchingSchur_eq_add_matchingMixedTerm hΛ, complexQuadForm_add]
  refine ⟨him, (mem_spectrum_complex_matchingSchur_lower hA hC hΛ hShat_pd.isUnit hμ).2, ?_⟩
  rw [hre, div_lt_one (hShat_pd.complexQuadForm_pos hv)]
  linarith [hmix.complexQuadForm_pos hv]

/-- **Strict real eigenpair enclosure in `[1 / 2, 1)`** under `(matchingMixedTerm A B Λhat).PosDef`.
-/
theorem eigenvalue_mem_Ico_matchingSchur [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosDef) {μ : ℝ} {v : m → ℝ} (hv : v ≠ 0)
    (hμ : ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ)) *ᵥ v = μ • v) :
    μ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hShat_pd := posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ hmix.posSemidef
  obtain ⟨hpos, hray⟩ := real_eigenvector_rayleigh hShat_pd hv hμ
  have hsplit : v ⬝ᵥ (matchingSchur A B Λhat *ᵥ v) =
      v ⬝ᵥ ((C + B * A⁻¹ * Bᵀ) *ᵥ v) + v ⬝ᵥ (matchingMixedTerm A B Λhat *ᵥ v) := by
    rw [matchingSchur_eq_add_matchingMixedTerm hΛ, Matrix.add_mulVec, dotProduct_add]
  have hmix_pos : 0 < v ⬝ᵥ (matchingMixedTerm A B Λhat *ᵥ v) := by
    simpa only [star_trivial] using hmix.dotProduct_mulVec_pos hv
  refine ⟨eigenvalue_le_matchingSchur_lower hA hΛ hShat_pd.isUnit hv hμ, ?_⟩
  rw [hray, div_lt_one hpos]; linarith

/-- **Strict real spectrum enclosure in `[1 / 2, 1)`** under `(matchingMixedTerm A B Λhat).PosDef`.
-/
theorem mem_spectrum_real_matchingSchur_Ico [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : Matrix m m ℝ} (hC : C.PosDef)
    {B Λhat : Matrix m n ℝ} (hΛ : IsMatchingFactor A C Λhat)
    (hmix : (matchingMixedTerm A B Λhat).PosDef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((matchingSchur A B Λhat)⁻¹ * (C + B * A⁻¹ * Bᵀ))) :
    μ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨v, hv, hmul⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact eigenvalue_mem_Ico_matchingSchur hA hC hΛ hmix hv hmul

end MatchingSpectralBounds

section ProportionalSpecializations
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posSemidef_mixedTerm_proportional {A B : Matrix n n ℝ} (hA : A.PosDef) {β : ℝ}
    (hB : (B + Bᵀ).PosSemidef) :
    (matchingMixedTerm A B (proportionalMatchingFactor A β)).PosSemidef := by
  rw [matchingMixedTerm_proportionalMatchingFactor hA B β, add_comm Bᵀ B]
  exact hB.smul (one_div_nonneg.mpr (Real.sqrt_nonneg β))

private lemma posDef_mixedTerm_proportional {A B : Matrix n n ℝ} (hA : A.PosDef) {β : ℝ}
    (hβ : 0 < β) (hB : (B + Bᵀ).PosDef) :
    (matchingMixedTerm A B (proportionalMatchingFactor A β)).PosDef := by
  rw [matchingMixedTerm_proportionalMatchingFactor hA B β, add_comm Bᵀ B]
  exact hB.smul (one_div_pos.mpr (Real.sqrt_pos.mpr hβ))

/-- **Proportional PDE-control complex spectral enclosure in `[1 / 2, 1]`** uniformly for `β > 0`.
-/
theorem mem_spectrum_complex_matchingSchur_proportional_Icc {A B : Matrix n n ℝ} (hA : A.PosDef)
    {β : ℝ} (hβ : 0 < β) (hB : (B + Bᵀ).PosSemidef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((matchingSchur A B (proportionalMatchingFactor A β))⁻¹ *
        ((1 / β) • A + B * A⁻¹ * Bᵀ)).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  mem_spectrum_complex_matchingSchur_Icc hA (hA.smul (one_div_pos.mpr hβ))
    (isMatchingFactor_proportionalMatchingFactor hA hβ) (posSemidef_mixedTerm_proportional hA hB) hμ

/-- **Proportional PDE-control real spectral enclosure in `[1 / 2, 1]`** uniformly for `β > 0`. -/
theorem mem_spectrum_real_matchingSchur_proportional_Icc {A B : Matrix n n ℝ} (hA : A.PosDef)
    {β : ℝ} (hβ : 0 < β) (hB : (B + Bᵀ).PosSemidef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ
      ((matchingSchur A B (proportionalMatchingFactor A β))⁻¹ * ((1 / β) • A + B * A⁻¹ * Bᵀ))) :
    μ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  mem_spectrum_real_matchingSchur_Icc hA (hA.smul (one_div_pos.mpr hβ))
    (isMatchingFactor_proportionalMatchingFactor hA hβ) (posSemidef_mixedTerm_proportional hA hB) hμ

/-- **Proportional PDE-control strict complex spectral enclosure in `[1 / 2, 1)`** for `β > 0`. -/
theorem mem_spectrum_complex_matchingSchur_proportional_Ico {A B : Matrix n n ℝ} (hA : A.PosDef)
    {β : ℝ} (hβ : 0 < β) (hB : (B + Bᵀ).PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((matchingSchur A B (proportionalMatchingFactor A β))⁻¹ *
        ((1 / β) • A + B * A⁻¹ * Bᵀ)).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ico (1 / 2 : ℝ) 1 :=
  mem_spectrum_complex_matchingSchur_Ico hA (hA.smul (one_div_pos.mpr hβ))
    (isMatchingFactor_proportionalMatchingFactor hA hβ)
    (posDef_mixedTerm_proportional hA hβ hB) hμ

/-- **Proportional PDE-control strict real spectral enclosure in `[1 / 2, 1)`** for `β > 0`. -/
theorem mem_spectrum_real_matchingSchur_proportional_Ico {A B : Matrix n n ℝ} (hA : A.PosDef)
    {β : ℝ} (hβ : 0 < β) (hB : (B + Bᵀ).PosDef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ
      ((matchingSchur A B (proportionalMatchingFactor A β))⁻¹ * ((1 / β) • A + B * A⁻¹ * Bᵀ))) :
    μ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
  mem_spectrum_real_matchingSchur_Ico hA (hA.smul (one_div_pos.mpr hβ))
    (isMatchingFactor_proportionalMatchingFactor hA hβ)
    (posDef_mixedTerm_proportional hA hβ hB) hμ

end ProportionalSpecializations

/-! ### 3. Jacobi and Chebyshev Semi-Iteration Approximations for the `(1,1)`-Block -/

section ChebyshevJacobiApprox

/-- When `A` is positive definite over `ℝ`, its Jacobi diagonal part `A.diagPart` is `PosDef`. -/
theorem posDef_diagPart {n : Type*} [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    A.diagPart.PosDef := by
  rw [Matrix.diagPart_def]; exact Matrix.PosDef.diagonal fun _ ↦ hA.diag_pos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `A` is positive definite over `ℝ`, its Jacobi diagonal part `A.diagPart` is invertible. -/
theorem isUnit_diagPart_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit A.diagPart :=
  (posDef_diagPart hA).isUnit

/-- The Jacobi splitting iteration matrix of `(A.diagPart, A.diagPart - A)` is `A.jacobiMatrix`. -/
theorem splittingIterMatrix_jacobi_eq (A : Matrix n n ℝ) :
    Matrix.splittingIterMatrix A.diagPart (A.diagPart - A) = A.jacobiMatrix := by
  rw [Matrix.splittingIterMatrix_def, Matrix.jacobiMatrix_def]

/-- Exact error identity for `ν` steps of Chebyshev semi-iteration with Jacobi preconditioner
`A.diagPart` on `[α, β]` (`0 < α < β`, `1 ≤ ν`). -/
theorem inv_mulVec_sub_chebyshev_jacobi_smoother {A : Matrix n n ℝ} (hA : A.PosDef)
    {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (b : n → ℝ) :
    A⁻¹ *ᵥ b -
        Matrix.polySmootherApply A A.diagPart
          (Matrix.richardsonCorrectionPoly (Polynomial.chebyshevWeight ν α β) ν) b =
      (Polynomial.aeval (A.diagPart⁻¹ * A) (Polynomial.chebyshevResidualPoly ν α β)) *ᵥ
        (A⁻¹ *ᵥ b) := by
  rw [Matrix.inv_mulVec_sub_polySmootherApply hA.isUnit,
    Matrix.one_sub_X_mul_richardsonCorrectionPoly,
    ← Polynomial.chebyshevResidualPoly_eq_prod hν hα hαβ]

end ChebyshevJacobiApprox

/-! ### 4. Incompressible Block PCD Schur Complement Approximation -/

section IncompressiblePCD
variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Incompressible block pressure–convection–diffusion (PCD) Schur complement approximation
`((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * Ap⁻¹ * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp)`. -/
@[nolint defsWithUnderscore] noncomputable def pcdSchurApprox (m : ℕ) (Kp : Matrix p p ℝ)
    (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    Matrix (Fin m × p) (Fin m × p) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * Ap⁻¹ * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp)

/-- Definitional unfolding of `pcdSchurApprox`. -/
theorem pcdSchurApprox_def (m : ℕ) (Kp : Matrix p p ℝ)
    (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    pcdSchurApprox m Kp Ap Mp =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * Ap⁻¹ * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp) := by
  rfl

/-- Invertibility of `pcdSchurApprox m Kp Ap Mp` when `Kp`, `Ap`, and `Mp` are invertible. -/
theorem isUnit_pcdSchurApprox (m : ℕ) {Kp : Matrix p p ℝ}
    {Ap : Matrix (Fin m × p) (Fin m × p) ℝ} {Mp : Matrix p p ℝ}
    (hKp : IsUnit Kp) (hAp : IsUnit Ap) (hMp : IsUnit Mp) :
    IsUnit (pcdSchurApprox m Kp Ap Mp) := by
  rw [pcdSchurApprox_def]
  exact ((Matrix.IsUnit.kronecker isUnit_one hKp).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr hAp)).mul (Matrix.IsUnit.kronecker isUnit_one hMp)

/-- **Matrix-free PCD inverse formula**: `(pcdSchurApprox m Kp Ap Mp)⁻¹ =
(I_m ⊗ₖ Mp⁻¹) * Ap * (I_m ⊗ₖ Kp⁻¹)`. -/
theorem pcdSchurApprox_inv (m : ℕ) {Kp : Matrix p p ℝ}
    {Ap : Matrix (Fin m × p) (Fin m × p) ℝ} {Mp : Matrix p p ℝ}
    (hKp : IsUnit Kp) (hAp : IsUnit Ap) (hMp : IsUnit Mp) :
    (pcdSchurApprox m Kp Ap Mp)⁻¹ =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp⁻¹) * Ap *
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [pcdSchurApprox_def]
  calc
    (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * Ap⁻¹ *
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp)) *
        (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp⁻¹) * Ap *
          ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp⁻¹))
        = ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) *
            (Ap⁻¹ * ((((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp) *
              ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp⁻¹)) * Ap)) *
            ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp⁻¹) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * (Ap⁻¹ * (1 * Ap)) *
          ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp⁻¹) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_nonsing_inv Mp (Mp.isUnit_iff_isUnit_det.mp hMp), Matrix.one_kronecker_one]
    _ = ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp) * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp⁻¹) := by
          rw [Matrix.one_mul, Matrix.nonsing_inv_mul Ap (Ap.isUnit_iff_isUnit_det.mp hAp),
            Matrix.mul_one]
    _ = 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_nonsing_inv Kp (Kp.isUnit_iff_isUnit_det.mp hKp), Matrix.one_kronecker_one]

/-- **Kronecker-decoupled PCD identity**: when `Ap = Tm ⊗ₖ Ap0` with `Tm` and `Ap0` invertible,
`pcdSchurApprox m Kp (Tm ⊗ₖ Ap0) Mp = Tm⁻¹ ⊗ₖ (Kp * Ap0⁻¹ * Mp)`. -/
theorem pcdSchurApprox_kronecker (m : ℕ) (Kp : Matrix p p ℝ)
    {Tm : Matrix (Fin m) (Fin m) ℝ} {Ap0 : Matrix p p ℝ} (Mp : Matrix p p ℝ)
    (hTm : IsUnit Tm) (hAp0 : IsUnit Ap0) :
    pcdSchurApprox m Kp (Tm ⊗ₖ Ap0) Mp = Tm⁻¹ ⊗ₖ (Kp * Ap0⁻¹ * Mp) := by
  have hinv : (Tm ⊗ₖ Ap0)⁻¹ = Tm⁻¹ ⊗ₖ Ap0⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv Tm (Tm.isUnit_iff_isUnit_det.mp hTm),
      Matrix.mul_nonsing_inv Ap0 (Ap0.isUnit_iff_isUnit_det.mp hAp0), Matrix.one_kronecker_one]
  rw [pcdSchurApprox_def, hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **Nonsingularity of the outer incompressible block-triangular preconditioner**. -/
theorem isUnit_incompressibleBlockPrecond {v : Type*} [Fintype v] [DecidableEq v] (m : ℕ)
    {ATilde : Matrix (Fin m × v) (Fin m × v) ℝ} (Div : Matrix p v ℝ)
    {Kp : Matrix p p ℝ} {Ap : Matrix (Fin m × p) (Fin m × p) ℝ} {Mp : Matrix p p ℝ}
    (hATilde : IsUnit ATilde) (hKp : IsUnit Kp) (hAp : IsUnit Ap) (hMp : IsUnit Mp) :
    IsUnit
      (approxBlockPrecond ATilde ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div))
        (pcdSchurApprox m Kp Ap Mp)) :=
  (isUnit_approxBlockPrecond_iff ATilde ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div))
    (pcdSchurApprox m Kp Ap Mp)).mpr ⟨hATilde, isUnit_pcdSchurApprox m hKp hAp hMp⟩

end IncompressiblePCD

/-! ### 5. Concrete `Fin 2` Benchmark Non-Vacuity Witness -/

section BenchmarkWitness

/-- Concrete non-vacuity benchmark witness on `Fin 2` jointly instantiating positive-definite
`(A, C)`, non-symmetric strictly accretive `B`, proportional matching, degree-`2` minimal
polynomial, `2`-step GMRES termination, strict `[1 / 2, 1)` matching spectrum, and Kronecker-
decoupled PCD Schur approximation. -/
theorem exists_matching_pcd_fin_two_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ),
      A.PosDef ∧ C.PosDef ∧ 0 < β ∧ (B + Bᵀ).PosDef ∧
        C = (1 / β) • A ∧
        IsMatchingFactor A C (proportionalMatchingFactor A β) ∧
        (matchingSchur A B (proportionalMatchingFactor A β)).PosDef ∧
        (minpoly ℝ ((idealBlockPrecond A B B C)⁻¹ * allAtOnceMatrix A B B C)).natDegree = 2 ∧
        (∀ b : Fin 2 ⊕ Fin 2 → ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
          ((idealBlockPrecond A B B C)⁻¹ * allAtOnceMatrix A B B C).gmresIterate
            ((idealBlockPrecond A B B C)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) x₀ 2 =
            (allAtOnceMatrix A B B C)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) ∧
        (∀ μ ∈ spectrum ℝ
          ((matchingSchur A B (proportionalMatchingFactor A β))⁻¹ * (C + B * A⁻¹ * Bᵀ)),
          μ ∈ Set.Ico (1 / 2 : ℝ) 1) ∧
        pcdSchurApprox 2 A (A ⊗ₖ A) C = A⁻¹ ⊗ₖ (A * A⁻¹ * C) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then (1 : ℝ)
    else if i = 1 ∧ j = 0 then (-1 : ℝ) else (2 : ℝ)
  let β : ℝ := 1 / 4
  let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / β) • A
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hβ : 0 < β := by norm_num [β]
  have hC : C.PosDef := hA.smul (one_div_pos.mpr hβ)
  have hBBt : B + Bᵀ = Matrix.diagonal ![2, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.diagonal, Function.swap] <;> norm_num
  have hBpd : (B + Bᵀ).PosDef := by
    rw [hBBt]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hBne : B ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [B] at h00
  have hΛ := isMatchingFactor_proportionalMatchingFactor hA hβ
  have hShat_pd := posDef_matchingSchur_of_posSemidef_mixedTerm hA hC hΛ
    (posSemidef_mixedTerm_proportional hA hBpd.posSemidef)
  have hS_pd : (negSchurComplement A B B C).PosDef :=
    hC.add_posSemidef (posSemidef_mul_inv_mul_transpose hA B)
  refine ⟨A, B, C, β, hA, hC, hβ, hBpd, rfl, hΛ, hShat_pd,
    (minpoly_natDegree_idealPrecond_eq_two_iff hA.isUnit hS_pd.isUnit).mpr hBne,
    fun b x₀ ↦ gmresIterate_idealPrecond_two hA.isUnit hS_pd.isUnit b x₀,
    fun μ hμ ↦ mem_spectrum_real_matchingSchur_proportional_Ico hA hβ hBpd hμ,
    pcdSchurApprox_kronecker 2 A C hA.isUnit hA.isUnit⟩

end BenchmarkWitness

end Papers.arxiv_2408_17312
