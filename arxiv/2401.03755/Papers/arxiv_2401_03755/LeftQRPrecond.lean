module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Eda Oktay, "Mixed Precision
   FGMRES-Based Iterative Refinement for Weighted Least Squares", arXiv:2401.03755v1,
   https://arxiv.org/abs/2401.03755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03755.Defs
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Left QR Preconditioner Analysis for FGMRES-WLSIR

Formalizes Section 3 (eqs. (6)–(13)) of Carson and Oktay (arXiv:2401.03755), analyzing the left
QR preconditioner `M_l = [[α D⁻¹, Q R̂], [R̂ᵀ Qᵀ, 0]]` for the augmented weighted least squares
system `Ã = [[α D⁻¹, A], [Aᵀ, 0]]` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03755.posDef_transpose_mul_posDef_mul_of_orthonormalCols`:
  positive-definiteness of `Qᵀ D Q` for positive-definite `D` and column-orthonormal `Q`.
- `Papers.arxiv_2401_03755.leftQRPrecond_mul_leftQRPrecondInv`,
  `Papers.arxiv_2401_03755.leftQRPrecondInv_mul_leftQRPrecond`,
  `Papers.arxiv_2401_03755.isUnit_leftQRPrecond`,
  `Papers.arxiv_2401_03755.leftQRPrecond_inv_eq`:
  explicit block inverse formula for `M_l` (eq. (6)).
- `Papers.arxiv_2401_03755.augmentedMatrix_sub_leftQRPrecond`,
  `Papers.arxiv_2401_03755.leftQRPrecondInv_mul_augmentedMatrix`,
  `Papers.arxiv_2401_03755.leftQRPrecondInv_mul_errorBlockMatrix`,
  `Papers.arxiv_2401_03755.leftQRPrecond_one_eq_lsir`,
  `Papers.arxiv_2401_03755.weightedPinv_one`:
  perturbation decomposition `M_l⁻¹ Ã = I + M_l⁻¹ Ẽ`, explicit 2×2 block expansion of `M_l⁻¹ Ẽ`,
  and specialization to `D = I`.
- `Papers.arxiv_2401_03755.weightedPinv_eq_pinv_mul_sqrt`,
  `Papers.arxiv_2401_03755.spectralNorm_pinv_sqrt_mul_le`,
  `Papers.arxiv_2401_03755.spectralNorm_sqrt_mul_spectralNorm_invSqrt`,
  `Papers.arxiv_2401_03755.spectralNorm_weightedPinv_le_sqrt_condTwo`,
  `Papers.arxiv_2401_03755.spectralNorm_weightedPinv_one`:
  weighted pseudoinverse spectral norm bound `‖(Qᵀ D Q)⁻¹ Qᵀ D‖₂ ≤ κ₂(D)^{1/2}` (eq. (9)).
- `Papers.arxiv_2401_03755.obliqueProj_mul_self`,
  `Papers.arxiv_2401_03755.obliqueProj_ne_zero`,
  `Papers.arxiv_2401_03755.spectralNorm_one_sub_obliqueProj_le`,
  `Papers.arxiv_2401_03755.transpose_mul_posDef_mul_pinv`,
  `Papers.arxiv_2401_03755.spectralNorm_pinv_transpose_mul_posDef_le`,
  `Papers.arxiv_2401_03755.frobeniusNorm_block11_le`,
  `Papers.arxiv_2401_03755.frobeniusNorm_block12_le`,
  `Papers.arxiv_2401_03755.frobeniusNorm_block22_le`,
  `Papers.arxiv_2401_03755.frobeniusNorm_block21_le`:
  oblique projection norm bound and Frobenius-norm bounds for all four blocks of `M_l⁻¹ Ẽ`.
- `Papers.arxiv_2401_03755.linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_exact`,
  `Papers.arxiv_2401_03755.isUnit_rhat_of_qr_perturbation`,
  `Papers.arxiv_2401_03755.spectralNorm_rhat_inv_le_of_qr_perturbation`,
  `Papers.arxiv_2401_03755.linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_of_pinv_alpha`,
  `Papers.arxiv_2401_03755.sqrt_add_mul_pinv_mul_frobenius_le_condInfty`,
  `Papers.arxiv_2401_03755.condInfty_leftQRPrecondInv_mul_augmentedMatrix_le`,
  `Papers.arxiv_2401_03755.linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_one_le`:
  combined `∞`-norm perturbation and condition number bounds (eqs. (11)–(13)) and recovery of
  the unweighted GMRES-LSIR bound at `D = I`.
- `Papers.arxiv_2401_03755.exists_leftQRPrecond_witness`:
  concrete `3 × 2` non-vacuity witness with `D = diag(1, 4, 9)` satisfying all hypotheses jointly.
-/

namespace Papers.arxiv_2401_03755

open Matrix
open scoped BigOperators MatrixOrder

public section

variable {l m n p : Type*}

/-! ### Private Algebraic and Spectral Norm Helpers -/

private theorem matrix_inv_one [Fintype m] [DecidableEq m] :
    (1 : Matrix m m ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem mulVec_injective_of_isOrthonormalCols [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) : Function.Injective Q.mulVec := by
  intro x y hxy
  have h1 : Qᵀ *ᵥ (Q *ᵥ x) = Qᵀ *ᵥ (Q *ᵥ y) := congrArg (Qᵀ *ᵥ ·) hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hQ] at h1
  simpa using h1

private theorem pinv_eq_transpose_of_isOrthonormalCols [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) : Q.pinv = Qᵀ := by
  rw [Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_of_isOrthonormalCols hQ),
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff.mp hQ,
    matrix_inv_one, Matrix.one_mul]

private theorem pinv_mul_self_of_mulVec_injective [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private theorem isSymm_cfc_sqrt [Fintype m] (D : Matrix m m ℝ) :
    let _ := Classical.decEq m
    (CFC.sqrt D)ᵀ = CFC.sqrt D := by
  intro _
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq

private theorem cfc_sqrt_mul_self [Fintype m] {D : Matrix m m ℝ} (hD : D.PosDef) :
    let _ := Classical.decEq m
    CFC.sqrt D * CFC.sqrt D = D := by
  intro _
  exact CFC.sqrt_mul_sqrt_self D (Matrix.nonneg_iff_posSemidef.mpr hD.posSemidef)

private theorem spectralNorm_le_one_of_symm_idempotent [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hPsymm : Pᵀ = P) (hPid : P * P = P) :
    Matrix.spectralNorm P ≤ 1 := by
  have hsq : Matrix.spectralNorm P ^ 2 = Matrix.spectralNorm P := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hPsymm, hPid]
  nlinarith [Matrix.spectralNorm_nonneg P]

private theorem spectralNorm_mul_pinv_le_one [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) : Matrix.spectralNorm (A * A.pinv) ≤ 1 := by
  refine spectralNorm_le_one_of_symm_idempotent ?_ ?_
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv A).eq
  · rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

private theorem spectralNorm_pinv_mul_le_one [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.spectralNorm (A.pinv * A) ≤ 1 := by
  refine spectralNorm_le_one_of_symm_idempotent ?_ ?_
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_pinv_mul A).eq
  · rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

private theorem toEuclideanLin_mul_apply' [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem toEuclideanLin_add_apply [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  change ((A + B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i + (B *ᵥ x.ofLp) i
  rw [Matrix.add_mulVec, Pi.add_apply]

private theorem spectralNorm_one_le_one [Fintype m] [DecidableEq m] :
    Matrix.spectralNorm (1 : Matrix m m ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]
  intro x
  have h1 : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
    ext i
    change ((1 : Matrix m m ℝ) *ᵥ x.ofLp) i = x i
    simp
  rw [h1, one_mul]

private theorem weightScaleBound_one [Fintype m] [DecidableEq m] :
    weightScaleBound (1 : Matrix m m ℝ) = 1 := by
  rw [weightScaleBound_def, matrix_inv_one, max_self]
  exact max_eq_left spectralNorm_one_le_one

private theorem spectralNorm_pos_of_isUnit [Fintype n] [DecidableEq n] [Nonempty n]
    {Rhat : Matrix n n ℝ} (hR : IsUnit Rhat) : 0 < Matrix.spectralNorm Rhat⁻¹ := by
  refine lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) ?_
  intro hzero
  have hinv0 : Rhat⁻¹ = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp hzero.symm
  have h1 : Rhat * Rhat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Rhat ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  rw [hinv0, Matrix.mul_zero] at h1
  exact zero_ne_one h1

private theorem spectralNorm_diagonal_le [Fintype m] [DecidableEq m]
    {d : m → ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  rw [Matrix.spectralNorm_le_iff hc]
  intro x
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ((Matrix.diagonal d).toEuclideanLin x) i = d i * x i := by
      change (Matrix.diagonal d *ᵥ x.ofLp) i = d i * x i
      simp [Matrix.mulVec_diagonal]
    rw [hi, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.diagonal d).toEuclideanLin x), mul_nonneg hc (norm_nonneg x)]

/-! ### 1. Explicit Inverse of the Left QR Preconditioner -/

/-- If `D` is symmetric positive definite and `Q` has orthonormal columns, then `Qᵀ D Q` is
symmetric positive definite. -/
theorem posDef_transpose_mul_posDef_mul_of_orthonormalCols [Fintype m] [Finite n] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    (Qᵀ * D * Q).PosDef := by
  let _ := Fintype.ofFinite n
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hD.conjTranspose_mul_mul_same (mulVec_injective_of_isOrthonormalCols hQ)

/-- Right inverse identity `M_l * M_l⁻¹ = I` for the left QR preconditioner. -/
theorem leftQRPrecond_mul_leftQRPrecondInv [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q)) :
    leftQRPrecond α D Q Rhat * leftQRPrecondInv α D Q Rhat = 1 := by
  have hD_inv : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hR_inv : Rhat * Rhat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Rhat ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  have hRt_unit : IsUnit Rhatᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hRt_inv : Rhatᵀ * Rhatᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Rhatᵀ hRt_unit
  have hS_inv : (Qᵀ * D * Q) * (Qᵀ * D * Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Qᵀ * D * Q) ((Matrix.isUnit_iff_isUnit_det _).mp hQDQ)
  rw [leftQRPrecond_def, leftQRPrecondInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · have h1 : (α • D⁻¹) * (α⁻¹ • (D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D)) =
        1 - Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul,
        Matrix.mul_sub, hD_inv]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D⁻¹ D, hD_inv, Matrix.one_mul]
    have h2 : (Q * Rhat) * (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) =
        Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rhat Rhat⁻¹, hR_inv, Matrix.one_mul]
    rw [h1, h2, sub_add_cancel]
  · have h1 : (α • D⁻¹) * (D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹) =
        α • (Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹) := by
      rw [Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D⁻¹ D, hD_inv, Matrix.one_mul]
    have h2 : (Q * Rhat) * ((-α) • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)) =
        -(α • (Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)) := by
      rw [Matrix.mul_smul, neg_smul]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rhat Rhat⁻¹, hR_inv, Matrix.one_mul]
    rw [h1, h2, add_neg_cancel]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, Matrix.mul_sub]
    have hsub : (Rhatᵀ * Qᵀ) * (D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) = (Rhatᵀ * Qᵀ) * D := by
      calc
        (Rhatᵀ * Qᵀ) * (D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D)
            = Rhatᵀ * (((Qᵀ * D * Q) * (Qᵀ * D * Q)⁻¹) * Qᵀ * D) := by
              simp only [Matrix.mul_assoc]
        _ = Rhatᵀ * ((1 : Matrix n n ℝ) * Qᵀ * D) := by rw [hS_inv]
        _ = (Rhatᵀ * Qᵀ) * D := by rw [Matrix.one_mul, Matrix.mul_assoc]
    rw [hsub, sub_self, smul_zero]
  · rw [Matrix.zero_mul, add_zero]
    calc
      (Rhatᵀ * Qᵀ) * (D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)
          = Rhatᵀ * (((Qᵀ * D * Q) * (Qᵀ * D * Q)⁻¹) * Rhatᵀ⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Rhatᵀ * (1 * Rhatᵀ⁻¹) := by rw [hS_inv]
      _ = 1 := by rw [Matrix.one_mul, hRt_inv]

/-- Invertibility of the left QR preconditioner `M_l`. -/
theorem isUnit_leftQRPrecond [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q)) :
    IsUnit (leftQRPrecond α D Q Rhat) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet := congrArg Matrix.det (leftQRPrecond_mul_leftQRPrecondInv hα hD hR hQDQ)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact IsUnit.mk0 _ (left_ne_zero_of_mul_eq_one hdet)

/-- The matrix inverse `M_l⁻¹` equals the explicit block formula `leftQRPrecondInv`. -/
theorem leftQRPrecond_inv_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q)) :
    (leftQRPrecond α D Q Rhat)⁻¹ = leftQRPrecondInv α D Q Rhat :=
  Matrix.inv_eq_right_inv (leftQRPrecond_mul_leftQRPrecondInv hα hD hR hQDQ)

/-- Left inverse identity `M_l⁻¹ * M_l = I` for the left QR preconditioner. -/
theorem leftQRPrecondInv_mul_leftQRPrecond [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q)) :
    leftQRPrecondInv α D Q Rhat * leftQRPrecond α D Q Rhat = 1 := by
  rw [← leftQRPrecond_inv_eq hα hD hR hQDQ]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leftQRPrecond hα hD hR hQDQ))

/-! ### 2. Perturbation Decomposition and Block Product `M_l⁻¹ Ẽ` -/

/-- If `A + E = Q R̂`, then `Ã - M_l = Ẽ`. -/
theorem augmentedMatrix_sub_leftQRPrecond [Fintype m] [Fintype n] [DecidableEq m]
    {α : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hAE : A + E = Q * Rhat) :
    augmentedMatrix α D A - leftQRPrecond α D Q Rhat = errorBlockMatrix E := by
  have hsub : A - Q * Rhat = -E := by
    rw [← hAE]
    abel
  have hsubT : Aᵀ - Rhatᵀ * Qᵀ = -Eᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_sub, hsub, Matrix.transpose_neg]
  rw [augmentedMatrix_def, leftQRPrecond_def, errorBlockMatrix_def]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.sub_apply]
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
    have h := congrFun (congrFun hsub i) j
    simpa [Matrix.sub_apply] using h
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    have h := congrFun (congrFun hsubT i) j
    simpa [Matrix.sub_apply] using h
  · simp [Matrix.sub_apply]

/-- Exact preconditioned system identity `M_l⁻¹ Ã = I + M_l⁻¹ Ẽ`. -/
theorem leftQRPrecondInv_mul_augmentedMatrix [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q))
    (hAE : A + E = Q * Rhat) :
    leftQRPrecondInv α D Q Rhat * augmentedMatrix α D A =
      1 + leftQRPrecondInv α D Q Rhat * errorBlockMatrix E := by
  have hAeq : augmentedMatrix α D A = leftQRPrecond α D Q Rhat + errorBlockMatrix E := by
    rw [← augmentedMatrix_sub_leftQRPrecond hAE, add_sub_cancel]
  rw [hAeq, Matrix.mul_add, leftQRPrecondInv_mul_leftQRPrecond hα hD hR hQDQ]

/-- Exact 2×2 block expansion of `M_l⁻¹ Ẽ`. -/
theorem leftQRPrecondInv_mul_errorBlockMatrix [Fintype m] [Fintype n] [DecidableEq n]
    (α : ℝ) (D : Matrix m m ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) (E : Matrix m n ℝ) :
    leftQRPrecondInv α D Q Rhat * errorBlockMatrix E =
      Matrix.fromBlocks
        (-(D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ))
        (-(α⁻¹ • ((D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) * E)))
        (α • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ))
        (-(Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D * E)) := by
  rw [leftQRPrecondInv_def, errorBlockMatrix_def, Matrix.fromBlocks_multiply]
  congr 1
  · simp [Matrix.mul_neg]
  · simp [Matrix.mul_neg, Matrix.smul_mul]
  · simp [Matrix.mul_neg, Matrix.smul_mul]
  · simp [Matrix.mul_neg]

/-- Specialization of the left QR preconditioner at `D = I`, recovering the unweighted LSIR
preconditioner. -/
theorem leftQRPrecond_one_eq_lsir [Fintype m] [Fintype n] [DecidableEq m]
    (α : ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    leftQRPrecond α (1 : Matrix m m ℝ) Q Rhat =
      Matrix.fromBlocks (α • (1 : Matrix m m ℝ)) (Q * Rhat) (Rhatᵀ * Qᵀ) 0 := by
  rw [leftQRPrecond_def, matrix_inv_one]

/-- Specialization of the weighted pseudoinverse at `D = I`: `(Qᵀ I Q)⁻¹ Qᵀ I = Qᵀ`. -/
theorem weightedPinv_one [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) :
    weightedPinv (1 : Matrix m m ℝ) Q = Qᵀ := by
  rw [weightedPinv_def, Matrix.mul_one, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hQ,
    matrix_inv_one, Matrix.one_mul]

/-! ### 3. Weighted Pseudoinverse Spectral Norm Bound -/

/-- Factoring the weighted pseudoinverse through `Q_D = D^{1/2} Q`:
`(Qᵀ D Q)⁻¹ Qᵀ D = (D^{1/2} Q)† D^{1/2}`. -/
theorem weightedPinv_eq_pinv_mul_sqrt [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    let _ := Classical.decEq m
    weightedPinv D Q = (CFC.sqrt D * Q).pinv * CFC.sqrt D := by
  intro _
  have hQinj : Function.Injective Q.mulVec := mulVec_injective_of_isOrthonormalCols hQ
  have hQDinj : Function.Injective (CFC.sqrt D * Q).mulVec := by
    intro x y hxy
    have h1 : hD.invSqrt *ᵥ ((CFC.sqrt D * Q) *ᵥ x) = hD.invSqrt *ᵥ ((CFC.sqrt D * Q) *ᵥ y) :=
      congrArg (hD.invSqrt *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hD.invSqrt_mul_sqrt,
      Matrix.one_mul] at h1
    exact hQinj h1
  rw [Matrix.pinv_eq_of_mulVec_injective hQDinj, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, isSymm_cfc_sqrt D]
  have hgram : Qᵀ * CFC.sqrt D * (CFC.sqrt D * Q) = Qᵀ * D * Q := by
    calc
      Qᵀ * CFC.sqrt D * (CFC.sqrt D * Q)
          = Qᵀ * (CFC.sqrt D * CFC.sqrt D) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * D * Q := by rw [cfc_sqrt_mul_self hD]
  rw [hgram, weightedPinv_def]
  calc
    (Qᵀ * D * Q)⁻¹ * Qᵀ * D
        = (Qᵀ * D * Q)⁻¹ * Qᵀ * (CFC.sqrt D * CFC.sqrt D) := by rw [cfc_sqrt_mul_self hD]
    _ = (Qᵀ * D * Q)⁻¹ * (Qᵀ * CFC.sqrt D) * CFC.sqrt D := by simp only [Matrix.mul_assoc]

/-- Spectral norm submultiplicativity bound for `(D^{1/2} Q)†`:
`‖(D^{1/2} Q)†‖₂ ≤ ‖Q†‖₂ ‖D^{-1/2}‖₂`. -/
theorem spectralNorm_pinv_sqrt_mul_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (CFC.sqrt D * Q).pinv ≤
      Matrix.spectralNorm Q.pinv * Matrix.spectralNorm hD.invSqrt := by
  have hleft : Q.pinv * hD.invSqrt * (CFC.sqrt D * Q) = 1 := by
    rw [pinv_eq_transpose_of_isOrthonormalCols hQ]
    calc
      Qᵀ * hD.invSqrt * (CFC.sqrt D * Q)
          = Qᵀ * (hD.invSqrt * CFC.sqrt D) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hD.invSqrt_mul_sqrt, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hfactor : (CFC.sqrt D * Q).pinv =
      (Q.pinv * hD.invSqrt) * ((CFC.sqrt D * Q) * (CFC.sqrt D * Q).pinv) := by
    rw [← Matrix.mul_assoc (Q.pinv * hD.invSqrt), hleft, Matrix.one_mul]
  calc
    Matrix.spectralNorm (CFC.sqrt D * Q).pinv
        = Matrix.spectralNorm ((Q.pinv * hD.invSqrt) *
            ((CFC.sqrt D * Q) * (CFC.sqrt D * Q).pinv)) := by
          conv_lhs => rw [hfactor]
    _ ≤ Matrix.spectralNorm (Q.pinv * hD.invSqrt) *
          Matrix.spectralNorm ((CFC.sqrt D * Q) * (CFC.sqrt D * Q).pinv) :=
      Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (Q.pinv * hD.invSqrt) * 1 :=
      mul_le_mul_of_nonneg_left (spectralNorm_mul_pinv_le_one _) (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (Q.pinv * hD.invSqrt) := mul_one _
    _ ≤ Matrix.spectralNorm Q.pinv * Matrix.spectralNorm hD.invSqrt :=
      Matrix.spectralNorm_mul_le _ _

/-- Identity `‖D^{1/2}‖₂ · ‖D^{-1/2}‖₂ = κ₂(D)^{1/2}` for positive-definite `D`. -/
theorem spectralNorm_sqrt_mul_spectralNorm_invSqrt [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) :
    Matrix.spectralNorm (CFC.sqrt D) * Matrix.spectralNorm hD.invSqrt =
      Real.sqrt (condTwo D) := by
  have hsq1 : Matrix.spectralNorm (CFC.sqrt D) ^ 2 = Matrix.spectralNorm D := by
    rw [← Matrix.spectralNorm_transpose_mul_self, isSymm_cfc_sqrt D, cfc_sqrt_mul_self hD]
  have hsq2 : Matrix.spectralNorm hD.invSqrt ^ 2 = Matrix.spectralNorm D⁻¹ := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hD.isSymm_invSqrt.eq, hD.invSqrt_mul_invSqrt]
  have hprod : (Matrix.spectralNorm (CFC.sqrt D) * Matrix.spectralNorm hD.invSqrt) ^ 2 =
      condTwo D := by
    rw [mul_pow, hsq1, hsq2, condTwo_of_isUnit hD.isUnit]
  rw [← hprod, Real.sqrt_sq (mul_nonneg (Matrix.spectralNorm_nonneg _)
    (Matrix.spectralNorm_nonneg _))]

/-- Weighted pseudoinverse bound: `‖(Qᵀ D Q)⁻¹ Qᵀ D‖₂ ≤ κ₂(D)^{1/2}`. -/
theorem spectralNorm_weightedPinv_le_sqrt_condTwo [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (weightedPinv D Q) ≤ Real.sqrt (condTwo D) := by
  have hQpinv : Matrix.spectralNorm Q.pinv ≤ 1 := by
    rw [pinv_eq_transpose_of_isOrthonormalCols hQ, Matrix.spectralNorm_transpose]
    exact hQ.spectralNorm_le_one
  have hnn1 : 0 ≤ Matrix.spectralNorm hD.invSqrt := Matrix.spectralNorm_nonneg _
  have hnn2 : 0 ≤ Matrix.spectralNorm (CFC.sqrt D) := Matrix.spectralNorm_nonneg _
  calc
    Matrix.spectralNorm (weightedPinv D Q)
        = Matrix.spectralNorm ((CFC.sqrt D * Q).pinv * CFC.sqrt D) := by
          rw [weightedPinv_eq_pinv_mul_sqrt hD hQ]
    _ ≤ Matrix.spectralNorm (CFC.sqrt D * Q).pinv * Matrix.spectralNorm (CFC.sqrt D) :=
      Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm Q.pinv * Matrix.spectralNorm hD.invSqrt) *
          Matrix.spectralNorm (CFC.sqrt D) :=
      mul_le_mul_of_nonneg_right (spectralNorm_pinv_sqrt_mul_le hD hQ) hnn2
    _ ≤ (1 * Matrix.spectralNorm hD.invSqrt) * Matrix.spectralNorm (CFC.sqrt D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQpinv hnn1) hnn2
    _ = Matrix.spectralNorm (CFC.sqrt D) * Matrix.spectralNorm hD.invSqrt := by ring
    _ = Real.sqrt (condTwo D) := spectralNorm_sqrt_mul_spectralNorm_invSqrt hD

/-- At `D = I`, the weighted pseudoinverse of a column-orthonormal matrix has spectral norm `1`. -/
theorem spectralNorm_weightedPinv_one [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n] {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (weightedPinv (1 : Matrix m m ℝ) Q) = 1 := by
  rw [weightedPinv_one hQ, Matrix.spectralNorm_transpose]
  apply le_antisymm hQ.spectralNorm_le_one
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Q e
  rw [hQ.norm_toEuclideanLin, he, mul_one] at hle
  exact hle

/-! ### 4. Four Frobenius-Norm Block Bounds -/

/-- The oblique projection `P = Q (Qᵀ D Q)⁻¹ Qᵀ D` is idempotent. -/
theorem obliqueProj_mul_self [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    (Q * weightedPinv D Q) * (Q * weightedPinv D Q) = Q * weightedPinv D Q := by
  have hQDQ : IsUnit (Qᵀ * D * Q) :=
    (posDef_transpose_mul_posDef_mul_of_orthonormalCols hD hQ).isUnit
  have hleft : weightedPinv D Q * Q = 1 := by
    rw [weightedPinv_def]
    calc
      (Qᵀ * D * Q)⁻¹ * Qᵀ * D * Q = (Qᵀ * D * Q)⁻¹ * (Qᵀ * D * Q) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQDQ)
  calc
    (Q * weightedPinv D Q) * (Q * weightedPinv D Q)
        = Q * (weightedPinv D Q * Q) * weightedPinv D Q := by simp only [Matrix.mul_assoc]
    _ = Q * weightedPinv D Q := by rw [hleft, Matrix.mul_one]

/-- The oblique projection `Q (Qᵀ D Q)⁻¹ Qᵀ D` is nonzero when `n` is nonempty. -/
theorem obliqueProj_ne_zero [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    Q * weightedPinv D Q ≠ 0 := by
  intro h0
  have hQDQ : IsUnit (Qᵀ * D * Q) :=
    (posDef_transpose_mul_posDef_mul_of_orthonormalCols hD hQ).isUnit
  have hleft : weightedPinv D Q * Q = 1 := by
    rw [weightedPinv_def]
    calc
      (Qᵀ * D * Q)⁻¹ * Qᵀ * D * Q = (Qᵀ * D * Q)⁻¹ * (Qᵀ * D * Q) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQDQ)
  have h1 : Qᵀ * (Q * weightedPinv D Q) * Q = 1 := by
    calc
      Qᵀ * (Q * weightedPinv D Q) * Q
          = (Qᵀ * Q) * (weightedPinv D Q * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.isOrthonormalCols_iff.mp hQ, hleft]
      _ = 1 := one_mul 1
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
  exact zero_ne_one h1

/-- Spectral norm bound for the complementary oblique projection:
`‖I - Q (Qᵀ D Q)⁻¹ Qᵀ D‖₂ ≤ ‖(Qᵀ D Q)⁻¹ Qᵀ D‖₂`. -/
theorem spectralNorm_one_sub_obliqueProj_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n] {D : Matrix m m ℝ} {Q : Matrix m n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (1 - Q * weightedPinv D Q) ≤ Matrix.spectralNorm (weightedPinv D Q) := by
  calc
    Matrix.spectralNorm (1 - Q * weightedPinv D Q)
        ≤ Matrix.spectralNorm (Q * weightedPinv D Q) :=
      spectralNorm_one_sub_le_of_mul_self (obliqueProj_mul_self hD hQ) (obliqueProj_ne_zero hD hQ)
    _ = Matrix.spectralNorm (weightedPinv D Q) := hQ.spectralNorm_mul_left _

/-- Right-inverse identity `(Qᵀ D) (Qᵀ D)† = I` for positive-definite `D` and column-orthonormal
`Q`. -/
theorem transpose_mul_posDef_mul_pinv [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    (Qᵀ * D) * (Qᵀ * D).pinv = 1 := by
  classical
  have hD_inv : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
  have hright : (Qᵀ * D) * (D⁻¹ * Q) = 1 := by
    calc
      (Qᵀ * D) * (D⁻¹ * Q) = Qᵀ * (D * D⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hD_inv, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hinj : Function.Injective (Qᵀ * D).vecMul := by
    intro v w hvw
    have h1 : (v ᵥ* (Qᵀ * D)) ᵥ* (D⁻¹ * Q) = (w ᵥ* (Qᵀ * D)) ᵥ* (D⁻¹ * Q) :=
      congrArg (· ᵥ* (D⁻¹ * Q)) hvw
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hright] at h1
    simpa using h1
  have hunit : IsUnit ((Qᵀ * D) * (Qᵀ * D)ᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective (Qᵀ * D)).mpr hinj
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Spectral norm bound `‖(Qᵀ D)†‖₂ ≤ ‖D⁻¹‖₂`. -/
theorem spectralNorm_pinv_transpose_mul_posDef_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {D : Matrix m m ℝ} {Q : Matrix m n ℝ} (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (Qᵀ * D).pinv ≤ Matrix.spectralNorm D⁻¹ := by
  have hD_inv : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
  have hright : (Qᵀ * D) * (D⁻¹ * Q) = 1 := by
    calc
      (Qᵀ * D) * (D⁻¹ * Q) = Qᵀ * (D * D⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hD_inv, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hfactor : (Qᵀ * D).pinv = ((Qᵀ * D).pinv * (Qᵀ * D)) * (D⁻¹ * Q) := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  calc
    Matrix.spectralNorm (Qᵀ * D).pinv
        = Matrix.spectralNorm (((Qᵀ * D).pinv * (Qᵀ * D)) * (D⁻¹ * Q)) := by
          conv_lhs => rw [hfactor]
    _ ≤ Matrix.spectralNorm ((Qᵀ * D).pinv * (Qᵀ * D)) * Matrix.spectralNorm (D⁻¹ * Q) :=
      Matrix.spectralNorm_mul_le _ _
    _ ≤ 1 * Matrix.spectralNorm (D⁻¹ * Q) :=
      mul_le_mul_of_nonneg_right (spectralNorm_pinv_mul_le_one _) (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (D⁻¹ * Q) := one_mul _
    _ ≤ Matrix.spectralNorm D⁻¹ * Matrix.spectralNorm Q := Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm D⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hQ.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm D⁻¹ := mul_one _

/-- Frobenius-norm bound for the `(1, 1)` block of `M_l⁻¹ Ẽ`. -/
theorem frobeniusNorm_block11_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {D : Matrix m m ℝ} {Q E : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    frobeniusNorm (-(D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤
      Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
  have hDherm : Dᵀ = D := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hD.isHermitian.eq
  have hSsymm : (Qᵀ * D * Q)ᵀ = Qᵀ * D * Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_transpose_mul_posDef_mul_of_orthonormalCols hD hQ).isHermitian.eq
  have hT : D * Q * (Qᵀ * D * Q)⁻¹ = (weightedPinv D Q)ᵀ := by
    rw [weightedPinv_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hDherm, Matrix.transpose_nonsing_inv, hSsymm, Matrix.mul_assoc]
  rw [frobeniusNorm_neg, Matrix.mul_assoc (D * Q * (Qᵀ * D * Q)⁻¹), hT]
  calc
    frobeniusNorm ((weightedPinv D Q)ᵀ * (Rhatᵀ⁻¹ * Eᵀ))
        ≤ Matrix.spectralNorm (weightedPinv D Q)ᵀ * frobeniusNorm (Rhatᵀ⁻¹ * Eᵀ) :=
      frobeniusNorm_mul_le_spectralNorm_mul _ _
    _ ≤ Matrix.spectralNorm (weightedPinv D Q)ᵀ *
          (Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ) :=
      mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_spectralNorm_mul _ _)
        (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
      rw [Matrix.spectralNorm_transpose, ← Matrix.transpose_nonsing_inv,
        Matrix.spectralNorm_transpose, frobeniusNorm_transpose, mul_assoc]

/-- Frobenius-norm bound for the `(1, 2)` block of `M_l⁻¹ Ẽ`. -/
theorem frobeniusNorm_block12_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n] {α : ℝ} {D : Matrix m m ℝ} {Q E : Matrix m n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    frobeniusNorm (-(α⁻¹ • ((D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) * E))) ≤
      |α|⁻¹ * Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm D *
        frobeniusNorm E := by
  have hfactor : D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D = D * (1 - Q * weightedPinv D Q) := by
    rw [weightedPinv_def, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hαnn : 0 ≤ |α|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hDnn : 0 ≤ Matrix.spectralNorm D := Matrix.spectralNorm_nonneg _
  rw [frobeniusNorm_neg, frobeniusNorm_smul, abs_inv, hfactor, Matrix.mul_assoc D]
  calc
    |α|⁻¹ * frobeniusNorm (D * ((1 - Q * weightedPinv D Q) * E))
        ≤ |α|⁻¹ * (Matrix.spectralNorm D * frobeniusNorm ((1 - Q * weightedPinv D Q) * E)) :=
      mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_spectralNorm_mul _ _) hαnn
    _ ≤ |α|⁻¹ * (Matrix.spectralNorm D *
          (Matrix.spectralNorm (1 - Q * weightedPinv D Q) * frobeniusNorm E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (frobeniusNorm_mul_le_spectralNorm_mul _ _) hDnn) hαnn
    _ ≤ |α|⁻¹ * (Matrix.spectralNorm D *
          (Matrix.spectralNorm (weightedPinv D Q) * frobeniusNorm E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (spectralNorm_one_sub_obliqueProj_le hD hQ)
          (frobeniusNorm_nonneg _)) hDnn) hαnn
    _ = |α|⁻¹ * Matrix.spectralNorm (weightedPinv D Q) *
          Matrix.spectralNorm D * frobeniusNorm E := by ring

/-- Frobenius-norm bound for the `(2, 2)` block of `M_l⁻¹ Ẽ`. -/
theorem frobeniusNorm_block22_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : Matrix m m ℝ) (Q E : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    frobeniusNorm (-(Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D * E)) ≤
      Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
  have hfactor : Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D * E = Rhat⁻¹ * (weightedPinv D Q * E) := by
    rw [weightedPinv_def]
    simp only [Matrix.mul_assoc]
  rw [frobeniusNorm_neg, hfactor]
  calc
    frobeniusNorm (Rhat⁻¹ * (weightedPinv D Q * E))
        ≤ Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm (weightedPinv D Q * E) :=
      frobeniusNorm_mul_le_spectralNorm_mul _ _
    _ ≤ Matrix.spectralNorm Rhat⁻¹ *
          (Matrix.spectralNorm (weightedPinv D Q) * frobeniusNorm E) :=
      mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_spectralNorm_mul _ _)
        (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
      ring

/-- Frobenius-norm bound for the `(2, 1)` block of `M_l⁻¹ Ẽ`. -/
theorem frobeniusNorm_block21_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Q E : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) :
    frobeniusNorm (α • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤
      |α| * Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm D⁻¹ *
        Matrix.spectralNorm Rhat⁻¹ ^ 2 * frobeniusNorm E := by
  have hpinv : (Qᵀ * D) * (Qᵀ * D).pinv = 1 := transpose_mul_posDef_mul_pinv hD hQ
  have hfactor : Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ =
      Rhat⁻¹ * (weightedPinv D Q * ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ))) := by
    rw [weightedPinv_def]
    calc
      Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ
          = Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * 1 * Rhatᵀ⁻¹ * Eᵀ := by rw [Matrix.mul_one]
      _ = Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * ((Qᵀ * D) * (Qᵀ * D).pinv) * Rhatᵀ⁻¹ * Eᵀ := by rw [hpinv]
      _ = Rhat⁻¹ * (((Qᵀ * D * Q)⁻¹ * Qᵀ * D) * ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ))) := by
        simp only [Matrix.mul_assoc]
  have h1 : frobeniusNorm (Rhatᵀ⁻¹ * Eᵀ) ≤ Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ :=
    frobeniusNorm_mul_le_spectralNorm_mul _ _
  have h2 : frobeniusNorm ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ)) ≤
      Matrix.spectralNorm D⁻¹ * (Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ) :=
    le_trans (frobeniusNorm_mul_le_spectralNorm_mul _ _)
      (mul_le_mul (spectralNorm_pinv_transpose_mul_posDef_le hD hQ) h1
        (frobeniusNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
  have h3 : frobeniusNorm (weightedPinv D Q * ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ))) ≤
      Matrix.spectralNorm (weightedPinv D Q) *
        (Matrix.spectralNorm D⁻¹ * (Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ)) :=
    le_trans (frobeniusNorm_mul_le_spectralNorm_mul _ _)
      (mul_le_mul_of_nonneg_left h2 (Matrix.spectralNorm_nonneg _))
  have h4 : frobeniusNorm (Rhat⁻¹ * (weightedPinv D Q * ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ)))) ≤
      Matrix.spectralNorm Rhat⁻¹ * (Matrix.spectralNorm (weightedPinv D Q) *
        (Matrix.spectralNorm D⁻¹ * (Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ))) :=
    le_trans (frobeniusNorm_mul_le_spectralNorm_mul _ _)
      (mul_le_mul_of_nonneg_left h3 (Matrix.spectralNorm_nonneg _))
  rw [frobeniusNorm_smul, hfactor]
  calc
    |α| * frobeniusNorm (Rhat⁻¹ * (weightedPinv D Q * ((Qᵀ * D).pinv * (Rhatᵀ⁻¹ * Eᵀ))))
        ≤ |α| * (Matrix.spectralNorm Rhat⁻¹ * (Matrix.spectralNorm (weightedPinv D Q) *
            (Matrix.spectralNorm D⁻¹ * (Matrix.spectralNorm Rhatᵀ⁻¹ * frobeniusNorm Eᵀ)))) :=
      mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = |α| * Matrix.spectralNorm (weightedPinv D Q) * Matrix.spectralNorm D⁻¹ *
          Matrix.spectralNorm Rhat⁻¹ ^ 2 * frobeniusNorm E := by
      rw [← Matrix.transpose_nonsing_inv, Matrix.spectralNorm_transpose, frobeniusNorm_transpose]
      ring

/-! ### 5. Combined Perturbation and Condition Number Bounds -/

/-- Exact `∞`-norm perturbation bound for `M_l⁻¹ Ẽ` when `|α| = ‖R̂⁻¹‖₂⁻¹`. -/
theorem linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_exact
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α : ℝ} {D : Matrix m m ℝ} {Q E : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols) (hR : IsUnit Rhat)
    (hα : |α| = (Matrix.spectralNorm Rhat⁻¹)⁻¹) :
    Matrix.linftyOpNorm (leftQRPrecondInv α D Q Rhat * errorBlockMatrix E) ≤
      (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
        Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
  have hRpos : 0 < Matrix.spectralNorm Rhat⁻¹ := spectralNorm_pos_of_isUnit hR
  set ρ := Matrix.spectralNorm (weightedPinv D Q)
  set θ := weightScaleBound D
  set C := ρ * θ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E
  have hρ : 0 ≤ ρ := Matrix.spectralNorm_nonneg _
  have hE : 0 ≤ frobeniusNorm E := frobeniusNorm_nonneg _
  have h1θ : 1 ≤ θ := one_le_weightScaleBound D
  have h11 : frobeniusNorm (-(D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤ C := by
    refine le_trans (frobeniusNorm_block11_le hD hQ) ?_
    calc
      ρ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E
          = ρ * 1 * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by ring
      _ ≤ ρ * θ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by gcongr
  have h22 : frobeniusNorm (-(Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D * E)) ≤ C := by
    refine le_trans (frobeniusNorm_block22_le D Q E Rhat) ?_
    calc
      ρ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E
          = ρ * 1 * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by ring
      _ ≤ ρ * θ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by gcongr
  have h12 : frobeniusNorm (-(α⁻¹ • ((D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) * E))) ≤ C := by
    refine le_trans (frobeniusNorm_block12_le hD hQ) ?_
    rw [hα, inv_inv]
    have hDθ : Matrix.spectralNorm D ≤ θ := spectralNorm_le_weightScaleBound D
    calc
      Matrix.spectralNorm Rhat⁻¹ * ρ * Matrix.spectralNorm D * frobeniusNorm E
          = ρ * Matrix.spectralNorm D * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by ring
      _ ≤ ρ * θ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by gcongr
  have h21 : frobeniusNorm (α • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤ C := by
    refine le_trans (frobeniusNorm_block21_le hD hQ) ?_
    rw [hα]
    have hDinvθ : Matrix.spectralNorm D⁻¹ ≤ θ := spectralNorm_inv_le_weightScaleBound D
    have hcancel : (Matrix.spectralNorm Rhat⁻¹)⁻¹ * ρ * Matrix.spectralNorm D⁻¹ *
        Matrix.spectralNorm Rhat⁻¹ ^ 2 * frobeniusNorm E =
        ρ * Matrix.spectralNorm D⁻¹ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
      field_simp [hRpos.ne']
    rw [hcancel]
    dsimp only [C]
    gcongr
  rw [leftQRPrecondInv_mul_errorBlockMatrix]
  calc
    Matrix.linftyOpNorm _
        ≤ Real.sqrt (Fintype.card m : ℝ) * max _ _ +
          Real.sqrt (Fintype.card n : ℝ) * max _ _ :=
      linftyOpNorm_fromBlocks_le _ _ _ _
    _ ≤ Real.sqrt (Fintype.card m : ℝ) * C + Real.sqrt (Fintype.card n : ℝ) * C := by
      gcongr
      · exact max_le h11 h21
      · exact max_le h12 h22
    _ = (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
          ρ * θ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
      dsimp only [C]
      ring

/-- If `A + E = Q R̂` with `A` full column rank and `‖A†‖₂ ‖E‖₂ < 1`, then `R̂` is invertible. -/
theorem isUnit_rhat_of_qr_perturbation [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hAE : A + E = Q * Rhat)
    (hA : Function.Injective A.mulVec)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1) :
    IsUnit Rhat := by
  have hApinvA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hRinj : Function.Injective Rhat.mulVec := by
    intro u v huv
    have hdiff : Rhat *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (u - v)
    have hRx : Rhat.toEuclideanLin x = 0 := by
      ext i
      exact congrFun hdiff i
    have hAEx : (A + E).toEuclideanLin x = 0 := by
      rw [hAE, toEuclideanLin_mul_apply', hRx, map_zero]
    have hAx : A.toEuclideanLin x = -(E.toEuclideanLin x) := by
      rw [toEuclideanLin_add_apply] at hAEx
      exact eq_neg_of_add_eq_zero_left hAEx
    have hx_eq : x = A.pinv.toEuclideanLin (A.toEuclideanLin x) := by
      rw [← toEuclideanLin_mul_apply', hApinvA]
      ext i
      change x i = ((1 : Matrix n n ℝ) *ᵥ x.ofLp) i
      simp
    have hnorm : ‖x‖ ≤ Matrix.spectralNorm A.pinv * Matrix.spectralNorm E * ‖x‖ := by
      calc
        ‖x‖ = ‖A.pinv.toEuclideanLin (A.toEuclideanLin x)‖ := by rw [← hx_eq]
        _ ≤ Matrix.spectralNorm A.pinv * ‖A.toEuclideanLin x‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
        _ = Matrix.spectralNorm A.pinv * ‖E.toEuclideanLin x‖ := by rw [hAx, norm_neg]
        _ ≤ Matrix.spectralNorm A.pinv * (Matrix.spectralNorm E * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
            (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm A.pinv * Matrix.spectralNorm E * ‖x‖ := by ring
    have hx0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    have hsub0 : u - v = 0 := by
      have hx' : x = 0 := norm_eq_zero.mp hx0
      ext i
      exact congrFun (congrArg WithLp.ofLp hx') i
    exact sub_eq_zero.mp hsub0
  have hunit : IsUnit (Rhatᴴ * Rhat) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Rhat).mpr hRinj
  have hdet : IsUnit (Rhatᴴ * Rhat).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)

/-- Perturbation bound on `‖R̂⁻¹‖₂` from `A + E = Q R̂` when `‖A†‖₂ ‖E‖₂ < 1`:
`‖R̂⁻¹‖₂ ≤ ‖A†‖₂ / (1 - ‖A†‖₂ ‖E‖₂)`. -/
theorem spectralNorm_rhat_inv_le_of_qr_perturbation [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hAE : A + E = Q * Rhat) (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1) :
    Matrix.spectralNorm Rhat⁻¹ ≤
      Matrix.spectralNorm A.pinv / (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) := by
  have hR : IsUnit Rhat := isUnit_rhat_of_qr_perturbation hAE hA hpert
  have hRmul : Rhat * Rhat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Rhat ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  have hApinvA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hηpos : 0 < 1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E := sub_pos.mpr hpert
  rw [Matrix.spectralNorm_le_iff (div_nonneg (Matrix.spectralNorm_nonneg _) hηpos.le)]
  intro y
  set x := Rhat⁻¹.toEuclideanLin y
  have hRx : Rhat.toEuclideanLin x = y := by
    change Rhat.toEuclideanLin (Rhat⁻¹.toEuclideanLin y) = y
    rw [← toEuclideanLin_mul_apply', hRmul]
    ext i
    change ((1 : Matrix n n ℝ) *ᵥ y.ofLp) i = y i
    simp
  have hAEx_norm : ‖(A + E).toEuclideanLin x‖ = ‖y‖ := by
    rw [hAE, toEuclideanLin_mul_apply', hQ.norm_toEuclideanLin, hRx]
  have hx_eq : x = A.pinv.toEuclideanLin ((A + E).toEuclideanLin x - E.toEuclideanLin x) := by
    have hsub : (A + E).toEuclideanLin x - E.toEuclideanLin x = A.toEuclideanLin x := by
      rw [toEuclideanLin_add_apply, add_sub_cancel_right]
    rw [hsub, ← toEuclideanLin_mul_apply', hApinvA]
    ext i
    change x i = ((1 : Matrix n n ℝ) *ᵥ x.ofLp) i
    simp
  have hnorm : ‖x‖ ≤ Matrix.spectralNorm A.pinv * ‖y‖ +
      Matrix.spectralNorm A.pinv * Matrix.spectralNorm E * ‖x‖ := by
    calc
      ‖x‖ = ‖A.pinv.toEuclideanLin ((A + E).toEuclideanLin x - E.toEuclideanLin x)‖ := by
            rw [← hx_eq]
      _ = ‖A.pinv.toEuclideanLin ((A + E).toEuclideanLin x) -
            A.pinv.toEuclideanLin (E.toEuclideanLin x)‖ := by rw [map_sub]
      _ ≤ ‖A.pinv.toEuclideanLin ((A + E).toEuclideanLin x)‖ +
            ‖A.pinv.toEuclideanLin (E.toEuclideanLin x)‖ := norm_sub_le _ _
      _ ≤ Matrix.spectralNorm A.pinv * ‖(A + E).toEuclideanLin x‖ +
            Matrix.spectralNorm A.pinv * ‖E.toEuclideanLin x‖ :=
        add_le_add (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
          (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
      _ ≤ Matrix.spectralNorm A.pinv * ‖y‖ +
            Matrix.spectralNorm A.pinv * (Matrix.spectralNorm E * ‖x‖) := by
        rw [hAEx_norm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Matrix.norm_toEuclideanLin_le_spectralNorm _ _) (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm A.pinv * ‖y‖ +
            Matrix.spectralNorm A.pinv * Matrix.spectralNorm E * ‖x‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hηpos]
  nlinarith

/-- Perturbation bound on `‖M_l⁻¹ Ẽ‖_∞` for the choice `|α| = ‖A†‖₂⁻¹`, retaining the exact
second-order perturbation factor `(1 - ‖A†‖₂ ‖E‖₂)⁻²`. -/
theorem linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_of_pinv_alpha
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec) (hAE : A + E = Q * Rhat)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹) :
    Matrix.linftyOpNorm (leftQRPrecondInv α D Q Rhat * errorBlockMatrix E) ≤
      ((Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
        Matrix.spectralNorm A.pinv * frobeniusNorm E) /
        (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 := by
  have hApinvA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hApinv_pos : 0 < Matrix.spectralNorm A.pinv := by
    refine lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) ?_
    intro h0
    have hA0 : A.pinv = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp h0.symm
    rw [hA0, Matrix.zero_mul] at hApinvA
    exact zero_ne_one hApinvA
  set η := 1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E
  have hηpos : 0 < η := sub_pos.mpr hpert
  have hηle1 : η ≤ 1 := by
    dsimp [η]
    nlinarith [Matrix.spectralNorm_nonneg A.pinv, Matrix.spectralNorm_nonneg E]
  have hηsq_pos : 0 < η ^ 2 := sq_pos_of_pos hηpos
  have hηsq_le : η ^ 2 ≤ η := by nlinarith
  have hηsq_le1 : η ^ 2 ≤ 1 := by nlinarith
  have hRbound : Matrix.spectralNorm Rhat⁻¹ ≤ Matrix.spectralNorm A.pinv / η :=
    spectralNorm_rhat_inv_le_of_qr_perturbation hAE hQ hA hpert
  set ρ := Matrix.spectralNorm (weightedPinv D Q)
  set θ := weightScaleBound D
  set C := ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2
  have hρ : 0 ≤ ρ := Matrix.spectralNorm_nonneg _
  have hE : 0 ≤ frobeniusNorm E := frobeniusNorm_nonneg _
  have h1θ : 1 ≤ θ := one_le_weightScaleBound D
  have hdiv_le : Matrix.spectralNorm A.pinv / η ≤ Matrix.spectralNorm A.pinv / η ^ 2 :=
    div_le_div_of_nonneg_left hApinv_pos.le hηsq_pos hηsq_le
  have h11 : frobeniusNorm (-(D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤ C := by
    refine le_trans (frobeniusNorm_block11_le hD hQ) ?_
    calc
      ρ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E
          ≤ ρ * (Matrix.spectralNorm A.pinv / η) * frobeniusNorm E := by gcongr
      _ ≤ ρ * (Matrix.spectralNorm A.pinv / η ^ 2) * frobeniusNorm E := by gcongr
      _ = ρ * 1 * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by ring
      _ ≤ ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by gcongr
  have h22 : frobeniusNorm (-(Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D * E)) ≤ C := by
    refine le_trans (frobeniusNorm_block22_le D Q E Rhat) ?_
    calc
      ρ * Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E
          ≤ ρ * (Matrix.spectralNorm A.pinv / η) * frobeniusNorm E := by gcongr
      _ ≤ ρ * (Matrix.spectralNorm A.pinv / η ^ 2) * frobeniusNorm E := by gcongr
      _ = ρ * 1 * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by ring
      _ ≤ ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by gcongr
  have h12 : frobeniusNorm (-(α⁻¹ • ((D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D) * E))) ≤ C := by
    refine le_trans (frobeniusNorm_block12_le hD hQ) ?_
    rw [hα, inv_inv]
    have hDθ : Matrix.spectralNorm D ≤ θ := spectralNorm_le_weightScaleBound D
    have hle1 : Matrix.spectralNorm A.pinv ≤ Matrix.spectralNorm A.pinv / η ^ 2 := by
      rw [le_div_iff₀ hηsq_pos]
      nlinarith
    calc
      Matrix.spectralNorm A.pinv * ρ * Matrix.spectralNorm D * frobeniusNorm E
          = ρ * Matrix.spectralNorm D * Matrix.spectralNorm A.pinv * frobeniusNorm E := by ring
      _ ≤ ρ * θ * (Matrix.spectralNorm A.pinv / η ^ 2) * frobeniusNorm E := by gcongr
      _ = ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by ring
  have h21 : frobeniusNorm (α • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹ * Eᵀ)) ≤ C := by
    refine le_trans (frobeniusNorm_block21_le hD hQ) ?_
    rw [hα]
    have hDinvθ : Matrix.spectralNorm D⁻¹ ≤ θ := spectralNorm_inv_le_weightScaleBound D
    have hDinv_nn : 0 ≤ Matrix.spectralNorm D⁻¹ := Matrix.spectralNorm_nonneg _
    have hRsq : Matrix.spectralNorm Rhat⁻¹ ^ 2 ≤ (Matrix.spectralNorm A.pinv / η) ^ 2 :=
      pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hRbound 2
    calc
      (Matrix.spectralNorm A.pinv)⁻¹ * ρ * Matrix.spectralNorm D⁻¹ *
          Matrix.spectralNorm Rhat⁻¹ ^ 2 * frobeniusNorm E
          ≤ (Matrix.spectralNorm A.pinv)⁻¹ * ρ * Matrix.spectralNorm D⁻¹ *
              (Matrix.spectralNorm A.pinv / η) ^ 2 * frobeniusNorm E := by gcongr
      _ = ρ * Matrix.spectralNorm D⁻¹ * Matrix.spectralNorm A.pinv *
            frobeniusNorm E / η ^ 2 := by
        field_simp [hApinv_pos.ne', hηpos.ne']
      _ ≤ ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E / η ^ 2 := by gcongr
  rw [leftQRPrecondInv_mul_errorBlockMatrix]
  calc
    Matrix.linftyOpNorm _
        ≤ Real.sqrt (Fintype.card m : ℝ) * max _ _ +
          Real.sqrt (Fintype.card n : ℝ) * max _ _ :=
      linftyOpNorm_fromBlocks_le _ _ _ _
    _ ≤ Real.sqrt (Fintype.card m : ℝ) * C + Real.sqrt (Fintype.card n : ℝ) * C := by
      gcongr
      · exact max_le h11 h21
      · exact max_le h12 h22
    _ = ((Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
          ρ * θ * Matrix.spectralNorm A.pinv * frobeniusNorm E) / η ^ 2 := by
      dsimp only [C]
      ring

/-- Norm-conversion inequality converting `(√m + √n) ‖A†‖₂ ‖E‖_F` into `2 m √n γ κ_∞(A)` under
`n ≤ m` and `‖E‖_F ≤ γ ‖A‖_F`. -/
theorem sqrt_add_mul_pinv_mul_frobenius_le_condInfty
    [Fintype m] [Fintype n] [DecidableEq m]
    {A E : Matrix m n ℝ} {γ : ℝ}
    (hmn : Fintype.card n ≤ Fintype.card m) (hγ : 0 ≤ γ)
    (hE : frobeniusNorm E ≤ γ * frobeniusNorm A) :
    (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm A.pinv * frobeniusNorm E ≤
      2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A := by
  have hsqrt_le : Real.sqrt (Fintype.card n : ℝ) ≤ Real.sqrt (Fintype.card m : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
  have h1 : Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ) ≤
      2 * Real.sqrt (Fintype.card m : ℝ) := by linarith
  have h2 : Matrix.spectralNorm A.pinv ≤
      Real.sqrt (Fintype.card n : ℝ) * Matrix.linftyOpNorm A.pinv :=
    spectralNorm_le_sqrt_mul_linftyOpNorm A.pinv
  have h3 : frobeniusNorm E ≤ γ * (Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A) :=
    le_trans hE (mul_le_mul_of_nonneg_left (frobeniusNorm_le_sqrt_mul_linftyOpNorm A) hγ)
  have hsq : Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card m : ℝ) =
      (Fintype.card m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hApinv_nn : 0 ≤ Matrix.spectralNorm A.pinv := Matrix.spectralNorm_nonneg _
  have hE_nn : 0 ≤ frobeniusNorm E := frobeniusNorm_nonneg _
  have hApinv_inf_nn : 0 ≤ Matrix.linftyOpNorm A.pinv := Matrix.linftyOpNorm_nonneg _
  calc
    (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm A.pinv * frobeniusNorm E
        ≤ (2 * Real.sqrt (Fintype.card m : ℝ)) *
            (Real.sqrt (Fintype.card n : ℝ) * Matrix.linftyOpNorm A.pinv) *
            (γ * (Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A)) := by
          gcongr
    _ = 2 * (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card m : ℝ)) *
          Real.sqrt (Fintype.card n : ℝ) * γ *
          (Matrix.linftyOpNorm A * Matrix.linftyOpNorm A.pinv) := by ring
    _ = 2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A := by
      rw [hsq, condInfty_def]

/-- Neumann-series condition number bound for the left-preconditioned augmented matrix:
if `‖M_l⁻¹ Ẽ‖_∞ ≤ β < 1`, then `M_l⁻¹ Ã` is invertible and `κ_∞(M_l⁻¹ Ã) ≤ (1 + β) / (1 - β)`. -/
theorem condInfty_leftQRPrecondInv_mul_augmentedMatrix_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α β : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hα : α ≠ 0) (hD : IsUnit D) (hR : IsUnit Rhat) (hQDQ : IsUnit (Qᵀ * D * Q))
    (hAE : A + E = Q * Rhat)
    (hβ : Matrix.linftyOpNorm (leftQRPrecondInv α D Q Rhat * errorBlockMatrix E) ≤ β)
    (hβ1 : β < 1) :
    IsUnit (leftQRPrecondInv α D Q Rhat * augmentedMatrix α D A) ∧
      condInfty (leftQRPrecondInv α D Q Rhat * augmentedMatrix α D A) ≤
        (1 + β) / (1 - β) := by
  set X := leftQRPrecondInv α D Q Rhat * errorBlockMatrix E
  have hXlt : Matrix.linftyOpNorm X < 1 := lt_of_le_of_lt hβ hβ1
  have hmul : leftQRPrecondInv α D Q Rhat * augmentedMatrix α D A = 1 + X :=
    leftQRPrecondInv_mul_augmentedMatrix hα hD hR hQDQ hAE
  have hunit : IsUnit (1 + X) := isUnit_one_add_of_linftyOpNorm_lt_one hXlt
  refine ⟨hmul ▸ hunit, ?_⟩
  rw [hmul, condInfty_of_isUnit hunit]
  have hnorm_add : Matrix.linftyOpNorm (1 + X) ≤ 1 + β := by
    calc
      Matrix.linftyOpNorm (1 + X) ≤ Matrix.linftyOpNorm (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) +
          Matrix.linftyOpNorm X := linftyOpNorm_add_le _ _
      _ = 1 + Matrix.linftyOpNorm X := by rw [linftyOpNorm_one]
      _ ≤ 1 + β := by linarith
  have h1βpos : 0 < 1 - β := sub_pos.mpr hβ1
  have hnorm_inv : Matrix.linftyOpNorm (1 + X)⁻¹ ≤ (1 - β)⁻¹ := by
    refine le_trans (linftyOpNorm_inv_one_add_le hXlt) ?_
    exact inv_anti₀ h1βpos (by linarith)
  have hβ_nn : 0 ≤ β := le_trans (Matrix.linftyOpNorm_nonneg X) hβ
  calc
    Matrix.linftyOpNorm (1 + X) * Matrix.linftyOpNorm (1 + X)⁻¹
        ≤ (1 + β) * (1 - β)⁻¹ :=
      mul_le_mul hnorm_add hnorm_inv (Matrix.linftyOpNorm_nonneg _) (by linarith)
    _ = (1 + β) / (1 - β) := by rw [div_eq_mul_inv]

/-- Specialization of the `∞`-norm perturbation bound at `D = I` (`ρ = 1, θ = 1`), recovering
the GMRES-LSIR perturbation bound. -/
theorem linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_one_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α : ℝ} {Q E : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hQ : Q.IsOrthonormalCols) (hR : IsUnit Rhat)
    (hα : |α| = (Matrix.spectralNorm Rhat⁻¹)⁻¹) :
    Matrix.linftyOpNorm (leftQRPrecondInv α (1 : Matrix m m ℝ) Q Rhat * errorBlockMatrix E) ≤
      (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E := by
  have h := linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_exact
    (D := (1 : Matrix m m ℝ)) (E := E) Matrix.PosDef.one hQ hR hα
  rw [spectralNorm_weightedPinv_one hQ, weightScaleBound_one, mul_one, mul_one] at h
  exact h

private theorem card_le_of_mulVec_injective [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    Fintype.card n ≤ Fintype.card m := by
  have hle := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) hA
  simpa [Module.finrank_pi] using hle

private theorem alpha_ne_zero_of_abs_eq_inv_spectralNorm_pinv
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty n]
    {α : ℝ} {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹) : α ≠ 0 := by
  classical
  have hApinvA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hpos : 0 < Matrix.spectralNorm A.pinv := by
    refine lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) ?_
    intro h0
    have hA0 : A.pinv = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp h0.symm
    rw [hA0, Matrix.zero_mul] at hApinvA
    exact zero_ne_one hApinvA
  intro h0
  rw [h0, abs_zero] at hα
  exact (inv_pos.mpr hpos).ne' hα.symm

/-- End-to-end Section 3 eq. (12) (`eq:err_wlsir_qr`) perturbation bound directly on
`(leftQRPrecond α D Q Rhat)⁻¹`, combining `linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le`
with `sqrt_add_mul_pinv_mul_frobenius_le_condInfty`. -/
theorem linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α γ : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec) (hAE : A + E = Q * Rhat)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹)
    (hγ : 0 ≤ γ) (hE : frobeniusNorm E ≤ γ * frobeniusNorm A) :
    Matrix.linftyOpNorm ((leftQRPrecond α D Q Rhat)⁻¹ * errorBlockMatrix E) ≤
      (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A) /
        (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 := by
  have hα0 : α ≠ 0 := alpha_ne_zero_of_abs_eq_inv_spectralNorm_pinv hA hα
  have hR : IsUnit Rhat := isUnit_rhat_of_qr_perturbation hAE hA hpert
  have hQDQ : IsUnit (Qᵀ * D * Q) :=
    (posDef_transpose_mul_posDef_mul_of_orthonormalCols hD hQ).isUnit
  rw [leftQRPrecond_inv_eq hα0 hD.isUnit hR hQDQ]
  refine le_trans
    (linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_of_pinv_alpha
      hD hQ hA hAE hpert hα) ?_
  have hconv := sqrt_add_mul_pinv_mul_frobenius_le_condInfty
    (card_le_of_mulVec_injective hA) hγ hE
  have hηsq : 0 < (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hpert)
  have hρ : 0 ≤ Matrix.spectralNorm (weightedPinv D Q) := Matrix.spectralNorm_nonneg _
  have hθ : 0 ≤ weightScaleBound D := le_trans zero_le_one (one_le_weightScaleBound D)
  refine div_le_div_of_nonneg_right ?_ hηsq.le
  calc
    (Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
        Matrix.spectralNorm A.pinv * frobeniusNorm E
        = Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
          ((Real.sqrt (Fintype.card m : ℝ) + Real.sqrt (Fintype.card n : ℝ)) *
            Matrix.spectralNorm A.pinv * frobeniusNorm E) := by ring
    _ ≤ Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
          (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A) :=
        mul_le_mul_of_nonneg_left hconv (mul_nonneg hρ hθ)
    _ = 2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
          Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A := by ring

/-- End-to-end Section 3 eq. (13) (`eq:kinfbound`) condition-number bound directly on
`(leftQRPrecond α D Q Rhat)⁻¹ * augmentedMatrix α D A`. -/
theorem condInfty_leftQRPrecond_inv_mul_augmentedMatrix_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α γ : ℝ} {D : Matrix m m ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hD : D.PosDef) (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec) (hAE : A + E = Q * Rhat)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹)
    (hγ : 0 ≤ γ) (hE : frobeniusNorm E ≤ γ * frobeniusNorm A)
    (hβ1 : (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
      Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 < 1) :
    let β := (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
      Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2
    IsUnit ((leftQRPrecond α D Q Rhat)⁻¹ * augmentedMatrix α D A) ∧
      condInfty ((leftQRPrecond α D Q Rhat)⁻¹ * augmentedMatrix α D A) ≤
        (1 + β) / (1 - β) := by
  have hα0 : α ≠ 0 := alpha_ne_zero_of_abs_eq_inv_spectralNorm_pinv hA hα
  have hR : IsUnit Rhat := isUnit_rhat_of_qr_perturbation hAE hA hpert
  have hQDQ : IsUnit (Qᵀ * D * Q) :=
    (posDef_transpose_mul_posDef_mul_of_orthonormalCols hD hQ).isUnit
  have hbound := linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_le
    hD hQ hA hAE hpert hα hγ hE
  rw [leftQRPrecond_inv_eq hα0 hD.isUnit hR hQDQ] at hbound ⊢
  exact condInfty_leftQRPrecondInv_mul_augmentedMatrix_le hα0 hD.isUnit hR hQDQ hAE hbound hβ1

/-- Unweighted (`D = I`) specialization of eq. (12) (`ρ = 1, θ = 1`), recovering the GMRES-LSIR
perturbation bound of Section 3 (line 279). -/
theorem linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_one_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α γ : ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec) (hAE : A + E = Q * Rhat)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹)
    (hγ : 0 ≤ γ) (hE : frobeniusNorm E ≤ γ * frobeniusNorm A) :
    Matrix.linftyOpNorm ((leftQRPrecond α (1 : Matrix m m ℝ) Q Rhat)⁻¹ * errorBlockMatrix E) ≤
      (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A) /
        (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 := by
  have h := linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_le
    (D := (1 : Matrix m m ℝ)) Matrix.PosDef.one hQ hA hAE hpert hα hγ hE
  rw [spectralNorm_weightedPinv_one hQ, weightScaleBound_one, mul_one, mul_one] at h
  exact h

/-- Unweighted (`D = I`) specialization of eq. (13), recovering the GMRES-LSIR condition-number
bound of Section 2 (eq. (5)) and Section 3 (line 279). -/
theorem condInfty_leftQRPrecond_inv_mul_augmentedMatrix_one_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    {α γ : ℝ} {A E Q : Matrix m n ℝ} {Rhat : Matrix n n ℝ}
    (hQ : Q.IsOrthonormalCols)
    (hA : Function.Injective A.mulVec) (hAE : A + E = Q * Rhat)
    (hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1)
    (hα : |α| = (Matrix.spectralNorm A.pinv)⁻¹)
    (hγ : 0 ≤ γ) (hE : frobeniusNorm E ≤ γ * frobeniusNorm A)
    (hβ1 : (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 < 1) :
    let β := (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2
    IsUnit ((leftQRPrecond α (1 : Matrix m m ℝ) Q Rhat)⁻¹ *
        augmentedMatrix α (1 : Matrix m m ℝ) A) ∧
      condInfty ((leftQRPrecond α (1 : Matrix m m ℝ) Q Rhat)⁻¹ *
        augmentedMatrix α (1 : Matrix m m ℝ) A) ≤ (1 + β) / (1 - β) := by
  have hβ1' : (2 * (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
      Matrix.spectralNorm (weightedPinv (1 : Matrix m m ℝ) Q) *
      weightScaleBound (1 : Matrix m m ℝ) * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 < 1 := by
    rw [spectralNorm_weightedPinv_one hQ, weightScaleBound_one, mul_one, mul_one]
    exact hβ1
  have h := condInfty_leftQRPrecond_inv_mul_augmentedMatrix_le
    (D := (1 : Matrix m m ℝ)) Matrix.PosDef.one hQ hA hAE hpert hα hγ hE hβ1'
  simpa only [spectralNorm_weightedPinv_one hQ, weightScaleBound_one, mul_one] using h

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Concrete `3 × 2` witness with diagonal `D = diag(1, 4, 9)`, non-aligned column-orthonormal `Q`,
invertible `R̂`, nonzero perturbation `E`, and `‖E‖_F ≤ γ ‖A‖_F`, jointly inhabiting all
hypotheses of both the exact-`α` perturbation bound and the end-to-end Section 3 eq. (13)
(`condInfty_leftQRPrecond_inv_mul_augmentedMatrix_le`) condition-number bound (`β < 1`). -/
theorem exists_leftQRPrecond_witness :
    ∃ (α₁ α₂ γ : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (A E Q : Matrix (Fin 3) (Fin 2) ℝ)
      (Rhat : Matrix (Fin 2) (Fin 2) ℝ),
      D = Matrix.diagonal ![1, 4, 9] ∧
      D.PosDef ∧
      Q.IsOrthonormalCols ∧
      IsUnit Rhat ∧
      α₁ ≠ 0 ∧
      |α₁| = (Matrix.spectralNorm Rhat⁻¹)⁻¹ ∧
      |α₂| = (Matrix.spectralNorm A.pinv)⁻¹ ∧
      E ≠ 0 ∧
      A + E = Q * Rhat ∧
      Function.Injective A.mulVec ∧
      Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1 ∧
      0 ≤ γ ∧
      frobeniusNorm E ≤ γ * frobeniusNorm A ∧
      Matrix.linftyOpNorm (leftQRPrecondInv α₁ D Q Rhat * errorBlockMatrix E) < 1 ∧
      (2 * (Fintype.card (Fin 3) : ℝ) * Real.sqrt (Fintype.card (Fin 2) : ℝ) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A) /
        (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 < 1 := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let Rhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 100000, 0], ![0, 0], ![0, 0]]
  let A : Matrix (Fin 3) (Fin 2) ℝ := Q * Rhat - E
  let γ : ℝ := (1 : ℝ) / 100000
  let α₂ : ℝ := (Matrix.spectralNorm A.pinv)⁻¹
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hR_pd : Rhat.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hR : IsUnit Rhat := hR_pd.isUnit
  have hRinv : Rhat⁻¹ = Matrix.diagonal ![(1 : ℝ) / 2, 1] := by
    apply Matrix.inv_eq_right_inv; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Rhat, Matrix.mul_apply, Fin.sum_univ_two]
  have hRinv_norm : Matrix.spectralNorm Rhat⁻¹ = 1 := by
    apply le_antisymm
    · rw [hRinv]; refine spectralNorm_diagonal_le zero_le_one fun i => ?_; fin_cases i <;> norm_num
    · let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      have he1 : ‖e1‖ = 1 := by simp [e1]
      have hmap : Rhat⁻¹.toEuclideanLin e1 = e1 := by
        ext i; change (Rhat⁻¹ *ᵥ e1.ofLp) i = e1 i
        fin_cases i <;> simp [hRinv, e1, Matrix.mulVec, dotProduct]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Rhat⁻¹ e1
      rwa [hmap, he1, mul_one] at hle
  have hEne : E ≠ 0 := fun h0 => by
    have h00 := congrFun (congrFun h0 0) 0; norm_num [E] at h00
  have hEfrob : frobeniusNorm E = (1 : ℝ) / 100000 := by
    rw [frobeniusNorm_eq_sqrt_sum_sq]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 2, (E i j) ^ 2 = ((1 : ℝ) / 100000) ^ 2 := by
      simp [E, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hEspec : Matrix.spectralNorm E ≤ (1 : ℝ) / 100000 :=
    le_trans (spectralNorm_le_frobeniusNorm E) hEfrob.le
  have hAE : A + E = Q * Rhat := sub_add_cancel _ _
  have hAx_lb : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((99999 : ℝ) / 100000) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
    intro x
    have hRlb : ‖x‖ ≤ ‖Rhat.toEuclideanLin x‖ := by
      have h1 : x = Rhat⁻¹.toEuclideanLin (Rhat.toEuclideanLin x) := by
        rw [← toEuclideanLin_mul_apply',
          Matrix.nonsing_inv_mul Rhat ((Matrix.isUnit_iff_isUnit_det _).mp hR)]
        ext i; change x i = ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) i; simp
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Rhat⁻¹ (Rhat.toEuclideanLin x)
      rwa [← h1, hRinv_norm, one_mul] at hle
    have hQRx : ‖(Q * Rhat).toEuclideanLin x‖ = ‖Rhat.toEuclideanLin x‖ := by
      rw [toEuclideanLin_mul_apply', hQ.norm_toEuclideanLin]
    have htri : ‖(Q * Rhat).toEuclideanLin x‖ ≤ ‖A.toEuclideanLin x‖ + ‖E.toEuclideanLin x‖ := by
      rw [← hAE, toEuclideanLin_add_apply]; exact norm_add_le _ _
    have hEx : ‖E.toEuclideanLin x‖ ≤ ((1 : ℝ) / 100000) * ‖x‖ :=
      le_trans (Matrix.norm_toEuclideanLin_le_spectralNorm E x)
        (mul_le_mul_of_nonneg_right hEspec (norm_nonneg x))
    linarith
  have hAinj : Function.Injective A.mulVec := by
    intro u v huv
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (u - v)
    have hAx0 : A.toEuclideanLin x = 0 := by
      ext i; change (A *ᵥ (u - v)) i = 0; rw [Matrix.mulVec_sub, huv, sub_self]; rfl
    have hlb := hAx_lb x; rw [hAx0, norm_zero] at hlb
    have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg x))
    exact sub_eq_zero.mp (by ext i; exact congrFun (congrArg WithLp.ofLp hx0) i)
  have hApinv_le : Matrix.spectralNorm A.pinv ≤ 2 := by
    rw [Matrix.spectralNorm_le_iff (by norm_num)]
    intro y; set x := A.pinv.toEuclideanLin y
    have hlb := hAx_lb x
    have hAx_le : ‖A.toEuclideanLin x‖ ≤ ‖y‖ := by
      change ‖A.toEuclideanLin (A.pinv.toEuclideanLin y)‖ ≤ ‖y‖
      rw [← toEuclideanLin_mul_apply']
      exact le_trans (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
        (by nlinarith [spectralNorm_mul_pinv_le_one A, norm_nonneg y])
    linarith [norm_nonneg x]
  have hpert_half : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E ≤ 1 / 2 :=
    le_trans (mul_le_mul hApinv_le hEspec (Matrix.spectralNorm_nonneg _) (by norm_num))
      (by norm_num)
  have hpert : Matrix.spectralNorm A.pinv * Matrix.spectralNorm E < 1 := by linarith
  have hA_entries : A = Matrix.of ![![(6 : ℝ) / 5 - 1 / 100000, 0], ![8 / 5, 0], ![0, 1]] := by
    ext i j
    dsimp only [A, Rhat]
    rw [Matrix.sub_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [Q, E] <;> norm_num
  have hAfrob_ge : 1 ≤ frobeniusNorm A := by
    rw [frobeniusNorm_eq_sqrt_sum_sq]
    apply Real.le_sqrt_of_sq_le
    have hterm : (A 2 1) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 2, (A i j) ^ 2 := by
      refine le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (A 2 j)) (Finset.mem_univ 1))
        (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)) (Finset.mem_univ 2))
    have hA21 : A 2 1 = 1 := by rw [hA_entries]; simp
    rw [hA21] at hterm; linarith
  have hEγ : frobeniusNorm E ≤ γ * frobeniusNorm A := by
    rw [hEfrob]; dsimp [γ]; nlinarith
  have hAnorm_inf : Matrix.linftyOpNorm A ≤ 2 := by
    rw [linftyOpNorm_le_iff (by norm_num), hA_entries]; intro i
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hsqrt3 : Real.sqrt (3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hApinv_inf : Matrix.linftyOpNorm A.pinv ≤ 4 := by
    have h1 := linftyOpNorm_le_sqrt_mul_spectralNorm A.pinv
    rw [Fintype.card_fin] at h1; simp only [Nat.cast_ofNat] at h1
    nlinarith [Matrix.spectralNorm_nonneg A.pinv, Real.sqrt_nonneg (3 : ℝ)]
  have hcondA : condInfty A ≤ 8 := by
    rw [condInfty_def]
    exact le_trans (mul_le_mul hAnorm_inf hApinv_inf (Matrix.linftyOpNorm_nonneg _) (by norm_num))
      (by norm_num)
  have hDinv : D⁻¹ = Matrix.diagonal ![1, (1 : ℝ) / 4, (1 : ℝ) / 9] := by
    apply Matrix.inv_eq_right_inv; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hθ_le : weightScaleBound D ≤ 9 := by
    rw [weightScaleBound_def]
    refine max_le (by norm_num) (max_le
      (spectralNorm_diagonal_le (by norm_num) fun i => by fin_cases i <;> norm_num) ?_)
    rw [hDinv]
    exact le_trans (spectralNorm_diagonal_le zero_le_one fun i => by fin_cases i <;> norm_num)
      (by norm_num)
  have hρ_le : Matrix.spectralNorm (weightedPinv D Q) ≤ 3 := by
    refine le_trans (spectralNorm_weightedPinv_le_sqrt_condTwo hD hQ) ?_
    rw [condTwo_of_isUnit hD.isUnit]
    have hDn : Matrix.spectralNorm D ≤ 9 :=
      spectralNorm_diagonal_le (by norm_num) fun i => by fin_cases i <;> norm_num
    have hDinvn : Matrix.spectralNorm D⁻¹ ≤ 1 := by
      rw [hDinv]; exact spectralNorm_diagonal_le zero_le_one fun i => by fin_cases i <;> norm_num
    have h9 : Matrix.spectralNorm D * Matrix.spectralNorm D⁻¹ ≤ 9 := by
      nlinarith [Matrix.spectralNorm_nonneg D, Matrix.spectralNorm_nonneg D⁻¹]
    exact le_trans (Real.sqrt_le_sqrt h9) (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])
  have hα₁_abs : |(1 : ℝ)| = (Matrix.spectralNorm Rhat⁻¹)⁻¹ := by rw [hRinv_norm]; norm_num
  have hα₂_abs : |α₂| = (Matrix.spectralNorm A.pinv)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (Matrix.spectralNorm_nonneg _))
  have hlinfty_lt : Matrix.linftyOpNorm (leftQRPrecondInv 1 D Q Rhat * errorBlockMatrix E) < 1 := by
    have hbound := linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_exact
      (E := E) hD hQ hR hα₁_abs
    have hstep : (Real.sqrt (Fintype.card (Fin 3) : ℝ) + Real.sqrt (Fintype.card (Fin 2) : ℝ)) *
        Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D *
        Matrix.spectralNorm Rhat⁻¹ * frobeniusNorm E ≤
          (2 + 2) * 3 * 9 * 1 * ((1 : ℝ) / 100000) := by
      rw [Fintype.card_fin, Fintype.card_fin, hRinv_norm, hEfrob]; simp only [Nat.cast_ofNat]
      have hsum_le : Real.sqrt 3 + Real.sqrt 2 ≤ 2 + 2 := add_le_add hsqrt3 hsqrt2
      have hθ0 : 0 ≤ weightScaleBound D := le_trans zero_le_one (one_le_weightScaleBound D)
      have hρ0 : 0 ≤ Matrix.spectralNorm (weightedPinv D Q) := Matrix.spectralNorm_nonneg _
      have hsr0 : 0 ≤ Real.sqrt 3 + Real.sqrt 2 :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      gcongr
    linarith
  have hβ1 : (2 * (Fintype.card (Fin 3) : ℝ) * Real.sqrt (Fintype.card (Fin 2) : ℝ) *
      Matrix.spectralNorm (weightedPinv D Q) * weightScaleBound D * γ * condInfty A) /
      (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 < 1 := by
    rw [Fintype.card_fin, Fintype.card_fin]; simp only [Nat.cast_ofNat]
    have hden_ge : (1 / 4 : ℝ) ≤ (1 - Matrix.spectralNorm A.pinv * Matrix.spectralNorm E) ^ 2 := by
      nlinarith
    have hnum_le : 2 * (3 : ℝ) * Real.sqrt 2 * Matrix.spectralNorm (weightedPinv D Q) *
        weightScaleBound D * ((1 : ℝ) / 100000) * condInfty A ≤
        2 * 3 * 2 * 3 * 9 * ((1 : ℝ) / 100000) * 8 := by
      have hρ0 : 0 ≤ Matrix.spectralNorm (weightedPinv D Q) := Matrix.spectralNorm_nonneg _
      have hθ0 : 0 ≤ weightScaleBound D := le_trans zero_le_one (one_le_weightScaleBound D)
      have hc0 : 0 ≤ condInfty A := condInfty_nonneg A
      have hsr0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
      gcongr
    dsimp only [γ]
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨1, α₂, γ, D, A, E, Q, Rhat, rfl, hD, hQ, hR, one_ne_zero, hα₁_abs, hα₂_abs,
    hEne, hAE, hAinj, hpert, by dsimp [γ]; norm_num, hEγ, hlinfty_lt, hβ1⟩

end

end Papers.arxiv_2401_03755
