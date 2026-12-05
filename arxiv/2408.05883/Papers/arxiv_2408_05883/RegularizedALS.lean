module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "Low-Rank Approximation,
   Adaptation, and Other Tales", arXiv:2408.05883 (v1), https://arxiv.org/abs/2408.05883.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2408_05883.AlternatingLeastSquares

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Regularized and Masked Alternating Least Squares

This module formalizes Sections 2.1 and 2.2 of Jun Lu, *Low-Rank Approximation, Adaptation,
and Other Tales* (`arXiv:2408.05883v1`), under standard Lean axioms. Given
$A \in \mathbb{R}^{m \times n}$ and inner dimension $k$, Section 2.1 adds Frobenius regularization
$\lambda_w \|W\|_F^2 + \lambda_z \|Z\|_F^2$ ($\lambda_w, \lambda_z > 0$) to guarantee positive
definite Hessians for arbitrary rectangular shapes and rank-deficient iterates, while Section 2.2
extends this to Hadamard-masked matrix completion via observed-entry ridge updates.

## Main declarations

* `Papers.arxiv_2408_05883.alsRegLoss`, `Papers.arxiv_2408_05883.alsRegGradZ`,
  `Papers.arxiv_2408_05883.alsRegGradW`, `Papers.arxiv_2408_05883.alsRegHessianZ`,
  `Papers.arxiv_2408_05883.alsRegHessianW`, `Papers.arxiv_2408_05883.alsRegUpdateZ`,
  `Papers.arxiv_2408_05883.alsRegUpdateW`, `Papers.arxiv_2408_05883.alsRegStep`,
  `Papers.arxiv_2408_05883.tendsto_alsRegLoss_iterate_alsRegStep`: $\ell_2$-regularized ALS
  objective, gradients, Kronecker-factored positive-definite Hessians, unique block minimizers,
  monotone descent, and objective convergence along iterations without rank hypotheses.
* `Papers.arxiv_2408_05883.alsMaskedLoss`, `Papers.arxiv_2408_05883.alsMaskedColLoss`,
  `Papers.arxiv_2408_05883.alsMaskedColUpdateZ`, `Papers.arxiv_2408_05883.alsMaskedRowLoss`,
  `Papers.arxiv_2408_05883.alsMaskedRowUpdateW`, `Papers.arxiv_2408_05883.alsDualObs`,
  `Papers.arxiv_2408_05883.alsMaskedRegLoss`, `Papers.arxiv_2408_05883.alsMaskedRegStep`,
  `Papers.arxiv_2408_05883.tendsto_alsMaskedRegLoss_iterate_alsMaskedRegStep`: Hadamard-masked
  matrix completion objective, column-by-column and row-by-row observed-entry ridge updates,
  Algorithm 3 monotone descent, objective convergence, and rectangular / partial-mask non-vacuity
  witnesses (`exists_alsReg_rectangular_witness`, `exists_alsMaskedReg_partial_witness`).

## Source correspondence

* Section 2.1 (`\label{section:regularization-extention-general}`, Equations (9)–(11),
  Algorithm 2 `\label{alg:als-regularizer}`, lines 435–520): `alsRegLoss`, `alsRegGradZ`,
  `alsRegGradW`, `posDef_transpose_mul_self_add_smul_one`,
  `posDef_self_mul_transpose_add_smul_one`, `alsRegHessianZ`, `alsRegHessianW`,
  `posDef_alsRegHessianZ`, `posDef_alsRegHessianW`, `alsRegUpdateZ`, `alsRegUpdateW`,
  `alsRegLoss_sub_alsRegUpdateZ`, `alsRegLoss_sub_alsRegUpdateW`, `alsRegStep`,
  `alsRegLoss_alsRegStep_le`, `alsRegGradZ_eq_zero_iff`, `alsRegGradW_eq_zero_iff`,
  `alsRegLoss_iterate_alsRegStep_antitone`, `tendsto_alsRegLoss_iterate_alsRegStep`,
  `exists_alsReg_rectangular_witness`.
* Section 2.2 (`\label{section:alt-columb-by-column}`, Equations (12)–(14), Algorithm 3
  `\label{alg:als-regularizer-missing-entries}`, lines 523–622): `col_alsRegUpdateZ`,
  `col_transpose_alsRegUpdateW`, `alsMaskedLoss`, `alsMaskedColLoss`, `alsObservedRows`,
  `alsMaskedColUpdateZ`, `alsMaskedColLoss_sub_alsMaskedColUpdateZ`, `alsMaskedRowLoss`,
  `alsMaskedRowUpdateW`, `transpose_submatrix_cols`,
  `alsMaskedRowLoss_sub_alsMaskedRowUpdateW`, `alsDualObs`, `alsMaskedRegLoss`,
  `alsMaskedRegLoss_eq_alsMaskedLoss_add`, `alsMaskedRegStep`,
  `alsMaskedRegLoss_alsMaskedRegStep_le`, `alsMaskedRegLoss_iterate_alsMaskedRegStep_antitone`,
  `tendsto_alsMaskedRegLoss_iterate_alsMaskedRegStep`, `exists_alsMaskedReg_partial_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius

variable {m n k : Type*}

private theorem frobenius_norm_sq_eq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

private theorem frobenius_norm_sq_eq_trace_transpose_mul [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq, Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

private theorem frobenius_norm_add_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E + D‖ ^ 2 = ‖E‖ ^ 2 + 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_trace_transpose_mul]
  have htr : (Dᵀ * E).trace = (Eᵀ * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]
  ring

private theorem toLp_norm_sq_eq [Fintype m] (v : m → ℝ) :
    ‖toLp 2 v‖ ^ 2 = ∑ i : m, (v i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (toLp 2 v)

private theorem toLp_norm_sq_eq_dotProduct [Fintype m] (v : m → ℝ) :
    ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [toLp_norm_sq_eq]; simp [dotProduct, sq]

/-! ### Section 2.1: Regularization and Extension to General Matrices -/

/-- Regularized ALS loss $\|W Z - A\|_F^2 + \lambda_w \|W\|_F^2 + \lambda_z \|Z\|_F^2$. -/
noncomputable def alsRegLoss [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : ℝ :=
  ‖W * Z - A‖ ^ 2 + lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2

theorem alsRegLoss_def [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z = ‖W * Z - A‖ ^ 2 + lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2 := by rfl

/-- Decomposition of `alsRegLoss` into `alsLoss` plus the Frobenius regularization penalties. -/
theorem alsRegLoss_eq_alsLoss_add [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z = alsLoss A W Z + lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2 := by
  rw [alsRegLoss_def, alsLoss_eq_frobenius_norm_sq]

/-- Transpose duality for the regularized ALS objective. -/
theorem alsRegLoss_transpose [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss Aᵀ lamZ lamW Zᵀ Wᵀ = alsRegLoss A lamW lamZ W Z := by
  rw [alsRegLoss_eq_alsLoss_add, alsRegLoss_eq_alsLoss_add, alsLoss_transpose,
    frobenius_norm_transpose, frobenius_norm_transpose]
  ring

/-- Regularized $Z$-gradient $\nabla_Z L(Z \mid W) = 2 W^\top (W Z - A) + 2 \lambda_z Z$. -/
def alsRegGradZ [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : Matrix k n ℝ :=
  (2 : ℝ) • (Wᵀ * (W * Z - A)) + (2 * lamZ) • Z

theorem alsRegGradZ_def [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegGradZ A lamZ W Z = (2 : ℝ) • (Wᵀ * (W * Z - A)) + (2 * lamZ) • Z := by rfl

/-- Regularized $W$-gradient $\nabla_W L(W \mid Z) = 2 (W Z - A) Z^\top + 2 \lambda_w W$. -/
def alsRegGradW [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : Matrix m k ℝ :=
  (2 : ℝ) • ((W * Z - A) * Zᵀ) + (2 * lamW) • W

theorem alsRegGradW_def [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegGradW A lamW W Z = (2 : ℝ) • ((W * Z - A) * Zᵀ) + (2 * lamW) • W := by rfl

/-- Transpose duality between `alsRegGradW` and `alsRegGradZ`. -/
theorem transpose_alsRegGradW [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    (alsRegGradW A lamW W Z)ᵀ = alsRegGradZ Aᵀ lamW Zᵀ Wᵀ := by
  rw [alsRegGradW_def, alsRegGradZ_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Exact second-order Taylor expansion of `alsRegLoss` with respect to $Z$. -/
theorem alsRegLoss_add_right [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W : Matrix m k ℝ) (Z H : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W (Z + H) =
      alsRegLoss A lamW lamZ W Z + ((alsRegGradZ A lamZ W Z)ᵀ * H).trace +
        (‖W * H‖ ^ 2 + lamZ * ‖H‖ ^ 2) := by
  rw [alsRegLoss_eq_alsLoss_add, alsRegLoss_eq_alsLoss_add, alsLoss_add_right,
    frobenius_norm_add_sq]
  have htr : ((alsRegGradZ A lamZ W Z)ᵀ * H).trace =
      ((alsGradZ A W Z)ᵀ * H).trace + 2 * lamZ * (Zᵀ * H).trace := by
    rw [alsRegGradZ_def, ← alsGradZ_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  ring

/-- Exact second-order Taylor expansion of `alsRegLoss` with respect to $W$. -/
theorem alsRegLoss_add_left [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (W H : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ (W + H) Z =
      alsRegLoss A lamW lamZ W Z + ((alsRegGradW A lamW W Z)ᵀ * H).trace +
        (‖H * Z‖ ^ 2 + lamW * ‖H‖ ^ 2) := by
  rw [← alsRegLoss_transpose A lamW lamZ (W + H) Z, Matrix.transpose_add]
  have h := alsRegLoss_add_right Aᵀ lamZ lamW Zᵀ Wᵀ Hᵀ
  rw [alsRegLoss_transpose] at h
  have htr : ((alsRegGradZ Aᵀ lamW Zᵀ Wᵀ)ᵀ * Hᵀ).trace = ((alsRegGradW A lamW W Z)ᵀ * H).trace := by
    rw [← transpose_alsRegGradW, ← Matrix.transpose_mul, Matrix.trace_transpose,
      Matrix.trace_mul_comm]
  have hnorm1 : ‖Zᵀ * Hᵀ‖ = ‖H * Z‖ := by rw [← Matrix.transpose_mul, frobenius_norm_transpose]
  have hnorm2 : ‖Hᵀ‖ = ‖H‖ := frobenius_norm_transpose H
  rw [htr, hnorm1, hnorm2] at h
  exact h

/-- Unconditional positive definiteness of $W^\top W + \lambda_z I$ for $\lambda_z > 0$. -/
theorem posDef_transpose_mul_self_add_smul_one [Fintype m] [Finite k] [DecidableEq k]
    (W : Matrix m k ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) :
    (Wᵀ * W + lamZ • (1 : Matrix k k ℝ)).PosDef := by
  have hpsd : (Wᵀ * W).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self W
  have hpd : (lamZ • (1 : Matrix k k ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  exact hpd.posSemidef_add hpsd

/-- Unconditional positive definiteness of $Z Z^\top + \lambda_w I$ for $\lambda_w > 0$. -/
theorem posDef_self_mul_transpose_add_smul_one [Fintype n] [Finite k] [DecidableEq k]
    (Z : Matrix k n ℝ) {lamW : ℝ} (hlam : 0 < lamW) :
    (Z * Zᵀ + lamW • (1 : Matrix k k ℝ)).PosDef := by
  simpa using posDef_transpose_mul_self_add_smul_one Zᵀ hlam

/-- Regularized $Z$-Hessian $2 \widetilde{W}^\top \widetilde{W} + 2 \lambda_z I$. -/
def alsRegHessianZ (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k]
    (lamZ : ℝ) (W : Matrix m k ℝ) : Matrix (n × k) (n × k) ℝ :=
  alsHessianZ n W + (2 * lamZ) • 1

theorem alsRegHessianZ_def (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k]
    (lamZ : ℝ) (W : Matrix m k ℝ) :
    alsRegHessianZ n lamZ W = alsHessianZ n W + (2 * lamZ) • 1 := by rfl

/-- Kronecker factorization $\nabla^2 L(Z \mid W) = I_n \otimes (2 (W^\top W + \lambda_z I))$. -/
theorem alsRegHessianZ_eq (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k]
    (lamZ : ℝ) (W : Matrix m k ℝ) :
    alsRegHessianZ n lamZ W = (1 : Matrix n n ℝ) ⊗ₖ ((2 : ℝ) • (Wᵀ * W + lamZ • 1)) := by
  rw [alsRegHessianZ_def, alsHessianZ_eq]; ext ⟨j₁, l₁⟩ ⟨j₂, l₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  split_ifs <;> simp_all
  ring

/-- Unconditional positive definiteness of `alsRegHessianZ` for $\lambda_z > 0$. -/
theorem posDef_alsRegHessianZ [Fintype m] [Fintype n] [Finite k] [DecidableEq n] [DecidableEq k]
    (W : Matrix m k ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) : (alsRegHessianZ n lamZ W).PosDef := by
  rw [alsRegHessianZ_eq]
  exact ((posDef_transpose_mul_self_add_smul_one W hlam).smul (by norm_num)).one_kronecker

/-- Regularized $W$-Hessian $2 \widetilde{Z} \widetilde{Z}^\top + 2 \lambda_w I$. -/
def alsRegHessianW (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k]
    (lamW : ℝ) (Z : Matrix k n ℝ) : Matrix (m × k) (m × k) ℝ :=
  alsHessianW m Z + (2 * lamW) • 1

theorem alsRegHessianW_def (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k]
    (lamW : ℝ) (Z : Matrix k n ℝ) :
    alsRegHessianW m lamW Z = alsHessianW m Z + (2 * lamW) • 1 := by rfl

/-- Kronecker factorization $\nabla^2 L(W \mid Z) = I_m \otimes (2 (Z Z^\top + \lambda_w I))$. -/
theorem alsRegHessianW_eq (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k]
    (lamW : ℝ) (Z : Matrix k n ℝ) :
    alsRegHessianW m lamW Z = (1 : Matrix m m ℝ) ⊗ₖ ((2 : ℝ) • (Z * Zᵀ + lamW • 1)) := by
  rw [alsRegHessianW_def, alsHessianW_eq]; ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  split_ifs <;> simp_all
  ring

/-- Unconditional positive definiteness of `alsRegHessianW` for $\lambda_w > 0$. -/
theorem posDef_alsRegHessianW [Fintype m] [Fintype n] [Finite k] [DecidableEq m] [DecidableEq k]
    (Z : Matrix k n ℝ) {lamW : ℝ} (hlam : 0 < lamW) : (alsRegHessianW m lamW Z).PosDef := by
  rw [alsRegHessianW_eq]
  exact ((posDef_self_mul_transpose_add_smul_one Z hlam).smul (by norm_num)).one_kronecker

/-- Regularized least-squares update $Z = (W^\top W + \lambda_z I)^{-1} W^\top A$. -/
noncomputable def alsRegUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) : Matrix k n ℝ :=
  (Wᵀ * W + lamZ • 1)⁻¹ * Wᵀ * A

theorem alsRegUpdateZ_def [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) :
    alsRegUpdateZ A lamZ W = (Wᵀ * W + lamZ • 1)⁻¹ * Wᵀ * A := by rfl

/-- Regularized least-squares update $W = ((Z Z^\top + \lambda_w I)^{-1} Z A^\top)^\top$. -/
noncomputable def alsRegUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) : Matrix m k ℝ :=
  ((Z * Zᵀ + lamW • 1)⁻¹ * Z * Aᵀ)ᵀ

theorem alsRegUpdateW_def [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) :
    alsRegUpdateW A lamW Z = ((Z * Zᵀ + lamW • 1)⁻¹ * Z * Aᵀ)ᵀ := by rfl

@[simp] theorem transpose_alsRegUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) :
    (alsRegUpdateW A lamW Z)ᵀ = (Z * Zᵀ + lamW • 1)⁻¹ * Z * Aᵀ := by
  rw [alsRegUpdateW_def, Matrix.transpose_transpose]

/-- Transpose duality between `alsRegUpdateW` and `alsRegUpdateZ`. -/
theorem transpose_alsRegUpdateW_eq_alsRegUpdateZ [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) :
    (alsRegUpdateW A lamW Z)ᵀ = alsRegUpdateZ Aᵀ lamW Zᵀ := by
  rw [transpose_alsRegUpdateW, alsRegUpdateZ_def, Matrix.transpose_transpose]

/-- Normal equations $(W^\top W + \lambda_z I) Z^\star = W^\top A$ for `alsRegUpdateZ`. -/
theorem transpose_mul_self_add_smul_one_mul_alsRegUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) :
    (Wᵀ * W + lamZ • 1) * alsRegUpdateZ A lamZ W = Wᵀ * A := by
  have hunit : IsUnit (Wᵀ * W + lamZ • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_add_smul_one W hlam).isUnit
  rw [alsRegUpdateZ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- For $\lambda_z > 0$, `alsRegUpdateZ A lamZ W` has zero regularized $Z$-gradient for any $W$. -/
theorem alsRegGradZ_alsRegUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) :
    alsRegGradZ A lamZ W (alsRegUpdateZ A lamZ W) = 0 := by
  have hnorm := transpose_mul_self_add_smul_one_mul_alsRegUpdateZ A W hlam
  have h0 : Wᵀ * (W * alsRegUpdateZ A lamZ W - A) + lamZ • alsRegUpdateZ A lamZ W = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, sub_add_eq_add_sub]
    simpa [Matrix.add_mul] using sub_eq_zero.mpr hnorm
  calc alsRegGradZ A lamZ W (alsRegUpdateZ A lamZ W)
      = (2 : ℝ) • (Wᵀ * (W * alsRegUpdateZ A lamZ W - A) + lamZ • alsRegUpdateZ A lamZ W) := by
        rw [alsRegGradZ_def, smul_add, smul_smul]
    _ = 0 := by rw [h0, smul_zero]

/-- For $\lambda_w > 0$, `alsRegUpdateW A lamW Z` has zero regularized $W$-gradient for any $Z$. -/
theorem alsRegGradW_alsRegUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) {lamW : ℝ} (hlam : 0 < lamW) :
    alsRegGradW A lamW (alsRegUpdateW A lamW Z) Z = 0 := by
  rw [← Matrix.transpose_eq_zero, transpose_alsRegGradW, transpose_alsRegUpdateW_eq_alsRegUpdateZ]
  exact alsRegGradZ_alsRegUpdateZ Aᵀ Zᵀ hlam

/-- Quadratic excess of `alsRegLoss` in $Z$ above `alsRegUpdateZ A lamZ W` for $\lambda_z > 0$. -/
theorem alsRegLoss_sub_alsRegUpdateZ [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z - alsRegLoss A lamW lamZ W (alsRegUpdateZ A lamZ W) =
      ‖W * (Z - alsRegUpdateZ A lamZ W)‖ ^ 2 + lamZ * ‖Z - alsRegUpdateZ A lamZ W‖ ^ 2 := by
  have h := alsRegLoss_add_right A lamW lamZ W (alsRegUpdateZ A lamZ W) (Z - alsRegUpdateZ A lamZ W)
  rw [add_sub_cancel, alsRegGradZ_alsRegUpdateZ A W hlam, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.trace_zero, add_zero] at h
  linarith

/-- For $\lambda_z > 0$, `alsRegUpdateZ A lamZ W` globally minimizes `alsRegLoss` in $Z$. -/
theorem alsRegLoss_alsRegUpdateZ_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W (alsRegUpdateZ A lamZ W) ≤ alsRegLoss A lamW lamZ W Z := by
  have h := alsRegLoss_sub_alsRegUpdateZ A lamW hlam W Z
  have hnonneg :
      0 ≤ ‖W * (Z - alsRegUpdateZ A lamZ W)‖ ^ 2 + lamZ * ‖Z - alsRegUpdateZ A lamZ W‖ ^ 2 := by
    positivity
  linarith

/-- For $\lambda_z > 0$, `alsRegUpdateZ A lamZ W` is the unique global minimizer in $Z$. -/
theorem alsRegLoss_eq_alsRegLoss_alsRegUpdateZ_iff [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (lamW : ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z = alsRegLoss A lamW lamZ W (alsRegUpdateZ A lamZ W) ↔
      Z = alsRegUpdateZ A lamZ W := by
  refine ⟨fun heq ↦ ?_, fun hZ ↦ by rw [hZ]⟩
  have hdiff := alsRegLoss_sub_alsRegUpdateZ A lamW hlam W Z
  have h1 : 0 ≤ ‖W * (Z - alsRegUpdateZ A lamZ W)‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖Z - alsRegUpdateZ A lamZ W‖ ^ 2 := by positivity
  have hsq : ‖Z - alsRegUpdateZ A lamZ W‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Quadratic excess of `alsRegLoss` in $W$ above `alsRegUpdateW A lamW Z` for $\lambda_w > 0$. -/
theorem alsRegLoss_sub_alsRegUpdateW [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW) (lamZ : ℝ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z - alsRegLoss A lamW lamZ (alsRegUpdateW A lamW Z) Z =
      ‖(W - alsRegUpdateW A lamW Z) * Z‖ ^ 2 + lamW * ‖W - alsRegUpdateW A lamW Z‖ ^ 2 := by
  rw [← alsRegLoss_transpose A lamW lamZ W Z,
    ← alsRegLoss_transpose A lamW lamZ (alsRegUpdateW A lamW Z) Z,
    transpose_alsRegUpdateW_eq_alsRegUpdateZ, alsRegLoss_sub_alsRegUpdateZ Aᵀ lamZ hlam Zᵀ Wᵀ,
    ← transpose_alsRegUpdateW_eq_alsRegUpdateZ]
  have hnorm1 :
      ‖Zᵀ * (Wᵀ - (alsRegUpdateW A lamW Z)ᵀ)‖ = ‖(W - alsRegUpdateW A lamW Z) * Z‖ := by
    rw [← Matrix.transpose_sub, ← Matrix.transpose_mul, frobenius_norm_transpose]
  have hnorm2 : ‖Wᵀ - (alsRegUpdateW A lamW Z)ᵀ‖ = ‖W - alsRegUpdateW A lamW Z‖ := by
    rw [← Matrix.transpose_sub, frobenius_norm_transpose]
  rw [hnorm1, hnorm2]

/-- For $\lambda_w > 0$, `alsRegUpdateW A lamW Z` globally minimizes `alsRegLoss` in $W$. -/
theorem alsRegLoss_alsRegUpdateW_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW) (lamZ : ℝ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ (alsRegUpdateW A lamW Z) Z ≤ alsRegLoss A lamW lamZ W Z := by
  have h := alsRegLoss_sub_alsRegUpdateW A hlam lamZ W Z
  have hnonneg :
      0 ≤ ‖(W - alsRegUpdateW A lamW Z) * Z‖ ^ 2 + lamW * ‖W - alsRegUpdateW A lamW Z‖ ^ 2 := by
    positivity
  linarith

/-- For $\lambda_w > 0$, `alsRegUpdateW A lamW Z` is the unique global minimizer in $W$. -/
theorem alsRegLoss_eq_alsRegLoss_alsRegUpdateW_iff [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW) (lamZ : ℝ)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsRegLoss A lamW lamZ W Z = alsRegLoss A lamW lamZ (alsRegUpdateW A lamW Z) Z ↔
      W = alsRegUpdateW A lamW Z := by
  rw [← alsRegLoss_transpose A lamW lamZ W Z,
    ← alsRegLoss_transpose A lamW lamZ (alsRegUpdateW A lamW Z) Z,
    transpose_alsRegUpdateW_eq_alsRegUpdateZ,
    alsRegLoss_eq_alsRegLoss_alsRegUpdateZ_iff Aᵀ lamZ hlam Zᵀ Wᵀ,
    ← transpose_alsRegUpdateW_eq_alsRegUpdateZ, Matrix.transpose_inj]

/-- One full iteration of $\ell_2$-regularized Alternating Least Squares. -/
noncomputable def alsRegStep [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    Matrix m k ℝ × Matrix k n ℝ :=
  let Z' := alsRegUpdateZ A lamZ WZ.1; (alsRegUpdateW A lamW Z', Z')

theorem alsRegStep_def [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    alsRegStep A lamW lamZ WZ =
      (alsRegUpdateW A lamW (alsRegUpdateZ A lamZ WZ.1), alsRegUpdateZ A lamZ WZ.1) := by rfl

/-- Unconditional monotone loss decrease of regularized ALS for $\lambda_w, \lambda_z > 0$. -/
theorem alsRegLoss_alsRegStep_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    alsRegLoss A lamW lamZ (alsRegStep A lamW lamZ WZ).1 (alsRegStep A lamW lamZ WZ).2 ≤
      alsRegLoss A lamW lamZ WZ.1 WZ.2 := by
  calc alsRegLoss A lamW lamZ (alsRegUpdateW A lamW (alsRegUpdateZ A lamZ WZ.1))
        (alsRegUpdateZ A lamZ WZ.1)
      ≤ alsRegLoss A lamW lamZ WZ.1 (alsRegUpdateZ A lamZ WZ.1) :=
        alsRegLoss_alsRegUpdateW_le A hlamW lamZ WZ.1 (alsRegUpdateZ A lamZ WZ.1)
    _ ≤ alsRegLoss A lamW lamZ WZ.1 WZ.2 :=
        alsRegLoss_alsRegUpdateZ_le A lamW hlamZ WZ.1 WZ.2

/-- For $\lambda_z > 0$, `alsRegUpdateZ A lamZ W` is the unique root of $\nabla_Z L = 0$
(Equation 11). -/
theorem alsRegGradZ_eq_zero_iff [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) (Z : Matrix k n ℝ) :
    alsRegGradZ A lamZ W Z = 0 ↔ Z = alsRegUpdateZ A lamZ W := by
  refine ⟨fun hgrad ↦ ?_, fun hZ ↦ hZ ▸ alsRegGradZ_alsRegUpdateZ A W hlam⟩
  have hunit : IsUnit (Wᵀ * W + lamZ • (1 : Matrix k k ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_add_smul_one W hlam).isUnit
  have h0 : Wᵀ * (W * Z - A) + lamZ • Z = 0 := by
    have h2 : (2 : ℝ) • (Wᵀ * (W * Z - A) + lamZ • Z) = 0 := by
      rwa [smul_add, smul_smul, ← alsRegGradZ_def]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 : (Wᵀ * W + lamZ • 1) * Z = Wᵀ * A := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
    exact sub_eq_zero.mp (by simpa [Matrix.mul_sub, sub_add_eq_add_sub] using h0)
  calc Z = 1 * Z := (Matrix.one_mul Z).symm
    _ = (Wᵀ * W + lamZ • 1)⁻¹ * (Wᵀ * W + lamZ • 1) * Z := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (Wᵀ * W + lamZ • 1)⁻¹ * ((Wᵀ * W + lamZ • 1) * Z) := by rw [Matrix.mul_assoc]
    _ = alsRegUpdateZ A lamZ W := by rw [h1, alsRegUpdateZ_def, Matrix.mul_assoc]

/-- For $\lambda_w > 0$, `alsRegUpdateW A lamW Z` is the unique root of $\nabla_W L = 0$
(Equation 11). -/
theorem alsRegGradW_eq_zero_iff [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW) (Z : Matrix k n ℝ) (W : Matrix m k ℝ) :
    alsRegGradW A lamW W Z = 0 ↔ W = alsRegUpdateW A lamW Z := by
  rw [← Matrix.transpose_eq_zero, transpose_alsRegGradW, alsRegGradZ_eq_zero_iff Aᵀ Zᵀ hlam Wᵀ,
    ← transpose_alsRegUpdateW_eq_alsRegUpdateZ, Matrix.transpose_inj]

/-- Iterates of `alsRegStep` have antitone regularized loss for $\lambda_w, \lambda_z > 0$. -/
theorem alsRegLoss_iterate_alsRegStep_antitone
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    Antitone fun t : ℕ ↦
      alsRegLoss A lamW lamZ ((alsRegStep A lamW lamZ)^[t] WZ).1
        ((alsRegStep A lamW lamZ)^[t] WZ).2 :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact alsRegLoss_alsRegStep_le A hlamW hlamZ ((alsRegStep A lamW lamZ)^[t] WZ)

/-- For $\lambda_w, \lambda_z > 0$, the regularized ALS objective converges along iterations. -/
theorem tendsto_alsRegLoss_iterate_alsRegStep
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    ∃ L_inf : ℝ, Filter.Tendsto
      (fun t : ℕ ↦
        alsRegLoss A lamW lamZ ((alsRegStep A lamW lamZ)^[t] WZ).1
          ((alsRegStep A lamW lamZ)^[t] WZ).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, tendsto_atTop_ciInf
    (alsRegLoss_iterate_alsRegStep_antitone A hlamW hlamZ WZ) ⟨0, ?_⟩⟩
  intro y ⟨t, ht⟩
  subst ht
  dsimp only
  rw [alsRegLoss_def]
  positivity

/-! ### Section 2.2: Missing Entries and Rank-One Updates -/

/-- Column-by-column decomposition $z_j = (W^\top W + \lambda_z I)^{-1} W^\top a_j$. -/
theorem col_alsRegUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (j : n) :
    (alsRegUpdateZ A lamZ W).col j = (Wᵀ * W + lamZ • 1)⁻¹ *ᵥ (Wᵀ *ᵥ A.col j) := by
  ext l
  simp [alsRegUpdateZ_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.col]

/-- Column-by-column decomposition $w_i = (Z Z^\top + \lambda_w I)^{-1} Z b_i$. -/
theorem col_transpose_alsRegUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (i : m) :
    ((alsRegUpdateW A lamW Z)ᵀ).col i = (Z * Zᵀ + lamW • 1)⁻¹ *ᵥ (Z *ᵥ Aᵀ.col i) := by
  rw [transpose_alsRegUpdateW_eq_alsRegUpdateZ, col_alsRegUpdateZ, Matrix.transpose_transpose]

/-- The Hadamard-masked matrix completion loss $L_M(W, Z) = \|M \odot A - M \odot (W Z)\|_F^2$. -/
noncomputable def alsMaskedLoss [Fintype m] [Fintype n] [Fintype k]
    (M A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : ℝ :=
  ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2

theorem alsMaskedLoss_def [Fintype m] [Fintype n] [Fintype k]
    (M A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsMaskedLoss M A W Z = ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2 := by rfl

/-- Entrywise expansion of `alsMaskedLoss`. -/
theorem alsMaskedLoss_eq_sum [Fintype m] [Fintype n] [Fintype k]
    (M A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsMaskedLoss M A W Z =
      ∑ j : n, ∑ i : m, (M i j * (A i j - W.row i ⬝ᵥ Z.col j)) ^ 2 := by
  rw [alsMaskedLoss_def, frobenius_norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : W.row i ⬝ᵥ Z.col j = (W * Z) i j := by
    simp [Matrix.mul_apply, dotProduct, Matrix.row, Matrix.col]
  rw [hmul, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.hadamard_apply, ← mul_sub]

/-- When the mask $M$ is the all-ones matrix $\mathbf{1}$, `alsMaskedLoss` reduces to `alsLoss`. -/
theorem alsMaskedLoss_ones [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsMaskedLoss (Matrix.of fun _ _ ↦ (1 : ℝ)) A W Z = alsLoss A W Z := by
  rw [alsMaskedLoss_eq_sum, alsLoss_def]; simp

/-- For the mask $M_{ij} = \mathbf{1}_{i \in o_j}$, `alsMaskedLoss` sums over $i \in o_j$. -/
theorem alsMaskedLoss_indicator_col [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    (o : n → Finset m) (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsMaskedLoss (Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0) A W Z =
      ∑ j : n, ∑ i ∈ o j, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 := by
  rw [alsMaskedLoss_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (o j))]
  · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi; simp [hi]

/-- Regularized column objective $\sum_{i \in o} (A_{ij} - w_i^\top z)^2 + \lambda_z \|z\|_2^2$. -/
noncomputable def alsMaskedColLoss [Fintype k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (o : Finset m) (j : n) (z : k → ℝ) : ℝ :=
  ∑ i ∈ o, (A i j - W.row i ⬝ᵥ z) ^ 2 + lamZ * ‖toLp 2 z‖ ^ 2

theorem alsMaskedColLoss_def [Fintype k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (o : Finset m) (j : n) (z : k → ℝ) :
    alsMaskedColLoss A lamZ W o j z =
      ∑ i ∈ o, (A i j - W.row i ⬝ᵥ z) ^ 2 + lamZ * ‖toLp 2 z‖ ^ 2 := by rfl

/-- The observed-row submatrix $W[o, :] \in \mathbb{R}^{o \times k}$ for $o \subseteq m$. -/
def alsObservedRows (W : Matrix m k ℝ) (o : Finset m) : Matrix o k ℝ :=
  W.submatrix (Subtype.val : o → m) id

theorem alsObservedRows_def (W : Matrix m k ℝ) (o : Finset m) :
    alsObservedRows W o = W.submatrix (Subtype.val : o → m) id := by rfl

/-- Observed-entry update $z_j = (W[o, :]^\top W[o, :] + \lambda_z I)^{-1} W[o, :]^\top a_j[o]$. -/
noncomputable def alsMaskedColUpdateZ [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (o : Finset m) (j : n) : k → ℝ :=
  ((W.submatrix (Subtype.val : o → m) id)ᵀ * (W.submatrix (Subtype.val : o → m) id) +
      lamZ • 1)⁻¹ *ᵥ ((W.submatrix (Subtype.val : o → m) id)ᵀ *ᵥ (fun i : o ↦ A i.1 j))

theorem alsMaskedColUpdateZ_def [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamZ : ℝ) (W : Matrix m k ℝ) (o : Finset m) (j : n) :
    alsMaskedColUpdateZ A lamZ W o j =
      ((W.submatrix (Subtype.val : o → m) id)ᵀ * (W.submatrix (Subtype.val : o → m) id) +
          lamZ • 1)⁻¹ *ᵥ
        ((W.submatrix (Subtype.val : o → m) id)ᵀ *ᵥ (fun i : o ↦ A i.1 j)) := by rfl

/-- Normal equations for `alsMaskedColUpdateZ` when $\lambda_z > 0$. -/
theorem mulVec_alsMaskedColUpdateZ [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamZ : ℝ} (hlam : 0 < lamZ) (W : Matrix m k ℝ) (o : Finset m) (j : n) :
    ((W.submatrix (Subtype.val : o → m) id)ᵀ * (W.submatrix (Subtype.val : o → m) id) +
        lamZ • 1) *ᵥ
      alsMaskedColUpdateZ A lamZ W o j =
      (W.submatrix (Subtype.val : o → m) id)ᵀ *ᵥ (fun i : o ↦ A i.1 j) := by
  set Wo : Matrix o k ℝ := W.submatrix (Subtype.val : o → m) id
  have hunit : IsUnit (Woᵀ * Wo + lamZ • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_add_smul_one Wo hlam).isUnit
  rw [alsMaskedColUpdateZ_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- Exact quadratic excess of `alsMaskedColLoss` above `alsMaskedColUpdateZ` for $\lambda_z > 0$. -/
theorem alsMaskedColLoss_sub_alsMaskedColUpdateZ [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (o : Finset m) (j : n) (z : k → ℝ) : alsMaskedColLoss A lamZ W o j z -
        alsMaskedColLoss A lamZ W o j (alsMaskedColUpdateZ A lamZ W o j) =
      ‖toLp 2 ((W.submatrix (Subtype.val : o → m) id) *ᵥ
          (z - alsMaskedColUpdateZ A lamZ W o j))‖ ^ 2 +
        lamZ * ‖toLp 2 (z - alsMaskedColUpdateZ A lamZ W o j)‖ ^ 2 := by
  set Wo : Matrix o k ℝ := W.submatrix (Subtype.val : o → m) id
  set ao : o → ℝ := fun i : o ↦ A i.1 j
  set zStar : k → ℝ := alsMaskedColUpdateZ A lamZ W o j
  set d : k → ℝ := z - zStar
  have hsum (v : k → ℝ) :
      ∑ i ∈ o, (A i j - W.row i ⬝ᵥ v) ^ 2 = (Wo *ᵥ v - ao) ⬝ᵥ (Wo *ᵥ v - ao) := by
    rw [← Finset.sum_attach o, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : W.row i.1 ⬝ᵥ v = (Wo *ᵥ v) i := rfl
    rw [hrow]; simp only [Pi.sub_apply, ao]; ring
  rw [alsMaskedColLoss_def, alsMaskedColLoss_def, hsum z, hsum zStar,
    toLp_norm_sq_eq_dotProduct z, toLp_norm_sq_eq_dotProduct zStar,
    toLp_norm_sq_eq_dotProduct (Wo *ᵥ d), toLp_norm_sq_eq_dotProduct d]
  have hz : z = zStar + d := (add_sub_cancel zStar z).symm
  have hWoz : Wo *ᵥ z - ao = (Wo *ᵥ zStar - ao) + Wo *ᵥ d := by
    rw [hz, Matrix.mulVec_add, sub_add_eq_add_sub]
  have hnorm : (Woᵀ * Wo + lamZ • 1) *ᵥ zStar = Woᵀ *ᵥ ao :=
    mulVec_alsMaskedColUpdateZ A hlam W o j
  have horth : d ⬝ᵥ (Woᵀ *ᵥ (Wo *ᵥ zStar - ao)) + lamZ * (d ⬝ᵥ zStar) = 0 := by
    have hnorm' : (Woᵀ * Wo) *ᵥ zStar + lamZ • zStar = Woᵀ *ᵥ ao := by
      simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hnorm
    have h1 : Woᵀ *ᵥ (Wo *ᵥ zStar - ao) + lamZ • zStar = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_add_eq_add_sub, hnorm', sub_self]
    have h2 : d ⬝ᵥ (Woᵀ *ᵥ (Wo *ᵥ zStar - ao) + lamZ • zStar) = 0 := by rw [h1, dotProduct_zero]
    rwa [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
  have hdot1 : (Wo *ᵥ zStar - ao) ⬝ᵥ (Wo *ᵥ d) = d ⬝ᵥ (Woᵀ *ᵥ (Wo *ᵥ zStar - ao)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot2 : (Wo *ᵥ d) ⬝ᵥ (Wo *ᵥ zStar - ao) = d ⬝ᵥ (Woᵀ *ᵥ (Wo *ᵥ zStar - ao)) := by
    rw [dotProduct_comm, hdot1]
  have hexp1 : (Wo *ᵥ z - ao) ⬝ᵥ (Wo *ᵥ z - ao) =
      (Wo *ᵥ zStar - ao) ⬝ᵥ (Wo *ᵥ zStar - ao) +
        2 * (d ⬝ᵥ (Woᵀ *ᵥ (Wo *ᵥ zStar - ao))) + (Wo *ᵥ d) ⬝ᵥ (Wo *ᵥ d) := by
    rw [hWoz, add_dotProduct, dotProduct_add, dotProduct_add, hdot1, hdot2]; ring
  have hexp2 : z ⬝ᵥ z = zStar ⬝ᵥ zStar + 2 * (d ⬝ᵥ zStar) + d ⬝ᵥ d := by
    rw [hz, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm zStar d]; ring
  rw [hexp1, hexp2]; linear_combination 2 * horth

/-- For $\lambda_z > 0$, `alsMaskedColUpdateZ` globally minimizes `alsMaskedColLoss`. -/
theorem alsMaskedColLoss_alsMaskedColUpdateZ_le [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (o : Finset m) (j : n) (z : k → ℝ) :
    alsMaskedColLoss A lamZ W o j (alsMaskedColUpdateZ A lamZ W o j) ≤
      alsMaskedColLoss A lamZ W o j z := by
  have h := alsMaskedColLoss_sub_alsMaskedColUpdateZ A hlam W o j z
  have hnonneg :
      0 ≤ ‖toLp 2 ((W.submatrix (Subtype.val : o → m) id) *ᵥ
          (z - alsMaskedColUpdateZ A lamZ W o j))‖ ^ 2 +
        lamZ * ‖toLp 2 (z - alsMaskedColUpdateZ A lamZ W o j)‖ ^ 2 := by positivity
  linarith

/-- For $\lambda_z > 0$, `alsMaskedColUpdateZ` uniquely minimizes `alsMaskedColLoss`. -/
theorem alsMaskedColLoss_eq_alsMaskedColLoss_alsMaskedColUpdateZ_iff [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamZ : ℝ} (hlam : 0 < lamZ)
    (W : Matrix m k ℝ) (o : Finset m) (j : n) (z : k → ℝ) : alsMaskedColLoss A lamZ W o j z =
        alsMaskedColLoss A lamZ W o j (alsMaskedColUpdateZ A lamZ W o j) ↔
      z = alsMaskedColUpdateZ A lamZ W o j := by
  refine ⟨fun heq ↦ ?_, fun hz ↦ by rw [hz]⟩
  have h := alsMaskedColLoss_sub_alsMaskedColUpdateZ A hlam W o j z
  have h1 : 0 ≤ ‖toLp 2 ((W.submatrix (Subtype.val : o → m) id) *ᵥ
      (z - alsMaskedColUpdateZ A lamZ W o j))‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖toLp 2 (z - alsMaskedColUpdateZ A lamZ W o j)‖ ^ 2 := by positivity
  have hsq : ‖toLp 2 (z - alsMaskedColUpdateZ A lamZ W o j)‖ ^ 2 = 0 := by nlinarith
  have h0 : toLp 2 (z - alsMaskedColUpdateZ A lamZ W o j) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp (congrArg ofLp h0)

/-- Regularized row objective $\sum_{j \in p} (A_{ij} - w^\top z_j)^2 + \lambda_w \|w\|_2^2$. -/
noncomputable def alsMaskedRowLoss [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) : ℝ :=
  ∑ j ∈ p, (A i j - w ⬝ᵥ Z.col j) ^ 2 + lamW * ‖toLp 2 w‖ ^ 2

theorem alsMaskedRowLoss_def [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) :
    alsMaskedRowLoss A lamW Z p i w =
      ∑ j ∈ p, (A i j - w ⬝ᵥ Z.col j) ^ 2 + lamW * ‖toLp 2 w‖ ^ 2 := by rfl

/-- Duality between `alsMaskedRowLoss` and `alsMaskedColLoss` on the transposed data. -/
theorem alsMaskedRowLoss_eq_alsMaskedColLoss_transpose [Fintype k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) :
    alsMaskedRowLoss A lamW Z p i w = alsMaskedColLoss Aᵀ lamW Zᵀ p i w := by
  rw [alsMaskedRowLoss_def, alsMaskedColLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [dotProduct_comm]; rfl

/-- Observed-entry row update $w_i = (Z[:, p] Z[:, p]^\top + \lambda_w I)^{-1} Z[:, p] b_i[p]$. -/
noncomputable def alsMaskedRowUpdateW [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) : k → ℝ :=
  ((Z.submatrix id (Subtype.val : p → n)) * (Z.submatrix id (Subtype.val : p → n))ᵀ +
      lamW • 1)⁻¹ *ᵥ ((Z.submatrix id (Subtype.val : p → n)) *ᵥ (fun j : p ↦ A i j.1))

theorem alsMaskedRowUpdateW_def [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) :
    alsMaskedRowUpdateW A lamW Z p i =
      ((Z.submatrix id (Subtype.val : p → n)) * (Z.submatrix id (Subtype.val : p → n))ᵀ +
          lamW • 1)⁻¹ *ᵥ
        ((Z.submatrix id (Subtype.val : p → n)) *ᵥ (fun j : p ↦ A i j.1)) := by rfl

/-- Footnote identity: transposing column-selected submatrix `Z[:, p]ᵀ` equals selecting rows of
`Zᵀ` (`Zᵀ[p, :]`). -/
theorem transpose_submatrix_cols (Z : Matrix k n ℝ) (p : Finset n) :
    (Z.submatrix id (Subtype.val : p → n))ᵀ = Zᵀ.submatrix (Subtype.val : p → n) id := by rfl

/-- Duality between `alsMaskedRowUpdateW` and `alsMaskedColUpdateZ` on the transposed data. -/
theorem alsMaskedRowUpdateW_eq_alsMaskedColUpdateZ_transpose [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW : ℝ) (Z : Matrix k n ℝ) (p : Finset n) (i : m) :
    alsMaskedRowUpdateW A lamW Z p i = alsMaskedColUpdateZ Aᵀ lamW Zᵀ p i := by rfl

/-- Exact quadratic excess of `alsMaskedRowLoss` above `alsMaskedRowUpdateW` for $\lambda_w > 0$. -/
theorem alsMaskedRowLoss_sub_alsMaskedRowUpdateW [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW)
    (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) : alsMaskedRowLoss A lamW Z p i w -
        alsMaskedRowLoss A lamW Z p i (alsMaskedRowUpdateW A lamW Z p i) =
      ‖toLp 2 ((Z.submatrix id (Subtype.val : p → n))ᵀ *ᵥ
          (w - alsMaskedRowUpdateW A lamW Z p i))‖ ^ 2 +
        lamW * ‖toLp 2 (w - alsMaskedRowUpdateW A lamW Z p i)‖ ^ 2 := by
  rw [alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowUpdateW_eq_alsMaskedColUpdateZ_transpose]
  exact alsMaskedColLoss_sub_alsMaskedColUpdateZ Aᵀ hlam Zᵀ p i w

/-- For $\lambda_w > 0$, `alsMaskedRowUpdateW` globally minimizes `alsMaskedRowLoss`. -/
theorem alsMaskedRowLoss_alsMaskedRowUpdateW_le [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW)
    (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) :
    alsMaskedRowLoss A lamW Z p i (alsMaskedRowUpdateW A lamW Z p i) ≤
      alsMaskedRowLoss A lamW Z p i w := by
  rw [alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowUpdateW_eq_alsMaskedColUpdateZ_transpose]
  exact alsMaskedColLoss_alsMaskedColUpdateZ_le Aᵀ hlam Zᵀ p i w

/-- For $\lambda_w > 0$, `alsMaskedRowUpdateW` uniquely minimizes `alsMaskedRowLoss`. -/
theorem alsMaskedRowLoss_eq_alsMaskedRowLoss_alsMaskedRowUpdateW_iff [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW : ℝ} (hlam : 0 < lamW)
    (Z : Matrix k n ℝ) (p : Finset n) (i : m) (w : k → ℝ) : alsMaskedRowLoss A lamW Z p i w =
        alsMaskedRowLoss A lamW Z p i (alsMaskedRowUpdateW A lamW Z p i) ↔
      w = alsMaskedRowUpdateW A lamW Z p i := by
  rw [alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowLoss_eq_alsMaskedColLoss_transpose,
    alsMaskedRowUpdateW_eq_alsMaskedColUpdateZ_transpose]
  exact alsMaskedColLoss_eq_alsMaskedColLoss_alsMaskedColUpdateZ_iff Aᵀ hlam Zᵀ p i w

/-- Dual observed-column index set $p_i = \{j \in n \mid i \in o_j\}$ for row $i$. -/
def alsDualObs [Fintype n] [DecidableEq m] (o : n → Finset m) (i : m) : Finset n :=
  Finset.univ.filter fun j ↦ i ∈ o j

theorem alsDualObs_def [Fintype n] [DecidableEq m] (o : n → Finset m) (i : m) :
    alsDualObs o i = Finset.univ.filter fun j ↦ i ∈ o j := by rfl

@[simp, grind =] theorem mem_alsDualObs [Fintype n] [DecidableEq m]
    (o : n → Finset m) (i : m) (j : n) : j ∈ alsDualObs o i ↔ i ∈ o j := by simp [alsDualObs_def]

/-- Global masked $\ell_2$-regularized ALS objective over observed index sets $o_j \subseteq m$. -/
noncomputable def alsMaskedRegLoss [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (o : n → Finset m)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : ℝ :=
  ∑ j : n, ∑ i ∈ o j, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 + lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2

theorem alsMaskedRegLoss_def [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (o : n → Finset m)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsMaskedRegLoss A lamW lamZ o W Z =
      ∑ j : n, ∑ i ∈ o j, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 +
        lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2 := by rfl

/-- Decomposition of `alsMaskedRegLoss` into `alsMaskedLoss` on the indicator mask plus
regularization penalties. -/
theorem alsMaskedRegLoss_eq_alsMaskedLoss_add
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (o : n → Finset m)
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsMaskedRegLoss A lamW lamZ o W Z =
      alsMaskedLoss (Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0) A W Z +
        lamW * ‖W‖ ^ 2 + lamZ * ‖Z‖ ^ 2 := by
  rw [alsMaskedRegLoss_def, alsMaskedLoss_indicator_col]

/-- One full iteration of masked regularized ALS updating columns of $Z$ then rows of $W$. -/
noncomputable def alsMaskedRegStep [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (o : n → Finset m)
    (WZ : Matrix m k ℝ × Matrix k n ℝ) : Matrix m k ℝ × Matrix k n ℝ :=
  let Z' : Matrix k n ℝ := Matrix.of fun l j ↦ alsMaskedColUpdateZ A lamZ WZ.1 (o j) j l
  let W' : Matrix m k ℝ :=
    Matrix.of fun i l ↦ alsMaskedRowUpdateW A lamW Z' (alsDualObs o i) i l
  (W', Z')

theorem alsMaskedRegStep_def [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) (lamW lamZ : ℝ) (o : n → Finset m)
    (WZ : Matrix m k ℝ × Matrix k n ℝ) : alsMaskedRegStep A lamW lamZ o WZ =
      (let Z' : Matrix k n ℝ := Matrix.of fun l j ↦ alsMaskedColUpdateZ A lamZ WZ.1 (o j) j l
       (Matrix.of fun i l ↦
         alsMaskedRowUpdateW A lamW Z' (alsDualObs o i) i l, Z')) := by rfl

/-- Monotone loss decrease of masked regularized ALS for $\lambda_w, \lambda_z > 0$. -/
theorem alsMaskedRegLoss_alsMaskedRegStep_le
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (o : n → Finset m) (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    alsMaskedRegLoss A lamW lamZ o
        (alsMaskedRegStep A lamW lamZ o WZ).1 (alsMaskedRegStep A lamW lamZ o WZ).2 ≤
      alsMaskedRegLoss A lamW lamZ o WZ.1 WZ.2 := by
  have hcol (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsMaskedRegLoss A lamW lamZ o W Z =
      (∑ j : n, alsMaskedColLoss A lamZ W (o j) j (Z.col j)) + lamW * ‖W‖ ^ 2 := by
    rw [alsMaskedRegLoss_def, frobenius_norm_sq_eq Z, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ), Finset.mul_sum]
    simp_rw [alsMaskedColLoss_def, toLp_norm_sq_eq, Finset.sum_add_distrib, Matrix.col_apply]
    ring
  have hrow (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsMaskedRegLoss A lamW lamZ o W Z =
      (∑ i : m, alsMaskedRowLoss A lamW Z (alsDualObs o i) i (W.row i)) + lamZ * ‖Z‖ ^ 2 := by
    have hswap : (∑ j : n, ∑ i ∈ o j, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2) =
        ∑ i : m, ∑ j ∈ alsDualObs o i, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 := by
      have ho : ∀ j : n, o j = Finset.univ.filter (fun i ↦ i ∈ o j) := fun j ↦ by ext i; simp
      conv_lhs => arg 2; ext j; rw [ho j, Finset.sum_filter]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [alsDualObs_def, Finset.sum_filter]
    rw [alsMaskedRegLoss_def, hswap, frobenius_norm_sq_eq W, Finset.mul_sum]
    simp_rw [alsMaskedRowLoss_def, toLp_norm_sq_eq, Finset.sum_add_distrib, Matrix.row_apply]
  set Z' : Matrix k n ℝ := Matrix.of fun l j ↦ alsMaskedColUpdateZ A lamZ WZ.1 (o j) j l
  set W' : Matrix m k ℝ := Matrix.of fun i l ↦ alsMaskedRowUpdateW A lamW Z' (alsDualObs o i) i l
  change alsMaskedRegLoss A lamW lamZ o W' Z' ≤ alsMaskedRegLoss A lamW lamZ o WZ.1 WZ.2
  calc alsMaskedRegLoss A lamW lamZ o W' Z'
      ≤ alsMaskedRegLoss A lamW lamZ o WZ.1 Z' := by
        rw [hrow W' Z', hrow WZ.1 Z']; gcongr with i
        exact alsMaskedRowLoss_alsMaskedRowUpdateW_le A hlamW Z' (alsDualObs o i) i (WZ.1.row i)
    _ ≤ alsMaskedRegLoss A lamW lamZ o WZ.1 WZ.2 := by
        rw [hcol WZ.1 Z', hcol WZ.1 WZ.2]; gcongr with j
        exact alsMaskedColLoss_alsMaskedColUpdateZ_le A hlamZ WZ.1 (o j) j (WZ.2.col j)

/-- Iterates of `alsMaskedRegStep` have antitone masked regularized loss for
$\lambda_w, \lambda_z > 0$. -/
theorem alsMaskedRegLoss_iterate_alsMaskedRegStep_antitone
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (o : n → Finset m) (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    Antitone fun t : ℕ ↦
      alsMaskedRegLoss A lamW lamZ o
        ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).1
        ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).2 :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact alsMaskedRegLoss_alsMaskedRegStep_le A hlamW hlamZ o
      ((alsMaskedRegStep A lamW lamZ o)^[t] WZ)

/-- For $\lambda_w, \lambda_z > 0$, the masked regularized ALS objective converges along
iterations. -/
theorem tendsto_alsMaskedRegLoss_iterate_alsMaskedRegStep
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) {lamW lamZ : ℝ} (hlamW : 0 < lamW) (hlamZ : 0 < lamZ)
    (o : n → Finset m) (WZ : Matrix m k ℝ × Matrix k n ℝ) :
    ∃ L_inf : ℝ, Filter.Tendsto
      (fun t : ℕ ↦
        alsMaskedRegLoss A lamW lamZ o
          ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).1
          ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, tendsto_atTop_ciInf (alsMaskedRegLoss_iterate_alsMaskedRegStep_antitone
    A hlamW hlamZ o WZ) ⟨0, ?_⟩⟩
  intro y ⟨t, ht⟩
  subst ht
  dsimp only
  rw [alsMaskedRegLoss_def]
  have h1 : 0 ≤ ∑ j : n, ∑ i ∈ o j,
      (A i j - ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).1.row i ⬝ᵥ
        ((alsMaskedRegStep A lamW lamZ o)^[t] WZ).2.col j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-! ### Non-vacuity witnesses for Sections 2.1 and 2.2 -/

/-- Non-vacuity witness for Algorithm 2 on a rectangular `2 × 4` matrix (`m < n`) with
rank-deficient initialization `W₀ = 0` and nonzero `Z₀`, demonstrating unconditional positive
definiteness of `alsRegHessianZ` and strict single-step decrease of `alsRegLoss`. -/
theorem exists_alsReg_rectangular_witness :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (W₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (Z₀ : Matrix (Fin 2) (Fin 4) ℝ),
      W₀.rank = 0 ∧ (alsRegHessianZ (Fin 4) 1 W₀).PosDef ∧
      alsRegLoss A 1 1 (alsRegStep A 1 1 (W₀, Z₀)).1 (alsRegStep A 1 1 (W₀, Z₀)).2 <
        alsRegLoss A 1 1 W₀ Z₀ := by
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 2 else 0
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Z₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun l j ↦ if l.val = 0 ∧ j.val = 0 then 1 else 0
  have hW₀ : W₀.rank = 0 := by simp [W₀]
  have hpd : (alsRegHessianZ (Fin 4) 1 W₀).PosDef := posDef_alsRegHessianZ W₀ one_pos
  have hZ'_eq : alsRegUpdateZ A 1 W₀ = 0 := by
    simp [alsRegUpdateZ_def, W₀]
  have hZ_ne : Z₀ ≠ alsRegUpdateZ A 1 W₀ := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Z₀, hZ'_eq] at h00
  have hltZ : alsRegLoss A 1 1 W₀ (alsRegUpdateZ A 1 W₀) < alsRegLoss A 1 1 W₀ Z₀ :=
    lt_of_le_of_ne (alsRegLoss_alsRegUpdateZ_le A 1 one_pos W₀ Z₀)
      (Ne.symm ((alsRegLoss_eq_alsRegLoss_alsRegUpdateZ_iff A 1 one_pos W₀ Z₀).not.mpr hZ_ne))
  have hleW : alsRegLoss A 1 1 (alsRegStep A 1 1 (W₀, Z₀)).1 (alsRegStep A 1 1 (W₀, Z₀)).2 ≤
      alsRegLoss A 1 1 W₀ (alsRegUpdateZ A 1 W₀) :=
    alsRegLoss_alsRegUpdateW_le A one_pos 1 W₀ (alsRegUpdateZ A 1 W₀)
  exact ⟨A, W₀, Z₀, hW₀, hpd, hleW.trans_lt hltZ⟩

/-- Non-vacuity witness for Algorithm 3 on a `2 × 3` matrix with partial observation mask `o`
(containing both observed and missing entries) and rank-1 factors, realizing strict single-step
descent of `alsMaskedRegLoss`. -/
theorem exists_alsMaskedReg_partial_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (o : Fin 3 → Finset (Fin 2))
      (W₀ : Matrix (Fin 2) (Fin 1) ℝ) (Z₀ : Matrix (Fin 1) (Fin 3) ℝ),
      (∃ i j, i ∈ o j) ∧ (∃ i j, i ∉ o j) ∧
      alsMaskedRegLoss A 1 1 o
          (alsMaskedRegStep A 1 1 o (W₀, Z₀)).1 (alsMaskedRegStep A 1 1 o (W₀, Z₀)).2 <
        alsMaskedRegLoss A 1 1 o W₀ Z₀ := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  let o : Fin 3 → Finset (Fin 2) := fun j ↦ if j = 0 then {0} else {0, 1}
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Z₀ : Matrix (Fin 1) (Fin 3) ℝ := 0
  have hZ'_0 : alsMaskedColUpdateZ A 1 W₀ (o 0) 0 = ![1] := by
    ext l
    fin_cases l
    have hM : ((W₀.submatrix (Subtype.val : o 0 → Fin 2) id)ᵀ *
        (W₀.submatrix (Subtype.val : o 0 → Fin 2) id) + (1 : ℝ) • 1) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b
      simp [W₀, o, Matrix.mul_apply]
      norm_num
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
    simp only [alsMaskedColUpdateZ_def, hM, hinv, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Fin.sum_univ_one]
    simp [W₀, A, o]
  have hlt0 : alsMaskedColLoss A 1 W₀ (o 0) 0 (alsMaskedColUpdateZ A 1 W₀ (o 0) 0) <
      alsMaskedColLoss A 1 W₀ (o 0) 0 (Z₀.col 0) := by
    have hne : Z₀.col 0 ≠ alsMaskedColUpdateZ A 1 W₀ (o 0) 0 := fun h ↦ by
      have hv := congr_fun h 0
      simp [Z₀, hZ'_0] at hv
    exact lt_of_le_of_ne (alsMaskedColLoss_alsMaskedColUpdateZ_le A one_pos W₀ (o 0) 0 (Z₀.col 0))
      (Ne.symm
        ((alsMaskedColLoss_eq_alsMaskedColLoss_alsMaskedColUpdateZ_iff
          A one_pos W₀ (o 0) 0 (Z₀.col 0)).not.mpr hne))
  have hcol (W : Matrix (Fin 2) (Fin 1) ℝ) (Z : Matrix (Fin 1) (Fin 3) ℝ) :
      alsMaskedRegLoss A 1 1 o W Z =
        (∑ j : Fin 3, alsMaskedColLoss A 1 W (o j) j (Z.col j)) + 1 * ‖W‖ ^ 2 := by
    rw [alsMaskedRegLoss_def, frobenius_norm_sq_eq Z, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ), Finset.mul_sum]
    simp_rw [alsMaskedColLoss_def, toLp_norm_sq_eq, Finset.sum_add_distrib, Matrix.col_apply]
    ring
  have hrow (W : Matrix (Fin 2) (Fin 1) ℝ) (Z : Matrix (Fin 1) (Fin 3) ℝ) :
      alsMaskedRegLoss A 1 1 o W Z =
        (∑ i : Fin 2, alsMaskedRowLoss A 1 Z (alsDualObs o i) i (W.row i)) + 1 * ‖Z‖ ^ 2 := by
    have hswap : (∑ j : Fin 3, ∑ i ∈ o j, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2) =
        ∑ i : Fin 2, ∑ j ∈ alsDualObs o i, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 := by
      have ho : ∀ j : Fin 3, o j = Finset.univ.filter (fun i ↦ i ∈ o j) := fun j ↦ by ext i; simp
      conv_lhs => arg 2; ext j; rw [ho j, Finset.sum_filter]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [alsDualObs_def, Finset.sum_filter]
    rw [alsMaskedRegLoss_def, hswap, frobenius_norm_sq_eq W, Finset.mul_sum]
    simp_rw [alsMaskedRowLoss_def, toLp_norm_sq_eq, Finset.sum_add_distrib, Matrix.row_apply]
  set Z' : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun l j ↦ alsMaskedColUpdateZ A 1 W₀ (o j) j l
  set W' : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i l ↦ alsMaskedRowUpdateW A 1 Z' (alsDualObs o i) i l
  have hle_row : alsMaskedRegLoss A 1 1 o W' Z' ≤ alsMaskedRegLoss A 1 1 o W₀ Z' := by
    rw [hrow W' Z', hrow W₀ Z']; gcongr with i
    exact alsMaskedRowLoss_alsMaskedRowUpdateW_le A one_pos Z' (alsDualObs o i) i (W₀.row i)
  have hlt_col : alsMaskedRegLoss A 1 1 o W₀ Z' < alsMaskedRegLoss A 1 1 o W₀ Z₀ := by
    rw [hcol W₀ Z', hcol W₀ Z₀]
    have hsum_lt : (∑ j : Fin 3, alsMaskedColLoss A 1 W₀ (o j) j (Z'.col j)) <
        ∑ j : Fin 3, alsMaskedColLoss A 1 W₀ (o j) j (Z₀.col j) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_univ 0, hlt0⟩
      exact alsMaskedColLoss_alsMaskedColUpdateZ_le A one_pos W₀ (o j) j (Z₀.col j)
    linarith
  exact ⟨A, o, W₀, Z₀, ⟨0, 0, by simp [o]⟩, ⟨1, 0, by simp [o]⟩, hle_row.trans_lt hlt_col⟩

end Papers.arxiv_2408_05883
