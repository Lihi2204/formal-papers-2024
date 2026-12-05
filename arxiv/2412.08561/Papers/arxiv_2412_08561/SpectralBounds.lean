module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Matrix, Gram, and Spectral Foundations for Gram-Reduced Levenberg--Marquardt

This module provides the finite-dimensional Euclidean matrix, Gram, Loewner-order, smallest
singular value, regularized inverse norm, and real orthogonal singular value decomposition APIs
used throughout the global and local convergence analyses of Gram-Reduced Levenberg--Marquardt
(GRLM).

## Main declarations

- **Gram matrices**: `Papers.arxiv_2412_08561.gramMatrix`, `gramMatrix_def`, `gramMatrix_zero`,
  `gramMatrix_one`, `isHermitian_gramMatrix`, `posSemidef_gramMatrix`, `norm_gramMatrix_eq`,
  `norm_gramMatrix_le`, `norm_gramMatrix_sub_le`.
- **Euclidean linear map and Loewner-order bridges**: `inner_toEuclideanLin_transpose_left`,
  `inner_toEuclideanLin_gramMatrix`, `norm_toEuclideanLin_le`, `norm_transpose_eq`,
  `toEuclideanLin_inv_mul_cancel`, `toEuclideanLin_mul_inv_cancel`,
  `inner_toEuclideanLin_posSemidef_nonneg`, `inner_le_of_loewner_le`, `loewner_le_of_inner_le`,
  `le_iff_inner_toEuclideanLin_le`.
- **Regularized Gram inverses**: `posDef_add_smul_one_of_posSemidef`,
  `isUnit_add_smul_one_of_posSemidef`, `norm_inv_add_smul_one_le_of_posSemidef`,
  `posDef_add_smul_one_of_loewner_ge`, `isUnit_add_smul_one_of_loewner_ge`,
  `norm_inv_add_smul_one_le_of_loewner_ge`.
- **Smallest singular value and perturbation**: `Papers.arxiv_2412_08561.minSingularValue`,
  `minSingularValue_def`, `minSingularValue_nonneg`, `minSingularValue_zero`,
  `minSingularValue_one`, `minSingularValue_mul_norm_le`, `minSingularValue_le_opNorm`,
  `le_minSingularValue_of_forall_norm_le`, `minSingularValue_sq_smul_one_le_gramMatrix`,
  `minSingularValue_perturbation`.
- **Real orthogonal SVD and Gram-inverse factorization**: `exists_orthogonal_svd`,
  `diagonal_sq_add_smul_one`, `inv_diagonal_sq_add_smul_one`, `inv_gramMatrix_add_smul_one_of_svd`.

## Source correspondence

- `main.tex`, Section 2 (`sec:pre`):
  - Eq. (7): `gramMatrix`, `posSemidef_gramMatrix`.
  - Proposition 4 (matrix-level Gram norm and difference bounds):
    `norm_gramMatrix_eq`, `norm_gramMatrix_le`, `norm_gramMatrix_sub_le`.
- `main.tex`, Section 4 (SVD implementation of GRLM, lines 459-469):
  - `exists_orthogonal_svd`, `diagonal_sq_add_smul_one`, `inv_diagonal_sq_add_smul_one`,
    `inv_gramMatrix_add_smul_one_of_svd`.
- `main.tex`, Subsection "Local Convergence Analysis",
  Proposition 13 (spectral perturbation core):
  - `minSingularValue`, `minSingularValue_perturbation`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2412_08561

variable {d : ℕ}

/-! ### Gram Matrices -/

/-- The Gram matrix `Jᵀ * J` of a real `d × d` matrix `J`. -/
def gramMatrix (J : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Jᵀ * J

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def (J : Matrix (Fin d) (Fin d) ℝ) :
    gramMatrix J = Jᵀ * J := (rfl)

@[simp]
theorem gramMatrix_zero : gramMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [gramMatrix]

@[simp]
theorem gramMatrix_one : gramMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [gramMatrix]

/-- The Gram matrix `Jᵀ * J` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_gramMatrix (J : Matrix (Fin d) (Fin d) ℝ) :
    (gramMatrix J).IsHermitian := by
  rw [gramMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The Gram matrix `Jᵀ * J` is positive semidefinite. -/
theorem posSemidef_gramMatrix (J : Matrix (Fin d) (Fin d) ℝ) :
    (gramMatrix J).PosSemidef := by
  rw [gramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self J

/-- The `ℓ²` operator norm of `Aᵀ` equals that of `A`. -/
theorem norm_transpose_eq (A : Matrix (Fin d) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

/-- The spectral norm of the Gram matrix `Jᵀ * J` equals `‖J‖ ^ 2`. -/
theorem norm_gramMatrix_eq (J : Matrix (Fin d) (Fin d) ℝ) :
    ‖gramMatrix J‖ = ‖J‖ ^ 2 := by
  rw [gramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Upper bound on the spectral norm of `gramMatrix J` from a bound on `‖J‖`. -/
theorem norm_gramMatrix_le (J : Matrix (Fin d) (Fin d) ℝ) {L₁ : ℝ}
    (hJ : ‖J‖ ≤ L₁) : ‖gramMatrix J‖ ≤ L₁ ^ 2 := by
  rw [norm_gramMatrix_eq]
  exact pow_le_pow_left₀ (norm_nonneg J) hJ 2

/-- Lipschitz difference bound for the Gram map:
`‖J₁ᵀ J₁ - J₂ᵀ J₂‖ ≤ 2 * L₁ * ‖J₁ - J₂‖` whenever `‖J₁‖ ≤ L₁` and `‖J₂‖ ≤ L₁`. -/
theorem norm_gramMatrix_sub_le (J₁ J₂ : Matrix (Fin d) (Fin d) ℝ) {L₁ : ℝ}
    (hJ₁ : ‖J₁‖ ≤ L₁) (hJ₂ : ‖J₂‖ ≤ L₁) :
    ‖gramMatrix J₁ - gramMatrix J₂‖ ≤ 2 * L₁ * ‖J₁ - J₂‖ := by
  have hsplit : gramMatrix J₁ - gramMatrix J₂ =
      J₁ᵀ * (J₁ - J₂) + (J₁ - J₂)ᵀ * J₂ := by
    simp only [gramMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub]
    abel
  rw [hsplit]
  have h1 : ‖J₁ᵀ * (J₁ - J₂)‖ ≤ L₁ * ‖J₁ - J₂‖ := by
    calc
      ‖J₁ᵀ * (J₁ - J₂)‖ ≤ ‖J₁ᵀ‖ * ‖J₁ - J₂‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖J₁‖ * ‖J₁ - J₂‖ := by rw [norm_transpose_eq]
      _ ≤ L₁ * ‖J₁ - J₂‖ := mul_le_mul_of_nonneg_right hJ₁ (norm_nonneg _)
  have h2 : ‖(J₁ - J₂)ᵀ * J₂‖ ≤ L₁ * ‖J₁ - J₂‖ := by
    calc
      ‖(J₁ - J₂)ᵀ * J₂‖ ≤ ‖(J₁ - J₂)ᵀ‖ * ‖J₂‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖J₁ - J₂‖ * ‖J₂‖ := by rw [norm_transpose_eq]
      _ ≤ ‖J₁ - J₂‖ * L₁ := mul_le_mul_of_nonneg_left hJ₂ (norm_nonneg _)
      _ = L₁ * ‖J₁ - J₂‖ := mul_comm _ _
  calc
    ‖J₁ᵀ * (J₁ - J₂) + (J₁ - J₂)ᵀ * J₂‖
      ≤ ‖J₁ᵀ * (J₁ - J₂)‖ + ‖(J₁ - J₂)ᵀ * J₂‖ := norm_add_le _ _
    _ ≤ L₁ * ‖J₁ - J₂‖ + L₁ * ‖J₁ - J₂‖ := add_le_add h1 h2
    _ = 2 * L₁ * ‖J₁ - J₂‖ := by ring

/-! ### Bridges for `Matrix.toEuclideanLin` and Loewner Order -/

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]

private lemma isHermitian_smul_one (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- Transpose is the Euclidean adjoint for `Matrix.toEuclideanLin` over `ℝ`. -/
theorem inner_toEuclideanLin_transpose_left (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- The quadratic form of the Gram matrix `Jᵀ * J` equals `‖J x‖ ^ 2`. -/
theorem inner_toEuclideanLin_gramMatrix (J : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (gramMatrix J).toEuclideanLin x⟫_ℝ = ‖J.toEuclideanLin x‖ ^ 2 := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin J (1 : Matrix (Fin d) (Fin d) ℝ) x
  rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [gramMatrix_def, ← h]

/-- Spectral-norm action bound `‖A x‖ ≤ ‖A‖ * ‖x‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x

/-- Left cancellation `A⁻¹ (A x) = x` on Euclidean space for a unit matrix `A`. -/
theorem toEuclideanLin_inv_mul_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ (Fin d)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hdet, toEuclideanLin_one_apply]

/-- Right cancellation `A (A⁻¹ x) = x` on Euclidean space for a unit matrix `A`. -/
theorem toEuclideanLin_mul_inv_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hdet, toEuclideanLin_one_apply]

/-- Express the real Euclidean inner product `⟪x, M x⟫` as a matrix dot product. -/
private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply, star_trivial, dotProduct_comm] using
    (Matrix.inner_toEuclideanCLM M x x)

/-- Positive semidefinite matrices have nonnegative Euclidean quadratic forms. -/
theorem inner_toEuclideanLin_posSemidef_nonneg {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪x, G.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hG.dotProduct_mulVec_nonneg x.ofLp

/-- Loewner order `A ≤ B` implies pointwise inequality of Euclidean quadratic forms. -/
theorem inner_le_of_loewner_le {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnn := inner_toEuclideanLin_posSemidef_nonneg hsub x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hnn
  linarith

/-- For symmetric (Hermitian) real matrices, pointwise inequality of Euclidean quadratic forms
implies the Loewner order `A ≤ B`. -/
theorem loewner_le_of_inner_le {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (h : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ) :
    A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) ?_
  intro v
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hx := h x
  have hsub : 0 ≤ ⟪x, (B - A).toEuclideanLin x⟫_ℝ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    linarith
  simpa only [inner_toEuclideanLin_eq_dotProduct, x, WithLp.ofLp_toLp] using hsub

/-- Characterization of the Loewner order on symmetric real matrices via Euclidean quadratic
forms. -/
theorem le_iff_inner_toEuclideanLin_le {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ :=
  ⟨fun hAB x ↦ inner_le_of_loewner_le hAB x, loewner_le_of_inner_le hA hB⟩

/-! ### Regularized Gram Matrices and Inverse Operator Norm Bounds -/

/-- Adding a strictly positive multiple of the identity to a positive semidefinite matrix yields a
positive definite matrix. -/
theorem posDef_add_smul_one_of_posSemidef {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul hlam)

/-- Adding a strictly positive multiple of the identity to a positive semidefinite matrix yields an
invertible (unit) matrix. -/
theorem isUnit_add_smul_one_of_posSemidef {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (posDef_add_smul_one_of_posSemidef hG hlam).isUnit

/-- Spectral-norm bound `‖(G + lam • 1)⁻¹‖ ≤ lam⁻¹` for positive semidefinite `G` and `lam > 0`. -/
theorem norm_inv_add_smul_one_le_of_posSemidef {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖(G + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹‖ ≤ lam⁻¹ := by
  set M := G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM : IsUnit M := isUnit_add_smul_one_of_posSemidef hG hlam
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun y ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  set x := M⁻¹.toEuclideanLin y
  have hMx : M.toEuclideanLin x = y := toEuclideanLin_mul_inv_cancel hM y
  have hGx : 0 ≤ ⟪x, G.toEuclideanLin x⟫_ℝ := inner_toEuclideanLin_posSemidef_nonneg hG x
  have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ =
      ⟪x, G.toEuclideanLin x⟫_ℝ + lam * ‖x‖ ^ 2 := by
    simp only [M, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖y‖ := by
    rw [hMx]
    exact real_inner_le_norm x y
  have hquad : lam * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    rw [hinner] at hcs
    linarith
  have hlin : lam * ‖x‖ ≤ ‖y‖ := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0, mul_zero]
      exact norm_nonneg y
    · nlinarith
  exact (le_inv_mul_iff₀ hlam).mpr hlin

/-- If `c • 1 ≤ G` with `c > 0` and `lam ≥ 0`, then `G + lam • 1` is positive definite. -/
theorem posDef_add_smul_one_of_loewner_ge {G : Matrix (Fin d) (Fin d) ℝ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hG : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ G) :
    (G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hsplit : G + lam • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (G - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + (c + lam) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [add_smul]
    abel
  rw [hsplit]
  exact posDef_add_smul_one_of_posSemidef (Matrix.le_iff.mp hG) (by linarith)

/-- If `c • 1 ≤ G` with `c > 0` and `lam ≥ 0`, then `G + lam • 1` is invertible. -/
theorem isUnit_add_smul_one_of_loewner_ge {G : Matrix (Fin d) (Fin d) ℝ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hG : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ G) :
    IsUnit (G + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (posDef_add_smul_one_of_loewner_ge hc hlam hG).isUnit

/-- If `c • 1 ≤ G` with `c > 0` and `lam ≥ 0`, then `‖(G + lam • 1)⁻¹‖ ≤ c⁻¹`. -/
theorem norm_inv_add_smul_one_le_of_loewner_ge {G : Matrix (Fin d) (Fin d) ℝ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hG : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ G) :
    ‖(G + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹‖ ≤ c⁻¹ := by
  have hsplit : G + lam • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (G - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + (c + lam) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [add_smul]
    abel
  rw [hsplit]
  have h1 := norm_inv_add_smul_one_le_of_posSemidef
    (Matrix.le_iff.mp hG) (by linarith : 0 < c + lam)
  have h2 : (c + lam)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
  exact h1.trans h2

/-! ### Smallest Singular Value and Spectral Perturbation -/

/-- The smallest singular value `σ_min(A)` of a real `d × d` matrix `A`, defined as the
`(d - 1)`-th entry of `(Matrix.toEuclideanLin A).singularValues` when `0 < d`, and `0` when
`d = 0`. -/
noncomputable def minSingularValue (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if 0 < d then (Matrix.toEuclideanLin A).singularValues (d - 1) else 0

/-- Definitional unfolding of `minSingularValue`. -/
theorem minSingularValue_def (A : Matrix (Fin d) (Fin d) ℝ) :
    minSingularValue A =
      if 0 < d then (Matrix.toEuclideanLin A).singularValues (d - 1) else 0 := (rfl)

/-- The smallest singular value is always nonnegative. -/
theorem minSingularValue_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ minSingularValue A := by
  rw [minSingularValue_def]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

@[simp]
theorem minSingularValue_zero : minSingularValue (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [minSingularValue_def]
  split_ifs
  · simp
  · rfl

@[simp]
theorem minSingularValue_one [NeZero d] :
    minSingularValue (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have hd : 0 < d := NeZero.pos d
  rw [minSingularValue_def]
  simp only [hd, ↓reduceIte]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) :=
    Matrix.diagonal_one.symm
  rw [h1, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let k : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hsv := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin d) ℝ)
    (fun _ : Fin d ↦ (1 : ℝ)) (Equiv.refl (Fin d)) (fun _ _ _ ↦ le_rfl) k
  simpa [k] using hsv

/-- Lower stretching bound `σ_min(A) * ‖x‖ ≤ ‖A x‖` on Euclidean space. -/
theorem minSingularValue_mul_norm_le (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    minSingularValue A * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [minSingularValue_def]
  split_ifs with hd
  · refine (Matrix.toEuclideanLin A).singularValues_mul_norm_le_norm_apply ?_
    have huniv :
        {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) | (i : ℕ) ≤ d - 1} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hi : (i : ℕ) < d := by
        simpa [finrank_euclideanSpace] using i.isLt
      omega
    rw [huniv, OrthonormalBasis.spanIndices_eq_span, Set.image_univ]
    have hspan : Submodule.span ℝ (Set.range (Matrix.toEuclideanLin A).rightSingularBasis) = ⊤ :=
      (Matrix.toEuclideanLin A).rightSingularBasis.toBasis.span_eq
    rw [hspan]
    trivial
  · rw [zero_mul]
    exact norm_nonneg _

/-- The smallest singular value does not exceed the spectral norm: `σ_min(A) ≤ ‖A‖`. -/
theorem minSingularValue_le_opNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    minSingularValue A ≤ ‖A‖ := by
  rw [minSingularValue_def]
  split_ifs with hd
  · have hlt : d - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa [finrank_euclideanSpace] using Nat.sub_lt hd Nat.one_pos
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨d - 1, hlt⟩
    let v := (Matrix.toEuclideanLin A).rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := (Matrix.toEuclideanLin A).rightSingularBasis.norm_eq_one idx
    have hAv : ‖A.toEuclideanLin v‖ = (Matrix.toEuclideanLin A).singularValues (d - 1) :=
      (Matrix.toEuclideanLin A).norm_apply_rightSingularBasis idx
    calc
      (Matrix.toEuclideanLin A).singularValues (d - 1) = ‖A.toEuclideanLin v‖ := hAv.symm
      _ ≤ ‖A‖ * ‖v‖ := norm_toEuclideanLin_le A v
      _ = ‖A‖ := by rw [hv_norm, mul_one]
  · exact norm_nonneg A

/-- Variational lower bound on `σ_min(A)`: if `0 < d` and `μ * ‖x‖ ≤ ‖A x‖` for all `x`, then
`μ ≤ σ_min(A)`. -/
theorem le_minSingularValue_of_forall_norm_le {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hd : 0 < d) (h : ∀ x : EuclideanSpace ℝ (Fin d), μ * ‖x‖ ≤ ‖A.toEuclideanLin x‖) :
    μ ≤ minSingularValue A := by
  rw [minSingularValue_def]
  simp only [hd, ↓reduceIte]
  have hlt : d - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace] using Nat.sub_lt hd Nat.one_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨d - 1, hlt⟩
  let v := (Matrix.toEuclideanLin A).rightSingularBasis idx
  have hv_norm : ‖v‖ = 1 := (Matrix.toEuclideanLin A).rightSingularBasis.norm_eq_one idx
  have hAv : ‖A.toEuclideanLin v‖ = (Matrix.toEuclideanLin A).singularValues (d - 1) :=
    (Matrix.toEuclideanLin A).norm_apply_rightSingularBasis idx
  have hv := h v
  rw [hv_norm, mul_one, hAv] at hv
  exact hv

/-- Loewner lower bound `(σ_min(A) ^ 2) • 1 ≤ Jᵀ * J`. -/
theorem minSingularValue_sq_smul_one_le_gramMatrix (A : Matrix (Fin d) (Fin d) ℝ) :
    (minSingularValue A ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix A := by
  refine loewner_le_of_inner_le (isHermitian_smul_one _) (isHermitian_gramMatrix A) fun x ↦ ?_
  rw [inner_toEuclideanLin_gramMatrix]
  simp only [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (minSingularValue_nonneg A) (norm_nonneg x))
    (minSingularValue_mul_norm_le A x) 2

/-- Spectral perturbation for Gram matrices: if `minSingularValue A = μ > 0` and
`‖gramMatrix B - gramMatrix A‖ ≤ μ ^ 2 / 2`, then `μ / √2 ≤ minSingularValue B` and
`(μ ^ 2 / 2) • 1 ≤ gramMatrix B`. -/
theorem minSingularValue_perturbation {A B : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hA : minSingularValue A = μ)
    (hdiff : ‖gramMatrix B - gramMatrix A‖ ≤ μ ^ 2 / 2) :
    μ / Real.sqrt 2 ≤ minSingularValue B ∧
      (μ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix B := by
  have hd : 0 < d := by
    by_contra hd0
    have h0 : minSingularValue A = 0 := by
      rw [minSingularValue_def]
      simp only [hd0, ↓reduceIte]
    linarith
  have hquad : ∀ x : EuclideanSpace ℝ (Fin d),
      (μ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
    intro x
    have hAx : μ ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, (gramMatrix A).toEuclideanLin x⟫_ℝ := by
      rw [inner_toEuclideanLin_gramMatrix, ← hA, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (minSingularValue_nonneg A) (norm_nonneg x))
        (minSingularValue_mul_norm_le A x) 2
    have hpert : |⟪x, (gramMatrix B - gramMatrix A).toEuclideanLin x⟫_ℝ| ≤
        (μ ^ 2 / 2) * ‖x‖ ^ 2 := by
      calc
        |⟪x, (gramMatrix B - gramMatrix A).toEuclideanLin x⟫_ℝ|
          ≤ ‖x‖ * ‖(gramMatrix B - gramMatrix A).toEuclideanLin x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖gramMatrix B - gramMatrix A‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ x) (norm_nonneg x)
        _ = ‖gramMatrix B - gramMatrix A‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (μ ^ 2 / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    have hpert_lb : -((μ ^ 2 / 2) * ‖x‖ ^ 2) ≤
        ⟪x, (gramMatrix B - gramMatrix A).toEuclideanLin x⟫_ℝ :=
      (abs_le.mp hpert).1
    have hBx : ‖B.toEuclideanLin x‖ ^ 2 =
        ⟪x, (gramMatrix A).toEuclideanLin x⟫_ℝ +
          ⟪x, (gramMatrix B - gramMatrix A).toEuclideanLin x⟫_ℝ := by
      rw [← inner_toEuclideanLin_gramMatrix B x, map_sub, LinearMap.sub_apply, inner_sub_right]
      ring
    linarith
  refine ⟨?_, ?_⟩
  · refine le_minSingularValue_of_forall_norm_le hd fun x ↦ ?_
    have hsq : (μ / Real.sqrt 2 * ‖x‖) ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        (μ / Real.sqrt 2 * ‖x‖) ^ 2 = μ ^ 2 / (Real.sqrt 2) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = (μ ^ 2 / 2) * ‖x‖ ^ 2 := by rw [h2]
        _ ≤ ‖B.toEuclideanLin x‖ ^ 2 := hquad x
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq
  · refine loewner_le_of_inner_le (isHermitian_smul_one _)
      (isHermitian_gramMatrix B) fun x ↦ ?_
    rw [inner_toEuclideanLin_gramMatrix]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact hquad x

/-! ### Real Orthogonal SVD and Gram-Inverse Factorization -/

/-- Real orthogonal singular value decomposition: every `J : Matrix (Fin d) (Fin d) ℝ` factors as
`J = U * diagonal σ * Vᵀ` with `U, V : Matrix.orthogonalGroup (Fin d) ℝ` and `∀ i, 0 ≤ σ i`. -/
theorem exists_orthogonal_svd (J : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (U V : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      J = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  obtain ⟨U, V, hJ⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary J
  refine ⟨U, star V, fun i ↦ (Matrix.toEuclideanLin J).singularValues i,
    fun i ↦ LinearMap.singularValues_nonneg _ _, ?_⟩
  have hVt : ((star V : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      (V : Matrix (Fin d) (Fin d) ℝ) := by
    change ((V : Matrix (Fin d) (Fin d) ℝ)ᴴ)ᵀ = (V : Matrix (Fin d) (Fin d) ℝ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simpa only [hVt, RCLike.ofReal_real_eq_id, id_eq] using hJ

/-- Diagonal identity `(diagonal σ) ^ 2 + lam • 1 = diagonal (fun i ↦ σ i ^ 2 + lam)`. -/
theorem diagonal_sq_add_smul_one (σ : Fin d → ℝ) (lam : ℝ) :
    Matrix.diagonal σ ^ 2 + lam • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i ↦ σ i ^ 2 + lam) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [sq, Matrix.diagonal_mul_diagonal]
  · simp [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Inverse of the shifted squared diagonal matrix for `lam > 0`. -/
theorem inv_diagonal_sq_add_smul_one (σ : Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Matrix.diagonal σ ^ 2 + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) := by
  rw [diagonal_sq_add_smul_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have hne : ∀ i : Fin d, σ i ^ 2 + lam ≠ 0 := fun i ↦ by positivity
  have hfn : (fun i : Fin d ↦ (σ i ^ 2 + lam) * (σ i ^ 2 + lam)⁻¹) = fun _ ↦ 1 := by
    funext i
    exact mul_inv_cancel₀ (hne i)
  rw [hfn, Matrix.diagonal_one]

/-- SVD Gram-inverse factorization: if `J = U * diagonal σ * Vᵀ` with `U, V` orthogonal and
`lam > 0`, then `(Jᵀ J + lam • 1)⁻¹ = V * (diagonal σ ^ 2 + lam • 1)⁻¹ * Vᵀ`. -/
theorem inv_gramMatrix_add_smul_one_of_svd {J : Matrix (Fin d) (Fin d) ℝ}
    {U V : Matrix.orthogonalGroup (Fin d) ℝ} {σ : Fin d → ℝ}
    (hJ : J = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
      (V : Matrix (Fin d) (Fin d) ℝ)ᵀ)
    {lam : ℝ} (hlam : 0 < lam) :
    (gramMatrix J + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (V : Matrix (Fin d) (Fin d) ℝ) *
        (Matrix.diagonal σ ^ 2 + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  have hUtU : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp U.property)
  have hVtV : (V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp V.property)
  have hVVt : (V : Matrix (Fin d) (Fin d) ℝ) * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp V.property)
  set D := Matrix.diagonal σ
  have hgram : gramMatrix J =
      (V : Matrix (Fin d) (Fin d) ℝ) * D ^ 2 * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [gramMatrix_def, hJ]
    calc
      ((U : Matrix (Fin d) (Fin d) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ *
          ((U : Matrix (Fin d) (Fin d) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ)
        = (V : Matrix (Fin d) (Fin d) ℝ) * Dᵀ * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ *
            ((U : Matrix (Fin d) (Fin d) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (V : Matrix (Fin d) (Fin d) ℝ) * D *
            ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ)) *
            D * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
          simp only [D, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (V : Matrix (Fin d) (Fin d) ℝ) * D ^ 2 * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
          rw [hUtU]
          simp only [Matrix.mul_one, sq, Matrix.mul_assoc]
  set M := D ^ 2 + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM_mul_inv : M * M⁻¹ = 1 := by
    rw [show M = D ^ 2 + lam • 1 from rfl, inv_diagonal_sq_add_smul_one σ hlam,
      diagonal_sq_add_smul_one, Matrix.diagonal_mul_diagonal]
    have hfn : (fun i : Fin d ↦ (σ i ^ 2 + lam) * (σ i ^ 2 + lam)⁻¹) = fun _ ↦ 1 := by
      funext i
      exact mul_inv_cancel₀ (by positivity)
    rw [hfn, Matrix.diagonal_one]
  have hsum : gramMatrix J + lam • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (V : Matrix (Fin d) (Fin d) ℝ) * M * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [hgram]
    calc
      (V : Matrix (Fin d) (Fin d) ℝ) * D ^ 2 * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ +
          lam • (1 : Matrix (Fin d) (Fin d) ℝ)
        = (V : Matrix (Fin d) (Fin d) ℝ) * D ^ 2 * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ +
            lam • ((V : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
              (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) := by
          rw [Matrix.mul_one, hVVt]
      _ = (V : Matrix (Fin d) (Fin d) ℝ) * M * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
          simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum]
  refine Matrix.inv_eq_right_inv ?_
  calc
    ((V : Matrix (Fin d) (Fin d) ℝ) * M * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
        ((V : Matrix (Fin d) (Fin d) ℝ) * M⁻¹ * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ)
      = (V : Matrix (Fin d) (Fin d) ℝ) * M *
          ((V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ)) *
          M⁻¹ * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (V : Matrix (Fin d) (Fin d) ℝ) * (M * M⁻¹) * (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [hVtV]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by
        rw [hM_mul_inv, Matrix.mul_one, hVVt]

end Papers.arxiv_2412_08561
