/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.Defs
public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Discrepancy Prior Norm, Generalized Eigenbasis, and Factorizations (`arXiv:2402.10957`)

Formalization of the weighted Schatten 2-norm discrepancy prior derivation and the Cholesky-type
factorization `W_θ = L Lᵀ` of the prior precision matrix for Hart and van Bloemen Waanders
(`arXiv:2402.10957`, Section 4.1, Appendix A, and Appendix B Part 1).

## Main declarations

- `thetaBlockMat`, `discrepancyJacobian`, `weightedSchatten2Sq`: matrix extraction of the
  linear-sensitivity parameter block, the discrepancy Jacobian `∇_z δ(·, θ)`, and the
  `(W_u, W_z⁻¹)`-weighted squared Schatten 2-norm `Tr(W_z Aᵀ W_u A)`.
- `weightedSchatten2Sq_eq_schattenNorm_sq`, `weightedSchatten2Sq_eq_sum_inv_inner`,
  `discrepancyNormSq_eq_priorPrecision`: exact equivalence with `Matrix.schattenNorm 2`, the
  `W_z⁻¹`-orthonormal basis trace expansion, and the quadratic form identity
  `‖δ(z̃, θ)‖_{W_u}² + ‖∇_z δ(·, θ)‖² = θᵀ W_θ θ`.
- `IsWeightedEigenbasis`, `exists_isWeightedEigenbasis`: generalized `(W_u, M_u)` eigenbasis
  `Xᵀ M_u X = I`, `Xᵀ W_u X = Λ`, `Λ > 0`, together with `W_u = M_u X Λ Xᵀ M_u`,
  `W_u⁻¹ = X Λ⁻¹ Xᵀ`, and `X Xᵀ = M_u⁻¹`.
- `priorFactorL`, `priorFactorLInv`, `priorFactorL_mul_transpose`,
  `priorFactorLInv_mul_priorFactorL`, `priorFactorL_mul_priorFactorLInv`, `posDef_priorPrecision`,
  `priorPrecision_inv_eq`: block lower-triangular factorization `W_θ = L Lᵀ`, invertibility of `L`,
  positive definiteness of `W_θ`, and inverse formula `W_θ⁻¹ = L⁻ᵀ L⁻¹`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.1: equations `\eqref{eqn:discrepancy_norm}` and
  `\eqref{eqn:M_theta}`.
- Appendix A: Schatten 2-norm weighted inner product derivation of `W_θ`.
- Appendix B, Part 1 ("Factorizing `W_u` and `W_θ`"): equations `\eqref{eqn:L}` and
  `\eqref{eqn:Linv}`, and `W_θ⁻¹ = L⁻ᵀ L⁻¹`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix PaperLib

open scoped Kronecker MatrixOrder

namespace Papers.arxiv_2402_10957

/-! ### 1. Discrepancy Jacobian and Weighted Schatten 2-Norm (Appendix A) -/

section WeightedSchatten

variable {m n : ℕ}

/-- Matrix representation of the linear-sensitivity block `θ₁ ∈ ℝ^{m × n}` of
`θ : ThetaIdx m n → ℝ`. -/
def thetaBlockMat (θ : ThetaIdx m n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i k ↦ θ (Sum.inr (i, k))

/-- Definitional expansion of `thetaBlockMat`. -/
theorem thetaBlockMat_def (θ : ThetaIdx m n → ℝ) :
    thetaBlockMat θ = Matrix.of fun i k ↦ θ (Sum.inr (i, k)) := by rfl

/-- Entrywise evaluation of `thetaBlockMat`. -/
@[simp]
theorem thetaBlockMat_apply (θ : ThetaIdx m n → ℝ) (i : Fin m) (k : Fin n) :
    thetaBlockMat θ i k = θ (Sum.inr (i, k)) := by rfl

/-- Evaluation of `thetaBlockMat` on a block vector `vec2 θ₀ θ₁`. -/
theorem thetaBlockMat_vec2 (θ₀ : Fin m → ℝ) (θ₁ : Fin m × Fin n → ℝ) :
    thetaBlockMat (vec2 θ₀ θ₁) = Matrix.of fun i k ↦ θ₁ (i, k) := by
  ext i k; simp

/-- Discrepancy Jacobian `∇_z δ(·, θ) = Θ₁ M_z` with respect to the optimization variable `z`. -/
def discrepancyJacobian (M_z : Matrix (Fin n) (Fin n) ℝ) (θ : ThetaIdx m n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  thetaBlockMat θ * M_z

/-- Definitional expansion of `discrepancyJacobian`. -/
theorem discrepancyJacobian_def (M_z : Matrix (Fin n) (Fin n) ℝ) (θ : ThetaIdx m n → ℝ) :
    discrepancyJacobian M_z θ = thetaBlockMat θ * M_z := by rfl

/-- Entrywise expansion of `discrepancyJacobian`. -/
theorem discrepancyJacobian_apply (M_z : Matrix (Fin n) (Fin n) ℝ) (θ : ThetaIdx m n → ℝ)
    (i : Fin m) (r : Fin n) :
    discrepancyJacobian M_z θ i r = ∑ k : Fin n, θ (Sum.inr (i, k)) * M_z k r := by
  simp [discrepancyJacobian_def, Matrix.mul_apply]

/-- Squared Schatten 2-norm `Tr(W_z Aᵀ W_u A)` of `A : Matrix (Fin m) (Fin n) ℝ` induced by
range weight `W_u` and domain weight `W_z⁻¹`. -/
def weightedSchatten2Sq (W_u : Matrix (Fin m) (Fin m) ℝ) (W_z : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (W_z * Aᵀ * W_u * A).trace

/-- Definitional expansion of `weightedSchatten2Sq`. -/
theorem weightedSchatten2Sq_def (W_u : Matrix (Fin m) (Fin m) ℝ) (W_z : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedSchatten2Sq W_u W_z A = (W_z * Aᵀ * W_u * A).trace := by rfl

/-- Equivalence between `weightedSchatten2Sq` and the squared Schatten 2-norm of
`W_u^{1/2} A W_z^{1/2}` for positive-semidefinite weights. -/
theorem weightedSchatten2Sq_eq_schattenNorm_sq_of_posSemidef
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosSemidef) (hWz : W_z.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.schattenNorm 2 (CFC.sqrt W_u * A * CFC.sqrt W_z)) ^ 2 =
      weightedSchatten2Sq W_u W_z A := by
  have hSu : (CFC.sqrt W_u)ᵀ = CFC.sqrt W_u := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W_u)).isHermitian.eq]
  have hSz : (CFC.sqrt W_z)ᵀ = CFC.sqrt W_z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W_z)).isHermitian.eq]
  have hsq_u : CFC.sqrt W_u * CFC.sqrt W_u = W_u := CFC.sqrt_mul_sqrt_self W_u hWu.nonneg
  have hprod :
      (CFC.sqrt W_u * A * CFC.sqrt W_z)ᴴ * (CFC.sqrt W_u * A * CFC.sqrt W_z) =
        CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      hSu, hSz]
    calc CFC.sqrt W_z * (Aᵀ * CFC.sqrt W_u) * (CFC.sqrt W_u * A * CFC.sqrt W_z)
      _ = CFC.sqrt W_z * (Aᵀ * (CFC.sqrt W_u * CFC.sqrt W_u) * A) * CFC.sqrt W_z := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z := by rw [hsq_u]
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real, hprod,
    hWz.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm, weightedSchatten2Sq_def]
  simp only [Matrix.mul_assoc]

/-- Equivalence between `weightedSchatten2Sq` and the squared Schatten 2-norm of
`W_u^{1/2} A W_z^{1/2}` for positive-definite weights. -/
theorem weightedSchatten2Sq_eq_schattenNorm_sq
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.schattenNorm 2 (CFC.sqrt W_u * A * CFC.sqrt W_z)) ^ 2 =
      weightedSchatten2Sq W_u W_z A :=
  weightedSchatten2Sq_eq_schattenNorm_sq_of_posSemidef hWu.posSemidef hWz.posSemidef A

private lemma single_dotProduct_mulVec_single (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Pi.single k (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℝ)) = M k k := by
  simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]

private lemma vecMulVec_mulVec_self (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    vecMulVec (A *ᵥ z) (A *ᵥ z) = A * vecMulVec z z * Aᵀ := by
  ext r s
  simp only [vecMulVec_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Orthonormality of the basis `{W_z^{1/2} e_k}` in the `W_z⁻¹`-weighted inner product. -/
theorem sqrt_basis_orthonormal_inv {W_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.PosDef)
    (j k : Fin n) :
    (CFC.sqrt W_z *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ
        (W_z⁻¹ *ᵥ (CFC.sqrt W_z *ᵥ Pi.single k (1 : ℝ))) =
      if j = k then 1 else 0 := by
  have hSz : (CFC.sqrt W_z)ᵀ = CFC.sqrt W_z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W_z)).isHermitian.eq]
  have hmid : CFC.sqrt W_z * W_z⁻¹ * CFC.sqrt W_z = 1 := by
    rw [← hWz.invSqrt_mul_invSqrt]
    calc CFC.sqrt W_z * (hWz.invSqrt * hWz.invSqrt) * CFC.sqrt W_z
      _ = (CFC.sqrt W_z * hWz.invSqrt) * (hWz.invSqrt * CFC.sqrt W_z) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWz.sqrt_mul_invSqrt, hWz.invSqrt_mul_sqrt, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, hSz, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hmid, Matrix.vecMul_one]
  by_cases hjk : j = k
  · subst hjk; simp [dotProduct_single]
  · simp [hjk, dotProduct_single]

/-- Basis trace expansion of `weightedSchatten2Sq` in the `W_z⁻¹`-weighted inner product. -/
theorem weightedSchatten2Sq_eq_sum_inv_inner
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedSchatten2Sq W_u W_z A =
      ∑ k : Fin n, (CFC.sqrt W_z *ᵥ Pi.single k (1 : ℝ)) ⬝ᵥ
        (W_z⁻¹ *ᵥ ((W_z * Aᵀ * W_u * A) *ᵥ (CFC.sqrt W_z *ᵥ Pi.single k (1 : ℝ)))) := by
  have hWz_det : IsUnit W_z.det := (Matrix.isUnit_iff_isUnit_det W_z).mp hWz.isUnit
  have hSz : (CFC.sqrt W_z)ᵀ = CFC.sqrt W_z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W_z)).isHermitian.eq]
  have hterm : ∀ k : Fin n,
      (CFC.sqrt W_z *ᵥ Pi.single k (1 : ℝ)) ⬝ᵥ
          (W_z⁻¹ *ᵥ ((W_z * Aᵀ * W_u * A) *ᵥ (CFC.sqrt W_z *ᵥ Pi.single k (1 : ℝ)))) =
        (CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z) k k := fun k ↦ by
    have hinv : W_z⁻¹ * (W_z * Aᵀ * W_u * A) = Aᵀ * W_u * A := by
      calc W_z⁻¹ * (W_z * Aᵀ * W_u * A)
        _ = (W_z⁻¹ * W_z) * (Aᵀ * W_u * A) := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * W_u * A := by rw [Matrix.nonsing_inv_mul W_z hWz_det, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, hSz,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      single_dotProduct_mulVec_single]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  symm
  change (CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z).trace = weightedSchatten2Sq W_u W_z A
  rw [hWz.posSemidef.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm, weightedSchatten2Sq_def]
  simp only [Matrix.mul_assoc]

/-- Quadratic-form expansion of `weightedSchatten2Sq` over the canonical basis of `ℝ^n`. -/
theorem weightedSchatten2Sq_eq_sum_basis_quad
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedSchatten2Sq W_u W_z A =
      ∑ k : Fin n, Pi.single k (1 : ℝ) ⬝ᵥ
        ((CFC.sqrt W_z * Aᵀ * W_u * A * CFC.sqrt W_z) *ᵥ Pi.single k (1 : ℝ)) := by
  have hterm : ∀ k : Fin n,
      Pi.single k (1 : ℝ) ⬝ᵥ
          ((CFC.sqrt W_z * Aᵀ * W_u * A * CFC.sqrt W_z) *ᵥ Pi.single k (1 : ℝ)) =
        (CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z) k k := fun k ↦ by
    rw [single_dotProduct_mulVec_single]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  symm
  change (CFC.sqrt W_z * (Aᵀ * W_u * A) * CFC.sqrt W_z).trace = weightedSchatten2Sq W_u W_z A
  rw [hWz.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm, weightedSchatten2Sq_def]
  simp only [Matrix.mul_assoc]

/-- Block matrix representation of the nominal discrepancy quadratic form `‖δ(z̃, θ)‖_{W_u}²`. -/
theorem discrepancy_quad_matrix_eq
    (W_u : Matrix (Fin m) (Fin m) ℝ) {M_z : Matrix (Fin n) (Fin n) ℝ} (hMz : M_z.IsSymm)
    (ztilde : Fin n → ℝ) :
    (discrepancyMatrix (m := m) M_z ztilde)ᵀ * W_u * discrepancyMatrix M_z ztilde =
      Matrix.fromBlocks
        W_u
        (kronRowVec W_u (ztilde ᵥ* M_z))
        (kronColVec W_u (M_z *ᵥ ztilde))
        (W_u ⊗ₖ (M_z * vecMulVec ztilde ztilde * M_z)) := by
  have hv : ztilde ᵥ* M_z = M_z *ᵥ ztilde := by
    rw [← Matrix.mulVec_transpose, hMz.eq]
  have hT : (discrepancyMatrix (m := m) M_z ztilde)ᵀ =
      Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ)
        (kronColVec (1 : Matrix (Fin m) (Fin m) ℝ) (M_z *ᵥ ztilde)) := by
    ext (i | ⟨r, k⟩) j
    · simp [discrepancyMatrix_def, Matrix.one_apply, eq_comm]
    · simp [discrepancyMatrix_def, Matrix.one_apply, hv, eq_comm]
  have hD : discrepancyMatrix (m := m) M_z ztilde =
      Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℝ)
        (kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (ztilde ᵥ* M_z)) :=
    discrepancyMatrix_def M_z ztilde
  have h12 : W_u * kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (ztilde ᵥ* M_z) =
      kronRowVec W_u (ztilde ᵥ* M_z) := by
    rw [mul_kronRowVec, Matrix.mul_one]
  have h21 : kronColVec (1 : Matrix (Fin m) (Fin m) ℝ) (M_z *ᵥ ztilde) * W_u =
      kronColVec W_u (M_z *ᵥ ztilde) := by
    rw [kronColVec_mul, Matrix.one_mul]
  have h22 : kronColVec (1 : Matrix (Fin m) (Fin m) ℝ) (M_z *ᵥ ztilde) *
      (W_u * kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (ztilde ᵥ* M_z)) =
      W_u ⊗ₖ (M_z * vecMulVec ztilde ztilde * M_z) := by
    rw [h12, kronColVec_mul_kronRowVec, Matrix.one_mul, hv, vecMulVec_mulVec_self, hMz.eq]
  rw [hT, hD, Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, h21, h22, h12]

/-- Block quadratic-form representation of the Jacobian Schatten 2-norm term
`‖∇_z δ(·, θ)‖²` when `M_z` and `W_z` are symmetric. -/
theorem weightedSchatten2Sq_discrepancyJacobian_eq
    (W_u : Matrix (Fin m) (Fin m) ℝ) {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hMz : M_z.IsSymm) (hWz : W_z.IsSymm) (θ : ThetaIdx m n → ℝ) :
    weightedSchatten2Sq W_u W_z (discrepancyJacobian M_z θ) =
      θ ⬝ᵥ (Matrix.fromBlocks
        (0 : Matrix (Fin m) (Fin m) ℝ)
        (0 : Matrix (Fin m) (Fin m × Fin n) ℝ)
        (0 : Matrix (Fin m × Fin n) (Fin m) ℝ)
        (W_u ⊗ₖ (M_z * W_z * M_z)) *ᵥ θ) := by
  set K : Matrix (Fin n) (Fin n) ℝ := M_z * W_z * M_z with hK_def
  have hK : K.IsSymm := by
    rw [hK_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hMz.eq, hWz.eq,
      ← Matrix.mul_assoc]
  have hK_symm : ∀ d b : Fin n, K d b = K b d := fun d b ↦ hK.apply b d
  have htr : weightedSchatten2Sq W_u W_z (discrepancyJacobian M_z θ) =
      (K * (thetaBlockMat θ)ᵀ * W_u * thetaBlockMat θ).trace := by
    rw [weightedSchatten2Sq_def, discrepancyJacobian_def, Matrix.transpose_mul, hMz.eq]
    have hcyc : (W_z * (M_z * (thetaBlockMat θ)ᵀ) * W_u * (thetaBlockMat θ * M_z)).trace =
        (M_z * (W_z * (M_z * (thetaBlockMat θ)ᵀ) * W_u * thetaBlockMat θ)).trace := by
      rw [← Matrix.mul_assoc (W_z * (M_z * (thetaBlockMat θ)ᵀ) * W_u) (thetaBlockMat θ) M_z,
        Matrix.trace_mul_comm]
    rw [hcyc, hK_def]
    simp only [Matrix.mul_assoc]
  let θ₀ : Fin m → ℝ := fun i ↦ θ (Sum.inl i)
  let θ₁ : Fin m × Fin n → ℝ := fun ik ↦ θ (Sum.inr ik)
  have hθ : θ = vec2 θ₀ θ₁ := (vec2_surjective θ).symm
  conv_rhs => rw [hθ]
  rw [fromBlocks_mulVec_vec2, zero_mulVec, zero_mulVec, zero_add, zero_mulVec, zero_add,
    dotProduct_vec2, dotProduct_zero, zero_add, htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
    thetaBlockMat_apply, kroneckerMap_apply, mulVec, dotProduct, Fintype.sum_prod_type, θ₁]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hK_symm d b]; ring

/-- **Appendix A quadratic form identity:**
`‖δ(z̃, θ)‖_{W_u}² + ‖∇_z δ(·, θ)‖² = θᵀ W_θ θ`. -/
theorem discrepancyNormSq_eq_priorPrecision
    (W_u : Matrix (Fin m) (Fin m) ℝ) {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hMz : M_z.IsSymm) (hWz : W_z.IsSymm) (ztilde : Fin n → ℝ) (θ : ThetaIdx m n → ℝ) :
    (discrepancy M_z ztilde θ) ⬝ᵥ (W_u *ᵥ discrepancy M_z ztilde θ) +
        weightedSchatten2Sq W_u W_z (discrepancyJacobian M_z θ) =
      θ ⬝ᵥ (priorPrecision W_u W_z M_z ztilde *ᵥ θ) := by
  let D := discrepancyMatrix (m := m) M_z ztilde
  have h1 : (discrepancy M_z ztilde θ) ⬝ᵥ (W_u *ᵥ discrepancy M_z ztilde θ) =
      θ ⬝ᵥ ((Dᵀ * W_u * D) *ᵥ θ) := by
    rw [discrepancy_def]
    calc (D *ᵥ θ) ⬝ᵥ (W_u *ᵥ (D *ᵥ θ))
      _ = (W_u *ᵥ (D *ᵥ θ)) ⬝ᵥ (D *ᵥ θ) := dotProduct_comm _ _
      _ = ((W_u *ᵥ (D *ᵥ θ)) ᵥ* D) ⬝ᵥ θ := Matrix.dotProduct_mulVec _ _ _
      _ = (Dᵀ *ᵥ (W_u *ᵥ (D *ᵥ θ))) ⬝ᵥ θ := by rw [← Matrix.mulVec_transpose]
      _ = ((Dᵀ * W_u * D) *ᵥ θ) ⬝ᵥ θ := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = θ ⬝ᵥ ((Dᵀ * W_u * D) *ᵥ θ) := dotProduct_comm _ _
  have hsum :
      Matrix.fromBlocks W_u (kronRowVec W_u (ztilde ᵥ* M_z)) (kronColVec W_u (M_z *ᵥ ztilde))
          (W_u ⊗ₖ (M_z * vecMulVec ztilde ztilde * M_z)) +
        Matrix.fromBlocks 0 0 0 (W_u ⊗ₖ (M_z * W_z * M_z)) =
      priorPrecision W_u W_z M_z ztilde := by
    rw [priorPrecision_def, Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
    congr 1
    rw [← Matrix.kroneckerMap_add_right (fun a b ↦ a * b) (fun a b₁ b₂ ↦ mul_add a b₁ b₂)]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, add_comm]
  rw [h1, discrepancy_quad_matrix_eq W_u hMz ztilde,
    weightedSchatten2Sq_discrepancyJacobian_eq W_u hMz hWz θ, ← dotProduct_add,
    ← add_mulVec, hsum]

end WeightedSchatten

/-! ### 2. Generalized Eigenbasis and Factorization `W_θ = L Lᵀ` (Appendix B, Part 1) -/

section WeightedEigenbasis

variable {m : ℕ}

/-- `IsWeightedEigenbasis W_u M_u X lam` states that the columns of `X` form an `M_u`-orthonormal
generalized eigenbasis of `(W_u, M_u)` with strictly positive eigenvalues `lam`:
`Xᵀ M_u X = I`, `Xᵀ W_u X = diag(lam)`, and `∀ j, 0 < lam j`. -/
def IsWeightedEigenbasis (W_u M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) : Prop :=
  Xᵀ * M_u * X = 1 ∧ Xᵀ * W_u * X = diagonal lam ∧ ∀ j, 0 < lam j

/-- Unfolded definition of `IsWeightedEigenbasis`. -/
theorem isWeightedEigenbasis_def (W_u M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    IsWeightedEigenbasis W_u M_u X lam =
      (Xᵀ * M_u * X = 1 ∧ Xᵀ * W_u * X = diagonal lam ∧ ∀ j, 0 < lam j) := by rfl

/-- Characterization of `IsWeightedEigenbasis`. -/
@[simp]
theorem isWeightedEigenbasis_iff {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} :
    IsWeightedEigenbasis W_u M_u X lam ↔
      Xᵀ * M_u * X = 1 ∧ Xᵀ * W_u * X = diagonal lam ∧ ∀ j, 0 < lam j := by rfl

/-- Any `IsWeightedEigenbasis` gives a `Matrix.IsPencilEigenbasis`. -/
theorem IsWeightedEigenbasis.isPencilEigenbasis {W_u M_u X : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (h : IsWeightedEigenbasis W_u M_u X lam) :
    Matrix.IsPencilEigenbasis W_u M_u X lam :=
  Matrix.isPencilEigenbasis_iff.mpr ⟨h.1, h.2.1⟩

/-- Invertibility of the eigenbasis matrix `X`. -/
theorem IsWeightedEigenbasis.isUnit {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : IsUnit X :=
  h.isPencilEigenbasis.isUnit

/-- Invertibility of the metric matrix `M_u`. -/
theorem IsWeightedEigenbasis.isUnit_right {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : IsUnit M_u :=
  h.isPencilEigenbasis.isUnit_right

/-- Symmetry of the metric matrix `M_u`. -/
theorem IsWeightedEigenbasis.isSymm_right {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : M_u.IsSymm :=
  h.isPencilEigenbasis.isSymm_right

/-- Symmetry of `W_u`. -/
theorem IsWeightedEigenbasis.isSymm_left {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : W_u.IsSymm :=
  h.isPencilEigenbasis.isSymm_left

/-- Positive definiteness of `M_u`. -/
theorem IsWeightedEigenbasis.posDef_right {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : M_u.PosDef :=
  h.isPencilEigenbasis.posDef_right

/-- Positive definiteness of `W_u`. -/
theorem IsWeightedEigenbasis.posDef_left {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) : W_u.PosDef :=
  h.isPencilEigenbasis.posDef_iff.mpr h.2.2

/-- Exact congruence factorization `W_u = M_u * X * diagonal lam * Xᵀ * M_u`. -/
theorem IsWeightedEigenbasis.eq_mul_diagonal_mul_transpose
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) :
    W_u = M_u * X * diagonal lam * Xᵀ * M_u :=
  h.isPencilEigenbasis.eq_mul_diagonal_mul_transpose

/-- Exact inverse identity `X * Xᵀ = M_u⁻¹`. -/
theorem IsWeightedEigenbasis.mul_transpose_eq_inv
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) :
    X * Xᵀ = M_u⁻¹ :=
  h.isPencilEigenbasis.inv_right_eq.symm

/-- Spectral inverse factorization `W_u⁻¹ = X * diagonal lam⁻¹ * Xᵀ`. -/
theorem IsWeightedEigenbasis.inv_eq
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) :
    W_u⁻¹ = X * diagonal lam⁻¹ * Xᵀ := by
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp h.isUnit
  have hdiag : diagonal lam⁻¹ * diagonal lam = 1 := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (h.2.2 i).ne']
    · simp [hij]
  refine Matrix.inv_eq_left_inv ?_
  calc (X * diagonal lam⁻¹ * Xᵀ) * W_u
    _ = (X * (diagonal lam⁻¹ * (Xᵀ * W_u * X))) * X⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX_det, Matrix.mul_one]
    _ = 1 := by rw [h.2.1, hdiag, Matrix.mul_one, Matrix.mul_nonsing_inv X hX_det]

/-- Right generalized eigenvector identity `W_u⁻¹ * M_u * X = X * diagonal lam⁻¹`. -/
theorem IsWeightedEigenbasis.inv_mul_eq
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsWeightedEigenbasis W_u M_u X lam) :
    W_u⁻¹ * M_u * X = X * diagonal lam⁻¹ := by
  calc W_u⁻¹ * M_u * X
    _ = (X * diagonal lam⁻¹ * Xᵀ) * M_u * X := by rw [h.inv_eq]
    _ = X * diagonal lam⁻¹ * (Xᵀ * M_u * X) := by simp only [Matrix.mul_assoc]
    _ = X * diagonal lam⁻¹ := by rw [h.1, Matrix.mul_one]

/-- **Existence of an `M_u`-orthonormal generalized eigenbasis** for positive-definite `W_u` and
`M_u`. -/
theorem exists_isWeightedEigenbasis {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hWu : W_u.PosDef) (hMu : M_u.PosDef) :
    ∃ (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ), IsWeightedEigenbasis W_u M_u X lam := by
  have hsymm : (W_u - M_u).IsSymm := (hWu.isHermitian.sub hMu.isHermitian).isSymm
  obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hMu hsymm
  have hV := Matrix.isPencilEigenbasis_iff.mp hVd
  have hVWV : Vᵀ * W_u * V = diagonal (fun j ↦ 1 + d j) := by
    have hW : W_u = (W_u - M_u) + M_u := (sub_add_cancel W_u M_u).symm
    conv_lhs => rw [hW]
    rw [Matrix.mul_add, Matrix.add_mul, hV.2, hV.1, ← diagonal_one, diagonal_add]
    congr 1; ext j; ring
  have hpos : ∀ j, 0 < 1 + d j := by
    have hadd : ((W_u - M_u) + M_u).PosDef := by simpa only [sub_add_cancel] using hWu
    intro j
    linarith [hVd.posDef_add_iff.mp hadd j]
  exact ⟨V, fun j ↦ 1 + d j, hV.1, hVWV, hpos⟩

end WeightedEigenbasis

section PriorFactorization

variable {m n : ℕ}

/-- Block lower-triangular Cholesky-type factor `L` of `priorPrecision W_u W_z M_z ztilde`:
`[[M_u X Λ^{1/2}, 0], [M_u X Λ^{1/2} ⊗ M_z z̃, M_u X Λ^{1/2} ⊗ M_z W_z^{1/2}]]`. -/
def priorFactorL (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  Matrix.fromBlocks
    (M_u * X * diagonal (fun j ↦ Real.sqrt (lam j)))
    0
    (kronColVec (M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))) (M_z *ᵥ ztilde))
    ((M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))) ⊗ₖ (M_z * CFC.sqrt W_z))

/-- Definitional expansion of `priorFactorL`. -/
theorem priorFactorL_def (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    priorFactorL M_u X lam W_z M_z ztilde =
      Matrix.fromBlocks
        (M_u * X * diagonal (fun j ↦ Real.sqrt (lam j)))
        0
        (kronColVec (M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))) (M_z *ᵥ ztilde))
        ((M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))) ⊗ₖ (M_z * CFC.sqrt W_z)) := by rfl

/-- Explicit inverse `L⁻¹` of `priorFactorL`:
`[[Λ^{-1/2} Xᵀ, 0], [Λ^{-1/2} Xᵀ ⊗ (-W_z^{-1/2} z̃), Λ^{-1/2} Xᵀ ⊗ W_z^{-1/2} M_z⁻¹]]`. -/
def priorFactorLInv (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  Matrix.fromBlocks
    (diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ)
    0
    (kronColVec (diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ) (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)))
    ((diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ) ⊗ₖ ((CFC.sqrt W_z)⁻¹ * M_z⁻¹))

/-- Definitional expansion of `priorFactorLInv`. -/
theorem priorFactorLInv_def (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    priorFactorLInv X lam W_z M_z ztilde =
      Matrix.fromBlocks
        (diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ)
        0
        (kronColVec (diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ)
          (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)))
        ((diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ) ⊗ₖ
          ((CFC.sqrt W_z)⁻¹ * M_z⁻¹)) := by rfl

/-- **Prior precision factorization `L * Lᵀ = W_θ`.** -/
theorem priorFactorL_mul_transpose
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosSemidef) (hMz : M_z.IsSymm)
    (ztilde : Fin n → ℝ) :
    priorFactorL M_u X lam W_z M_z ztilde * (priorFactorL M_u X lam W_z M_z ztilde)ᵀ =
      priorPrecision W_u W_z M_z ztilde := by
  let U : Matrix (Fin m) (Fin m) ℝ := M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))
  let B : Matrix (Fin n) (Fin n) ℝ := M_z * CFC.sqrt W_z
  have hU_sq : U * Uᵀ = W_u := by
    have hsqrt : diagonal (fun j ↦ Real.sqrt (lam j)) * diagonal (fun j ↦ Real.sqrt (lam j)) =
        diagonal lam := by
      rw [diagonal_mul_diagonal]
      congr 1; ext j
      exact Real.mul_self_sqrt (hX.2.2 j).le
    calc U * Uᵀ
      _ = (M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))) *
            (diagonal (fun j ↦ Real.sqrt (lam j)) * Xᵀ * M_u) := by
          simp only [U, Matrix.transpose_mul, diagonal_transpose, hX.isSymm_right.eq,
            Matrix.mul_assoc]
      _ = M_u * X * (diagonal (fun j ↦ Real.sqrt (lam j)) *
            diagonal (fun j ↦ Real.sqrt (lam j))) * Xᵀ * M_u := by
          simp only [Matrix.mul_assoc]
      _ = M_u * X * diagonal lam * Xᵀ * M_u := by rw [hsqrt]
      _ = W_u := hX.eq_mul_diagonal_mul_transpose.symm
  have hB_sq : B * Bᵀ = M_z * W_z * M_z := by
    calc B * Bᵀ
      _ = (M_z * CFC.sqrt W_z) * ((CFC.sqrt W_z)ᵀ * M_zᵀ) := by
          simp only [B, Matrix.transpose_mul]
      _ = M_z * (CFC.sqrt W_z * (CFC.sqrt W_z)ᵀ) * M_z := by
          rw [hMz.eq]; simp only [Matrix.mul_assoc]
      _ = M_z * W_z * M_z := by rw [hWz.sqrt_mul_transpose_sqrt]
  have h12 : U * kronRowVec Uᵀ (M_z *ᵥ ztilde) = kronRowVec W_u (ztilde ᵥ* M_z) := by
    rw [mul_kronRowVec, hU_sq, ← Matrix.mulVec_transpose, hMz.eq]
  have h21 : kronColVec U (M_z *ᵥ ztilde) * Uᵀ = kronColVec W_u (M_z *ᵥ ztilde) := by
    rw [kronColVec_mul, hU_sq]
  have hvec : vecMulVec (M_z *ᵥ ztilde) (M_z *ᵥ ztilde) =
      M_z * vecMulVec ztilde ztilde * M_z := by
    rw [vecMulVec_mulVec_self, hMz.eq]
  have h22 :
      kronColVec U (M_z *ᵥ ztilde) * kronRowVec Uᵀ (M_z *ᵥ ztilde) +
        (U ⊗ₖ B) * (Uᵀ ⊗ₖ Bᵀ) =
      W_u ⊗ₖ (M_z * (W_z + vecMulVec ztilde ztilde) * M_z) := by
    rw [kronColVec_mul_kronRowVec, hU_sq, hvec, ← Matrix.mul_kronecker_mul, hU_sq, hB_sq,
      ← Matrix.kroneckerMap_add_right (fun a b ↦ a * b) (fun a b₁ b₂ ↦ mul_add a b₁ b₂)]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, add_comm]
  rw [priorFactorL_def, priorPrecision_def]
  change Matrix.fromBlocks U 0 (kronColVec U (M_z *ᵥ ztilde)) (U ⊗ₖ B) *
      (Matrix.fromBlocks U 0 (kronColVec U (M_z *ᵥ ztilde)) (U ⊗ₖ B))ᵀ = _
  rw [Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    ← Matrix.kroneckerMap_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [hU_sq, h12, h21, h22]

/-- **Left-inverse verification `L⁻¹ * L = 1`.** -/
theorem priorFactorLInv_mul_priorFactorL
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    priorFactorLInv X lam W_z M_z ztilde * priorFactorL M_u X lam W_z M_z ztilde = 1 := by
  let U : Matrix (Fin m) (Fin m) ℝ := M_u * X * diagonal (fun j ↦ Real.sqrt (lam j))
  let Uinv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ
  let Sinv : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt W_z)⁻¹
  have hSinv : Sinv = hWz.invSqrt := by dsimp only [Sinv]; exact hWz.invSqrt_def.symm
  have hSinv_mul : Sinv * CFC.sqrt W_z = 1 := by
    rw [hSinv, hWz.invSqrt_mul_sqrt]
  have hMz_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  have hUinv_U : Uinv * U = 1 := by
    have hdiag : diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) *
        diagonal (fun j ↦ Real.sqrt (lam j)) = 1 := by
      rw [diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hX.2.2 i)).ne']
      · simp [hij]
    calc Uinv * U
      _ = diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * (Xᵀ * M_u * X) *
            diagonal (fun j ↦ Real.sqrt (lam j)) := by
          simp only [Uinv, U, Matrix.mul_assoc]
      _ = 1 := by rw [hX.1, Matrix.mul_one, hdiag]
  have h21 :
      kronColVec Uinv (-(Sinv *ᵥ ztilde)) * U +
        (Uinv ⊗ₖ (Sinv * M_z⁻¹)) * kronColVec U (M_z *ᵥ ztilde) = 0 := by
    have hMz_inv : (Sinv * M_z⁻¹) *ᵥ (M_z *ᵥ ztilde) = Sinv *ᵥ ztilde := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul M_z hMz_det,
        Matrix.mul_one]
    rw [kronColVec_mul, kronecker_mul_kronColVec, hUinv_U, hMz_inv]
    ext ⟨i, k⟩ j
    simp [kronColVec_apply]
  have h22 : (Uinv ⊗ₖ (Sinv * M_z⁻¹)) * (U ⊗ₖ (M_z * CFC.sqrt W_z)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hUinv_U]
    have hright : (Sinv * M_z⁻¹) * (M_z * CFC.sqrt W_z) = 1 := by
      calc (Sinv * M_z⁻¹) * (M_z * CFC.sqrt W_z)
        _ = Sinv * (M_z⁻¹ * M_z) * CFC.sqrt W_z := by simp only [Matrix.mul_assoc]
        _ = Sinv * CFC.sqrt W_z := by
            rw [Matrix.nonsing_inv_mul M_z hMz_det, Matrix.mul_one]
        _ = 1 := hSinv_mul
    rw [hright, Matrix.one_kronecker_one]
  rw [priorFactorLInv_def, priorFactorL_def]
  change Matrix.fromBlocks Uinv 0 (kronColVec Uinv (-(Sinv *ᵥ ztilde))) (Uinv ⊗ₖ (Sinv * M_z⁻¹)) *
      Matrix.fromBlocks U 0 (kronColVec U (M_z *ᵥ ztilde)) (U ⊗ₖ (M_z * CFC.sqrt W_z)) = 1
  rw [Matrix.fromBlocks_multiply, hUinv_U, Matrix.zero_mul, add_zero, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, h21, Matrix.mul_zero, zero_add, h22]
  exact Matrix.fromBlocks_one

/-- **Right-inverse verification `L * L⁻¹ = 1`.** -/
theorem priorFactorL_mul_priorFactorLInv
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    priorFactorL M_u X lam W_z M_z ztilde * priorFactorLInv X lam W_z M_z ztilde = 1 :=
  mul_eq_one_comm.mpr (priorFactorLInv_mul_priorFactorL hX hWz hMz ztilde)

/-- Invertibility of `priorFactorL`. -/
theorem isUnit_priorFactorL
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    IsUnit (priorFactorL M_u X lam W_z M_z ztilde) :=
  ⟨⟨priorFactorL M_u X lam W_z M_z ztilde, priorFactorLInv X lam W_z M_z ztilde,
    priorFactorL_mul_priorFactorLInv hX hWz hMz ztilde,
    priorFactorLInv_mul_priorFactorL hX hWz hMz ztilde⟩, rfl⟩

/-- Invertibility of `priorFactorLInv`. -/
theorem isUnit_priorFactorLInv
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    IsUnit (priorFactorLInv X lam W_z M_z ztilde) :=
  ⟨⟨priorFactorLInv X lam W_z M_z ztilde, priorFactorL M_u X lam W_z M_z ztilde,
    priorFactorLInv_mul_priorFactorL hX hWz hMz ztilde,
    priorFactorL_mul_priorFactorLInv hX hWz hMz ztilde⟩, rfl⟩

/-- **Positive definiteness of the prior precision matrix `W_θ`.** -/
theorem posDef_priorPrecision
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    (priorPrecision W_u W_z M_z ztilde).PosDef := by
  obtain ⟨X, lam, hX⟩ := exists_isWeightedEigenbasis hWu (Matrix.PosDef.one (n := Fin m) (R := ℝ))
  let L := priorFactorL (1 : Matrix (Fin m) (Fin m) ℝ) X lam W_z M_z ztilde
  let LInv := priorFactorLInv X lam W_z M_z ztilde
  have hLLt : L * Lᵀ = priorPrecision W_u W_z M_z ztilde :=
    priorFactorL_mul_transpose hX hWz.posSemidef hMz ztilde
  have hRL : L * LInv = 1 := priorFactorL_mul_priorFactorLInv hX hWz hMz_unit ztilde
  have hinj : Function.Injective L.vecMul := fun v₁ v₂ hv ↦ by
    have h := congrArg (fun w ↦ w ᵥ* LInv) hv
    simpa only [Matrix.vecMul_vecMul, hRL, Matrix.vecMul_one] using h
  have hpos : (L * Lᴴ).PosDef := Matrix.PosDef.mul_conjTranspose_self L hinj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hLLt] using hpos

/-- Positive definiteness of `W_θ` when `W_u`, `W_z`, and `M_z` are positive definite. -/
theorem posDef_priorPrecision_of_posDef
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.PosDef) (ztilde : Fin n → ℝ) :
    (priorPrecision W_u W_z M_z ztilde).PosDef :=
  posDef_priorPrecision hWu hWz hMz.isHermitian.isSymm hMz.isUnit ztilde

/-- **Prior covariance factorization `W_θ⁻¹ = L⁻ᵀ L⁻¹`.** -/
theorem priorPrecision_inv_eq
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z) (ztilde : Fin n → ℝ) :
    (priorPrecision W_u W_z M_z ztilde)⁻¹ =
      (priorFactorLInv X lam W_z M_z ztilde)ᵀ * priorFactorLInv X lam W_z M_z ztilde := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let LInv := priorFactorLInv X lam W_z M_z ztilde
  have hLLt : L * Lᵀ = priorPrecision W_u W_z M_z ztilde :=
    priorFactorL_mul_transpose hX hWz.posSemidef hMz ztilde
  have hLinvL : LInv * L = 1 := priorFactorLInv_mul_priorFactorL hX hWz hMz_unit ztilde
  have hLLinv : L * LInv = 1 := priorFactorL_mul_priorFactorLInv hX hWz hMz_unit ztilde
  refine Matrix.inv_eq_left_inv ?_
  calc (LInvᵀ * LInv) * priorPrecision W_u W_z M_z ztilde
    _ = (LInvᵀ * LInv) * (L * Lᵀ) := by rw [hLLt]
    _ = LInvᵀ * (LInv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
    _ = (L * LInv)ᵀ := by rw [hLinvL, Matrix.mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [hLLinv, Matrix.transpose_one]

end PriorFactorization

end Papers.arxiv_2402_10957
