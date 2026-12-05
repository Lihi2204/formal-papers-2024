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

public import Papers.arxiv_2402_10957.GramAndComplement

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Thin GSVD of Observation Matrix, Covariance Factorization, and Theorem 4.1 (`arXiv:2402.10957`)

Weighted generalized singular value decomposition (GSVD) of the stacked observation operator `A`,
Sherman–Morrison–Woodbury inversion of the factored inner precision matrix `C`, low-rank update
formula `Σ = W_θ⁻¹ - Ψ D Ψᵀ` for the posterior covariance, and the Kronecker-sum closed-form
posterior mean formula of Theorem 4.1 (`arXiv:2402.10957`, Section 4.3 and Appendix B Parts 2–3).

## Main declarations

- `obsLeftSingMat`, `obsSingDiag`, `obsRightSingVec`, `obsRightSingMat`: thin weighted GSVD factors
  `Ξ = Γ ⊗ₖ X`, `Φ_{(i, j)} = √(μ_i / λ_j)`, `ψ_{i, j}` (`\eqref{eqn:psi_ij}`), and `Ψ`.
- `posteriorMatC`, `posteriorDiagD`: inner precision matrix `C = α_d I + Lᵀ Ψ Φ² Ψᵀ L`
  (`\eqref{eqn:X}`) and diagonal Woodbury factor `D_{(i, j)} = μ_i / (μ_i + α_d λ_j)`.
- `obsLeftSingMat_weighted_orthonormal`, `priorFactorL_transpose_mulVec_obsRightSingVec`,
  `transpose_priorFactorL_mul_obsRightSingMat_orthonormal`, `obsRightSingMat_weighted_orthonormal`,
  `obsMatrix_eq_gsvd`: weighted orthonormality, `\eqref{eqn:Lt_psi_ij}`, and `A = Ξ Φ Ψᵀ W_θ`.
- `posteriorPrecision_eq_factor`, `posteriorMatC_inv_eq`, `posteriorCov_eq_factor`,
  `posteriorCov_eq_sub`: `\eqref{eqn:sigma_inv_factor}`, `C⁻¹`, `\eqref{eqn:sigma_factors}`, and
  `\eqref{eqn:Sigma}` (`Σ = W_θ⁻¹ - Ψ D Ψᵀ`).
- `IsWeightedEigenbasis.shifted_inv_eq`, `posteriorMeanVec_eq_posteriorMeanFormula`: spectral
  inverse of `α_d • W_u + μ_i • M_u` and Theorem 4.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.3: Theorem 4.1 (`thm:post_mean`).
- Appendix B, "Proof of Theorem 4.1" (lines 923–985): `\eqref{eqn:psi_ij}`, `\eqref{eqn:w_vecs}`,
  `\eqref{eqn:sigma_inv_factor}`, `\eqref{eqn:X}`, `\eqref{eqn:sigma_factors}`, `\eqref{eqn:Sigma}`,
  and `\eqref{eqn:Lt_psi_ij}`.

## Formalization Notes

- In Appendix B (`main.tex` lines 924 and 997), the identity in `Ψᵀ W_θ Ψ = I_{mN}` and
  `(Lᵀ Ψ)ᵀ (Lᵀ Ψ) = I_{mN}` is printed with subscript `p` (`I_p`) rather than `mN`; here `Ψ` has
  column index `Fin N × Fin m`, so the Gram identity holds on `Fin N × Fin m`.
-/

public section
noncomputable section

open Matrix
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_10957

/-! ### 1. Thin Weighted GSVD Operators and Factored Precision Matrices -/

section GSVDDefs

variable {m n N : ℕ}

/-- Left generalized singular vector matrix `Ξ = Γ ⊗ₖ X` of `obsMatrix` (Appendix B, line 940). -/
def obsLeftSingMat (Γ : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ := Γ ⊗ₖ X

/-- Definitional unfolding of `obsLeftSingMat`. -/
theorem obsLeftSingMat_def (Γ : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin m) (Fin m) ℝ) :
    obsLeftSingMat Γ X = Γ ⊗ₖ X := by rfl

/-- Generalized singular value diagonal `Φ_{(i, j)} = √(μ_i / λ_j)` (Appendix B, line 940). -/
def obsSingDiag (μ : Fin N → ℝ) (lam : Fin m → ℝ) (ij : Fin N × Fin m) : ℝ :=
  Real.sqrt (μ ij.1 / lam ij.2)

/-- Definitional unfolding of `obsSingDiag`. -/
theorem obsSingDiag_def (μ : Fin N → ℝ) (lam : Fin m → ℝ) (ij : Fin N × Fin m) :
    obsSingDiag μ lam ij = Real.sqrt (μ ij.1 / lam ij.2) := by rfl

/-- Right generalized singular vector `ψ_{i, j}` of `obsMatrix` (`\eqref{eqn:psi_ij}`). -/
def obsRightSingVec (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (ij : Fin N × Fin m) : ThetaIdx m n → ℝ :=
  (Real.sqrt (μ ij.1 * lam ij.2))⁻¹ • (let g_i : Fin N → ℝ := fun r ↦ Γ r ij.1
    let x_j : Fin m → ℝ := fun k ↦ X k ij.2
    vec2 (gramScalarS W_z z ztilde g_i • x_j)
      (kronVec x_j (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i))))

/-- Definitional unfolding of `obsRightSingVec`. -/
theorem obsRightSingVec_def (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (ij : Fin N × Fin m) :
    obsRightSingVec X lam W_z M_z z ztilde Γ μ ij =
      (Real.sqrt (μ ij.1 * lam ij.2))⁻¹ • (let g_i : Fin N → ℝ := fun r ↦ Γ r ij.1
        let x_j : Fin m → ℝ := fun k ↦ X k ij.2
        vec2 (gramScalarS W_z z ztilde g_i • x_j)
          (kronVec x_j (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) := by rfl

/-- Matrix `Ψ` of right generalized singular vectors with columns `ψ_{i, j}` (Appendix B). -/
def obsRightSingMat (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) : Matrix (ThetaIdx m n) (Fin N × Fin m) ℝ :=
  Matrix.of fun idx ij ↦ obsRightSingVec X lam W_z M_z z ztilde Γ μ ij idx

/-- Definitional unfolding of `obsRightSingMat`. -/
theorem obsRightSingMat_def (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    obsRightSingMat X lam W_z M_z z ztilde Γ μ =
      Matrix.of fun idx ij ↦ obsRightSingVec X lam W_z M_z z ztilde Γ μ ij idx := by rfl

/-- Entrywise evaluation of `obsRightSingMat`. -/
@[simp] theorem obsRightSingMat_apply (X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (idx : ThetaIdx m n) (ij : Fin N × Fin m) :
    obsRightSingMat X lam W_z M_z z ztilde Γ μ idx ij =
      obsRightSingVec X lam W_z M_z z ztilde Γ μ ij idx := by rfl

/-- Factored inner posterior precision matrix `C = α_d I + Lᵀ Ψ Φ² Ψᵀ L` (`\eqref{eqn:X}`). -/
def posteriorMatC (α_d : ℝ) (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  α_d • 1 + Lᵀ * Ψ * diagonal (fun ij ↦ obsSingDiag μ lam ij ^ 2) * Ψᵀ * L

/-- Definitional unfolding of `posteriorMatC`. -/
theorem posteriorMatC_def (α_d : ℝ) (M_u X : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ =
      let L := priorFactorL M_u X lam W_z M_z ztilde
      let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
      α_d • 1 + Lᵀ * Ψ * diagonal (fun ij ↦ obsSingDiag μ lam ij ^ 2) * Ψᵀ * L := by rfl

/-- Diagonal Woodbury entries `D_{(i, j)} = μ_i / (μ_i + α_d λ_j)` (Appendix B, line 978). -/
def posteriorDiagD (α_d : ℝ) (μ : Fin N → ℝ) (lam : Fin m → ℝ) (ij : Fin N × Fin m) : ℝ :=
  μ ij.1 / (μ ij.1 + α_d * lam ij.2)

/-- Definitional unfolding of `posteriorDiagD`. -/
theorem posteriorDiagD_def (α_d : ℝ) (μ : Fin N → ℝ) (lam : Fin m → ℝ) (ij : Fin N × Fin m) :
    posteriorDiagD α_d μ lam ij = μ ij.1 / (μ ij.1 + α_d * lam ij.2) := by rfl

end GSVDDefs

/-! ### 2. Orthonormality of Singular Vectors and Thin GSVD of `A` -/

section GSVDIdentities

variable {m n N : ℕ}

private lemma inv_sqrt_mul_mul_sqrt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ * Real.sqrt b = (Real.sqrt a)⁻¹ := by
  by_cases ha : 0 ≤ a
  · rw [Real.sqrt_mul ha, mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne', mul_one]
  · have ha' : a < 0 := lt_of_not_ge ha
    simp [Real.sqrt_eq_zero_of_nonpos (mul_neg_of_neg_of_pos ha' hb).le,
      Real.sqrt_eq_zero_of_nonpos ha'.le]

/-- `(I_N ⊗ M_u)`-weighted orthonormality `Ξᵀ (I_N ⊗ M_u) Ξ = I_{mN}` of `obsLeftSingMat`. -/
theorem obsLeftSingMat_weighted_orthonormal
    {Γ : Matrix (Fin N) (Fin N) ℝ} {M_u X : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γᵀ * Γ = 1) (hX : Xᵀ * M_u * X = 1) :
    (obsLeftSingMat Γ X)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * obsLeftSingMat Γ X = 1 := by
  rw [obsLeftSingMat_def, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hΓ, hX, Matrix.one_kronecker_one]

/-- **Action of `Lᵀ` on `ψ_{i, j}`** (`\eqref{eqn:Lt_psi_ij}`). -/
theorem priorFactorL_transpose_mulVec_obsRightSingVec
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (i : Fin N) (j : Fin m) :
    (priorFactorL M_u X lam W_z M_z ztilde)ᵀ *ᵥ
        obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) =
      (Real.sqrt (μ i))⁻¹ •
        vec2 (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun r ↦ Γ r i)) • Pi.single j 1)
          (kronVec (Pi.single j 1)
            ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun r ↦ Γ r i))) := by
  obtain ⟨hXM, -, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  let U : Matrix (Fin m) (Fin m) ℝ := M_u * X * diagonal (fun k ↦ Real.sqrt (lam k))
  let B : Matrix (Fin n) (Fin n) ℝ := M_z * CFC.sqrt W_z
  let g_i : Fin N → ℝ := fun r ↦ Γ r i
  let x_j : Fin m → ℝ := fun k ↦ X k j
  let w_i : Fin n → ℝ := M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)
  have hMz_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz_unit
  have hx_eq : x_j = X *ᵥ Pi.single j 1 := by ext k; simp [x_j, mulVec, dotProduct, Pi.single_apply]
  have hUt_x : Uᵀ *ᵥ x_j = Real.sqrt (lam j) • Pi.single j 1 := by
    calc Uᵀ *ᵥ x_j = (diagonal (fun k ↦ Real.sqrt (lam k)) * (Xᵀ * M_u * X)) *ᵥ Pi.single j 1 := by
            simp only [U, hx_eq, Matrix.transpose_mul, diagonal_transpose, hX.isSymm_right.eq,
              Matrix.mul_assoc, mulVec_mulVec]
      _ = Real.sqrt (lam j) • Pi.single j 1 := by
            rw [hXM, Matrix.mul_one]
            ext k; by_cases hkj : k = j <;> simp [mulVec, dotProduct, diagonal_apply,
              Pi.single_apply, hkj]
  have hMz_w : M_z *ᵥ w_i = W_z⁻¹ *ᵥ gramVecY z ztilde g_i := by
    dsimp only [w_i]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv M_z hMz_det, one_mulVec]
  have hdot_top : (M_z *ᵥ ztilde) ⬝ᵥ w_i = gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ ztilde) := by
    conv_lhs => rw [← hMz.eq, mulVec_transpose]
    rw [← dotProduct_mulVec, hMz_w, dotProduct_mulVec, ← mulVec_transpose,
      hWz.inv.isHermitian.isSymm.eq, dotProduct_comm]
  have hBt_w : Bᵀ *ᵥ w_i = (CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde g_i := by
    have hSz : (CFC.sqrt W_z)ᵀ = CFC.sqrt W_z := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W_z)).isHermitian.eq]
    have hS_inv : CFC.sqrt W_z * W_z⁻¹ = (CFC.sqrt W_z)⁻¹ := by
      rw [← hWz.invSqrt_mul_invSqrt, ← Matrix.mul_assoc, hWz.sqrt_mul_invSqrt, Matrix.one_mul,
        hWz.invSqrt_def]
    have hBt : Bᵀ = CFC.sqrt W_z * M_z := by simp [B, Matrix.transpose_mul, hSz, hMz.eq]
    rw [hBt, ← mulVec_mulVec, hMz_w, mulVec_mulVec, hS_inv]
  rw [priorFactorL_def, obsRightSingVec_def, mulVec_smul]
  change (Real.sqrt (μ i * lam j))⁻¹ •
      ((Matrix.fromBlocks U 0 (kronColVec U (M_z *ᵥ ztilde)) (U ⊗ₖ B))ᵀ *ᵥ
        vec2 (gramScalarS W_z z ztilde g_i • x_j) (kronVec x_j w_i)) = _
  rw [Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    ← Matrix.kroneckerMap_transpose, fromBlocks_mulVec_vec2, zero_mulVec, zero_add,
    mulVec_smul, kronRowVec_mulVec_kronVec, kronecker_mulVec_kronVec, hUt_x, hdot_top, hBt_w,
    smul_smul, smul_smul, ← add_smul]
  have htop : gramScalarS W_z z ztilde g_i * Real.sqrt (lam j) +
      gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ ztilde) * Real.sqrt (lam j) =
      Real.sqrt (lam j) * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i) := by rw [gramScalarS_def]; ring
  rw [htop, ← smul_smul, kronVec_smul_left, ← vec2_smul, smul_smul,
    inv_sqrt_mul_mul_sqrt (μ i) (hlam_pos j)]

private lemma vecMulVec_mulVec {α : Type*} [Fintype α] (u v w : α → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext k; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]; rw [mul_comm]

private lemma gram_inner_identity
    {W_z : Matrix (Fin n) (Fin n) ℝ} (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (u v : Fin N → ℝ) :
    ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ u) * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ v) +
        gramVecY z ztilde u ⬝ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde v) =
      u ⬝ᵥ (dataGramMatrix W_z z ztilde *ᵥ v) := by
  let e : Fin N → ℝ := fun _ ↦ 1
  let Zc : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun k ℓ ↦ z ℓ k - ztilde k
  have hZc : ∀ w : Fin N → ℝ, Zc *ᵥ w = gramVecY z ztilde w := fun w ↦ by
    rw [gramVecY_eq_sum]; ext k
    simp only [Zc, mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, mul_comm (w _)]
  have hG : dataGramMatrix W_z z ztilde = vecMulVec e e + Zcᵀ * W_z⁻¹ * Zc :=
    dataGramMatrix_eq_vecMulVec_add W_z z ztilde
  rw [hG, add_mulVec, dotProduct_add]; congr 1
  · rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u e, mul_comm]
  · symm
    rw [← hZc u, ← hZc v, Matrix.mul_assoc, mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]

/-- **Euclidean orthonormality `(Lᵀ Ψ)ᵀ (Lᵀ Ψ) = I_{mN}`** (Appendix B, line 997). -/
theorem transpose_priorFactorL_mul_obsRightSingMat_orthonormal
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hX : IsWeightedEigenbasis W_u M_u X lam)
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    ((priorFactorL M_u X lam W_z M_z ztilde)ᵀ * obsRightSingMat X lam W_z M_z z ztilde Γ μ)ᵀ *
      ((priorFactorL M_u X lam W_z M_z ztilde)ᵀ * obsRightSingMat X lam W_z M_z z ztilde Γ μ) =
      1 := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  have hcol : ∀ i : Fin N, ∀ j : Fin m, (fun idx ↦ (Lᵀ * Ψ) idx (i, j)) =
      Lᵀ *ᵥ obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) := fun i j ↦ by
    ext idx; simp [Ψ, Matrix.mul_apply, mulVec, dotProduct]
  have hSinv_dot : ∀ a b : Fin n → ℝ,
      ((CFC.sqrt W_z)⁻¹ *ᵥ a) ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ b) = a ⬝ᵥ (W_z⁻¹ *ᵥ b) := fun a b ↦ by
    rw [← hWz.invSqrt_def, ← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul,
      hWz.isSymm_invSqrt.eq, hWz.invSqrt_mul_invSqrt, ← dotProduct_mulVec]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  change (fun idx ↦ (Lᵀ * Ψ) idx (i₁, j₁)) ⬝ᵥ (fun idx ↦ (Lᵀ * Ψ) idx (i₂, j₂)) =
    (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) (i₁, j₁) (i₂, j₂)
  rw [hcol i₁ j₁, hcol i₂ j₂,
    priorFactorL_transpose_mulVec_obsRightSingVec hX hWz hMz hMz_unit z ztilde Γ μ i₁ j₁,
    priorFactorL_transpose_mulVec_obsRightSingVec hX hWz hMz hMz_unit z ztilde Γ μ i₂ j₂,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_vec2,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_kronVec, hSinv_dot]
  have hsingle : (Pi.single j₁ (1 : ℝ) : Fin m → ℝ) ⬝ᵥ Pi.single j₂ 1 =
      if j₁ = j₂ then 1 else 0 := by by_cases hjj : j₁ = j₂ <;> simp [hjj, dotProduct_single]
  rw [hsingle]; by_cases hjj : j₁ = j₂
  · subst hjj; simp only [↓reduceIte, mul_one, one_mul]; rw [gram_inner_identity]
    let g₁ : Fin N → ℝ := fun r ↦ Γ r i₁; let g₂ : Fin N → ℝ := fun r ↦ Γ r i₂
    have hg₂_eq : g₂ = Γ *ᵥ Pi.single i₂ 1 := by
      ext r; simp [g₂, mulVec, dotProduct, Pi.single_apply]
    have hGg₂ : dataGramMatrix W_z z ztilde *ᵥ g₂ = μ i₂ • g₂ := by
      rw [hg₂_eq, mulVec_mulVec, hΓ.mul_eq, ← mulVec_mulVec]
      ext r; simp [mulVec, dotProduct, diagonal_apply, Pi.single_apply, mul_comm (μ i₂)]
    have hg_dot : g₁ ⬝ᵥ g₂ = if i₁ = i₂ then 1 else 0 := by
      simpa [g₁, g₂, Matrix.mul_apply, dotProduct, Matrix.one_apply] using
        congr_fun (congr_fun hΓ.transpose_mul_self i₁) i₂
    change (Real.sqrt (μ i₁))⁻¹ * ((Real.sqrt (μ i₂))⁻¹ *
      (g₁ ⬝ᵥ (dataGramMatrix W_z z ztilde *ᵥ g₂))) = _
    rw [hGg₂, dotProduct_smul, smul_eq_mul, hg_dot]; by_cases hii : i₁ = i₂
    · subst hii; have hpos : 0 < μ i₁ := hΓ.pos i₁
      simp only [↓reduceIte, mul_one, Matrix.one_apply_eq]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']; exact (Real.sq_sqrt hpos.le).symm
    · simp [hii]
  · simp [hjj]

/-- **`W_θ`-weighted orthonormality `Ψᵀ W_θ Ψ = I_{mN}`** (Appendix B, lines 924 and 997). -/
theorem obsRightSingMat_weighted_orthonormal
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hX : IsWeightedEigenbasis W_u M_u X lam)
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    (obsRightSingMat X lam W_z M_z z ztilde Γ μ)ᵀ * priorPrecision W_u W_z M_z ztilde *
        obsRightSingMat X lam W_z M_z z ztilde Γ μ = 1 := by
  rw [← priorFactorL_mul_transpose hX hWz.posSemidef hMz ztilde]
  simpa only [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc] using
    transpose_priorFactorL_mul_obsRightSingMat_orthonormal hX hWz hMz hMz_unit hΓ

private lemma sum_gram_mul_dotProduct_ones {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : Γ * Γᵀ = 1) (ℓ : Fin N) :
    ∑ i : Fin N, Γ ℓ i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun s ↦ Γ s i) = 1 := by
  have hrow : ∀ s : Fin N, ∑ i : Fin N, Γ ℓ i * Γ s i = (Γ * Γᵀ) ℓ s := fun s ↦ by
    simp [Matrix.mul_apply]
  calc ∑ i : Fin N, Γ ℓ i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun s ↦ Γ s i)
      = ∑ s : Fin N, ∑ i : Fin N, Γ ℓ i * Γ s i := by
          simp only [dotProduct, one_mul, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ s : Fin N, (Γ * Γᵀ) ℓ s := Finset.sum_congr rfl fun s _ ↦ hrow s
    _ = 1 := by rw [hΓ]; simp [Matrix.one_apply]

private lemma sum_gram_smul_gramVecY {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : Γ * Γᵀ = 1) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (ℓ : Fin N) :
    ∑ i : Fin N, Γ ℓ i • gramVecY z ztilde (fun s ↦ Γ s i) = z ℓ - ztilde := by
  have hrow : ∀ s : Fin N, ∑ i : Fin N, Γ ℓ i * Γ s i = (Γ * Γᵀ) ℓ s := fun s ↦ by
    simp [Matrix.mul_apply]
  ext k; simp only [gramVecY_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ s : Fin N, (∑ i : Fin N, Γ ℓ i * (Γ s i * (z s - ztilde) k)) =
      (Γ * Γᵀ) ℓ s * (z s - ztilde) k := fun s ↦ by
    rw [← hrow s, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsum, hΓ]; simp [Matrix.one_apply]

/-- **Thin weighted GSVD of `obsMatrix`** (Appendix B, line 924):
`A = Ξ * diagonal Φ * Ψᵀ * W_θ`. -/
theorem obsMatrix_eq_gsvd
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    obsMatrix (m := m) M_z z = obsLeftSingMat Γ X * diagonal (obsSingDiag μ lam) *
      (obsRightSingMat X lam W_z M_z z ztilde Γ μ)ᵀ * priorPrecision W_u W_z M_z ztilde := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let LInv := priorFactorLInv X lam W_z M_z ztilde
  let Ξ := obsLeftSingMat Γ X
  let Φ := obsSingDiag μ lam
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  have hLinvT_LT : LInvᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, priorFactorL_mul_priorFactorLInv hX hWz hMz_unit ztilde,
      transpose_one]
  have hcore : obsMatrix (m := m) M_z z * LInvᵀ = Ξ * diagonal Φ * (Lᵀ * Ψ)ᵀ := by
    have hcancel : ∀ i : Fin N, ∀ j : Fin m,
        Φ (i, j) * (Real.sqrt (μ i))⁻¹ = (Real.sqrt (lam j))⁻¹ := fun i j ↦ by
      dsimp only [Φ, obsSingDiag]; have hμ_pos : 0 < μ i := hΓ.pos i
      rw [Real.sqrt_div hμ_pos.le, div_eq_mul_inv, mul_comm (Real.sqrt (μ i)), mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hμ_pos).ne', mul_one]
    have hcol : ∀ i : Fin N, ∀ j : Fin m, ∀ idx : ThetaIdx m n,
        (Lᵀ * Ψ) idx (i, j) = ((Real.sqrt (μ i))⁻¹ •
          vec2 (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun s ↦ Γ s i)) • Pi.single j 1)
            (kronVec (Pi.single j 1)
              ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun s ↦ Γ s i)))) idx := fun i j idx ↦ by
      rw [← priorFactorL_transpose_mulVec_obsRightSingVec hX hWz hMz hMz_unit z ztilde Γ μ i j]
      simp [L, Ψ, Matrix.mul_apply, mulVec, dotProduct]
    ext ⟨ℓ, r⟩ idx
    have hlhs : (obsMatrix (m := m) M_z z * LInvᵀ) (ℓ, r) idx =
        (discrepancyMatrix (m := m) M_z (z ℓ) * LInvᵀ) r idx := by simp [Matrix.mul_apply]
    rw [hlhs, discrepancyMatrix_mul_priorFactorLInv_transpose hWz hMz hMz_unit ztilde (z ℓ),
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_diagonal, Ξ, obsLeftSingMat_def, kroneckerMap_apply, transpose_apply,
      hcol]
    rcases idx with j₀ | ⟨j₀, k₀⟩
    · simp only [Matrix.fromCols_apply_inl, Matrix.mul_diagonal, Pi.smul_apply, vec2_inl,
        smul_eq_mul, Pi.single_apply]
      have hinner : ∀ i : Fin N, (∑ j : Fin m, Γ ℓ i * X r j * Φ (i, j) *
          ((Real.sqrt (μ i))⁻¹ * (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun s ↦ Γ s i) *
            if j₀ = j then 1 else 0))) =
          (X r j₀ * (Real.sqrt (lam j₀))⁻¹) *
            (Γ ℓ i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun s ↦ Γ s i)) := fun i ↦ by
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte, mul_one]
          linear_combination
            X r j₀ * Γ ℓ i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun s ↦ Γ s i) * hcancel i j₀
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum,
        sum_gram_mul_dotProduct_ones hΓ.mul_transpose_self, mul_one]
    · simp only [Matrix.fromCols_apply_inr, kronRowVec_apply, Matrix.mul_diagonal, Pi.smul_apply,
        vec2_inr, kronVec_apply, smul_eq_mul, Pi.single_apply]
      have hinner : ∀ i : Fin N, (∑ j : Fin m, Γ ℓ i * X r j * Φ (i, j) *
          ((Real.sqrt (μ i))⁻¹ * ((if j₀ = j then 1 else 0) *
            ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun s ↦ Γ s i)) k₀))) =
          (X r j₀ * (Real.sqrt (lam j₀))⁻¹) *
            (Γ ℓ i * ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun s ↦ Γ s i)) k₀) := fun i ↦ by
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte, one_mul]
          linear_combination X r j₀ * Γ ℓ i *
            ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun s ↦ Γ s i)) k₀ * hcancel i j₀
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hvec_sum :
          ∑ i : Fin N, Γ ℓ i * ((CFC.sqrt W_z)⁻¹ *ᵥ gramVecY z ztilde (fun s ↦ Γ s i)) k₀ =
            ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) k₀ := by
        rw [← sum_gram_smul_gramVecY hΓ.mul_transpose_self z ztilde ℓ, mulVec_sum]
        simp [Finset.sum_apply, mulVec_smul]
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum, hvec_sum]
  calc obsMatrix (m := m) M_z z
      = (obsMatrix (m := m) M_z z * LInvᵀ) * Lᵀ := by
          rw [Matrix.mul_assoc, hLinvT_LT, Matrix.mul_one]
    _ = Ξ * diagonal Φ * Ψᵀ * (L * Lᵀ) := by
          rw [hcore]; simp only [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Ξ * diagonal Φ * Ψᵀ * priorPrecision W_u W_z M_z ztilde := by
          rw [priorFactorL_mul_transpose hX hWz.posSemidef hMz ztilde]

end GSVDIdentities

/-! ### 3. Posterior Precision, Covariance Factorizations, and Theorem 4.1 -/

section PosteriorCovAndMean

variable {m n N : ℕ}

/-- Explicit matrix inverse `(priorFactorL M_u X lam W_z M_z ztilde)⁻¹ = priorFactorLInv ...`. -/
theorem priorFactorL_inv_eq
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    (priorFactorL M_u X lam W_z M_z ztilde)⁻¹ = priorFactorLInv X lam W_z M_z ztilde :=
  Matrix.inv_eq_right_inv (priorFactorL_mul_priorFactorLInv hX hWz hMz ztilde)

/-- **Factored posterior precision** `Σ⁻¹ = α_d⁻¹ (L C Lᵀ)` (`\eqref{eqn:sigma_inv_factor}`). -/
theorem posteriorPrecision_eq_factor
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hα : 0 < α_d)
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    posteriorPrecision α_d W_u M_u W_z M_z z ztilde =
      α_d⁻¹ • (priorFactorL M_u X lam W_z M_z ztilde *
        posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ *
        (priorFactorL M_u X lam W_z M_z ztilde)ᵀ) := by
  obtain ⟨hXM, -, -⟩ := isWeightedEigenbasis_iff.mp hX
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ξ := obsLeftSingMat Γ X; let Φ := obsSingDiag μ lam
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  have hLLt : L * Lᵀ = priorPrecision W_u W_z M_z ztilde :=
    priorFactorL_mul_transpose hX hWz.posSemidef hMz ztilde
  have hA : obsMatrix (m := m) M_z z = Ξ * diagonal Φ * Ψᵀ * (L * Lᵀ) := by
    rw [hLLt]; exact obsMatrix_eq_gsvd hX hWz hMz hMz_unit hΓ
  have hΞ_orth : Ξᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * Ξ = 1 :=
    obsLeftSingMat_weighted_orthonormal hΓ.transpose_mul_self hXM
  have hΦ_sq : diagonal Φ * diagonal Φ = diagonal (fun ij ↦ Φ ij ^ 2) := by
    rw [diagonal_mul_diagonal]; congr 1; ext ij; ring
  have hquad : (obsMatrix (m := m) M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) *
      obsMatrix (m := m) M_z z = L * (Lᵀ * Ψ * diagonal (fun ij ↦ Φ ij ^ 2) * Ψᵀ * L) * Lᵀ := by
    rw [hA]
    calc (Ξ * diagonal Φ * Ψᵀ * (L * Lᵀ))ᵀ *
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * (Ξ * diagonal Φ * Ψᵀ * (L * Lᵀ))
        = L * Lᵀ * Ψ * diagonal Φ * (Ξᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * Ξ) *
            diagonal Φ * Ψᵀ * L * Lᵀ := by
            simp only [Matrix.transpose_mul, transpose_transpose, diagonal_transpose,
              Matrix.mul_assoc]
      _ = L * (Lᵀ * Ψ * diagonal (fun ij ↦ Φ ij ^ 2) * Ψᵀ * L) * Lᵀ := by
            rw [hΞ_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (diagonal Φ), hΦ_sq]
  rw [posteriorPrecision_def, ← hLLt, hquad, posteriorMatC_def]
  change L * Lᵀ + α_d⁻¹ • (L * (Lᵀ * Ψ * diagonal (fun ij ↦ Φ ij ^ 2) * Ψᵀ * L) * Lᵀ) =
    α_d⁻¹ • (L * (α_d • 1 + Lᵀ * Ψ * diagonal (fun ij ↦ Φ ij ^ 2) * Ψᵀ * L) * Lᵀ)
  rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

/-- **Woodbury inverse of `posteriorMatC`** (Appendix B, line 976):
`C⁻¹ = α_d⁻¹ • (I - Lᵀ Ψ D Ψᵀ L)`. -/
theorem posteriorMatC_inv_eq
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hα : 0 < α_d)
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    (posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ)⁻¹ =
      α_d⁻¹ • (1 - (priorFactorL M_u X lam W_z M_z ztilde)ᵀ *
        obsRightSingMat X lam W_z M_z z ztilde Γ μ * diagonal (posteriorDiagD α_d μ lam) *
        (obsRightSingMat X lam W_z M_z z ztilde Γ μ)ᵀ *
        priorFactorL M_u X lam W_z M_z ztilde) := by
  obtain ⟨-, -, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ
  let U := Lᵀ * Ψ; let Φ2 : Fin N × Fin m → ℝ := fun ij ↦ obsSingDiag μ lam ij ^ 2
  let D := posteriorDiagD α_d μ lam
  have hUtU : Uᵀ * U = 1 :=
    transpose_priorFactorL_mul_obsRightSingMat_orthonormal hX hWz hMz hMz_unit hΓ
  have hUt : Uᵀ = Ψᵀ * L := by simp [U, Matrix.transpose_mul]
  have hC : posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ = α_d • 1 + U * diagonal Φ2 * Uᵀ := by
    rw [posteriorMatC_def, hUt]; dsimp only [L, Ψ, U, Φ2]; simp only [Matrix.mul_assoc]
  have hdiag_cancel : -(α_d • diagonal D) + diagonal Φ2 - diagonal Φ2 * diagonal D = 0 := by
    rw [diagonal_mul_diagonal]; ext a b; by_cases hab : a = b
    · subst hab; rcases a with ⟨i, j⟩
      have hμ : 0 < μ i := hΓ.pos i; have hlam : 0 < lam j := hlam_pos j
      have hΦ2 : Φ2 (i, j) = μ i / lam j := Real.sq_sqrt (div_nonneg hμ.le hlam.le)
      have hden : μ i + α_d * lam j ≠ 0 := by positivity
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        diagonal_apply_eq, Matrix.zero_apply, smul_eq_mul, hΦ2, D, posteriorDiagD_def]
      field_simp [hlam.ne', hden]; ring
    · simp [hab]
  refine Matrix.inv_eq_right_inv ?_; rw [hC]
  change (α_d • 1 + U * diagonal Φ2 * Uᵀ) * (α_d⁻¹ • (1 - U * diagonal D * Ψᵀ * L)) = 1
  have hU_rhs : U * diagonal D * Ψᵀ * L = U * diagonal D * Uᵀ := by
    rw [hUt]; simp only [Matrix.mul_assoc]
  rw [hU_rhs, Matrix.mul_smul]
  have hexpand : (α_d • 1 + U * diagonal Φ2 * Uᵀ) * (1 - U * diagonal D * Uᵀ) =
      α_d • 1 + U * (-(α_d • diagonal D) + diagonal Φ2 - diagonal Φ2 * diagonal D) * Uᵀ := by
    have h4 : (U * diagonal Φ2 * Uᵀ) * (U * diagonal D * Uᵀ) =
        U * (diagonal Φ2 * diagonal D) * Uᵀ := by
      calc (U * diagonal Φ2 * Uᵀ) * (U * diagonal D * Uᵀ)
          = U * diagonal Φ2 * (Uᵀ * U) * diagonal D * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal Φ2 * diagonal D) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, h4]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]; abel
  rw [hexpand, hdiag_cancel, Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_smul,
    inv_mul_cancel₀ hα.ne', one_smul]

/-- **Factored posterior covariance** `Σ = α_d (L⁻ᵀ C⁻¹ L⁻¹)` (`\eqref{eqn:sigma_factors}`). -/
theorem posteriorCov_eq_factor
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hα : 0 < α_d)
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    posteriorCov α_d W_u M_u W_z M_z z ztilde =
      α_d • (((priorFactorL M_u X lam W_z M_z ztilde)⁻¹)ᵀ *
        (posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ)⁻¹ *
        (priorFactorL M_u X lam W_z M_z ztilde)⁻¹) := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let C := posteriorMatC α_d M_u X lam W_z M_z z ztilde Γ μ
  have hL_det : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_priorFactorL hX hWz hMz_unit ztilde)
  have hP_pos : (posteriorPrecision α_d W_u M_u W_z M_z z ztilde).PosDef :=
    posDef_posteriorPrecision hα hX.posDef_left hX.posDef_right.posSemidef hWz hMz hMz_unit
      z ztilde
  have hP_fac : posteriorPrecision α_d W_u M_u W_z M_z z ztilde = α_d⁻¹ • (L * C * Lᵀ) :=
    posteriorPrecision_eq_factor hα hX hWz hMz hMz_unit hΓ
  have hC_det : IsUnit C.det := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hP_pos.isUnit
    rw [hP_fac, Matrix.det_smul, det_mul, det_mul, det_transpose] at hdet
    exact IsUnit.of_mul_eq_one
      ((α_d⁻¹ ^ Fintype.card (ThetaIdx m n) * L.det * L.det) * hdet.unit⁻¹)
      (by have hu := hdet.mul_val_inv; linear_combination hu)
  have hLT_inv : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL_det, transpose_one]
  rw [posteriorCov_def]; refine Matrix.inv_eq_right_inv ?_; rw [hP_fac]
  calc (α_d⁻¹ • (L * C * Lᵀ)) * (α_d • ((L⁻¹)ᵀ * C⁻¹ * L⁻¹))
      = (α_d⁻¹ * α_d) • (L * C * (Lᵀ * (L⁻¹)ᵀ) * C⁻¹ * L⁻¹) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = L * (C * C⁻¹) * L⁻¹ := by
          rw [inv_mul_cancel₀ hα.ne', one_smul, hLT_inv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv C hC_det, Matrix.mul_one, Matrix.mul_nonsing_inv L hL_det]

/-- **Woodbury posterior covariance update** `Σ = W_θ⁻¹ - Ψ D Ψᵀ` (`\eqref{eqn:Sigma}`). -/
theorem posteriorCov_eq_sub
    {α_d : ℝ} {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} (hα : 0 < α_d)
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hWz : W_z.PosDef) (hMz : M_z.IsSymm)
    (hMz_unit : IsUnit M_z) (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) :
    posteriorCov α_d W_u M_u W_z M_z z ztilde =
      (priorPrecision W_u W_z M_z ztilde)⁻¹ -
        obsRightSingMat X lam W_z M_z z ztilde Γ μ * diagonal (posteriorDiagD α_d μ lam) *
          (obsRightSingMat X lam W_z M_z z ztilde Γ μ)ᵀ := by
  let L := priorFactorL M_u X lam W_z M_z ztilde
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ; let D := posteriorDiagD α_d μ lam
  have hLinv : L⁻¹ = priorFactorLInv X lam W_z M_z ztilde :=
    priorFactorL_inv_eq hX hWz hMz_unit ztilde
  have hLLinv : L * L⁻¹ = 1 := by
    rw [hLinv]; exact priorFactorL_mul_priorFactorLInv hX hWz hMz_unit ztilde
  have hLinvT_LT : (L⁻¹)ᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hLLinv, transpose_one]
  have hW_inv : (L⁻¹)ᵀ * L⁻¹ = (priorPrecision W_u W_z M_z ztilde)⁻¹ := by
    rw [hLinv, priorPrecision_inv_eq hX hWz hMz hMz_unit ztilde]
  rw [posteriorCov_eq_factor hα hX hWz hMz hMz_unit hΓ,
    posteriorMatC_inv_eq hα hX hWz hMz hMz_unit hΓ,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  calc (L⁻¹)ᵀ * (1 - Lᵀ * Ψ * diagonal D * Ψᵀ * L) * L⁻¹
      = (L⁻¹)ᵀ * L⁻¹ - ((L⁻¹)ᵀ * Lᵀ) * Ψ * diagonal D * Ψᵀ * (L * L⁻¹) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (priorPrecision W_u W_z M_z ztilde)⁻¹ - Ψ * diagonal D * Ψᵀ := by
          rw [hW_inv, hLinvT_LT, hLLinv, Matrix.one_mul, Matrix.mul_one]

/-- Spectral inverse `(α_d • W_u + μ_i • M_u)⁻¹ = X * diagonal (α_d * lam + μ_i)⁻¹ * Xᵀ`. -/
theorem IsWeightedEigenbasis.shifted_inv_eq
    {W_u M_u X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {α_d μ_i : ℝ}
    (hX : IsWeightedEigenbasis W_u M_u X lam) (hα : 0 < α_d) (hμ : 0 ≤ μ_i) :
    (α_d • W_u + μ_i • M_u)⁻¹ = X * diagonal (fun j ↦ (α_d * lam j + μ_i)⁻¹) * Xᵀ := by
  obtain ⟨hXM, hXW, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXtSX : Xᵀ * (α_d • W_u + μ_i • M_u) * X = diagonal (fun j ↦ α_d * lam j + μ_i) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hXW, hXM]; ext a b; by_cases hab : a = b <;> simp [hab]
  have hdiag : diagonal (fun j ↦ (α_d * lam j + μ_i)⁻¹) *
      diagonal (fun j ↦ α_d * lam j + μ_i) = 1 := by
    rw [diagonal_mul_diagonal]; ext a b; by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (by linarith [mul_pos hα (hlam_pos a)] :
        α_d * lam a + μ_i ≠ 0)]
    · simp [hab]
  refine Matrix.inv_eq_left_inv ?_
  calc (X * diagonal (fun j ↦ (α_d * lam j + μ_i)⁻¹) * Xᵀ) * (α_d • W_u + μ_i • M_u)
      = X * (diagonal (fun j ↦ (α_d * lam j + μ_i)⁻¹) *
          (Xᵀ * (α_d • W_u + μ_i • M_u) * X)) * X⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX_det, Matrix.mul_one]
    _ = 1 := by rw [hXtSX, hdiag, Matrix.mul_one, Matrix.mul_nonsing_inv X hX_det]

private lemma mul_diagonal_mul_transpose_mulVec
    (X : Matrix (Fin m) (Fin m) ℝ) (c w : Fin m → ℝ) :
    (X * diagonal c * Xᵀ) *ᵥ w = ∑ j : Fin m, (c j * ((fun k ↦ X k j) ⬝ᵥ w)) • fun k ↦ X k j := by
  ext r; rw [← mulVec_mulVec]
  simp only [mulVec, dotProduct, Matrix.mul_diagonal, transpose_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma priorPrecision_inv_mulVec_discrepancy_transpose
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde z_ℓ : Fin n → ℝ) (w : Fin m → ℝ) :
    (priorPrecision W_u W_z M_z ztilde)⁻¹ *ᵥ ((discrepancyMatrix M_z z_ℓ)ᵀ *ᵥ w) =
      vec2 (meanScalarA W_z ztilde z_ℓ • (W_u⁻¹ *ᵥ w))
        (kronVec (W_u⁻¹ *ᵥ w) (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde)))) := by
  let u_ℓ := W_u⁻¹ *ᵥ w; let v_ℓ := M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde))
  let a_ℓ := meanScalarA W_z ztilde z_ℓ; let ans := vec2 (a_ℓ • u_ℓ) (kronVec u_ℓ v_ℓ)
  have hWu_det : IsUnit W_u.det := (Matrix.isUnit_iff_isUnit_det W_u).mp hWu.isUnit
  have hWz_det : IsUnit W_z.det := (Matrix.isUnit_iff_isUnit_det W_z).mp hWz.isUnit
  have hMz_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz_unit
  have hW_det : IsUnit (priorPrecision W_u W_z M_z ztilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_priorPrecision hWu hWz hMz hMz_unit ztilde).isUnit
  have hWu_u : W_u *ᵥ u_ℓ = w := by
    dsimp only [u_ℓ]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv W_u hWu_det, one_mulVec]
  have hMz_v : M_z *ᵥ v_ℓ = W_z⁻¹ *ᵥ (z_ℓ - ztilde) := by
    dsimp only [v_ℓ]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv M_z hMz_det, one_mulVec]
  have hdot : ztilde ⬝ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde)) = 1 - a_ℓ := by
    dsimp only [a_ℓ]; rw [meanScalarA_def]; ring
  have hdot_v : (ztilde ᵥ* M_z) ⬝ᵥ v_ℓ = 1 - a_ℓ := by rw [← dotProduct_mulVec, hMz_v, hdot]
  have hbot_z : a_ℓ • (M_z *ᵥ ztilde) + (M_z * (W_z + vecMulVec ztilde ztilde) * M_z) *ᵥ v_ℓ =
      z_ℓ ᵥ* M_z := by
    calc a_ℓ • (M_z *ᵥ ztilde) + (M_z * (W_z + vecMulVec ztilde ztilde) * M_z) *ᵥ v_ℓ
        = a_ℓ • (M_z *ᵥ ztilde) +
            M_z *ᵥ (W_z *ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde)) + (1 - a_ℓ) • ztilde) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hMz_v, add_mulVec,
              vecMulVec_mulVec, hdot]
      _ = M_z *ᵥ z_ℓ := by
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv W_z hWz_det, one_mulVec,
              ← mulVec_smul, ← mulVec_add]
            congr 1; ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      _ = z_ℓ ᵥ* M_z := by rw [← mulVec_transpose, hMz.eq]
  have hmul : priorPrecision W_u W_z M_z ztilde *ᵥ ans = (discrepancyMatrix M_z z_ℓ)ᵀ *ᵥ w := by
    rw [priorPrecision_def]; dsimp only [ans]
    rw [fromBlocks_mulVec_vec2, mulVec_smul, kronRowVec_mulVec_kronVec, hWu_u, hdot_v,
      ← add_smul, add_sub_cancel, one_smul, mulVec_smul, kronColVec_mulVec,
      kronecker_mulVec_kronVec, hWu_u, ← kronVec_smul_right, ← kronVec_add_right, hbot_z]
    ext (r | ⟨r, k⟩) <;> simp [discrepancyMatrix_def, mulVec, dotProduct, Matrix.one_apply,
      mul_comm]
  change _ = ans; rw [← hmul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hW_det, one_mulVec]

/-- **Theorem 4.1**: Kronecker-sum closed-form expression for the
Bayesian posterior mean `θ̄` using `O(N)` solves on `ℝ^m` and `ℝ^n`. -/
theorem posteriorMeanVec_eq_posteriorMeanFormula
    {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (hα : 0 < α_d) (hWu : W_u.PosDef) (hMu : M_u.PosDef) (hWz : W_z.PosDef)
    (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (hΓ : IsGramEigenbasis (dataGramMatrix W_z z ztilde) Γ μ) (d : Fin N × Fin m → ℝ) :
    posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d =
      posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d := by
  obtain ⟨X, lam, hX⟩ := exists_isWeightedEigenbasis hWu hMu
  obtain ⟨hXM, -, hlam_pos⟩ := isWeightedEigenbasis_iff.mp hX
  let Ψ := obsRightSingMat X lam W_z M_z z ztilde Γ μ; let D := posteriorDiagD α_d μ lam
  have hMz_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz_unit
  have hWz_symm : W_z.IsSymm := hWz.isHermitian.isSymm
  have hWz_inv_symm : (W_z⁻¹).IsSymm := hWz.inv.isHermitian.isSymm
  have hrhs_vec : ((obsMatrix (m := m) M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u)) *ᵥ d =
      ∑ ℓ : Fin N, (discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ (M_u *ᵥ fun r ↦ d (ℓ, r)) := by
    rw [← mulVec_mulVec]
    have hMu_d : (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) *ᵥ d) =
        fun ℓs ↦ (M_u *ᵥ fun r ↦ d (ℓs.1, r)) ℓs.2 := by
      ext ⟨ℓ, s⟩; simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
        Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ℓ]
      · simp
      · intro ℓ' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    rw [hMu_d]; ext idx; simp only [mulVec, dotProduct, transpose_apply, obsMatrix_apply,
      Fintype.sum_prod_type, Finset.sum_apply]
  have hsub_term : ∀ ℓ : Fin N,
      (Ψ * diagonal D * Ψᵀ) *ᵥ ((discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ (M_u *ᵥ fun r ↦ d (ℓ, r))) =
        ∑ i : Fin N, let g_i : Fin N → ℝ := fun r ↦ Γ r i
          let u_iℓ := shiftedDataU α_d (μ i) W_u M_u (precondDataU W_u M_u (fun r ↦ d (ℓ, r)))
          meanScalarB W_z z ztilde (z ℓ) g_i • vec2 (gramScalarS W_z z ztilde g_i • u_iℓ)
            (kronVec u_iℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i))) := fun ℓ ↦ by
    let w_ℓ : Fin m → ℝ := M_u *ᵥ fun r ↦ d (ℓ, r)
    have hψ_dot : ∀ i : Fin N, ∀ j : Fin m,
        obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) ⬝ᵥ
            ((discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ w_ℓ) =
          (Real.sqrt (μ i * lam j))⁻¹ * meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) *
            ((fun k ↦ X k j) ⬝ᵥ w_ℓ) := fun i j ↦ by
      let g_i : Fin N → ℝ := fun r ↦ Γ r i; let y_i : Fin n → ℝ := gramVecY z ztilde g_i
      have hdot_adj : obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) ⬝ᵥ
          ((discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ w_ℓ) =
          discrepancy M_z (z ℓ) (obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j)) ⬝ᵥ w_ℓ := by
        rw [dotProduct_mulVec, vecMul_transpose, discrepancy_def]
      have hMz_y : (z ℓ ᵥ* M_z) ⬝ᵥ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ y_i)) = z ℓ ⬝ᵥ (W_z⁻¹ *ᵥ y_i) := by
        rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv M_z hMz_det, one_mulVec]
      have hy_symm : y_i ⬝ᵥ (W_z⁻¹ *ᵥ ztilde) = ztilde ⬝ᵥ (W_z⁻¹ *ᵥ y_i) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hWz_inv_symm.eq, dotProduct_comm]
      have hb_eq : gramScalarS W_z z ztilde g_i + z ℓ ⬝ᵥ (W_z⁻¹ *ᵥ y_i) =
          meanScalarB W_z z ztilde (z ℓ) g_i := by
        rw [gramScalarS_def, hy_symm, meanScalarB_eq hWz_symm, sub_dotProduct]; ring
      rw [hdot_adj, obsRightSingVec_def, discrepancy_smul_right, discrepancy_vec2_kronVec, hMz_y,
        ← add_smul, hb_eq, smul_smul, smul_dotProduct, smul_eq_mul]
    have hshift_u : ∀ i : Fin N,
        shiftedDataU α_d (μ i) W_u M_u (precondDataU W_u M_u (fun r ↦ d (ℓ, r))) =
          ∑ j : Fin m, ((lam j * (α_d * lam j + μ i))⁻¹ * ((fun k ↦ X k j) ⬝ᵥ w_ℓ)) •
            (fun k ↦ X k j) := fun i ↦ by
      have hmat : (α_d • W_u + μ i • M_u)⁻¹ * M_u * W_u⁻¹ =
          X * diagonal (fun j ↦ (lam j * (α_d * lam j + μ i))⁻¹) * Xᵀ := by
        rw [hX.shifted_inv_eq hα (hΓ.pos i).le, hX.inv_eq]
        calc (X * diagonal (fun j ↦ (α_d * lam j + μ i)⁻¹) * Xᵀ) * M_u *
                (X * diagonal lam⁻¹ * Xᵀ)
            = X * diagonal (fun j ↦ (α_d * lam j + μ i)⁻¹) *
                (Xᵀ * M_u * X) * diagonal lam⁻¹ * Xᵀ := by simp only [Matrix.mul_assoc]
          _ = X * (diagonal (fun j ↦ (α_d * lam j + μ i)⁻¹) * diagonal lam⁻¹) * Xᵀ := by
                rw [hXM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = X * diagonal (fun j ↦ (lam j * (α_d * lam j + μ i))⁻¹) * Xᵀ := by
                rw [diagonal_mul_diagonal]
                congr 3; ext j; simp only [Pi.inv_apply, ← mul_inv]; congr 1; ring
      rw [shiftedDataU_def, precondDataU_def]
      change (α_d • W_u + μ i • M_u)⁻¹ *ᵥ (M_u *ᵥ (W_u⁻¹ *ᵥ w_ℓ)) = _
      rw [mulVec_mulVec, mulVec_mulVec, hmat, mul_diagonal_mul_transpose_mulVec]
    have hexpand : (Ψ * diagonal D * Ψᵀ) *ᵥ ((discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ w_ℓ) =
        ∑ i : Fin N, ∑ j : Fin m, (D (i, j) * (obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) ⬝ᵥ
          ((discrepancyMatrix M_z (z ℓ))ᵀ *ᵥ w_ℓ))) •
            obsRightSingVec X lam W_z M_z z ztilde Γ μ (i, j) := by
      ext idx; rw [← mulVec_mulVec]
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_diagonal, Ψ,
        obsRightSingMat_apply, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexpand]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hscalar : ∀ j : Fin m, D (i, j) * ((Real.sqrt (μ i * lam j))⁻¹ *
        meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) * ((fun k ↦ X k j) ⬝ᵥ w_ℓ)) *
        (Real.sqrt (μ i * lam j))⁻¹ = meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) *
          ((lam j * (α_d * lam j + μ i))⁻¹ * ((fun k ↦ X k j) ⬝ᵥ w_ℓ)) := fun j ↦ by
      have hμ : 0 < μ i := hΓ.pos i; have hlam : 0 < lam j := hlam_pos j
      have hsq : Real.sqrt (μ i * lam j) ^ 2 = μ i * lam j := Real.sq_sqrt (mul_pos hμ hlam).le
      have hsne : Real.sqrt (μ i * lam j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ hlam)).ne'
      have hden1 : μ i + α_d * lam j ≠ 0 := by positivity
      have hden2 : α_d * lam j + μ i ≠ 0 := by positivity
      dsimp only [D, posteriorDiagD]
      have hd : (μ i / (μ i + α_d * lam j)) * (Real.sqrt (μ i * lam j))⁻¹ *
          (Real.sqrt (μ i * lam j))⁻¹ = (lam j * (α_d * lam j + μ i))⁻¹ := by
        field_simp [hsne, hden1, hden2, hlam.ne']; rw [hsq]; ring
      linear_combination
        (meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) * ((fun k ↦ X k j) ⬝ᵥ w_ℓ)) * hd
    simp_rw [hψ_dot]; conv_lhs => arg 2; ext j; rw [obsRightSingVec_def, smul_smul, hscalar j]
    rw [hshift_u i]; ext (r | ⟨r, k⟩)
    · simp only [Finset.sum_apply, Pi.smul_apply, vec2_inl, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Finset.sum_apply, Pi.smul_apply, vec2_inr, kronVec_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [posteriorMeanVec_def, Matrix.mul_assoc (posteriorCov α_d W_u M_u W_z M_z z ztilde),
    ← mulVec_mulVec, hrhs_vec, posteriorCov_eq_sub hα hX hWz hMz hMz_unit hΓ,
    mulVec_sum, posteriorMeanFormula_def]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sub_mulVec,
    priorPrecision_inv_mulVec_discrepancy_transpose hWu hWz hMz hMz_unit ztilde (z ℓ),
    hsub_term ℓ, precondDataU_def]

end PosteriorCovAndMean

end Papers.arxiv_2402_10957
