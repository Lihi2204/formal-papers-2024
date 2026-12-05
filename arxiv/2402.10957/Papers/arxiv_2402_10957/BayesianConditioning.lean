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

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.Distributions.GaussianSum
public import Papers.arxiv_2402_10957.Defs
public import Papers.arxiv_2402_10957.PriorModel
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Posterior Conditioning and Prior Discrepancy Law (`arXiv:2402.10957`)

Measure-theoretic Bayesian posterior conditioning for the linear-Gaussian discrepancy calibration
problem (Section 4.2), prior discrepancy marginal law at `z̃` (Section 5.2 and Appendix D), and
the Kronecker covariance identity for `A W_θ⁻¹ Aᵀ` (Appendix B).

## Main declarations

- `posteriorPrecision`, `posteriorCov`, `posteriorMeanVec`: Bayesian posterior precision `Σ⁻¹`,
  covariance `Σ`, and mean `θ̄` (`\eqref{eqn:post_mean_product}`).
- `posDef_posteriorPrecision`, `posDef_posteriorCov`: positive definiteness of `Σ⁻¹` and `Σ`.
- `discrepancyMatrix_ztilde_mul_priorPrecision_inv_mul_transpose`,
  `hasLaw_prior_discrepancy_at_ztilde`: prior discrepancy evaluated at `z̃` follows
  `N(0, W_u⁻¹)`.
- `obsMatrix_mul_priorPrecision_inv_mul_transpose`,
  `obsMatrix_mul_priorPrecision_inv_mul_transpose_mul_kronecker`:
  `A W_θ⁻¹ Aᵀ (I_N ⊗ M_u) = G ⊗ (W_u⁻¹ M_u)`.
- `condDistrib_posterior`: regular conditional distribution `condDistrib Θ D_obs P` equals
  `multivariateGaussian θ̄(d) Σ` almost everywhere with respect to `P.map D_obs`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.2 (`Defining the likelihood`): equation `\eqref{eqn:post_mean_product}`.
- Section 5.2 (, line 642) and Appendix D (line 1127):
  prior discrepancy marginal `δ(z̃, Θ) ~ N(0, W_u⁻¹)`.
- Appendix B (line 932): `A W_θ⁻¹ Aᵀ (I_N ⊗ M_u) = G ⊗ (W_u⁻¹ M_u)`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_10957

/-! ### 1. Posterior Precision, Covariance, and Mean Operators -/

section PosteriorOperators

variable {m n N : ℕ}

/-- Posterior precision matrix `Σ⁻¹ = W_θ + α_d⁻¹ Aᵀ (I_N ⊗ M_u) A`
(`\eqref{eqn:post_mean_product}`). -/
def posteriorPrecision (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  priorPrecision W_u W_z M_z ztilde +
    α_d⁻¹ • ((obsMatrix M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * obsMatrix M_z z)

/-- Definitional unfolding of `posteriorPrecision`. -/
theorem posteriorPrecision_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    posteriorPrecision α_d W_u M_u W_z M_z z ztilde =
      priorPrecision W_u W_z M_z ztilde +
        α_d⁻¹ •
          ((obsMatrix M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) * obsMatrix M_z z) := by
  rfl

/-- Posterior covariance matrix `Σ = (W_θ + α_d⁻¹ Aᵀ (I_N ⊗ M_u) A)⁻¹`
(`\eqref{eqn:post_mean_product}`). -/
def posteriorCov (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  (posteriorPrecision α_d W_u M_u W_z M_z z ztilde)⁻¹

/-- Definitional unfolding of `posteriorCov`. -/
theorem posteriorCov_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    posteriorCov α_d W_u M_u W_z M_z z ztilde =
      (posteriorPrecision α_d W_u M_u W_z M_z z ztilde)⁻¹ := by
  rfl

/-- Posterior mean vector `θ̄ = α_d⁻¹ Σ Aᵀ (I_N ⊗ M_u) d` (`\eqref{eqn:post_mean_product}`). -/
def posteriorMeanVec (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (d : Fin N × Fin m → ℝ) : ThetaIdx m n → ℝ :=
  α_d⁻¹ •
    ((posteriorCov α_d W_u M_u W_z M_z z ztilde * (obsMatrix M_z z)ᵀ *
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u)) *ᵥ d)

/-- Definitional unfolding of `posteriorMeanVec`. -/
theorem posteriorMeanVec_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (d : Fin N × Fin m → ℝ) :
    posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d =
      α_d⁻¹ •
        ((posteriorCov α_d W_u M_u W_z M_z z ztilde * (obsMatrix M_z z)ᵀ *
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u)) *ᵥ d) := by
  rfl

/-- Positive definiteness of `(1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u` when `M_u` is positive
definite. -/
theorem posDef_one_kronecker {M_u : Matrix (Fin m) (Fin m) ℝ} (hMu : M_u.PosDef) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u).PosDef :=
  (Matrix.PosDef.one (n := Fin N) (R := ℝ)).kronecker hMu

/-- Inverse of `(1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u` for invertible `M_u`. -/
theorem inv_one_kronecker {M_u : Matrix (Fin m) (Fin m) ℝ} (hMu : IsUnit M_u) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u)⁻¹ =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u⁻¹ := by
  have hdet : IsUnit M_u.det := (Matrix.isUnit_iff_isUnit_det M_u).mp hMu
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv M_u hdet,
    Matrix.one_kronecker_one]

/-- Positive definiteness of `posteriorPrecision` for `α_d > 0` and positive-definite `W_u`, `W_z`,
symmetric invertible `M_z`, and positive-semidefinite `M_u`. -/
theorem posDef_posteriorPrecision {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} (hα : 0 < α_d) (hWu : W_u.PosDef)
    (hMu : M_u.PosSemidef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    (posteriorPrecision α_d W_u M_u W_z M_z z ztilde).PosDef := by
  have hWθ : (priorPrecision W_u W_z M_z ztilde).PosDef :=
    posDef_priorPrecision hWu hWz hMz hMz_unit ztilde
  have hKM : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u).PosSemidef :=
    (Matrix.PosSemidef.one (n := Fin N) (R := ℝ)).kronecker hMu
  have hpsd :
      (α_d⁻¹ •
        ((obsMatrix M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) *
          obsMatrix M_z z)).PosSemidef := by
    have hA :
        ((obsMatrix M_z z)ᴴ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) *
          obsMatrix M_z z).PosSemidef :=
      hKM.conjTranspose_mul_mul_same (obsMatrix M_z z)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hA
    exact hA.smul (inv_nonneg.mpr hα.le)
  rw [posteriorPrecision_def]
  exact hWθ.add_posSemidef hpsd

/-- Positive definiteness of `posteriorCov`. -/
theorem posDef_posteriorCov {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} (hα : 0 < α_d) (hWu : W_u.PosDef)
    (hMu : M_u.PosSemidef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    (posteriorCov α_d W_u M_u W_z M_z z ztilde).PosDef :=
  (posDef_posteriorPrecision hα hWu hMu hWz hMz hMz_unit z ztilde).inv

end PosteriorOperators

/-! ### 2. Prior Discrepancy Covariance and Kronecker Identity for `A W_θ⁻¹ Aᵀ` -/

section PriorDiscrepancyAndKronecker

variable {m n N : ℕ}

/-- Action of a single discrepancy row block `[I_m, I_m ⊗ z_ptᵀ M_z]` on `L⁻ᵀ`. -/
theorem discrepancyMatrix_mul_priorFactorLInv_transpose
    {X : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde z_pt : Fin n → ℝ) :
    discrepancyMatrix (m := m) M_z z_pt * (priorFactorLInv X lam W_z M_z ztilde)ᵀ =
      Matrix.fromCols
        (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹))
        (kronRowVec (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹))
          ((CFC.sqrt W_z)⁻¹ *ᵥ (z_pt - ztilde))) := by
  let Uinv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Xᵀ
  have hUinvT : Uinvᵀ = X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) := by
    simp [Uinv, Matrix.transpose_mul]
  have hSinv_symm : ((CFC.sqrt W_z)⁻¹).IsSymm := by
    rw [← hWz.invSqrt_def]
    exact hWz.posDef_invSqrt.isHermitian.isSymm
  have hMz_inv_symm : (M_z⁻¹).IsSymm := hMz.inv
  have hMz_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz_unit
  have hvec : (z_pt ᵥ* M_z) ᵥ* (M_z⁻¹ * (CFC.sqrt W_z)⁻¹) = (CFC.sqrt W_z)⁻¹ *ᵥ z_pt := by
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M_z hMz_det,
      Matrix.one_mul, ← Matrix.mulVec_transpose, hSinv_symm.eq]
  rw [discrepancyMatrix_def, priorFactorLInv_def]
  change Matrix.fromCols 1 (kronRowVec 1 (z_pt ᵥ* M_z)) *
      (Matrix.fromBlocks Uinv 0 (kronColVec Uinv (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)))
        (Uinv ⊗ₖ ((CFC.sqrt W_z)⁻¹ * M_z⁻¹)))ᵀ = _
  rw [Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    ← Matrix.kroneckerMap_transpose, hUinvT, Matrix.transpose_mul, hMz_inv_symm.eq,
    hSinv_symm.eq]
  ext i (j | ⟨j, k⟩)
  · simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks,
      Matrix.mul_apply, Matrix.one_apply]
  · simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hprod :
        (kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (z_pt ᵥ* M_z) *
          ((X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) ⊗ₖ
            (M_z⁻¹ * (CFC.sqrt W_z)⁻¹))) i (j, k) =
        kronRowVec (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹))
          ((CFC.sqrt W_z)⁻¹ *ᵥ z_pt) i (j, k) := by
      rw [kronRowVec_mul_kronecker, Matrix.one_mul, hvec]
    change kronRowVec (X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹))
        (-((CFC.sqrt W_z)⁻¹ *ᵥ ztilde)) i (j, k) +
      (kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (z_pt ᵥ* M_z) *
        ((X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) ⊗ₖ
          (M_z⁻¹ * (CFC.sqrt W_z)⁻¹))) i (j, k) = _
    rw [hprod]
    simp only [kronRowVec_apply, Pi.neg_apply, mulVec_sub, Pi.sub_apply]
    ring

/-- Cross-covariance identity between `δ(z₁, Θ)` and `δ(z₂, Θ)` under the prior `N(0, W_θ⁻¹)`:
`A(z₁) * W_θ⁻¹ * A(z₂)ᵀ = (1 + (z₁ - z̃)ᵀ W_z⁻¹ (z₂ - z̃)) • W_u⁻¹`. -/
theorem discrepancyMatrix_mul_priorPrecision_inv_mul_transpose
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde z₁ z₂ : Fin n → ℝ) :
    discrepancyMatrix (m := m) M_z z₁ * (priorPrecision W_u W_z M_z ztilde)⁻¹ *
        (discrepancyMatrix (m := m) M_z z₂)ᵀ =
      (1 + (z₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z₂ - ztilde))) • W_u⁻¹ := by
  obtain ⟨X, lam, hX⟩ := exists_isWeightedEigenbasis hWu (Matrix.PosDef.one (n := Fin m) (R := ℝ))
  have hX' := isWeightedEigenbasis_iff.mp hX
  let R : Matrix (Fin m) (Fin m) ℝ := X * diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)
  have hRRt : R * Rᵀ = W_u⁻¹ := by
    have hsq : diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) *
        diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) = diagonal lam⁻¹ := by
      rw [diagonal_mul_diagonal]
      congr 1; ext j
      rw [← mul_inv, Real.mul_self_sqrt (hX'.2.2 j).le, Pi.inv_apply]
    calc R * Rᵀ
      _ = X * (diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) *
            diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) * Xᵀ := by
          dsimp only [R]
          rw [Matrix.transpose_mul, diagonal_transpose]
          simp only [Matrix.mul_assoc]
      _ = X * diagonal lam⁻¹ * Xᵀ := by rw [hsq]
      _ = W_u⁻¹ := hX.inv_eq.symm
  have hdot :
      ((CFC.sqrt W_z)⁻¹ *ᵥ (z₁ - ztilde)) ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z₂ - ztilde)) =
        (z₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z₂ - ztilde)) := by
    have hSinv : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
    have hSinv_symm : (hWz.invSqrt)ᵀ = hWz.invSqrt := hWz.isSymm_invSqrt.eq
    rw [hSinv, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hSinv_symm, hWz.invSqrt_mul_invSqrt, ← Matrix.dotProduct_mulVec]
  calc discrepancyMatrix (m := m) M_z z₁ * (priorPrecision W_u W_z M_z ztilde)⁻¹ *
        (discrepancyMatrix (m := m) M_z z₂)ᵀ
    _ = (discrepancyMatrix (m := m) M_z z₁ * (priorFactorLInv X lam W_z M_z ztilde)ᵀ) *
          (discrepancyMatrix (m := m) M_z z₂ * (priorFactorLInv X lam W_z M_z ztilde)ᵀ)ᵀ := by
        rw [priorPrecision_inv_eq hX hWz hMz hMz_unit ztilde]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.fromCols R (kronRowVec R ((CFC.sqrt W_z)⁻¹ *ᵥ (z₁ - ztilde))) *
          (Matrix.fromCols R (kronRowVec R ((CFC.sqrt W_z)⁻¹ *ᵥ (z₂ - ztilde))))ᵀ := by
        rw [discrepancyMatrix_mul_priorFactorLInv_transpose hWz hMz hMz_unit ztilde z₁,
          discrepancyMatrix_mul_priorFactorLInv_transpose hWz hMz hMz_unit ztilde z₂]
    _ = R * Rᵀ + kronRowVec R ((CFC.sqrt W_z)⁻¹ *ᵥ (z₁ - ztilde)) *
          kronColVec Rᵀ ((CFC.sqrt W_z)⁻¹ *ᵥ (z₂ - ztilde)) := by
        rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, transpose_kronRowVec]
    _ = W_u⁻¹ + (((CFC.sqrt W_z)⁻¹ *ᵥ (z₁ - ztilde)) ⬝ᵥ
          ((CFC.sqrt W_z)⁻¹ *ᵥ (z₂ - ztilde))) • W_u⁻¹ := by
        rw [kronRowVec_mul_kronColVec, hRRt]
    _ = (1 + (z₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z₂ - ztilde))) • W_u⁻¹ := by
        rw [hdot, add_smul, one_smul]

/-- **Prior discrepancy covariance at `z̃`** (Section 5.2 and Appendix D):
`A(z̃) * W_θ⁻¹ * A(z̃)ᵀ = W_u⁻¹`. -/
theorem discrepancyMatrix_ztilde_mul_priorPrecision_inv_mul_transpose
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde : Fin n → ℝ) :
    discrepancyMatrix (m := m) M_z ztilde * (priorPrecision W_u W_z M_z ztilde)⁻¹ *
        (discrepancyMatrix (m := m) M_z ztilde)ᵀ = W_u⁻¹ := by
  rw [discrepancyMatrix_mul_priorPrecision_inv_mul_transpose hWu hWz hMz hMz_unit ztilde ztilde
    ztilde]
  simp

/-- **Prior discrepancy marginal law at `z̃`** (Section 5.2 line 642 and Appendix D line 1127):
if `Θ ~ N(0, W_θ⁻¹)`, then `δ(z̃, Θ) ~ N(0, W_u⁻¹)`. -/
theorem hasLaw_prior_discrepancy_at_ztilde
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (ztilde : Fin n → ℝ) {Θ : Ω → EuclideanSpace ℝ (ThetaIdx m n)}
    (hΘ : HasLaw Θ (multivariateGaussian 0 (priorPrecision W_u W_z M_z ztilde)⁻¹) P) :
    HasLaw (fun ω ↦ (discrepancyMatrix (m := m) M_z ztilde).toEuclideanLin (Θ ω))
      (multivariateGaussian 0 W_u⁻¹) P := by
  have hS : (priorPrecision W_u W_z M_z ztilde)⁻¹.PosSemidef :=
    (posDef_priorPrecision hWu hWz hMz hMz_unit ztilde).inv.posSemidef
  let L := discrepancyMatrix (m := m) M_z ztilde
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ThetaIdx m n)) hS L (0 : EuclideanSpace ℝ (Fin m))
  simp only [map_zero, add_zero] at hmap
  rw [discrepancyMatrix_ztilde_mul_priorPrecision_inv_mul_transpose hWu hWz hMz hMz_unit ztilde]
    at hmap
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (ThetaIdx m n) ↦ L.toEuclideanLin x) :=
    L.toEuclideanLin.toContinuousLinearMap.measurable
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hΘ.aemeasurable, ?_⟩
  change Measure.map ((fun x : EuclideanSpace ℝ (ThetaIdx m n) ↦ L.toEuclideanLin x) ∘ Θ) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hΘ.aemeasurable, hΘ.map_eq, hmap]

/-- **Kronecker factorization of `A * W_θ⁻¹ * Aᵀ`** (Appendix B):
`A * W_θ⁻¹ * Aᵀ = G ⊗ₖ W_u⁻¹`. -/
theorem obsMatrix_mul_priorPrecision_inv_mul_transpose
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    obsMatrix (m := m) M_z z * (priorPrecision W_u W_z M_z ztilde)⁻¹ *
        (obsMatrix (m := m) M_z z)ᵀ =
      dataGramMatrix W_z z ztilde ⊗ₖ W_u⁻¹ := by
  ext ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩
  have hblock := congr_fun (congr_fun
    (discrepancyMatrix_mul_priorPrecision_inv_mul_transpose (m := m) hWu hWz hMz hMz_unit
      ztilde (z ℓ₁) (z ℓ₂)) i₁) i₂
  simpa only [Matrix.mul_assoc, Matrix.mul_apply, obsMatrix_apply, transpose_apply,
    Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, dataGramMatrix_apply] using hblock

/-- **Weighted Kronecker identity `A * W_θ⁻¹ * Aᵀ * (I_N ⊗ M_u) = G ⊗ (W_u⁻¹ * M_u)`**
(Appendix B line 932). -/
theorem obsMatrix_mul_priorPrecision_inv_mul_transpose_mul_kronecker
    {W_u M_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    obsMatrix (m := m) M_z z * (priorPrecision W_u W_z M_z ztilde)⁻¹ *
        (obsMatrix (m := m) M_z z)ᵀ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) =
      dataGramMatrix W_z z ztilde ⊗ₖ (W_u⁻¹ * M_u) := by
  rw [obsMatrix_mul_priorPrecision_inv_mul_transpose hWu hWz hMz hMz_unit z ztilde,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end PriorDiscrepancyAndKronecker

/-! ### 3. Measure-Theoretic Bayesian Posterior Conditioning (Section 4.2) -/

section BayesianConditioning

variable {m n N : ℕ}

private theorem woodbury_mean_and_cov_identities {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} {S_η : Matrix κ κ ℝ}
    (A : Matrix κ ι ℝ) (hW : W.PosDef) (hSη : S_η.PosDef) :
    let R := A * W⁻¹ * Aᵀ + S_η
    let P := W + Aᵀ * S_η⁻¹ * A
    R.PosDef ∧
      W⁻¹ * Aᵀ * R⁻¹ = P⁻¹ * Aᵀ * S_η⁻¹ ∧
      W⁻¹ - W⁻¹ * Aᵀ * R⁻¹ * A * W⁻¹ = P⁻¹ := by
  intro R P
  have hW_inv : W⁻¹.PosDef := hW.inv
  have hSη_inv : S_η⁻¹.PosDef := hSη.inv
  have hAWA_psd : (A * W⁻¹ * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW_inv.posSemidef.mul_mul_conjTranspose_same A
  have hR_pos : R.PosDef := by
    dsimp only [R]; rw [add_comm]; exact hSη.add_posSemidef hAWA_psd
  have hASA_psd : (Aᵀ * S_η⁻¹ * A).PosSemidef := by
    have h := hSη_inv.posSemidef.conjTranspose_mul_mul_same A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hP_pos : P.PosDef := hW.add_posSemidef hASA_psd
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hSη_det : IsUnit S_η.det := (Matrix.isUnit_iff_isUnit_det S_η).mp hSη.isUnit
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pos.isUnit
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pos.isUnit
  have hcross : P * (W⁻¹ * Aᵀ) = Aᵀ * S_η⁻¹ * R := by
    calc P * (W⁻¹ * Aᵀ)
      _ = W * W⁻¹ * Aᵀ + Aᵀ * S_η⁻¹ * (A * W⁻¹ * Aᵀ) := by
          dsimp only [P]; simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Aᵀ + Aᵀ * S_η⁻¹ * (A * W⁻¹ * Aᵀ) := by
          rw [Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
      _ = Aᵀ * (S_η⁻¹ * S_η) + Aᵀ * S_η⁻¹ * (A * W⁻¹ * Aᵀ) := by
          rw [Matrix.nonsing_inv_mul S_η hSη_det, Matrix.mul_one]
      _ = Aᵀ * S_η⁻¹ * R := by
          dsimp only [R]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
          rw [add_comm]
  have hmean : W⁻¹ * Aᵀ * R⁻¹ = P⁻¹ * Aᵀ * S_η⁻¹ := by
    calc W⁻¹ * Aᵀ * R⁻¹
      _ = (P⁻¹ * P) * (W⁻¹ * Aᵀ) * R⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mul]
      _ = P⁻¹ * (P * (W⁻¹ * Aᵀ)) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (Aᵀ * S_η⁻¹ * R) * R⁻¹ := by rw [hcross]
      _ = P⁻¹ * Aᵀ * S_η⁻¹ * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * Aᵀ * S_η⁻¹ := by rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  have hcov : W⁻¹ - W⁻¹ * Aᵀ * R⁻¹ * A * W⁻¹ = P⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc P * (W⁻¹ - W⁻¹ * Aᵀ * R⁻¹ * A * W⁻¹)
      _ = P * W⁻¹ - P * (W⁻¹ * Aᵀ * R⁻¹) * A * W⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = P * W⁻¹ - (P * P⁻¹) * Aᵀ * S_η⁻¹ * A * W⁻¹ := by
          rw [hmean]; simp only [Matrix.mul_assoc]
      _ = (W + Aᵀ * S_η⁻¹ * A) * W⁻¹ - Aᵀ * S_η⁻¹ * A * W⁻¹ := by
          rw [Matrix.mul_nonsing_inv P hP_det, Matrix.one_mul]
      _ = W * W⁻¹ := by simp only [Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
      _ = 1 := Matrix.mul_nonsing_inv W hW_det
  exact ⟨hR_pos, hmean, hcov⟩

/-- **Bayesian posterior conditioning theorem** (Section 4.2, `\eqref{eqn:post_mean_product}`):
for independent prior parameter `Θ ~ N(0, W_θ⁻¹)` and additive noise
`η ~ N(0, α_d (I_N ⊗ M_u⁻¹))` with observation `D_obs = A Θ + η`, the regular conditional
distribution `condDistrib Θ D_obs P` is `P.map D_obs`-almost everywhere equal to
`N(posteriorMeanVec d, posteriorCov)`. -/
theorem condDistrib_posterior
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α_d) (hWu : W_u.PosDef) (hMu : M_u.PosDef)
    (hWz : W_z.PosDef) (hMz : M_z.IsSymm) (hMz_unit : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    {Θ : Ω → EuclideanSpace ℝ (ThetaIdx m n)}
    {η : Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hindep : IndepFun Θ η P)
    (hΘ : HasLaw Θ (multivariateGaussian 0 (priorPrecision W_u W_z M_z ztilde)⁻¹) P)
    (hη : HasLaw η
      (multivariateGaussian 0 (α_d • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u⁻¹))) P) :
    let D_obs : Ω → EuclideanSpace ℝ (Fin N × Fin m) :=
      fun ω ↦ (obsMatrix (m := m) M_z z).toEuclideanLin (Θ ω) + η ω
    ∀ᵐ d ∂(P.map D_obs),
      condDistrib Θ D_obs P d =
        multivariateGaussian
          (WithLp.toLp 2 (posteriorMeanVec α_d W_u M_u W_z M_z z ztilde d.ofLp))
          (posteriorCov α_d W_u M_u W_z M_z z ztilde) := by
  intro D_obs
  let W := priorPrecision W_u W_z M_z ztilde
  let A := obsMatrix (m := m) M_z z
  let S_η := α_d • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u⁻¹)
  have hW : W.PosDef := posDef_priorPrecision hWu hWz hMz hMz_unit ztilde
  have hSη : S_η.PosDef := ((posDef_one_kronecker (N := N) hMu.inv)).smul hα
  have hSη_inv : S_η⁻¹ = α_d⁻¹ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) := by
    have hMu_det : IsUnit M_u.det := (Matrix.isUnit_iff_isUnit_det M_u).mp hMu.isUnit
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S_η]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', one_smul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.nonsing_inv_mul M_u hMu_det, Matrix.one_kronecker_one]
  let M₁ : Matrix (ThetaIdx m n ⊕ (Fin N × Fin m)) (ThetaIdx m n) ℝ := Matrix.fromRows 1 A
  let M₂ : Matrix (ThetaIdx m n ⊕ (Fin N × Fin m)) (Fin N × Fin m) ℝ := Matrix.fromRows 0 1
  let X₁ : Ω → EuclideanSpace ℝ (ThetaIdx m n ⊕ (Fin N × Fin m)) :=
    fun ω ↦ M₁.toEuclideanLin (Θ ω)
  let X₂ : Ω → EuclideanSpace ℝ (ThetaIdx m n ⊕ (Fin N × Fin m)) :=
    fun ω ↦ M₂.toEuclideanLin (η ω)
  have hmeas₁ : Measurable (fun x ↦ M₁.toEuclideanLin x) :=
    M₁.toEuclideanLin.toContinuousLinearMap.measurable
  have hmeas₂ : Measurable (fun y ↦ M₂.toEuclideanLin y) :=
    M₂.toEuclideanLin.toContinuousLinearMap.measurable
  have hindep_X : IndepFun X₁ X₂ P := hindep.comp hmeas₁ hmeas₂
  have hX₁_law : HasLaw X₁ (multivariateGaussian 0 (M₁ * W⁻¹ * M₁ᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (ThetaIdx m n)) hW.inv.posSemidef M₁ 0
    simp only [map_zero, add_zero] at hmap
    refine ⟨hmeas₁.aemeasurable.comp_aemeasurable hΘ.aemeasurable, ?_⟩
    change Measure.map ((fun x ↦ M₁.toEuclideanLin x) ∘ Θ) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas₁.aemeasurable hΘ.aemeasurable,
      hΘ.map_eq, hmap]
  have hX₂_law : HasLaw X₂ (multivariateGaussian 0 (M₂ * S_η * M₂ᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin N × Fin m)) hSη.posSemidef M₂ 0
    simp only [map_zero, add_zero] at hmap
    refine ⟨hmeas₂.aemeasurable.comp_aemeasurable hη.aemeasurable, ?_⟩
    change Measure.map ((fun y ↦ M₂.toEuclideanLin y) ∘ η) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas₂.aemeasurable hη.aemeasurable,
      hη.map_eq, hmap]
  have hPSD₁ : (M₁ * W⁻¹ * M₁ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.inv.posSemidef.mul_mul_conjTranspose_same M₁
  have hPSD₂ : (M₂ * S_η * M₂ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSη.posSemidef.mul_mul_conjTranspose_same M₂
  let S_joint := M₁ * W⁻¹ * M₁ᵀ + M₂ * S_η * M₂ᵀ
  have hX_sum : HasLaw (X₁ + X₂) (multivariateGaussian 0 S_joint) P :=
    hindep_X.hasLaw_add_multivariateGaussian_zero hX₁_law hX₂_law hPSD₁ hPSD₂
  have hS_joint_blocks :
      S_joint = Matrix.fromBlocks W⁻¹ (W⁻¹ * Aᵀ) (A * W⁻¹) (A * W⁻¹ * Aᵀ + S_η) := by
    ext (i | k) (j | l) <;>
      simp only [S_joint, M₁, M₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.zero_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hsub₁₁ : S_joint.submatrix Sum.inl Sum.inl = W⁻¹ := by
    rw [hS_joint_blocks]; ext; rfl
  have hsub₁₂ : S_joint.submatrix Sum.inl Sum.inr = W⁻¹ * Aᵀ := by
    rw [hS_joint_blocks]; ext; rfl
  have hsub₂₁ : S_joint.submatrix Sum.inr Sum.inl = A * W⁻¹ := by
    rw [hS_joint_blocks]; ext; rfl
  have hsub₂₂ : S_joint.submatrix Sum.inr Sum.inr = A * W⁻¹ * Aᵀ + S_η := by
    rw [hS_joint_blocks]; ext; rfl
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd ((X₁ + X₂) ω)).1) = Θ := by
    funext ω; ext i
    simp [X₁, X₂, M₁, M₂, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd ((X₁ + X₂) ω)).2) = D_obs := by
    funext ω; ext k
    simp [X₁, X₂, M₁, M₂, D_obs, A, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian (X₁ + X₂) 0 hX_sum
    (hPSD₁.add hPSD₂)
  rw [hfst, hsnd] at hcond
  obtain ⟨hR_pos, hmean_id, hcov_id⟩ := woodbury_mean_and_cov_identities A hW hSη
  have hP_eq : W + Aᵀ * S_η⁻¹ * A = posteriorPrecision α_d W_u M_u W_z M_z z ztilde := by
    rw [hSη_inv, posteriorPrecision_def]
    simp [W, A, Matrix.mul_smul, Matrix.mul_assoc]
  have hS₂₂ : (S_joint.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hsub₂₂]; exact hR_pos
  have hcov_eq : S_joint.gaussianCondCov = posteriorCov α_d W_u M_u W_z M_z z ztilde := by
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂, hsub₁₁, hsub₁₂, hsub₂₁, hsub₂₂, posteriorCov_def,
      ← hP_eq]
    simpa only [Matrix.mul_assoc] using hcov_id
  filter_upwards [hcond] with d hd
  rw [hd, EuclideanSpace.gaussianCondKernel_apply, hcov_eq]
  congr 1
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂ d, map_zero, hsub₁₂, hsub₂₂]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, sub_zero]
  have hmat : W⁻¹ * Aᵀ * (A * W⁻¹ * Aᵀ + S_η)⁻¹ =
      α_d⁻¹ • (posteriorCov α_d W_u M_u W_z M_z z ztilde * Aᵀ *
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u)) := by
    rw [hmean_id, hP_eq, ← posteriorCov_def, hSη_inv]
    simp [Matrix.mul_smul, Matrix.mul_assoc]
  rw [hmat]
  ext i
  simp [posteriorMeanVec_def, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_assoc]

end BayesianConditioning

end Papers.arxiv_2402_10957
