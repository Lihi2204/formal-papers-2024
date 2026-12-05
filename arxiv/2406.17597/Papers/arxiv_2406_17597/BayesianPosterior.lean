module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2406_17597.NullspacePrior
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Bayesian Linear Inverse Problem and Covariance Parameterization (`arXiv:2406.17597v1`)

This module formalizes the Bayesian Gaussian linear inverse problem of Section 1 together with
Subsections 6.1 and 6.2 of Kim Batselier, *Constructing structured tensor priors for Bayesian
inverse problems*, `arXiv:2406.17597v1` (`ex_article.tex`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406-17597».forwardDesignMatrix`, `Papers.«arxiv-2406-17597».posteriorCov`,
  `Papers.«arxiv-2406-17597».posteriorMean`, `Papers.«arxiv-2406-17597».jointMean`,
  `Papers.«arxiv-2406-17597».jointCov`,
  `Papers.«arxiv-2406-17597».gaussianCondKernel_jointMean_jointCov`:
  vectorized forward tensor measurement model and Woodbury equivalence between precision-form
  posterior formulas and the conditional Gaussian Markov kernel.
* `Papers.«arxiv-2406-17597».paramSqrtCov`, `Papers.«arxiv-2406-17597».paramPriorCov`,
  `Papers.«arxiv-2406-17597».support_multivariateGaussian_paramPriorCov`,
  `Papers.«arxiv-2406-17597».sqrtLeastSquaresMatrix`,
  `Papers.«arxiv-2406-17597».covChangeMatrix`:
  hyperparameterized prior covariances $\boldsymbol{V}_2(\boldsymbol{T}\boldsymbol{T}^T)
  \boldsymbol{V}_2^T$ and square-root least-squares change of variables.

## Source correspondence

* Section 1 (`\label{eq:forwardtensormodel}`, `ex_article.tex:59-112`):
  `forwardDesignMatrix`, `forwardDesignMatrix_mulVec_tensorVec_add`, `posteriorCov`,
  `posteriorMean`, `posDef_posteriorPrecision`, `posDef_posteriorCov`, `posteriorCov_zero_design`,
  `posteriorMean_zero_data`, `jointMean`, `jointCov`, `posDef_jointCov`,
  `gaussianCondCov_jointCov`, `add_mul_transpose_mulVec_eq_posteriorMean`,
  `gaussianCondMean_jointMean_jointCov`, `gaussianCondKernel_jointMean_jointCov`,
  `gaussianCondKernel_tikhonov_two_by_two`.
* Subsections 6.1 & 6.2 (`\label{sec:parameterization}`, `ex_article.tex:707-753`):
  `paramSqrtCov`, `paramPriorCov`, `isCovSqrtFactor_paramPriorCov`, `posSemidef_paramPriorCov`,
  `range_paramSqrtCov_of_isUnit`, `support_multivariateGaussian_paramPriorCov`,
  `paramPriorCov_smul_one`, `sqrtLeastSquaresMatrix`, `sqrtLeastSquaresRhs`, `covChangeMatrix`,
  `covChangeRhs`, `normalEq_sqrtLeastSquares_iff_eq_posteriorMean`,
  `covChange_weightedNormalEq_iff_eq_posteriorMean`,
  `covChange_psdSqrt_normalEq_iff_eq_posteriorMean`, `covChange_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators MatrixOrder

/-! ### 1. Forward tensor model and Bayesian Gaussian posterior -/

/-- Design matrix $\boldsymbol{\Phi} \in \mathbb{R}^{N \times \prod_d J_d}$ whose $n$-th row is
the column-major vectorization `tensorVec J (P n)` of the $n$-th measurement tensor. -/
def forwardDesignMatrix {D N : ℕ} (J : Fin D → ℕ) (P : Fin N → TensorArray J) :
    Matrix (Fin N) (Fin (∏ d, J d)) ℝ :=
  Matrix.of (fun n p ↦ tensorVec J (P n) p)

theorem forwardDesignMatrix_def {D N : ℕ} (J : Fin D → ℕ) (P : Fin N → TensorArray J) :
    forwardDesignMatrix J P = Matrix.of (fun n p ↦ tensorVec J (P n) p) := by rfl

@[simp, grind =]
theorem forwardDesignMatrix_apply {D N : ℕ} (J : Fin D → ℕ) (P : Fin N → TensorArray J)
    (n : Fin N) (p : Fin (∏ d, J d)) :
    forwardDesignMatrix J P n p = tensorVec J (P n) p := by rfl

/-- Vectorized forward tensor measurement equivalence: the $n$-th entry of
`forwardDesignMatrix J P *ᵥ tensorVec J W + ε` equals the Frobenius inner product
`Matrix.frobeniusInner (P n) W + ε n`. -/
theorem forwardDesignMatrix_mulVec_tensorVec_add {D N : ℕ} (J : Fin D → ℕ)
    (P : Fin N → TensorArray J) (W : TensorArray J) (ε : Fin N → ℝ) (n : Fin N) :
    (forwardDesignMatrix J P *ᵥ tensorVec J W + ε) n =
      Matrix.frobeniusInner (P n) W + ε n := by
  simp only [Pi.add_apply, add_left_inj]
  change tensorVec J (P n) ⬝ᵥ tensorVec J W = Matrix.frobeniusInner (P n) W
  rw [tensorVec_def, Matrix.dotProduct_colMajorVecEquiv, Matrix.frobeniusInner_eq_dotProduct]

/-- Bayesian Gaussian posterior covariance matrix
$\boldsymbol{P}_+ = (\boldsymbol{P}_0^{-1} + \boldsymbol{\Phi}^T \boldsymbol{\Sigma}^{-1}
\boldsymbol{\Phi})^{-1}$. -/
noncomputable def posteriorCov {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) : Matrix n n ℝ :=
  (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ)⁻¹

theorem posteriorCov_def {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    posteriorCov P₀ Φ Se = (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ)⁻¹ := by rfl

/-- Bayesian Gaussian posterior mean vector
$\boldsymbol{w}_+ = \boldsymbol{P}_+ (\boldsymbol{\Phi}^T \boldsymbol{\Sigma}^{-1}
\boldsymbol{y} + \boldsymbol{P}_0^{-1} \boldsymbol{w}_0)$. -/
noncomputable def posteriorMean {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (w₀ : n → ℝ) (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ)
    (y : N → ℝ) : n → ℝ :=
  posteriorCov P₀ Φ Se *ᵥ ((Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀)

theorem posteriorMean_def {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    (w₀ : n → ℝ) (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) (y : N → ℝ) :
    posteriorMean w₀ P₀ Φ Se y =
      posteriorCov P₀ Φ Se *ᵥ ((Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀) := by rfl

/-- When `P₀` and `Se` are positive definite, the posterior precision matrix
`P₀⁻¹ + Φᵀ * Se⁻¹ * Φ` is positive definite. -/
theorem posDef_posteriorPrecision {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ)
    {Se : Matrix N N ℝ} (hSe : Se.PosDef) :
    (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hP₀.inv.woodbury_posDef hSe.inv Φ

/-- When `P₀` and `Se` are positive definite, the posterior precision matrix
`P₀⁻¹ + Φᵀ * Se⁻¹ * Φ` is invertible (`IsUnit`). -/
theorem isUnit_posteriorPrecision {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ)
    {Se : Matrix N N ℝ} (hSe : Se.PosDef) :
    IsUnit (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) :=
  (posDef_posteriorPrecision hP₀ Φ hSe).isUnit

/-- When `P₀` and `Se` are positive definite, `posteriorCov P₀ Φ Se` is positive definite. -/
theorem posDef_posteriorCov {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ)
    {Se : Matrix N N ℝ} (hSe : Se.PosDef) :
    (posteriorCov P₀ Φ Se).PosDef := by
  rw [posteriorCov_def]
  exact (posDef_posteriorPrecision hP₀ Φ hSe).inv

/-- No-data prior covariance recovery: when `Φ = 0` and `P₀` is positive definite,
`posteriorCov P₀ 0 Se = P₀`. -/
theorem posteriorCov_zero_design {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Se : Matrix N N ℝ) :
    posteriorCov P₀ (0 : Matrix N n ℝ) Se = P₀ := by
  rw [posteriorCov_def]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero]
  exact Matrix.nonsing_inv_nonsing_inv P₀ ((Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit)

/-- No-data prior mean recovery: when `Φ = 0`, `y = 0`, and `P₀` is positive definite,
`posteriorMean w₀ P₀ 0 Se 0 = w₀`. -/
theorem posteriorMean_zero_data {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Se : Matrix N N ℝ) :
    posteriorMean w₀ P₀ (0 : Matrix N n ℝ) Se 0 = w₀ := by
  rw [posteriorMean_def, posteriorCov_zero_design hP₀ Se]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv P₀ ((Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit),
    Matrix.one_mulVec]

/-- Joint mean vector `(w₀, Φ w₀)` of `(w, y)` in `EuclideanSpace ℝ (n ⊕ N)` under the Gaussian
linear forward model `y = Φ w + ε`. -/
noncomputable def jointMean {n N : Type*} [Fintype n] [Fintype N] [DecidableEq n]
    (w₀ : EuclideanSpace ℝ n) (Φ : Matrix N n ℝ) : EuclideanSpace ℝ (n ⊕ N) :=
  EuclideanSpace.sumEquivProd.symm (w₀, Φ.toEuclideanLin w₀)

theorem jointMean_def {n N : Type*} [Fintype n] [Fintype N] [DecidableEq n]
    (w₀ : EuclideanSpace ℝ n) (Φ : Matrix N n ℝ) :
    jointMean w₀ Φ = EuclideanSpace.sumEquivProd.symm (w₀, Φ.toEuclideanLin w₀) := by rfl

/-- Joint block covariance matrix
$\begin{pmatrix} P_0 & P_0 \Phi^T \\ \Phi P_0 & \Phi P_0 \Phi^T + \Sigma \end{pmatrix}$ of
`(w, y)` under independent `w ~ N(w₀, P₀)` and `ε ~ N(0, Se)`. -/
def jointCov {n N : Type*} [Fintype n] (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ)
    (Se : Matrix N N ℝ) : Matrix (n ⊕ N) (n ⊕ N) ℝ :=
  Matrix.fromBlocks P₀ (P₀ * Φᵀ) (Φ * P₀) (Φ * P₀ * Φᵀ + Se)

theorem jointCov_def {n N : Type*} [Fintype n] (P₀ : Matrix n n ℝ)
    (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    jointCov P₀ Φ Se = Matrix.fromBlocks P₀ (P₀ * Φᵀ) (Φ * P₀) (Φ * P₀ * Φᵀ + Se) := by rfl

/-- When `P₀` and `Se` are positive definite, the joint block covariance `jointCov P₀ Φ Se` is
positive definite. -/
theorem posDef_jointCov {n N : Type*} [Fintype n] [Finite N]
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ}
    (hSe : Se.PosDef) :
    (jointCov P₀ Φ Se).PosDef := by
  classical
  have := Fintype.ofFinite N
  let L : Matrix (n ⊕ N) (n ⊕ N) ℝ := Matrix.fromBlocks 1 0 Φ 1
  let D : Matrix (n ⊕ N) (n ⊕ N) ℝ := Matrix.fromBlocks P₀ 0 0 Se
  have hD_herm : D.IsHermitian := by
    ext (i | i) (j | j)
    · exact hP₀.isHermitian.apply i j
    · simp [D]
    · simp [D]
    · exact hSe.isHermitian.apply i j
  have hD : D.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hD_herm, fun x hx ↦ ?_⟩
    let x₁ : n → ℝ := x ∘ Sum.inl
    let x₂ : N → ℝ := x ∘ Sum.inr
    have hsum : star x ⬝ᵥ (D *ᵥ x) = star x₁ ⬝ᵥ (P₀ *ᵥ x₁) + star x₂ ⬝ᵥ (Se *ᵥ x₂) := by
      have hx_eq : x = Sum.elim x₁ x₂ := by ext (i | i) <;> rfl
      conv_lhs => rw [hx_eq]
      simp [D, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hsum]
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun hx₂ ↦ hx <| by
        ext (i | i); exacts [congr_fun hx₁ i, congr_fun hx₂ i]
      have h1 : star x₁ ⬝ᵥ (P₀ *ᵥ x₁) = 0 := by simp [hx₁]
      rw [h1, zero_add]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hSe).2 hx₂
    · exact add_pos_of_pos_of_nonneg
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hP₀).2 hx₁)
        (hSe.posSemidef.dotProduct_mulVec_nonneg x₂)
  have hLT_inj : Function.Injective Lᵀ.mulVec := by
    intro u v huv
    let Linv : Matrix (n ⊕ N) (n ⊕ N) ℝ := Matrix.fromBlocks 1 0 (-Φ) 1
    have hleft : Linvᵀ * Lᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have hR : L * Linv = 1 := by
        simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      rw [hR, Matrix.transpose_one]
    have hc := congr_arg Linvᵀ.mulVec huv
    simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hc
  have hjoint_eq : jointCov P₀ Φ Se = Lᵀᴴ * D * Lᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simp [jointCov_def, L, D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  rw [hjoint_eq]
  exact hD.conjTranspose_mul_mul_same hLT_inj

/-- Woodbury–Schur equivalence for the posterior covariance: the conditional covariance
`Matrix.gaussianCondCov (jointCov P₀ Φ Se)` equals `posteriorCov P₀ Φ Se`. -/
theorem gaussianCondCov_jointCov {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ)
    {Se : Matrix N N ℝ} (hSe : Se.PosDef) :
    (jointCov P₀ Φ Se).gaussianCondCov = posteriorCov P₀ Φ Se := by
  have hJ : (jointCov P₀ Φ Se).PosDef := posDef_jointCov hP₀ Φ hSe
  have hS₂₂ : ((jointCov P₀ Φ Se).submatrix Sum.inr Sum.inr).PosDef :=
    hJ.submatrix Sum.inr_injective
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, posteriorCov_def]
  have h11 : (jointCov P₀ Φ Se).submatrix Sum.inl Sum.inl = P₀ := rfl
  have h12 : (jointCov P₀ Φ Se).submatrix Sum.inl Sum.inr = P₀ * Φᵀ := rfl
  have h21 : (jointCov P₀ Φ Se).submatrix Sum.inr Sum.inl = Φ * P₀ := rfl
  have h22 : (jointCov P₀ Φ Se).submatrix Sum.inr Sum.inr = Φ * P₀ * Φᵀ + Se := rfl
  rw [h11, h12, h21, h22, add_comm (Φ * P₀ * Φᵀ) Se]
  have hw := Matrix.woodbury_capacitance_inv_eq_sub_of_isUnit hSe.isUnit hP₀.isUnit
    (isUnit_posteriorPrecision hP₀ Φ hSe)
  simpa only [Matrix.mul_assoc] using hw.symm

/-- Dual-to-primal Woodbury identity for the posterior mean: if `v` solves
`(Φ * P₀ * Φᵀ + Se) *ᵥ v = y - Φ *ᵥ w₀`, then `w₀ + (P₀ * Φᵀ) *ᵥ v = posteriorMean w₀ P₀ Φ Se y`. -/
theorem add_mul_transpose_mulVec_eq_posteriorMean {n N : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ)
    {Se : Matrix N N ℝ} (hSe : Se.PosDef) (w₀ : n → ℝ) (y v : N → ℝ)
    (hv : (Φ * P₀ * Φᵀ + Se) *ᵥ v = y - Φ *ᵥ w₀) :
    w₀ + (P₀ * Φᵀ) *ᵥ v = posteriorMean w₀ P₀ Φ Se y := by
  have hprec : IsUnit (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) := isUnit_posteriorPrecision hP₀ Φ hSe
  have hPdet : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit
  have hSdet : IsUnit Se.det := (Matrix.isUnit_iff_isUnit_det Se).mp hSe.isUnit
  have hlhs : (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (w₀ + (P₀ * Φᵀ) *ᵥ v) =
      (Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀ := by
    have hmul1 : P₀⁻¹ * (P₀ * Φᵀ) = Φᵀ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hPdet, Matrix.one_mul]
    have hmul2 : (Φᵀ * Se⁻¹) *ᵥ (Se *ᵥ v) = Φᵀ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul Se hSdet,
        Matrix.mul_one]
    calc
      (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (w₀ + (P₀ * Φᵀ) *ᵥ v)
          = P₀⁻¹ *ᵥ w₀ + (Φᵀ * Se⁻¹ * Φ) *ᵥ w₀ +
              (P₀⁻¹ * (P₀ * Φᵀ)) *ᵥ v + (Φᵀ * Se⁻¹) *ᵥ ((Φ * P₀ * Φᵀ) *ᵥ v) := by
            simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mul,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
      _ = P₀⁻¹ *ᵥ w₀ + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀ + (Se *ᵥ v + (Φ * P₀ * Φᵀ) *ᵥ v)) := by
            rw [hmul1]
            simp only [Matrix.mulVec_add, hmul2, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
      _ = P₀⁻¹ *ᵥ w₀ + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀ + (y - Φ *ᵥ w₀)) := by
            rw [add_comm (Se *ᵥ v), ← Matrix.add_mulVec, hv]
      _ = (Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀ := by rw [add_sub_cancel, add_comm]
  rw [posteriorMean_def, posteriorCov_def, ← hlhs, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hprec), Matrix.one_mulVec]

/-- Woodbury equivalence for the posterior mean: the conditional mean
`EuclideanSpace.gaussianCondMean (jointMean w₀ Φ) (jointCov P₀ Φ Se) y` equals
`WithLp.toLp 2 (posteriorMean w₀.ofLp P₀ Φ Se y.ofLp)`. -/
theorem gaussianCondMean_jointMean_jointCov {n N : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] (w₀ : EuclideanSpace ℝ n) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y : EuclideanSpace ℝ N) :
    (jointMean w₀ Φ).gaussianCondMean (jointCov P₀ Φ Se) y =
      WithLp.toLp 2 (posteriorMean w₀.ofLp P₀ Φ Se y.ofLp) := by
  have hJ : (jointCov P₀ Φ Se).PosDef := posDef_jointCov hP₀ Φ hSe
  have hS₂₂ : ((jointCov P₀ Φ Se).submatrix Sum.inr Sum.inr).PosDef :=
    hJ.submatrix Sum.inr_injective
  have hΦP : (Φ * P₀ * Φᵀ + Se).PosDef := hS₂₂
  rw [EuclideanSpace.gaussianCondMean_of_posDef (jointMean w₀ Φ) hS₂₂ y, jointMean_def,
    ContinuousLinearEquiv.apply_symm_apply]
  have h12 : (jointCov P₀ Φ Se).submatrix Sum.inl Sum.inr = P₀ * Φᵀ := rfl
  have h22 : (jointCov P₀ Φ Se).submatrix Sum.inr Sum.inr = Φ * P₀ * Φᵀ + Se := rfl
  rw [h12, h22]
  let v : N → ℝ := (Φ * P₀ * Φᵀ + Se)⁻¹ *ᵥ (y.ofLp - Φ *ᵥ w₀.ofLp)
  have hv : (Φ * P₀ * Φᵀ + Se) *ᵥ v = y.ofLp - Φ *ᵥ w₀.ofLp := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦP.isUnit),
      Matrix.one_mulVec]
  have hvec := add_mul_transpose_mulVec_eq_posteriorMean hP₀ Φ hSe w₀.ofLp y.ofLp v hv
  ext i
  change w₀.ofLp i + ((P₀ * Φᵀ * (Φ * P₀ * Φᵀ + Se)⁻¹) *ᵥ (y.ofLp - Φ *ᵥ w₀.ofLp)) i =
    posteriorMean w₀.ofLp P₀ Φ Se y.ofLp i
  rw [← Matrix.mulVec_mulVec]
  exact congr_fun hvec i

/-- Conditional Gaussian Markov kernel theorem for the linear inverse problem: conditioning the
joint Gaussian law `(jointMean w₀ Φ, jointCov P₀ Φ Se)` on measurement `y` yields
`multivariateGaussian` with mean `posteriorMean` and covariance `posteriorCov`. -/
theorem gaussianCondKernel_jointMean_jointCov {n N : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] (w₀ : EuclideanSpace ℝ n) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y : EuclideanSpace ℝ N) :
    (jointMean w₀ Φ).gaussianCondKernel (jointCov P₀ Φ Se) y =
      multivariateGaussian (WithLp.toLp 2 (posteriorMean w₀.ofLp P₀ Φ Se y.ofLp))
        (posteriorCov P₀ Φ Se) := by
  rw [EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_jointMean_jointCov w₀ hP₀ Φ hSe y, gaussianCondCov_jointCov hP₀ Φ hSe]

/-- Non-degenerate intended-domain specialization of `gaussianCondKernel_jointMean_jointCov` to
$2 \times 2$ tensor measurements (`Fin (∏ _ : Fin 2, 2)`, `N = 2`) under positive-definite
isotropic prior `σP ^ 2 • 1` (`σP ≠ 0`) and white Gaussian noise `σe ^ 2 • 1` (`σe ≠ 0`). -/
theorem gaussianCondKernel_tikhonov_two_by_two
    (w₀ : EuclideanSpace ℝ (Fin (∏ _ : Fin 2, 2)))
    (P : Fin 2 → UniformTensor 2 2) {σP σe : ℝ} (hσP : σP ≠ 0) (hσe : σe ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (jointMean w₀ (forwardDesignMatrix (fun _ : Fin 2 ↦ 2) P)).gaussianCondKernel
      (jointCov ((σP ^ 2) • 1) (forwardDesignMatrix (fun _ : Fin 2 ↦ 2) P) ((σe ^ 2) • 1)) y =
      multivariateGaussian
        (WithLp.toLp 2 (posteriorMean w₀.ofLp ((σP ^ 2) • 1)
          (forwardDesignMatrix (fun _ : Fin 2 ↦ 2) P) ((σe ^ 2) • 1) y.ofLp))
        (posteriorCov ((σP ^ 2) • 1) (forwardDesignMatrix (fun _ : Fin 2 ↦ 2) P)
          ((σe ^ 2) • 1)) :=
  gaussianCondKernel_jointMean_jointCov w₀ (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσP))
    (forwardDesignMatrix (fun _ : Fin 2 ↦ 2) P)
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσe)) y

/-! ### 2. Parameterization of the prior covariance and change of variables -/

/-- Hyperparameterized covariance square-root factor $\sqrt{\boldsymbol{P}_0} = \boldsymbol{V}_2
\boldsymbol{T}$. -/
def paramSqrtCov {n r : Type*} [Fintype r] (V₂ : Matrix n r ℝ) (T : Matrix r r ℝ) :
    Matrix n r ℝ :=
  V₂ * T

theorem paramSqrtCov_def {n r : Type*} [Fintype r] (V₂ : Matrix n r ℝ) (T : Matrix r r ℝ) :
    paramSqrtCov V₂ T = V₂ * T := by rfl

/-- Hyperparameterized prior covariance matrix
$\boldsymbol{P}_0 = \boldsymbol{V}_2 (\boldsymbol{T} \boldsymbol{T}^T) \boldsymbol{V}_2^T$. -/
def paramPriorCov {n r : Type*} [Fintype r] (V₂ : Matrix n r ℝ) (T : Matrix r r ℝ) :
    Matrix n n ℝ :=
  V₂ * (T * Tᵀ) * V₂ᵀ

theorem paramPriorCov_def {n r : Type*} [Fintype r] (V₂ : Matrix n r ℝ) (T : Matrix r r ℝ) :
    paramPriorCov V₂ T = V₂ * (T * Tᵀ) * V₂ᵀ := by rfl

/-- `paramSqrtCov V₂ T` is a covariance square-root factor of `paramPriorCov V₂ T`. -/
theorem isCovSqrtFactor_paramPriorCov {n r : Type*} [Fintype r] (V₂ : Matrix n r ℝ)
    (T : Matrix r r ℝ) :
    IsCovSqrtFactor (paramPriorCov V₂ T) (paramSqrtCov V₂ T) := by
  rw [isCovSqrtFactor_iff, paramSqrtCov_def, paramPriorCov_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Every parameterized prior covariance `paramPriorCov V₂ T` is positive semidefinite. -/
theorem posSemidef_paramPriorCov {n r : Type*} [Finite n] [Fintype r] (V₂ : Matrix n r ℝ)
    (T : Matrix r r ℝ) :
    (paramPriorCov V₂ T).PosSemidef :=
  posSemidef_of_isCovSqrtFactor (isCovSqrtFactor_paramPriorCov V₂ T)

/-- If `T` is invertible and the columns of `V₂` span `LinearMap.ker A.mulVecLin`, then the
columns of `paramSqrtCov V₂ T` also span `LinearMap.ker A.mulVecLin`. -/
theorem range_paramSqrtCov_of_isUnit {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {V₂ : Matrix n r ℝ} {T : Matrix r r ℝ} (hT : IsUnit T)
    (hV₂ : LinearMap.range V₂.mulVecLin = LinearMap.ker A.mulVecLin) :
    LinearMap.range (paramSqrtCov V₂ T).mulVecLin = LinearMap.ker A.mulVecLin := by
  classical
  rw [paramSqrtCov_def, Matrix.mulVecLin_mul, ← hV₂]
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨x, rfl⟩
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  refine ⟨T⁻¹ *ᵥ x, ?_⟩
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hTdet]

/-- When `T` is invertible, `A *ᵥ w₀.ofLp = b`, and `V₂` spans `ker A`, the Gaussian prior with
covariance `paramPriorCov V₂ T` has exact support `constrainedEuclideanSet A b`. -/
theorem support_multivariateGaussian_paramPriorCov {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix m n ℝ} {b : m → ℝ} {w₀ : EuclideanSpace ℝ n}
    {V₂ : Matrix n r ℝ} {T : Matrix r r ℝ} (hT : IsUnit T) (hw₀ : A *ᵥ w₀.ofLp = b)
    (hV₂ : LinearMap.range V₂.mulVecLin = LinearMap.ker A.mulVecLin) :
    (multivariateGaussian w₀ (paramPriorCov V₂ T)).support = constrainedEuclideanSet A b := by
  rw [support_multivariateGaussian_eq_constrainedEuclideanSet_iff A b w₀
    (isCovSqrtFactor_paramPriorCov V₂ T)]
  exact ⟨hw₀, range_paramSqrtCov_of_isUnit hT hV₂⟩

/-- Isotropic hyperparameter specialization: choosing `T = σ • 1` yields
`paramPriorCov V₂ (σ • 1) = (σ ^ 2) • (V₂ * V₂ᵀ)`. -/
theorem paramPriorCov_smul_one {n r : Type*} [Fintype r] [DecidableEq r] (V₂ : Matrix n r ℝ)
    (σ : ℝ) :
    paramPriorCov V₂ (σ • (1 : Matrix r r ℝ)) = (σ ^ 2) • (V₂ * V₂ᵀ) := by
  rw [paramPriorCov_def, sq]
  simp [Matrix.transpose_smul, smul_smul]

/-- Stacked square-root least-squares design matrix
$\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}} \boldsymbol{\Phi} \\
\sqrt{\boldsymbol{P}_0^{-1}} \end{pmatrix}$. -/
noncomputable def sqrtLeastSquaresMatrix {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    Matrix (N ⊕ n) n ℝ :=
  Matrix.fromRows (psdSqrt Se⁻¹ * Φ) (psdSqrt P₀⁻¹)

theorem sqrtLeastSquaresMatrix_def {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (P₀ : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    sqrtLeastSquaresMatrix P₀ Φ Se =
      Matrix.fromRows (psdSqrt Se⁻¹ * Φ) (psdSqrt P₀⁻¹) := by rfl

/-- Stacked right-hand side vector
$\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}} \boldsymbol{y} \\
\sqrt{\boldsymbol{P}_0^{-1}} \boldsymbol{w}_0 \end{pmatrix}$ of the square-root least-squares
system. -/
noncomputable def sqrtLeastSquaresRhs {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (w₀ : n → ℝ) (P₀ : Matrix n n ℝ) (Se : Matrix N N ℝ) (y : N → ℝ) :
    N ⊕ n → ℝ :=
  Sum.elim (psdSqrt Se⁻¹ *ᵥ y) (psdSqrt P₀⁻¹ *ᵥ w₀)

theorem sqrtLeastSquaresRhs_def {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (w₀ : n → ℝ) (P₀ : Matrix n n ℝ) (Se : Matrix N N ℝ) (y : N → ℝ) :
    sqrtLeastSquaresRhs w₀ P₀ Se y =
      Sum.elim (psdSqrt Se⁻¹ *ᵥ y) (psdSqrt P₀⁻¹ *ᵥ w₀) := by rfl

/-- Transformed square-root design matrix
$\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}} \boldsymbol{\Phi} \boldsymbol{B} \\
\boldsymbol{I} \end{pmatrix}$ for a square-root factor `B` (`B * Bᵀ = P₀`) or matrix `B`. -/
noncomputable def covChangeMatrix {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (B : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    Matrix (N ⊕ n) n ℝ :=
  Matrix.fromRows (psdSqrt Se⁻¹ * Φ * B) 1

theorem covChangeMatrix_def {n N : Type*} [Fintype n] [DecidableEq n] [Fintype N]
    [DecidableEq N] (B : Matrix n n ℝ) (Φ : Matrix N n ℝ) (Se : Matrix N N ℝ) :
    covChangeMatrix B Φ Se = Matrix.fromRows (psdSqrt Se⁻¹ * Φ * B) 1 := by rfl

/-- Transformed right-hand side vector
$\begin{pmatrix} \sqrt{\boldsymbol{\Sigma}^{-1}} \boldsymbol{z} \\ \boldsymbol{0} \end{pmatrix}$
after the change of variables
$\boldsymbol{z} = \boldsymbol{y} - \boldsymbol{\Phi}\boldsymbol{w}_0$. -/
noncomputable def covChangeRhs {n N : Type*} [Fintype N] [DecidableEq N]
    (Se : Matrix N N ℝ) (z : N → ℝ) : N ⊕ n → ℝ :=
  Sum.elim (psdSqrt Se⁻¹ *ᵥ z) 0

theorem covChangeRhs_def {n N : Type*} [Fintype N] [DecidableEq N]
    (Se : Matrix N N ℝ) (z : N → ℝ) :
    covChangeRhs (n := n) Se z = Sum.elim (psdSqrt Se⁻¹ *ᵥ z) 0 := by rfl

private lemma psdSqrt_transpose_eq {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℝ) :
    (psdSqrt S)ᵀ = psdSqrt S := by
  rw [psdSqrt_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma transpose_psdSqrt_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    (psdSqrt S)ᵀ * psdSqrt S = S := by
  nth_rw 1 [psdSqrt_transpose_eq S]
  nth_rw 2 [← psdSqrt_transpose_eq S]
  exact isCovSqrtFactor_iff.mp (isCovSqrtFactor_psdSqrt_of_posSemidef hS)

private lemma gram_fromRows {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix m₁ n ℝ) (M₂ : Matrix m₂ n ℝ) :
    (Matrix.fromRows M₁ M₂)ᵀ * Matrix.fromRows M₁ M₂ = M₁ᵀ * M₁ + M₂ᵀ * M₂ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma transpose_mulVec_fromRows {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix m₁ n ℝ) (M₂ : Matrix m₂ n ℝ) (v₁ : m₁ → ℝ) (v₂ : m₂ → ℝ) :
    (Matrix.fromRows M₁ M₂)ᵀ *ᵥ Sum.elim v₁ v₂ = M₁ᵀ *ᵥ v₁ + M₂ᵀ *ᵥ v₂ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma posteriorPrecision_mulVec_iff_eq_posteriorMean {n N : Type*} [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef)
    (y : N → ℝ) (wPlus : n → ℝ) :
    (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ wPlus = (Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀ ↔
      wPlus = posteriorMean w₀ P₀ Φ Se y := by
  have hdet : IsUnit (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posteriorPrecision hP₀ Φ hSe)
  constructor
  · intro h
    rw [posteriorMean_def, posteriorCov_def, ← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [posteriorMean_def, posteriorCov_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For positive definite `P₀` and `Se`, the normal equations of the square-root least-squares
system `(sqrtLeastSquaresMatrix P₀ Φ Se, sqrtLeastSquaresRhs w₀ P₀ Se y)` hold if and only if
`wPlus = posteriorMean w₀ P₀ Φ Se y`. -/
theorem normalEq_sqrtLeastSquares_iff_eq_posteriorMean {n N : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y : N → ℝ) (wPlus : n → ℝ) :
    ((sqrtLeastSquaresMatrix P₀ Φ Se)ᵀ * sqrtLeastSquaresMatrix P₀ Φ Se) *ᵥ wPlus =
      (sqrtLeastSquaresMatrix P₀ Φ Se)ᵀ *ᵥ sqrtLeastSquaresRhs w₀ P₀ Se y ↔
      wPlus = posteriorMean w₀ P₀ Φ Se y := by
  have hgram : (sqrtLeastSquaresMatrix P₀ Φ Se)ᵀ * sqrtLeastSquaresMatrix P₀ Φ Se =
      P₀⁻¹ + Φᵀ * Se⁻¹ * Φ := by
    rw [sqrtLeastSquaresMatrix_def, gram_fromRows, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (psdSqrt Se⁻¹)ᵀ, transpose_psdSqrt_mul_self hSe.inv.posSemidef,
      transpose_psdSqrt_mul_self hP₀.inv.posSemidef, add_comm, Matrix.mul_assoc]
  have hrhs : (sqrtLeastSquaresMatrix P₀ Φ Se)ᵀ *ᵥ sqrtLeastSquaresRhs w₀ P₀ Se y =
      (Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀ := by
    rw [sqrtLeastSquaresMatrix_def, sqrtLeastSquaresRhs_def, transpose_mulVec_fromRows,
      Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      transpose_psdSqrt_mul_self hSe.inv.posSemidef, Matrix.mulVec_mulVec,
      transpose_psdSqrt_mul_self hP₀.inv.posSemidef]
  rw [hgram, hrhs, posteriorPrecision_mulVec_iff_eq_posteriorMean w₀ hP₀ Φ hSe y wPlus]

/-- Under `z = y - Φ *ᵥ w₀` and `wPlus = P₀ *ᵥ x + w₀` (`x = P₀⁻¹ *ᵥ (wPlus - w₀)`), the
`P₀`-weighted normal equation `(P₀ᵀ * Φᵀ * Se⁻¹ * Φ * P₀ + P₀) *ᵥ x = (P₀ᵀ * Φᵀ * Se⁻¹) *ᵥ z`
(equivalently `(Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (Φᵀ * Se⁻¹) *ᵥ z`) holds if and only if
`P₀ *ᵥ x + w₀ = posteriorMean w₀ P₀ Φ Se y`. -/
theorem covChange_weightedNormalEq_iff_eq_posteriorMean {n N : Type*} [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y : N → ℝ)
    (x : n → ℝ) :
    ((P₀ᵀ * Φᵀ * Se⁻¹ * Φ * P₀ + P₀) *ᵥ x = (P₀ᵀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) ↔
      (Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀)) ∧
    ((Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) ↔
      P₀ *ᵥ x + w₀ = posteriorMean w₀ P₀ Φ Se y) := by
  have hPsymm : P₀ᵀ = P₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP₀.isHermitian.eq
  have hPdet : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit
  have hPinj : ∀ u v : n → ℝ, P₀ *ᵥ u = P₀ *ᵥ v ↔ u = v := by
    refine fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hc := congr_arg P₀⁻¹.mulVec h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P₀ hPdet,
      Matrix.one_mulVec] using hc
  have hpart1 : (P₀ᵀ * Φᵀ * Se⁻¹ * Φ * P₀ + P₀) *ᵥ x = (P₀ᵀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) ↔
      (Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) := by
    rw [hPsymm]
    have hl : (P₀ * Φᵀ * Se⁻¹ * Φ * P₀ + P₀) *ᵥ x = P₀ *ᵥ ((Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x) := by
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have hr : (P₀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) = P₀ *ᵥ ((Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hl, hr, hPinj]
  refine ⟨hpart1, ?_⟩
  rw [← posteriorPrecision_mulVec_iff_eq_posteriorMean w₀ hP₀ Φ hSe y (P₀ *ᵥ x + w₀)]
  have hexp : (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (P₀ *ᵥ x + w₀) =
      (Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) + P₀⁻¹ *ᵥ w₀ := by
    have hPP : (P₀⁻¹ * P₀) *ᵥ x = x := by
      rw [Matrix.nonsing_inv_mul P₀ hPdet, Matrix.one_mulVec]
    calc
      (P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (P₀ *ᵥ x + w₀)
          = (P₀⁻¹ * P₀) *ᵥ x + P₀⁻¹ *ᵥ w₀ +
              (Φᵀ * Se⁻¹ * Φ * P₀) *ᵥ x + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) := by
            simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mul,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
      _ = (Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) + P₀⁻¹ *ᵥ w₀ := by
            rw [hPP, Matrix.add_mulVec, Matrix.one_mulVec]; abel
  rw [hexp, Matrix.mulVec_sub]
  constructor
  · intro h; rw [h]; abel
  · intro h
    have h' : (Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x + (Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) =
        (Φᵀ * Se⁻¹) *ᵥ y := add_right_cancel h
    rw [← h']; abel

/-- Under the square-root change of variables `wPlus = psdSqrt P₀ *ᵥ x + w₀`, the Euclidean
normal equations of `(covChangeMatrix (psdSqrt P₀) Φ Se, covChangeRhs Se (y - Φ *ᵥ w₀))` hold
if and only if `psdSqrt P₀ *ᵥ x + w₀ = posteriorMean w₀ P₀ Φ Se y`. -/
theorem covChange_psdSqrt_normalEq_iff_eq_posteriorMean {n N : Type*} [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosDef) (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y : N → ℝ)
    (x : n → ℝ) :
    ((covChangeMatrix (psdSqrt P₀) Φ Se)ᵀ * covChangeMatrix (psdSqrt P₀) Φ Se) *ᵥ x =
      (covChangeMatrix (psdSqrt P₀) Φ Se)ᵀ *ᵥ covChangeRhs (n := n) Se (y - Φ *ᵥ w₀) ↔
      psdSqrt P₀ *ᵥ x + w₀ = posteriorMean w₀ P₀ Φ Se y := by
  have hgram : (covChangeMatrix (psdSqrt P₀) Φ Se)ᵀ * covChangeMatrix (psdSqrt P₀) Φ Se =
      psdSqrt P₀ * Φᵀ * Se⁻¹ * Φ * psdSqrt P₀ + 1 := by
    rw [covChangeMatrix_def, gram_fromRows, Matrix.transpose_one, Matrix.one_mul]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, psdSqrt_transpose_eq P₀]
    rw [← Matrix.mul_assoc (psdSqrt Se⁻¹)ᵀ (psdSqrt Se⁻¹),
      transpose_psdSqrt_mul_self hSe.inv.posSemidef]
  have hrhs : (covChangeMatrix (psdSqrt P₀) Φ Se)ᵀ *ᵥ
      covChangeRhs (n := n) Se (y - Φ *ᵥ w₀) =
      (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀) := by
    rw [covChangeMatrix_def, covChangeRhs_def, transpose_mulVec_fromRows, Matrix.mulVec_zero,
      add_zero, Matrix.mulVec_mulVec]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, psdSqrt_transpose_eq P₀]
    rw [transpose_psdSqrt_mul_self hSe.inv.posSemidef]
  rw [hgram, hrhs]
  have hsq : psdSqrt P₀ * psdSqrt P₀ = P₀ := by
    nth_rw 2 [← psdSqrt_transpose_eq P₀]
    exact isCovSqrtFactor_iff.mp (isCovSqrtFactor_psdSqrt_of_posSemidef hP₀.posSemidef)
  have hPdet : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit
  have hSunit : IsUnit (psdSqrt P₀) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (psdSqrt P₀).det * (psdSqrt P₀).det = P₀.det := by
      rw [← Matrix.det_mul, hsq]
    exact isUnit_of_mul_isUnit_left (hdet ▸ hPdet)
  have hSdet : IsUnit (psdSqrt P₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have hSinj : ∀ u v : n → ℝ, psdSqrt P₀ *ᵥ u = psdSqrt P₀ *ᵥ v ↔ u = v := by
    refine fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hc := congr_arg (psdSqrt P₀)⁻¹.mulVec h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet,
      Matrix.one_mulVec] using hc
  have hSPS : psdSqrt P₀ * P₀⁻¹ * psdSqrt P₀ = 1 := by
    let S := psdSqrt P₀
    have hS : S * S = P₀ := hsq
    have hcomm : S * P₀ = P₀ * S := by rw [← hS, Matrix.mul_assoc]
    calc
      S * P₀⁻¹ * S
          = S * P₀⁻¹ * (S * P₀) * P₀⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv P₀ hPdet, Matrix.mul_one]
      _ = S * (P₀⁻¹ * P₀) * S * P₀⁻¹ := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul P₀ hPdet, Matrix.mul_one, hS,
              Matrix.mul_nonsing_inv P₀ hPdet]
  rw [← posteriorPrecision_mulVec_iff_eq_posteriorMean w₀ hP₀ Φ hSe y (psdSqrt P₀ *ᵥ x + w₀),
    ← hSinj ((P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (psdSqrt P₀ *ᵥ x + w₀))]
  have hl : psdSqrt P₀ *ᵥ ((P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (psdSqrt P₀ *ᵥ x + w₀)) =
      (psdSqrt P₀ * Φᵀ * Se⁻¹ * Φ * psdSqrt P₀ + 1) *ᵥ x +
        (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) + psdSqrt P₀ *ᵥ (P₀⁻¹ *ᵥ w₀) := by
    have hx1 : (psdSqrt P₀ * (P₀⁻¹ * psdSqrt P₀)) *ᵥ x = x := by
      rw [← Matrix.mul_assoc, hSPS, Matrix.one_mulVec]
    calc
      psdSqrt P₀ *ᵥ ((P₀⁻¹ + Φᵀ * Se⁻¹ * Φ) *ᵥ (psdSqrt P₀ *ᵥ x + w₀))
          = (psdSqrt P₀ * (P₀⁻¹ * psdSqrt P₀)) *ᵥ x + (psdSqrt P₀ * P₀⁻¹) *ᵥ w₀ +
              (psdSqrt P₀ * (Φᵀ * (Se⁻¹ * (Φ * psdSqrt P₀)))) *ᵥ x +
              (psdSqrt P₀ * (Φᵀ * (Se⁻¹ * Φ))) *ᵥ w₀ := by
            simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mul,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
      _ = (psdSqrt P₀ * Φᵀ * Se⁻¹ * Φ * psdSqrt P₀ + 1) *ᵥ x +
            (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) + psdSqrt P₀ *ᵥ (P₀⁻¹ *ᵥ w₀) := by
            rw [hx1]
            simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]; abel
  have hr : psdSqrt P₀ *ᵥ ((Φᵀ * Se⁻¹) *ᵥ y + P₀⁻¹ *ᵥ w₀) =
      (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ y + psdSqrt P₀ *ᵥ (P₀⁻¹ *ᵥ w₀) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hl, hr, Matrix.mulVec_sub]
  constructor
  · intro h; rw [h]; abel
  · intro h
    have h' : (psdSqrt P₀ * Φᵀ * Se⁻¹ * Φ * psdSqrt P₀ + 1) *ᵥ x +
        (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ (Φ *ᵥ w₀) =
        (psdSqrt P₀ * Φᵀ * Se⁻¹) *ᵥ y := add_right_cancel h
    rw [← h']; abel

/-- Non-degenerate `Fin 2` counterexample showing that the literal unweighted Euclidean normal
equation `(P₀ᵀ * Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (P₀ᵀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ w₀)` with
positive-definite `P₀ = 2 • 1` yields `P₀ *ᵥ x + w₀ ≠ posteriorMean w₀ P₀ Φ Se y`. -/
theorem covChange_literal_counterexample :
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Se : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![3, 0]
    let x : Fin 2 → ℝ := ![6 / 5, 0]
    P₀.PosDef ∧ Se.PosDef ∧
      (P₀ᵀ * Φᵀ * Se⁻¹ * Φ * P₀ + 1) *ᵥ x = (P₀ᵀ * Φᵀ * Se⁻¹) *ᵥ (y - Φ *ᵥ 0) ∧
      P₀ *ᵥ x + 0 ≠ posteriorMean 0 P₀ Φ Se y := by
  dsimp only
  have hP₀ : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hP₀, Matrix.PosDef.one, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro heq
    have hdet : IsUnit (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ +
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_posteriorPrecision hP₀ 1 Matrix.PosDef.one)
    have hm := congr_arg (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ +
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * 1).mulVec heq
    rw [posteriorMean_def, posteriorCov_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hm
    have h0 := congr_fun hm 0
    rw [hinv2] at h0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

end Papers.arxiv_2406_17597
