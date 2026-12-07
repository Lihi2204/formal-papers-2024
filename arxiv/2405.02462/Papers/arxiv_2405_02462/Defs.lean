module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Regression and Gradient Descent Definitions

This module defines the linear regression data-generating model, empirical mean-squared-error
training objective, single-step gradient descent update, residual error matrix, pointwise
generalization loss, optimal step-size formulas, generalization variance polynomial, and
centered minimum-norm / least-squares regression estimators on canonical matrix and Euclidean
carriers, together with product-measure and independent-entry Gaussian law characterizations.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».rowMatrix`, `frobenius_norm_sq_eq_sum_sq`,
  `frobenius_norm_sq_eq_trace_transpose_mul`: Isometric embedding of a scalar-output weight
  vector in `EuclideanSpace ℝ (Fin n)` as a `1 × n` matrix and real Frobenius norm identities.
* `Papers.«arxiv-2405.02462».sampleGramMatrix`, `linearResponse`, `scalarLinearResponse`:
  Design Gram matrix `X * Xᵀ` and noisy linear response models in matrix and scalar form.
* `Papers.«arxiv-2405.02462».empiricalMseLoss`, `gdWeightUpdate`, `gdUpdatedWeights`,
  `gdResidualMatrix`, `gdPointwiseLoss`: Empirical MSE loss, exact quadratic Frobenius gradient
  expansion, one-step gradient descent update, residual matrix, and pointwise test loss, along
  with scalar (`m = 1`) and noiseless systematic loss counterparts.
* `Papers.«arxiv-2405.02462».optimalStepSize`, `scalarOptimalStepSize`,
  `noiselessOptimalStepSize`, `gdVarianceBound`: Closed-form step sizes and finite-sample
  generalization variance bound polynomial.
* `Papers.«arxiv-2405.02462».lsqWeights`, `lsqScalarWeights`, `lsqPointwiseLoss`,
  `lsqScalarPointwiseLoss`: Centered Moore-Penrose estimator, measurability of `Matrix.pinv`,
  and Lagrangian minimum-Frobenius-norm optimality in the full-column-rank regime.
* `Papers.«arxiv-2405.02462».hasLaw_four_prod`,
  `hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun`, `hasLaw_stdGaussian_iff_iIndepFun`:
  Product-law assembly for independent random tuples and equivalence between standard
  matrix-normal / Euclidean Gaussian laws and i.i.d. entries.

## Source correspondence

* `arXiv:2405.02462v2` (`ex_article.tex`):
  * Problem setup, one-step gradient descent, and expected generalization error
    (`\label{sec:exgenerr}`, `\label{thm:EE}`, `\label{eq:ExpectedLoss}`).
  * Finite-sample variance bound and noiseless systematic error
    (`\label{sec:bounds}`, `\label{thm:BB}`).
  * Centered minimum-norm and least-squares regression (`\label{sec:LSQ}`, `\label{thm:LSQ}`).

* Formalization notes (`README.md#formalization-notes`):
  * Theorems `\label{thm:EE}`, `\label{thm:BB}`, and `\label{thm:LSQ}` write `σ² z_i` in prose,
    whereas the introduction and all proofs use `y_i = W₁ x_i + σ z_i` (`linearResponse`,
    `scalarLinearResponse`).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

variable {m n N : ℕ}

/-! ### Row-matrix and Frobenius norm bridges -/

/-- Embeds a vector in `EuclideanSpace ℝ (Fin n)` as a `1 × n` real row matrix. -/
def rowMatrix (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ w j
theorem rowMatrix_def (w : EuclideanSpace ℝ (Fin n)) :
    rowMatrix w = Matrix.of fun _ j ↦ w j := by rfl
@[simp, grind =] theorem rowMatrix_apply (w : EuclideanSpace ℝ (Fin n)) (i : Fin 1) (j : Fin n) :
    rowMatrix w i j = w j := by rfl

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]

/-- The squared Frobenius norm of a real matrix equals the trace of `Aᵀ * A`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

@[simp] theorem frobenius_norm_sq_rowMatrix (w : EuclideanSpace ℝ (Fin n)) :
    ‖rowMatrix w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq]
  simp only [rowMatrix_apply, Real.norm_eq_abs, sq_abs]

@[simp] theorem trace_transpose_mul_rowMatrix (w : EuclideanSpace ℝ (Fin n)) :
    ((rowMatrix w)ᵀ * rowMatrix w).trace = ‖w‖ ^ 2 := by
  rw [← frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_rowMatrix]

/-- Subtraction commutes with `rowMatrix`. -/
theorem rowMatrix_sub (u v : EuclideanSpace ℝ (Fin n)) :
    rowMatrix (u - v) = rowMatrix u - rowMatrix v := by ext; simp

@[simp] theorem rowMatrix_zero : rowMatrix (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext; simp

/-! ### Sample Gram matrix and linear response models -/

/-- Sample Gram matrix `Q = X * Xᵀ` of an `n × N` design matrix `X`. -/
def sampleGramMatrix (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ := X * Xᵀ
theorem sampleGramMatrix_def (X : Matrix (Fin n) (Fin N) ℝ) : sampleGramMatrix X = X * Xᵀ := by rfl
@[simp, grind =] theorem sampleGramMatrix_apply (X : Matrix (Fin n) (Fin N) ℝ) (i j : Fin n) :
    sampleGramMatrix X i j = ∑ r : Fin N, X i r * X j r := by
  simp [sampleGramMatrix_def, Matrix.mul_apply]

@[simp] theorem sampleGramMatrix_transpose (X : Matrix (Fin n) (Fin N) ℝ) :
    (sampleGramMatrix X)ᵀ = sampleGramMatrix X := by
  rw [sampleGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The sample Gram matrix `X * Xᵀ` is positive semidefinite. -/
theorem sampleGramMatrix_posSemidef (X : Matrix (Fin n) (Fin N) ℝ) :
    (sampleGramMatrix X).PosSemidef := by
  simpa only [sampleGramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

/-- Multi-output noisy linear response matrix `Y = W₁ * X + σ • Z`. -/
def linearResponse (W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Z : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin N) ℝ := W₁ * X + σ • Z
theorem linearResponse_def (W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Z : Matrix (Fin m) (Fin N) ℝ) : linearResponse W₁ σ X Z = W₁ * X + σ • Z := by rfl
@[simp, grind =] theorem linearResponse_apply (W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (r : Fin N) :
    linearResponse W₁ σ X Z i r = ∑ k : Fin n, W₁ i k * X k r + σ * Z i r := by
  simp [linearResponse_def, Matrix.mul_apply]

/-- Scalar-output noisy linear response vector `y = Xᵀ w₁ + σ z` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def scalarLinearResponse (w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Xᵀ *ᵥ w₁.ofLp + σ • z.ofLp)
theorem scalarLinearResponse_def (w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    scalarLinearResponse w₁ σ X z = WithLp.toLp 2 (Xᵀ *ᵥ w₁.ofLp + σ • z.ofLp) := by rfl
@[simp, grind =] theorem scalarLinearResponse_apply (w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) (r : Fin N) :
    scalarLinearResponse w₁ σ X z r = (Xᵀ *ᵥ w₁.ofLp) r + σ * z r := by rfl

/-- Embedding `scalarLinearResponse` via `rowMatrix` agrees with `linearResponse`. -/
theorem rowMatrix_scalarLinearResponse (w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    rowMatrix (scalarLinearResponse w₁ σ X z) =
      linearResponse (rowMatrix w₁) σ X (rowMatrix z) := by
  ext i r; simp [Matrix.mulVec, dotProduct, mul_comm]

/-! ### Empirical MSE training loss and one-step gradient descent -/

/-- Empirical mean-squared-error training objective `(1 / (2 N)) ‖W X - Y‖_F^2`. -/
noncomputable def empiricalMseLoss (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) : ℝ := (1 / (2 * (N : ℝ))) * ‖W * X - Y‖ ^ 2
theorem empiricalMseLoss_def (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    empiricalMseLoss X Y W = (1 / (2 * (N : ℝ))) * ‖W * X - Y‖ ^ 2 := by rfl

/-- The empirical MSE training objective is always nonnegative. -/
theorem empiricalMseLoss_nonneg (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ empiricalMseLoss X Y W := by
  rw [empiricalMseLoss_def]; positivity

/-- Exact second-order Frobenius Taylor expansion of `empiricalMseLoss`. -/
theorem empiricalMseLoss_add (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W H : Matrix (Fin m) (Fin n) ℝ) :
    empiricalMseLoss X Y (W + H) = empiricalMseLoss X Y W +
      (1 / (N : ℝ)) * ⟪(W * X - Y) * Xᵀ, H⟫_ℝ + (1 / (2 * (N : ℝ))) * ‖H * X‖ ^ 2 := by
  have hsplit : (W + H) * X - Y = (W * X - Y) + H * X := by
    rw [Matrix.add_mul, add_sub_right_comm]
  have hinner : ⟪W * X - Y, H * X⟫_ℝ = ⟪(W * X - Y) * Xᵀ, H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc (W * X - Y)ᵀ H X,
      Matrix.trace_mul_comm ((W * X - Y)ᵀ * H) X, Matrix.mul_assoc]
  rw [empiricalMseLoss_def, empiricalMseLoss_def, hsplit, norm_add_sq_real, hinner]
  simp only [one_div, mul_inv_rev]; ring

/-- Single-step gradient descent weight increment `ΔW = -(η / N) (W₀ X - Y) Xᵀ`. -/
noncomputable def gdWeightUpdate (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -(η / (N : ℝ)) • ((W₀ * X - Y) * Xᵀ)
theorem gdWeightUpdate_def (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) :
    gdWeightUpdate η W₀ X Y = -(η / (N : ℝ)) • ((W₀ * X - Y) * Xᵀ) := by rfl
@[simp, grind =] theorem gdWeightUpdate_apply (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (j : Fin n) :
    gdWeightUpdate η W₀ X Y i j =
      -(η / (N : ℝ) * ∑ r : Fin N, (∑ k : Fin n, W₀ i k * X k r - Y i r) * X j r) := by
  simp [gdWeightUpdate_def, Matrix.mul_apply]

/-- Decomposition of the gradient descent increment under `Y = W₁ X + σ Z`. -/
theorem gdWeightUpdate_linearResponse (η : ℝ) (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) :
    gdWeightUpdate η W₀ X (linearResponse W₁ σ X Z) =
      (η / (N : ℝ)) • ((W₁ - W₀) * sampleGramMatrix X) + (σ * (η / (N : ℝ))) • (Z * Xᵀ) := by
  rw [gdWeightUpdate_def, linearResponse_def, sampleGramMatrix_def]
  have hsub : -(W₀ * X - (W₁ * X + σ • Z)) = (W₁ - W₀) * X + σ • Z := by rw [Matrix.sub_mul]; abel
  rw [neg_smul, ← smul_neg, ← Matrix.neg_mul, hsub, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.smul_mul, smul_add, smul_smul, mul_comm (η / (N : ℝ)) σ]

/-- Updated weight matrix `W₀ + ΔW` after one step of gradient descent. -/
noncomputable def gdUpdatedWeights (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  W₀ + gdWeightUpdate η W₀ X Y
theorem gdUpdatedWeights_def (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) :
    gdUpdatedWeights η W₀ X Y = W₀ + gdWeightUpdate η W₀ X Y := by rfl
@[simp, grind =] theorem gdUpdatedWeights_apply (η : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (j : Fin n) :
    gdUpdatedWeights η W₀ X Y i j =
      W₀ i j - η / (N : ℝ) * ∑ r : Fin N, (∑ k : Fin n, W₀ i k * X k r - Y i r) * X j r := by
  simp [gdUpdatedWeights_def, sub_eq_add_neg]

/-- Weight error residual matrix `D = (W₁ - W₀) (I - (η / N) Q) - (σ η / N) Z Xᵀ`. -/
noncomputable def gdResidualMatrix (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (W₁ - W₀) * (1 - (η / (N : ℝ)) • sampleGramMatrix X) - (σ * (η / (N : ℝ))) • (Z * Xᵀ)
theorem gdResidualMatrix_def (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) :
    gdResidualMatrix W₀ W₁ σ η X Z =
      (W₁ - W₀) * (1 - (η / (N : ℝ)) • sampleGramMatrix X) - (σ * (η / (N : ℝ))) • (Z * Xᵀ) := by
  rfl
@[simp, grind =] theorem gdResidualMatrix_apply (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (j : Fin n) :
    gdResidualMatrix W₀ W₁ σ η X Z i j =
      (∑ k : Fin n, (W₁ i k - W₀ i k) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) k j - η / (N : ℝ) * ∑ r : Fin N, X k r * X j r)) -
        σ * (η / (N : ℝ)) * ∑ r : Fin N, Z i r * X j r := by
  simp [gdResidualMatrix_def, Matrix.mul_apply]

/-- The difference `W₁ - (W₀ + ΔW)` under the linear response model equals `gdResidualMatrix`. -/
theorem sub_gdUpdatedWeights_linearResponse (η : ℝ) (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) :
    W₁ - gdUpdatedWeights η W₀ X (linearResponse W₁ σ X Z) = gdResidualMatrix W₀ W₁ σ η X Z := by
  rw [gdUpdatedWeights_def, gdWeightUpdate_linearResponse, gdResidualMatrix_def,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]; abel

/-- Pointwise squared prediction error `‖W₁ x̂ + σ ẑ - (W₀ + ΔW) x̂‖²` at `(x̂, ẑ)`. -/
noncomputable def gdPointwiseLoss (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖W₁.toEuclideanLin xHat + σ • zHat -
    (gdUpdatedWeights η W₀ X (linearResponse W₁ σ X Z)).toEuclideanLin xHat‖ ^ 2
theorem gdPointwiseLoss_def (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    gdPointwiseLoss W₀ W₁ σ η X Z xHat zHat =
      ‖W₁.toEuclideanLin xHat + σ • zHat -
        (gdUpdatedWeights η W₀ X (linearResponse W₁ σ X Z)).toEuclideanLin xHat‖ ^ 2 := by rfl

/-- Pointwise gradient descent test loss is always nonnegative. -/
theorem gdPointwiseLoss_nonneg (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    0 ≤ gdPointwiseLoss W₀ W₁ σ η X Z xHat zHat := by rw [gdPointwiseLoss_def]; positivity

/-- Expresses `gdPointwiseLoss` in terms of `gdResidualMatrix`: `‖D x̂ + σ ẑ‖²`. -/
theorem gdPointwiseLoss_eq_norm_gdResidualMatrix (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    gdPointwiseLoss W₀ W₁ σ η X Z xHat zHat =
      ‖(gdResidualMatrix W₀ W₁ σ η X Z).toEuclideanLin xHat + σ • zHat‖ ^ 2 := by
  rw [gdPointwiseLoss_def, ← sub_gdUpdatedWeights_linearResponse, map_sub, LinearMap.sub_apply]
  congr 2; abel

private theorem measurable_euclidean_coord {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {v : Ω → EuclideanSpace ℝ (Fin k)} (hv : Measurable v) (i : Fin k) :
    Measurable fun ω ↦ v ω i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hv

private theorem measurable_norm_sq_toEuclideanLin_add {Ω : Type*} [MeasurableSpace Ω]
    (σ : ℝ) {M : Ω → Matrix (Fin m) (Fin n) ℝ} {x : Ω → EuclideanSpace ℝ (Fin n)}
    {z : Ω → EuclideanSpace ℝ (Fin m)} (hM : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hx : Measurable x) (hz : Measurable z) :
    Measurable fun ω ↦ ‖(M ω).toEuclideanLin (x ω) + σ • z ω‖ ^ 2 := by
  have heq : (fun ω ↦ ‖(M ω).toEuclideanLin (x ω) + σ • z ω‖ ^ 2) =
      fun ω ↦ ∑ i : Fin m, ((∑ j : Fin n, M ω i j * x ω j) + σ * z ω i) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hsum := Finset.measurable_sum Finset.univ fun j _ ↦
    (hM i j).mul (measurable_euclidean_coord hx j)
  exact (hsum.add (measurable_const.mul (measurable_euclidean_coord hz i))).pow_const 2

/-- Measurability of `gdPointwiseLoss` composed with measurable random inputs. -/
@[fun_prop] theorem measurable_gdPointwiseLoss {Ω : Type*} [MeasurableSpace Ω]
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable X) (hZ : Measurable Z) (hx : Measurable xHat) (hz : Measurable zHat) :
    Measurable fun ω ↦ gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω) := by
  simp only [gdPointwiseLoss_eq_norm_gdResidualMatrix]
  refine measurable_norm_sq_toEuclideanLin_add σ (fun i j ↦ ?_) hx hz
  simp only [gdResidualMatrix_apply]
  have hXe (k : Fin n) (r : Fin N) := (Matrix.measurable_apply (i := k) (j := r)).comp hX
  have hZe (r : Fin N) := (Matrix.measurable_apply (i := i) (j := r)).comp hZ
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
    (measurable_const.sub (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun r _ ↦ (hXe k r).mul (hXe j r))))).sub ?_
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ (hZe r).mul (hXe j r))

/-! ### Scalar (`m = 1`) gradient descent counterparts -/

/-- Scalar-output (`m = 1`) gradient descent update `Δw = -(η / N) X (Xᵀ w₀ - y)`. -/
noncomputable def gdScalarWeightUpdate (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-(η / (N : ℝ)) • (X *ᵥ (Xᵀ *ᵥ w₀.ofLp - y.ofLp)))
theorem gdScalarWeightUpdate_def (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    gdScalarWeightUpdate η w₀ X y =
      WithLp.toLp 2 (-(η / (N : ℝ)) • (X *ᵥ (Xᵀ *ᵥ w₀.ofLp - y.ofLp))) := by rfl
@[simp, grind =] theorem gdScalarWeightUpdate_apply (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (j : Fin n) :
    gdScalarWeightUpdate η w₀ X y j = -(η / (N : ℝ) * (X *ᵥ (Xᵀ *ᵥ w₀.ofLp - y.ofLp)) j) := by
  simp [gdScalarWeightUpdate_def]

/-- Embedding `gdScalarWeightUpdate` via `rowMatrix` agrees with `gdWeightUpdate`. -/
theorem rowMatrix_gdScalarWeightUpdate (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    rowMatrix (gdScalarWeightUpdate η w₀ X y) =
      gdWeightUpdate η (rowMatrix w₀) X (rowMatrix y) := by
  ext i j
  simp only [rowMatrix_apply, gdScalarWeightUpdate_apply, gdWeightUpdate_apply, Matrix.mulVec,
    dotProduct, Pi.sub_apply, Matrix.transpose_apply]
  congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Scalar-output (`m = 1`) updated weight vector `w₀ + Δw` after one step of gradient descent. -/
noncomputable def gdScalarUpdatedWeights (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  w₀ + gdScalarWeightUpdate η w₀ X y
theorem gdScalarUpdatedWeights_def (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    gdScalarUpdatedWeights η w₀ X y = w₀ + gdScalarWeightUpdate η w₀ X y := by rfl
@[simp, grind =] theorem gdScalarUpdatedWeights_apply (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (j : Fin n) :
    gdScalarUpdatedWeights η w₀ X y j =
      w₀ j - η / (N : ℝ) * (X *ᵥ (Xᵀ *ᵥ w₀.ofLp - y.ofLp)) j := by
  simp [gdScalarUpdatedWeights_def, sub_eq_add_neg]

/-- Embedding `gdScalarUpdatedWeights` via `rowMatrix` agrees with `gdUpdatedWeights`. -/
theorem rowMatrix_gdScalarUpdatedWeights (η : ℝ) (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    rowMatrix (gdScalarUpdatedWeights η w₀ X y) =
      gdUpdatedWeights η (rowMatrix w₀) X (rowMatrix y) := by
  ext i j
  have h := congr_fun (congr_fun (rowMatrix_gdScalarWeightUpdate η w₀ X y) i) j
  simp only [rowMatrix_apply, gdScalarUpdatedWeights_def, PiLp.add_apply,
    gdUpdatedWeights_def, Matrix.add_apply] at h ⊢
  rw [h]

/-- Scalar-output (`m = 1`) pointwise squared error `(⟪w₁, x̂⟫ + σ ẑ - ⟪w₀ + Δw, x̂⟫)²`. -/
noncomputable def gdScalarPointwiseLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) : ℝ :=
  (⟪w₁, xHat⟫_ℝ + σ * zHat -
    ⟪gdScalarUpdatedWeights η w₀ X (scalarLinearResponse w₁ σ X z), xHat⟫_ℝ) ^ 2
theorem gdScalarPointwiseLoss_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    gdScalarPointwiseLoss w₀ w₁ σ η X z xHat zHat =
      (⟪w₁, xHat⟫_ℝ + σ * zHat -
        ⟪gdScalarUpdatedWeights η w₀ X (scalarLinearResponse w₁ σ X z), xHat⟫_ℝ) ^ 2 := by rfl

/-- Scalar pointwise gradient descent test loss is always nonnegative. -/
theorem gdScalarPointwiseLoss_nonneg (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    0 ≤ gdScalarPointwiseLoss w₀ w₁ σ η X z xHat zHat := by
  rw [gdScalarPointwiseLoss_def]; positivity

private theorem toEuclideanLin_rowMatrix_zero (u x : EuclideanSpace ℝ (Fin n)) :
    (rowMatrix u).toEuclideanLin x 0 = ⟪u, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Exact bridge identifying `gdScalarPointwiseLoss` with `gdPointwiseLoss` at `m = 1`. -/
theorem gdScalarPointwiseLoss_eq_gdPointwiseLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    gdScalarPointwiseLoss w₀ w₁ σ η X z xHat zHat =
      gdPointwiseLoss (rowMatrix w₀) (rowMatrix w₁) σ η X (rowMatrix z) xHat
        (EuclideanSpace.single 0 zHat) := by
  rw [gdPointwiseLoss_def, ← rowMatrix_scalarLinearResponse, ← rowMatrix_gdScalarUpdatedWeights,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [toEuclideanLin_rowMatrix_zero, Real.norm_eq_abs, sq_abs, gdScalarPointwiseLoss_def]

private theorem measurable_rowMatrix_comp {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable fun ω ↦ rowMatrix (v ω) := by
  change Measurable fun ω (_ : Fin 1) (j : Fin n) ↦ v ω j
  exact Measurable.of_eval fun _ ↦ Measurable.of_eval fun j ↦ measurable_euclidean_coord hv j

private theorem measurable_single_zero_comp {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → ℝ} (hz : Measurable z) :
    Measurable fun ω ↦ EuclideanSpace.single (0 : Fin 1) (z ω) := by
  have hpi : Measurable fun ω (i : Fin 1) ↦ (if i = 0 then z ω else 0 : ℝ) :=
    Measurable.of_eval fun i ↦ by fin_cases i; simpa using hz
  convert (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp hpi with ω; ext i; fin_cases i; simp

/-- Measurability of `gdScalarPointwiseLoss` composed with measurable random inputs. -/
@[fun_prop] theorem measurable_gdScalarPointwiseLoss {Ω : Type*} [MeasurableSpace Ω]
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {z : Ω → EuclideanSpace ℝ (Fin N)}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hX : Measurable X) (hz : Measurable z) (hx : Measurable xHat) (hzHat : Measurable zHat) :
    Measurable fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) := by
  simp only [gdScalarPointwiseLoss_eq_gdPointwiseLoss]
  exact measurable_gdPointwiseLoss (rowMatrix w₀) (rowMatrix w₁) σ η hX
    (measurable_rowMatrix_comp hz) hx (measurable_single_zero_comp hzHat)

/-- Noiseless (`σ = 0`) systematic component of the scalar gradient descent test loss. -/
noncomputable def gdSystematicLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (xHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gdScalarPointwiseLoss w₀ w₁ 0 η X 0 xHat 0
theorem gdSystematicLoss_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    gdSystematicLoss w₀ w₁ η X xHat = gdScalarPointwiseLoss w₀ w₁ 0 η X 0 xHat 0 := by rfl

/-- The systematic loss is always nonnegative. -/
theorem gdSystematicLoss_nonneg (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gdSystematicLoss w₀ w₁ η X xHat := by
  rw [gdSystematicLoss_def]; exact gdScalarPointwiseLoss_nonneg w₀ w₁ 0 η X 0 xHat 0

/-- Expresses `gdSystematicLoss` as `⟪(I - (η / N) Q) (w₁ - w₀), x̂⟫²`. -/
theorem gdSystematicLoss_eq_sq_inner (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    gdSystematicLoss w₀ w₁ η X xHat =
      ⟪(1 - (η / (N : ℝ)) • sampleGramMatrix X).toEuclideanLin (w₁ - w₀), xHat⟫_ℝ ^ 2 := by
  rw [gdSystematicLoss_def, gdScalarPointwiseLoss_def]; congr 1
  have hdiff : w₁ - gdScalarUpdatedWeights η w₀ X (scalarLinearResponse w₁ 0 X 0) =
      (1 - (η / (N : ℝ)) • sampleGramMatrix X).toEuclideanLin (w₁ - w₀) := by
    ext j
    have hmul : Xᵀ *ᵥ w₀.ofLp - Xᵀ *ᵥ w₁.ofLp = -(Xᵀ *ᵥ (w₁ - w₀).ofLp) := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; abel
    simp only [PiLp.sub_apply, gdScalarUpdatedWeights_apply, scalarLinearResponse_def, zero_smul,
      add_zero, Matrix.toLpLin_apply, hmul, Matrix.mulVec_neg, Pi.neg_apply, sampleGramMatrix_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [zero_mul, add_zero, ← inner_sub_left, hdiff]

/-- Measurability of `gdSystematicLoss` composed with measurable random inputs. -/
@[fun_prop] theorem measurable_gdSystematicLoss {Ω : Type*} [MeasurableSpace Ω]
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hx : Measurable xHat) :
    Measurable fun ω ↦ gdSystematicLoss w₀ w₁ η (X ω) (xHat ω) := by
  simp only [gdSystematicLoss_def]
  exact measurable_gdScalarPointwiseLoss w₀ w₁ 0 η hX measurable_const hx measurable_const

/-! ### Optimal step sizes and generalization variance polynomial -/

/-- Optimal gradient descent step size minimizing expected multi-output test error. -/
noncomputable def optimalStepSize (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + (σ ^ 2 / ‖W₁ - W₀‖ ^ 2) * (m : ℝ) * (n : ℝ))
theorem optimalStepSize_def (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (N : ℕ) :
    optimalStepSize W₀ W₁ σ N =
      (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + (σ ^ 2 / ‖W₁ - W₀‖ ^ 2) * (m : ℝ) * (n : ℝ)) := by rfl

/-- Optimal gradient descent step size for scalar-output (`m = 1`) regression. -/
noncomputable def scalarOptimalStepSize (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + (σ ^ 2 / ‖w₁ - w₀‖ ^ 2) * (n : ℝ))
theorem scalarOptimalStepSize_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (N : ℕ) :
    scalarOptimalStepSize w₀ w₁ σ N =
      (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + (σ ^ 2 / ‖w₁ - w₀‖ ^ 2) * (n : ℝ)) := by rfl

/-- `scalarOptimalStepSize` agrees with `optimalStepSize` at `m = 1` via `rowMatrix`. -/
theorem scalarOptimalStepSize_eq_optimalStepSize (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (N : ℕ) :
    scalarOptimalStepSize w₀ w₁ σ N = optimalStepSize (rowMatrix w₀) (rowMatrix w₁) σ N := by
  rw [scalarOptimalStepSize_def, optimalStepSize_def, ← rowMatrix_sub,
    frobenius_norm_sq_rowMatrix, Nat.cast_one, mul_one]

/-- Signal-to-noise-free optimal step size `N / (N + n + 1)`. -/
noncomputable def noiselessOptimalStepSize (n N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1)
theorem noiselessOptimalStepSize_def (n N : ℕ) :
    noiselessOptimalStepSize n N = (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1) := by rfl

@[simp, grind =] theorem optimalStepSize_zero_noise (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) :
    optimalStepSize W₀ W₁ 0 N = noiselessOptimalStepSize n N := by
  simp [optimalStepSize_def, noiselessOptimalStepSize_def]

@[simp, grind =] theorem scalarOptimalStepSize_zero_noise (w₀ w₁ : EuclideanSpace ℝ (Fin n))
    (N : ℕ) : scalarOptimalStepSize w₀ w₁ 0 N = noiselessOptimalStepSize n N := by
  simp [scalarOptimalStepSize_def, noiselessOptimalStepSize_def]

/-- Algebraic identity `N / (N + n + 1) = 1 - (n + 1) / (N + n + 1)`. -/
theorem noiselessOptimalStepSize_eq_one_sub (n N : ℕ) :
    noiselessOptimalStepSize n N = 1 - ((n : ℝ) + 1) / ((N : ℝ) + (n : ℝ) + 1) := by
  rw [noiselessOptimalStepSize_def]
  have hpos : (0 : ℝ) < (N : ℝ) + (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- Finite-sample variance polynomial `V` for unit-step scalar gradient descent. -/
noncomputable def gdVarianceBound (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (N : ℕ) : ℝ :=
  σ ^ 4 * (2 + (12 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
      (6 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 + (4 * (n : ℝ)) / (N : ℝ)) +
    σ ^ 2 * ‖w₁ - w₀‖ ^ 2 *
      ((72 + 60 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
        (12 + 16 * (n : ℝ) + 4 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 + (4 + 4 * (n : ℝ)) / (N : ℝ)) +
    ‖w₁ - w₀‖ ^ 4 *
      ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
        (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2)
theorem gdVarianceBound_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (N : ℕ) :
    gdVarianceBound w₀ w₁ σ N =
      σ ^ 4 * (2 + (12 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (6 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 + (4 * (n : ℝ)) / (N : ℝ)) +
        σ ^ 2 * ‖w₁ - w₀‖ ^ 2 *
          ((72 + 60 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
            (12 + 16 * (n : ℝ) + 4 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 + (4 + 4 * (n : ℝ)) / (N : ℝ)) +
        ‖w₁ - w₀‖ ^ 4 *
          ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
            (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) := by rfl

/-- The finite-sample variance polynomial `gdVarianceBound` is nonnegative. -/
theorem gdVarianceBound_nonneg (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (N : ℕ) :
    0 ≤ gdVarianceBound w₀ w₁ σ N := by rw [gdVarianceBound_def]; positivity

@[simp, grind =] theorem gdVarianceBound_zero_noise (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    gdVarianceBound w₀ w₁ 0 N =
      ‖w₁ - w₀‖ ^ 4 * ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
        (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) := by simp [gdVarianceBound_def]

/-! ### Moore-Penrose pseudoinverse measurability and centered least-squares estimator -/

/-- On a positive-semidefinite real matrix, `Matrix.pinv` agrees with
`Matrix.covariancePseudoInverse`. -/
theorem pinv_eq_covariancePseudoInverse_of_posSemidef {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) : C.pinv = C.covariancePseudoInverse :=
  Matrix.eq_covariancePseudoInverse_of_penrose hC (Matrix.mul_pinv_mul_self C)
    (Matrix.pinv_mul_self_mul_pinv C) (Matrix.isHermitian_mul_pinv C)
    (Matrix.isHermitian_pinv_mul C)

/-- Expresses `X.pinv` via the spectral `covariancePseudoInverse` of `Xᵀ * X`. -/
theorem pinv_eq_covariancePseudoInverse_mul_transpose (X : Matrix (Fin n) (Fin N) ℝ) :
    X.pinv = (Xᵀ * X).covariancePseudoInverse * Xᵀ := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  rw [← Matrix.pinv_transpose_mul_self_mul_transpose X,
    pinv_eq_covariancePseudoInverse_of_posSemidef hpsd]

/-- Borel measurability of the Moore-Penrose pseudoinverse on `n × N` real matrices. -/
theorem measurable_pinv :
    Measurable (Matrix.pinv : Matrix (Fin n) (Fin N) ℝ → Matrix (Fin N) (Fin n) ℝ) := by
  have hfun : (Matrix.pinv : Matrix (Fin n) (Fin N) ℝ → Matrix (Fin N) (Fin n) ℝ) =
      fun X ↦ (Xᵀ * X).covariancePseudoInverse * Xᵀ :=
    funext pinv_eq_covariancePseudoInverse_mul_transpose
  rw [hfun]
  have hXT : Measurable fun X : Matrix (Fin n) (Fin N) ℝ ↦ Xᵀ :=
    continuous_id.matrix_transpose.measurable
  have hXTX := TauCeti.measurable_matrix_mul.comp (hXT.prodMk measurable_id)
  exact TauCeti.measurable_matrix_mul.comp
    ((Matrix.measurable_covariancePseudoInverse.comp hXTX).prodMk hXT)

/-- Centered minimum-norm / least-squares estimator `W = W₀ + (Y - W₀ X) X⁺`. -/
noncomputable def lsqWeights (W₀ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Y : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin n) ℝ := W₀ + (Y - W₀ * X) * X.pinv
theorem lsqWeights_def (W₀ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Y : Matrix (Fin m) (Fin N) ℝ) : lsqWeights W₀ X Y = W₀ + (Y - W₀ * X) * X.pinv := by rfl
@[simp, grind =] theorem lsqWeights_apply (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (j : Fin n) :
    lsqWeights W₀ X Y i j =
      W₀ i j + ∑ r : Fin N, (Y i r - ∑ k : Fin n, W₀ i k * X k r) * X.pinv r j := by
  simp [lsqWeights_def, Matrix.mul_apply]

/-- Weight error `W₁ - W` of `lsqWeights` under `Y = W₁ X + σ Z`. -/
theorem sub_lsqWeights_linearResponse (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) :
    W₁ - lsqWeights W₀ X (linearResponse W₁ σ X Z) =
      (W₁ - W₀) * (1 - X * X.pinv) - σ • (Z * X.pinv) := by
  rw [lsqWeights_def, linearResponse_def]
  have hlin : W₁ * X + σ • Z - W₀ * X = (W₁ - W₀) * X + σ • Z := by rw [Matrix.sub_mul]; abel
  rw [hlin, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Scalar-output (`m = 1`) centered estimator `w = w₀ + (X⁺)ᵀ (y - Xᵀ w₀)`. -/
noncomputable def lsqScalarWeights (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (w₀.ofLp + X.pinvᵀ *ᵥ (y.ofLp - Xᵀ *ᵥ w₀.ofLp))
theorem lsqScalarWeights_def (w₀ : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    lsqScalarWeights w₀ X y = WithLp.toLp 2 (w₀.ofLp + X.pinvᵀ *ᵥ (y.ofLp - Xᵀ *ᵥ w₀.ofLp)) := by
  rfl
@[simp, grind =] theorem lsqScalarWeights_apply (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (j : Fin n) :
    lsqScalarWeights w₀ X y j = w₀ j + (X.pinvᵀ *ᵥ (y.ofLp - Xᵀ *ᵥ w₀.ofLp)) j := by rfl

/-- Embedding `lsqScalarWeights` via `rowMatrix` agrees with `lsqWeights`. -/
theorem rowMatrix_lsqScalarWeights (w₀ : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    rowMatrix (lsqScalarWeights w₀ X y) = lsqWeights (rowMatrix w₀) X (rowMatrix y) := by
  ext i j
  simp only [rowMatrix_apply, lsqScalarWeights_apply, lsqWeights_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.sub_apply]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Pointwise squared prediction error `‖W₁ x̂ + σ ẑ - W_LSQ x̂‖²` of `lsqWeights`. -/
noncomputable def lsqPointwiseLoss (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖W₁.toEuclideanLin xHat + σ • zHat -
    (lsqWeights W₀ X (linearResponse W₁ σ X Z)).toEuclideanLin xHat‖ ^ 2
theorem lsqPointwiseLoss_def (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    lsqPointwiseLoss W₀ W₁ σ X Z xHat zHat =
      ‖W₁.toEuclideanLin xHat + σ • zHat -
        (lsqWeights W₀ X (linearResponse W₁ σ X Z)).toEuclideanLin xHat‖ ^ 2 := by rfl

/-- Pointwise least-squares test loss is always nonnegative. -/
theorem lsqPointwiseLoss_nonneg (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    0 ≤ lsqPointwiseLoss W₀ W₁ σ X Z xHat zHat := by rw [lsqPointwiseLoss_def]; positivity

/-- Expresses `lsqPointwiseLoss` via `(W₁ - W₀)(I - X X⁺) - σ Z X⁺`. -/
theorem lsqPointwiseLoss_eq_norm_sub (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    lsqPointwiseLoss W₀ W₁ σ X Z xHat zHat =
      ‖((W₁ - W₀) * (1 - X * X.pinv) - σ • (Z * X.pinv)).toEuclideanLin xHat + σ • zHat‖ ^ 2 := by
  rw [lsqPointwiseLoss_def, ← sub_lsqWeights_linearResponse, map_sub, LinearMap.sub_apply]
  congr 2; abel

/-- Measurability of `lsqPointwiseLoss` composed with measurable random inputs. -/
@[fun_prop] theorem measurable_lsqPointwiseLoss {Ω : Type*} [MeasurableSpace Ω]
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable X) (hZ : Measurable Z) (hx : Measurable xHat) (hz : Measurable zHat) :
    Measurable fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) := by
  simp only [lsqPointwiseLoss_eq_norm_sub]
  have hpinv : Measurable fun ω ↦ (X ω).pinv := measurable_pinv.comp hX
  refine measurable_norm_sq_toEuclideanLin_add σ (fun i j ↦ ?_) hx hz
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hXe (k : Fin n) (r : Fin N) := (Matrix.measurable_apply (i := k) (j := r)).comp hX
  have hPe (r : Fin N) (k : Fin n) := (Matrix.measurable_apply (i := r) (j := k)).comp hpinv
  have hZe (r : Fin N) := (Matrix.measurable_apply (i := i) (j := r)).comp hZ
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
    (measurable_const.sub
      (Finset.measurable_sum Finset.univ fun r _ ↦ (hXe k r).mul (hPe r j)))).sub ?_
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ (hZe r).mul (hPe r j))

/-- Scalar-output (`m = 1`) pointwise squared prediction error of `lsqScalarWeights`. -/
noncomputable def lsqScalarPointwiseLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) : ℝ :=
  (⟪w₁, xHat⟫_ℝ + σ * zHat -
    ⟪lsqScalarWeights w₀ X (scalarLinearResponse w₁ σ X z), xHat⟫_ℝ) ^ 2
theorem lsqScalarPointwiseLoss_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    lsqScalarPointwiseLoss w₀ w₁ σ X z xHat zHat =
      (⟪w₁, xHat⟫_ℝ + σ * zHat -
        ⟪lsqScalarWeights w₀ X (scalarLinearResponse w₁ σ X z), xHat⟫_ℝ) ^ 2 := by rfl

/-- Scalar pointwise least-squares test loss is always nonnegative. -/
theorem lsqScalarPointwiseLoss_nonneg (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    0 ≤ lsqScalarPointwiseLoss w₀ w₁ σ X z xHat zHat := by
  rw [lsqScalarPointwiseLoss_def]; positivity

/-- Exact bridge identifying `lsqScalarPointwiseLoss` with `lsqPointwiseLoss` at `m = 1`. -/
theorem lsqScalarPointwiseLoss_eq_lsqPointwiseLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    lsqScalarPointwiseLoss w₀ w₁ σ X z xHat zHat =
      lsqPointwiseLoss (rowMatrix w₀) (rowMatrix w₁) σ X (rowMatrix z) xHat
        (EuclideanSpace.single 0 zHat) := by
  rw [lsqPointwiseLoss_def, ← rowMatrix_scalarLinearResponse, ← rowMatrix_lsqScalarWeights,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [toEuclideanLin_rowMatrix_zero, Real.norm_eq_abs, sq_abs, lsqScalarPointwiseLoss_def]

/-- Measurability of `lsqScalarPointwiseLoss` composed with measurable random inputs. -/
@[fun_prop] theorem measurable_lsqScalarPointwiseLoss {Ω : Type*} [MeasurableSpace Ω]
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {z : Ω → EuclideanSpace ℝ (Fin N)}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hX : Measurable X) (hz : Measurable z) (hx : Measurable xHat) (hzHat : Measurable zHat) :
    Measurable fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) := by
  simp only [lsqScalarPointwiseLoss_eq_lsqPointwiseLoss]
  exact measurable_lsqPointwiseLoss (rowMatrix w₀) (rowMatrix w₁) σ hX
    (measurable_rowMatrix_comp hz) hx (measurable_single_zero_comp hzHat)

/-! ### Lagrangian minimum-norm optimality and full-rank specializations -/

/-- Under-parametrized Lagrangian `ℒ(W, Λ) = tr((W - W₀)(W - W₀)ᵀ) + tr(Λᵀ (W X - Y))`. -/
def lsqLagrangian (W₀ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Y : Matrix (Fin m) (Fin N) ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin m) (Fin N) ℝ) : ℝ :=
  ((W - W₀) * (W - W₀)ᵀ).trace + (Λᵀ * (W * X - Y)).trace
theorem lsqLagrangian_def (W₀ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Y : Matrix (Fin m) (Fin N) ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin m) (Fin N) ℝ) :
    lsqLagrangian W₀ X Y W Λ = ((W - W₀) * (W - W₀)ᵀ).trace + (Λᵀ * (W * X - Y)).trace := by rfl

/-- When `X` has full column rank (`Function.Injective X.mulVec`), `X.pinv * X = 1`. -/
theorem pinv_mul_eq_one_of_mulVec_injective {X : Matrix (Fin n) (Fin N) ℝ}
    (hX : Function.Injective X.mulVec) : X.pinv * X = 1 := by
  have hUnit : IsUnit (Xᵀ * X) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hX
  rw [Matrix.pinv_eq_of_mulVec_injective hX, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]

/-- When `X` has full column rank, `lsqWeights W₀ X Y = W₀ + (Y - W₀ X) (Xᵀ X)⁻¹ Xᵀ`. -/
theorem lsqWeights_eq_of_mulVec_injective (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    (Y : Matrix (Fin m) (Fin N) ℝ) :
    lsqWeights W₀ X Y = W₀ + (Y - W₀ * X) * (Xᵀ * X)⁻¹ * Xᵀ := by
  rw [lsqWeights_def, Matrix.pinv_eq_of_mulVec_injective hX,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- First-order Lagrangian stationarity `2 • (W - W₀) + Λ * Xᵀ = 0` with `W * X = Y`
under full column rank uniquely recovers `W = lsqWeights W₀ X Y`. -/
theorem eq_lsqWeights_of_lagrangian_stationarity (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    {Y : Matrix (Fin m) (Fin N) ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {Λ : Matrix (Fin m) (Fin N) ℝ}
    (hStat : (2 : ℝ) • (W - W₀) + Λ * Xᵀ = 0) (hFeas : W * X = Y) :
    W = lsqWeights W₀ X Y := by
  have hUnit : IsUnit (Xᵀ * X) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hX
  have hWdiff : W - W₀ = (-(2⁻¹ : ℝ) • Λ) * Xᵀ := by
    have h := congrArg ((2⁻¹ : ℝ) • ·) (eq_neg_of_add_eq_zero_left hStat)
    simpa only [inv_smul_smul₀ (two_ne_zero' ℝ), smul_neg, neg_smul, Matrix.smul_mul,
      Matrix.neg_mul] using h
  have hYX : Y - W₀ * X = (-(2⁻¹ : ℝ) • Λ) * (Xᵀ * X) := by
    rw [← hFeas, ← Matrix.sub_mul, hWdiff, Matrix.mul_assoc]
  have hLam : -(2⁻¹ : ℝ) • Λ = (Y - W₀ * X) * (Xᵀ * X)⁻¹ := by
    have h := congrArg (· * (Xᵀ * X)⁻¹) hYX
    rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one] at h
    exact h.symm
  rw [lsqWeights_eq_of_mulVec_injective W₀ hX Y, ← hLam, ← hWdiff, add_sub_cancel]

/-- When `X` has full column rank, `lsqWeights W₀ X Y` interpolates the data: `W * X = Y`. -/
theorem lsqWeights_mul_eq_of_mulVec_injective (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    (Y : Matrix (Fin m) (Fin N) ℝ) : lsqWeights W₀ X Y * X = Y := by
  rw [lsqWeights_def, Matrix.add_mul, Matrix.mul_assoc, pinv_mul_eq_one_of_mulVec_injective hX,
    Matrix.mul_one, add_sub_cancel]

/-- Pythagorean decomposition of `‖W - W₀‖_F^2` around `lsqWeights W₀ X Y` over `{W | W * X = Y}`
when `X` has full column rank. -/
theorem norm_sq_sub_eq_lsqWeights_add (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    {Y : Matrix (Fin m) (Fin N) ℝ} {W : Matrix (Fin m) (Fin n) ℝ} (hW : W * X = Y) :
    ‖W - W₀‖ ^ 2 = ‖lsqWeights W₀ X Y - W₀‖ ^ 2 + ‖W - lsqWeights W₀ X Y‖ ^ 2 := by
  let Wstar := lsqWeights W₀ X Y
  have hsplit : W - W₀ = (Wstar - W₀) + (W - Wstar) := by abel
  have hzero : (W - Wstar) * X = 0 := by
    dsimp only [Wstar]
    rw [Matrix.sub_mul, hW, lsqWeights_mul_eq_of_mulVec_injective W₀ hX Y, sub_self]
  have horth : ⟪Wstar - W₀, W - Wstar⟫_ℝ = 0 := by
    have hWstar : Wstar - W₀ = ((Y - W₀ * X) * (Xᵀ * X).pinv) * Xᵀ := by
      dsimp only [Wstar]; rw [lsqWeights_def, add_sub_cancel_left,
        ← Matrix.pinv_transpose_mul_self_mul_transpose X, Matrix.mul_assoc]
    rw [hWstar, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose,
      Matrix.trace_mul_comm (X * ((Y - W₀ * X) * (Xᵀ * X).pinv)ᵀ) (W - Wstar),
      ← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.trace_zero]
  change ‖W - W₀‖ ^ 2 = ‖Wstar - W₀‖ ^ 2 + ‖W - Wstar‖ ^ 2
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- Minimum Frobenius norm optimality of `lsqWeights W₀ X Y` over `{W | W * X = Y}`. -/
theorem norm_sq_lsqWeights_sub_le (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    {Y : Matrix (Fin m) (Fin N) ℝ} {W : Matrix (Fin m) (Fin n) ℝ} (hW : W * X = Y) :
    ‖lsqWeights W₀ X Y - W₀‖ ^ 2 ≤ ‖W - W₀‖ ^ 2 := by
  rw [norm_sq_sub_eq_lsqWeights_add W₀ hX hW]; linarith [sq_nonneg ‖W - lsqWeights W₀ X Y‖]

/-- Uniqueness of the minimum Frobenius norm interpolant over `{W | W * X = Y}`. -/
theorem norm_sq_lsqWeights_sub_eq_iff (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.mulVec)
    {Y : Matrix (Fin m) (Fin N) ℝ} {W : Matrix (Fin m) (Fin n) ℝ} (hW : W * X = Y) :
    ‖lsqWeights W₀ X Y - W₀‖ ^ 2 = ‖W - W₀‖ ^ 2 ↔ W = lsqWeights W₀ X Y := by
  rw [norm_sq_sub_eq_lsqWeights_add W₀ hX hW]
  refine ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))), ?_⟩
  rintro rfl; simp

/-- When `X` has full row rank (`Function.Injective X.vecMul`), `X * X.pinv = 1`. -/
theorem mul_pinv_eq_one_of_vecMul_injective {X : Matrix (Fin n) (Fin N) ℝ}
    (hX : Function.Injective X.vecMul) : X * X.pinv = 1 := by
  have hUnit : IsUnit (X * Xᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hX
  rw [Matrix.pinv_eq_of_vecMul_injective hX, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]

/-- Over-parametrized least-squares reduction: when `Function.Injective X.vecMul`,
`lsqWeights W₀ X Y = Y * Xᵀ * (X * Xᵀ)⁻¹`. -/
theorem lsqWeights_eq_of_vecMul_injective (W₀ : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin N) ℝ} (hX : Function.Injective X.vecMul)
    (Y : Matrix (Fin m) (Fin N) ℝ) : lsqWeights W₀ X Y = Y * Xᵀ * (X * Xᵀ)⁻¹ := by
  rw [lsqWeights_def, Matrix.sub_mul, Matrix.mul_assoc W₀ X X.pinv,
    mul_pinv_eq_one_of_vecMul_injective hX, Matrix.mul_one, add_sub_cancel,
    Matrix.pinv_eq_of_vecMul_injective hX, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

/-! ### Product-law and i.i.d. Gaussian entry characterizations -/

/-- Assembles a three-factor product law `μ₁.prod (μ₂.prod μ₃)` from marginal laws and
sequential pairwise independence. -/
theorem hasLaw_three_prod {Ω α₁ α₂ α₃ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    {P : Measure Ω} [IsFiniteMeasure P] {μ₁ : Measure α₁} {μ₂ : Measure α₂} {μ₃ : Measure α₃}
    {f₁ : Ω → α₁} {f₂ : Ω → α₂} {f₃ : Ω → α₃}
    (h1 : HasLaw f₁ μ₁ P) (h2 : HasLaw f₂ μ₂ P) (h3 : HasLaw f₃ μ₃ P)
    (h12 : IndepFun f₁ f₂ P) (h123 : IndepFun (fun ω ↦ (f₁ ω, f₂ ω)) f₃ P) :
    HasLaw (fun ω ↦ (f₁ ω, f₂ ω, f₃ ω)) (μ₁.prod (μ₂.prod μ₃)) P := by
  have : IsFiniteMeasure μ₂ := h2.isFiniteMeasure_iff.mp ‹_›
  have : IsFiniteMeasure μ₃ := h3.isFiniteMeasure_iff.mp ‹_›
  have hLaw12 := (indepFun_iff_hasLaw_prodMk_prod h1 h2).mp h12
  exact (measurePreserving_prodAssoc μ₁ μ₂ μ₃).fun_comp_hasLaw
    ((indepFun_iff_hasLaw_prodMk_prod hLaw12 h3).mp h123)

/-- Assembles a four-factor product law `μ₁.prod (μ₂.prod (μ₃.prod μ₄))` from marginal laws and
sequential independence of `(X, Z, x̂, ẑ)`. -/
theorem hasLaw_four_prod {Ω α₁ α₂ α₃ α₄ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄]
    {P : Measure Ω} [IsFiniteMeasure P]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {μ₃ : Measure α₃} {μ₄ : Measure α₄}
    {f₁ : Ω → α₁} {f₂ : Ω → α₂} {f₃ : Ω → α₃} {f₄ : Ω → α₄}
    (hX : HasLaw f₁ μ₁ P) (hZ : HasLaw f₂ μ₂ P) (hx : HasLaw f₃ μ₃ P) (hz : HasLaw f₄ μ₄ P)
    (h12 : IndepFun f₁ f₂ P) (h123 : IndepFun (fun ω ↦ (f₁ ω, f₂ ω)) f₃ P)
    (h1234 : IndepFun (fun ω ↦ (f₁ ω, f₂ ω, f₃ ω)) f₄ P) :
    HasLaw (fun ω ↦ (f₁ ω, f₂ ω, f₃ ω, f₄ ω)) (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) P := by
  have : IsFiniteMeasure μ₁ := hX.isFiniteMeasure_iff.mp ‹_›
  have : IsFiniteMeasure μ₂ := hZ.isFiniteMeasure_iff.mp ‹_›
  have : IsFiniteMeasure μ₃ := hx.isFiniteMeasure_iff.mp ‹_›
  have : IsFiniteMeasure μ₄ := hz.isFiniteMeasure_iff.mp ‹_›
  have hLaw123 := hasLaw_three_prod hX hZ hx h12 h123
  have hLaw123_4 := (indepFun_iff_hasLaw_prodMk_prod hLaw123 hz).mp h1234
  have hmp1 := measurePreserving_prodAssoc μ₁ (μ₂.prod μ₃) μ₄
  have hmp2 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ μ₃ μ₄)
  exact hmp2.fun_comp_hasLaw (hmp1.fun_comp_hasLaw hLaw123_4)

private theorem hasLaw_comp_measurableEquiv_iff {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α}
    {X : Ω → α} (e : α ≃ᵐ β) :
    HasLaw X μ P ↔ HasLaw (fun ω ↦ e (X ω)) (μ.map e) P := by
  constructor
  · exact (MeasurePreserving.mk e.measurable rfl).fun_comp_hasLaw
  · intro h
    have hmp : MeasurePreserving e.symm (μ.map e) μ := ⟨e.symm.measurable, e.symm.map_map_symm⟩
    simpa only [e.symm_apply_apply] using hmp.fun_comp_hasLaw h

private def matrixUncurryMeasurableEquiv (n N : ℕ) :
    Matrix (Fin n) (Fin N) ℝ ≃ᵐ (Fin n × Fin N → ℝ) where
  toFun A ij := A ij.1 ij.2
  invFun f := Matrix.of fun i r ↦ f (i, r)
  left_inv _ := rfl
  right_inv f := by ext ⟨i, r⟩; rfl
  measurable_toFun :=
    Measurable.of_eval fun ij : Fin n × Fin N ↦ Matrix.measurable_apply (i := ij.1) (j := ij.2)
  measurable_invFun := by
    change Measurable fun (f : Fin n × Fin N → ℝ) (i : Fin n) (r : Fin N) ↦ f (i, r)
    exact Measurable.of_eval fun i ↦ Measurable.of_eval fun r ↦ measurable_pi_apply (i, r)

private theorem map_matrixUncurry_matrixNormalMeasure_zero_one (n N : ℕ) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).map
        (matrixUncurryMeasurableEquiv n N) =
      Measure.pi fun _ : Fin n × Fin N ↦ gaussianReal 0 1 := by
  have hmean : WithLp.toLp 2 (0 : Matrix (Fin n) (Fin N) ℝ).vec = 0 := by ext; simp
  rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 Matrix.PosSemidef.one
      Matrix.PosSemidef.one,
    hmean, Matrix.one_kronecker_one, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (matrixUncurryMeasurableEquiv n N).measurable
      (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable,
    Measure.map_map
      ((matrixUncurryMeasurableEquiv n N).measurable.comp
        (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable)
      (WithLp.measurable_toLp 2 _)]
  have hcomp :
      ((⇑(matrixUncurryMeasurableEquiv n N) ∘ ⇑(TauCeti.matrixVecMeasurableEquiv 2).symm) ∘
          WithLp.toLp 2) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin N ↦ ℝ)
          (Equiv.prodComm (Fin N) (Fin n))) := by
    funext g; ext ⟨i, r⟩
    simp only [Function.comp_apply, TauCeti.matrixVecMeasurableEquiv_symm_apply,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    rfl
  rw [hcomp]
  exact (measurePreserving_piCongrLeft (α := fun _ : Fin n × Fin N ↦ ℝ)
    (μ := fun _ : Fin n × Fin N ↦ gaussianReal 0 1) (Equiv.prodComm (Fin N) (Fin n))).map_eq

/-- Standard matrix-normal law `matrixNormalMeasure 0 1 1` is equivalent to mutually independent
`gaussianReal 0 1` entries. -/
theorem hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ} :
    HasLaw X (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1) P ↔
      iIndepFun (fun (ij : Fin n × Fin N) ω ↦ X ω ij.1 ij.2) P ∧
        ∀ i r, HasLaw (fun ω ↦ X ω i r) (gaussianReal 0 1) P := by
  rw [hasLaw_comp_measurableEquiv_iff (matrixUncurryMeasurableEquiv n N),
    map_matrixUncurry_matrixNormalMeasure_zero_one n N]
  constructor
  · intro hPi
    have hE : ∀ ij : Fin n × Fin N, HasLaw (fun ω ↦ X ω ij.1 ij.2) (gaussianReal 0 1) P :=
      fun ij ↦ (measurePreserving_eval (μ := fun _ ↦ gaussianReal 0 1) ij).fun_comp_hasLaw hPi
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hE).mpr hPi, fun i r ↦ hE (i, r)⟩
  · rintro ⟨hIndep, hE⟩; exact hIndep.hasLaw_pi fun ij ↦ hE ij.1 ij.2

/-- Standard Euclidean Gaussian law `stdGaussian (EuclideanSpace ℝ (Fin n))` is equivalent to
mutually independent `gaussianReal 0 1` coordinates. -/
theorem hasLaw_stdGaussian_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ (Fin n)} :
    HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P ↔
      iIndepFun (fun (i : Fin n) ω ↦ x ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ x ω i) (gaussianReal 0 1) P := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map e =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map e.measurable (WithLp.measurable_toLp 2 _)]
    exact Measure.map_id
  rw [hasLaw_comp_measurableEquiv_iff e, hmap]
  constructor
  · intro hPi
    have hC : ∀ i : Fin n, HasLaw (fun ω ↦ x ω i) (gaussianReal 0 1) P :=
      fun i ↦ (measurePreserving_eval (μ := fun _ ↦ gaussianReal 0 1) i).fun_comp_hasLaw hPi
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hC).mpr hPi, hC⟩
  · rintro ⟨hIndep, hC⟩; exact hIndep.hasLaw_pi hC

end Papers.arxiv_2405_02462
