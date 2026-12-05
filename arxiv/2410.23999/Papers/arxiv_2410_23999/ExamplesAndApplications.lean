module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doulaye Dembele, "A Power Method for
   Computing Singular Value Decomposition", arXiv:2410.23999v3, https://arxiv.org/abs/2410.23999v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Experimental Examples, Principal Component Analysis, and Neural Network Autoencoders

This module formalizes Sections 3, 4.1, and 4.2 of Doulaye Dembele, *"A Power Method for Computing
Singular Value Decomposition"* (`arXiv:2410.23999`), under standard Lean axioms on top of
`Mathlib`, `TauCeti`, and `PaperLib`:

1. **Academic matrix examples and scaling (Section 3.1 & Section 3.2)**:
   * `exampleXa` (`3 × 3`), `exampleXb` (`5 × 4`), and `exampleXc` (`8 × 5`), with nonnegativity,
     determinants/kernels, ranks (`3`, `3`, `3`), Parseval traces (`10`, `775`, `2032`), and for
     `exampleXc` the exact spectrum `(√1248, 20, √384, 0, 0)`.
   * Entry scaling into `[0, 1]` (`maxEntry`), singular-value scaling, percentage reconstruction
     rate `reconstrRate`, and singular-value MSE `singularValueMSE` (external Iris, trachea, and
     MNIST empirical benchmark tables are not included).
2. **Principal component analysis (Section 4.1)**:
   * `sampleMean`, Bessel-corrected `sampleVariance`, `centeredMatrix`, `standardizedMatrix`,
     `sampleCovariance`, and `sampleCorrelation`, with vanishing column sums, positive
     semidefiniteness, symmetry, normalized diagonal `((m - 1 : ℕ) : ℝ) / (m : ℝ)`, Cauchy–Schwarz
     bounds, and SVD spectrum for `sampleCovariance`.
   * Dual Gram eigenvector correspondence (`Xᵀ * X` vs. `X * Xᵀ`), unit normalization, and
     `pcaAttributeMatrix`.
3. **Neural network autoencoders (Section 4.2)**:
   * `twoLayerAutoencoder` on `NeuralNetwork.ANN`, invariants, `vecMul` form, and continuity for
     `Real.sigmoid`, `NeuralNetwork.relu`, and `id`.
   * Linear (`id`) autoencoder `X * W * Wᵀ`, rank `≤ r`, Frobenius/trace error, Eckart–Young
     optimality via `Matrix.truncatedSVD`, and explicit `Fin 2` (`n = 2`, `r = 1 < 2`) witnesses for
     `Real.sigmoid` and `NeuralNetwork.relu` showing nonlinear narrow autoencoders need not reduce
     rank.

## Main declarations

* `exampleXa`, `exampleXb`, `exampleXc`, `exampleXa_rank`, `exampleXb_rank`,
  `exampleXc_singularValues_zero`, `exampleXc_singularValues_one`, `exampleXc_singularValues_two`,
  `exampleXc_rank`: academic matrix examples and spectra.
* `maxEntry`, `singularValues_inv_smul`, `reconstrRate`, `singularValueMSE`: entry scaling and
  reconstruction error metrics.
* `sampleMean`, `sampleVariance`, `centeredMatrix`, `standardizedMatrix`, `sampleCovariance`,
  `sampleCorrelation`, `pcaAttributeMatrix`, `isCompactSVD_pca`: PCA statistics and dual
  eigenvector correspondence.
* `twoLayerAutoencoder`, `batchRealize_twoLayerAutoencoder_id`,
  `exists_autoencoder_weight_eq_truncatedSVD`, `exists_sigmoid_autoencoder_full_rank`,
  `exists_relu_autoencoder_full_rank`: linear and nonlinear autoencoders.

## Source correspondence

* Section 3.1: `exampleXa`, `exampleXb`, `exampleXc`, `exampleXa_rank`, `exampleXb_rank`,
  `exampleXc_rank`, `exampleXc_singularValues_*`, `scaledEntries_mem_Icc`,
  `maxEntry_inv_smul_mem_Icc`, `singularValues_inv_smul`.
* Section 3.2: `reconstrRate`, `reconstrRate_inv_smul`, `singularValueMSE`.
* Section 4.1: `sampleMean`, `sampleVariance`, `centeredMatrix`, `standardizedMatrix`,
  `sampleCovariance`, `sampleCorrelation`, `mul_transpose_mulVec_of_transpose_mul`,
  `transpose_mul_mulVec_of_mul_transpose`, `dualLeftEigenvector_unit`, `pcaAttributeMatrix`,
  `isCompactSVD_pca`.
* Section 4.2: `twoLayerAutoencoder`, `realize_twoLayerAutoencoder_transpose_vecMul`,
  `realize_twoLayerAutoencoder_id_orthoWeights`, `batchRealize_twoLayerAutoencoder_id`,
  `sum_sq_singularValues_le_autoencoder_error`, `exists_autoencoder_weight_eq_truncatedSVD`,
  `exists_sigmoid_autoencoder_full_rank`, `exists_relu_autoencoder_full_rank`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23999

open Matrix
open scoped InnerProductSpace

/-! ### Section 1: Small-Size Academic Matrix Examples and Entry Scaling (§3.1, §3.2) -/

section AcademicExamples

/-- First academic test matrix `X_a ∈ ℝ^{3 × 3}`. -/
def exampleXa : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => (![(1 : ℝ), 1, 1]) j
    | 1 => (![(0 : ℝ), 2, 1]) j
    | 2 => (![(1 : ℝ), 0, 1]) j

/-- Definitional expansion of `exampleXa`. -/
theorem exampleXa_def :
    exampleXa = Matrix.of fun i j ↦
      match i with
      | 0 => (![(1 : ℝ), 1, 1]) j
      | 1 => (![(0 : ℝ), 2, 1]) j
      | 2 => (![(1 : ℝ), 0, 1]) j := rfl

@[simp, grind =]
theorem exampleXa_apply (i j : Fin 3) :
    exampleXa i j =
      match i with
      | 0 => (![(1 : ℝ), 1, 1]) j
      | 1 => (![(0 : ℝ), 2, 1]) j
      | 2 => (![(1 : ℝ), 0, 1]) j := rfl

/-- All entries of `exampleXa` are nonnegative. -/
theorem exampleXa_nonneg (i j : Fin 3) : 0 ≤ exampleXa i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- `exampleXa` has determinant `1`. -/
theorem exampleXa_det : exampleXa.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [exampleXa]

/-- `exampleXa` is invertible. -/
theorem exampleXa_isUnit : IsUnit exampleXa :=
  (Matrix.isUnit_iff_isUnit_det exampleXa).mpr (by rw [exampleXa_det]; exact isUnit_one)

/-- `exampleXa` has full rank `3`. -/
theorem exampleXa_rank : exampleXa.rank = 3 := by
  have hinj : Function.Injective exampleXa.mulVecLin := by
    intro x y hxy
    have hmul := congrArg (exampleXa⁻¹ *ᵥ ·) hxy
    have hinv : exampleXa⁻¹ * exampleXa = 1 :=
      Matrix.nonsing_inv_mul exampleXa (by rw [exampleXa_det]; exact isUnit_one)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv] using hmul
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- All three singular values of `exampleXa` are strictly positive. -/
theorem exampleXa_singularValues_pos (j : Fin 3) :
    0 < (toEuclideanLin exampleXa).singularValues j := by
  let D := Matrix.canonicalThinSVD exampleXa
  have hD : D.IsOrderedThinSVD exampleXa := Matrix.isOrderedThinSVD_canonicalThinSVD exampleXa
  rw [← hD.singularValues_eq j, hD.singularValues_pos_iff_lt_rank, exampleXa_rank]
  exact j.isLt

/-- The trace of `exampleXaᵀ * exampleXa` equals `10`. -/
theorem exampleXa_transpose_mul_self_trace : (exampleXaᵀ * exampleXa).trace = 10 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  simp [exampleXa]
  norm_num

/-- The sum of squared singular values of `exampleXa` equals `10`. -/
theorem exampleXa_sum_sq_singularValues :
    (∑ j : Fin 3, (toEuclideanLin exampleXa).singularValues j ^ 2) = 10 := by
  let D := Matrix.canonicalThinSVD exampleXa
  have hD : D.IsOrderedThinSVD exampleXa := Matrix.isOrderedThinSVD_canonicalThinSVD exampleXa
  have hsum : (∑ j : Fin 3, (toEuclideanLin exampleXa).singularValues j ^ 2) =
      ∑ j : Fin (min 3 3), D.s j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hD.singularValues_eq j).symm
  rw [hsum, hD.1.sum_sq_eq_trace_transpose_mul_self, exampleXa_transpose_mul_self_trace]

/-- Second academic test matrix `X_b ∈ ℝ^{5 × 4}`. -/
def exampleXb : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => (![(3 : ℝ), 1, 9, 2]) j
    | 1 => (![(10 : ℝ), 4, 8, 6]) j
    | 2 => (![(7 : ℝ), 6, 12, 1]) j
    | 3 => (![(11 : ℝ), 2, 5, 9]) j
    | 4 => (![(1 : ℝ), 1, 1, 0]) j

/-- Definitional expansion of `exampleXb`. -/
theorem exampleXb_def :
    exampleXb = Matrix.of fun i j ↦
      match i with
      | 0 => (![(3 : ℝ), 1, 9, 2]) j
      | 1 => (![(10 : ℝ), 4, 8, 6]) j
      | 2 => (![(7 : ℝ), 6, 12, 1]) j
      | 3 => (![(11 : ℝ), 2, 5, 9]) j
      | 4 => (![(1 : ℝ), 1, 1, 0]) j := rfl

@[simp, grind =]
theorem exampleXb_apply (i : Fin 5) (j : Fin 4) :
    exampleXb i j =
      match i with
      | 0 => (![(3 : ℝ), 1, 9, 2]) j
      | 1 => (![(10 : ℝ), 4, 8, 6]) j
      | 2 => (![(7 : ℝ), 6, 12, 1]) j
      | 3 => (![(11 : ℝ), 2, 5, 9]) j
      | 4 => (![(1 : ℝ), 1, 1, 0]) j := rfl

/-- All entries of `exampleXb` are nonnegative. -/
theorem exampleXb_nonneg (i : Fin 5) (j : Fin 4) : 0 ≤ exampleXb i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit null vector `(1, -1, 0, -1)` spanning the right kernel of `exampleXb`. -/
def xbKernelVec : Fin 4 → ℝ := ![1, -1, 0, -1]

/-- Definitional expansion of `xbKernelVec`. -/
theorem xbKernelVec_def : xbKernelVec = ![1, -1, 0, -1] := rfl

/-- `xbKernelVec` is nonzero. -/
theorem xbKernelVec_ne_zero : xbKernelVec ≠ 0 := by
  intro h; have h0 : xbKernelVec 0 = 0 := congrFun h 0; simp [xbKernelVec] at h0

/-- `exampleXb` annihilates `xbKernelVec`. -/
theorem exampleXb_mulVec_xbKernelVec : exampleXb *ᵥ xbKernelVec = 0 := by
  ext i
  fin_cases i <;>
    simp [exampleXb, xbKernelVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- The kernel of `exampleXb.mulVecLin` is the 1-dimensional span of `xbKernelVec`. -/
theorem ker_exampleXb_mulVecLin :
    LinearMap.ker exampleXb.mulVecLin = Submodule.span ℝ {xbKernelVec} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h4 := congrFun hx 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, exampleXb_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h4
    have hx1 : x 1 = -x 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    have hx3 : x 3 = -x 0 := by linarith
    have hxeq : x = x 0 • xbKernelVec := by ext j; fin_cases j <;> simp [xbKernelVec, hx1, hx2, hx3]
    rw [hxeq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl; exact exampleXb_mulVec_xbKernelVec

/-- `exampleXb` has rank `3`. -/
theorem exampleXb_rank : exampleXb.rank = 3 := by
  have hker : Module.finrank ℝ (LinearMap.ker exampleXb.mulVecLin) = 1 := by
    rw [ker_exampleXb_mulVecLin, finrank_span_singleton xbKernelVec_ne_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker exampleXb.mulVecLin
  rw [Module.finrank_fin_fun, hker] at hrk; change exampleXb.rank + 1 = 4 at hrk; omega

/-- The first three singular values of `exampleXb` are strictly positive. -/
theorem exampleXb_singularValues_pos (j : Fin 3) :
    0 < (toEuclideanLin exampleXb).singularValues j := by
  let D := Matrix.canonicalThinSVD exampleXb
  have hD : D.IsOrderedThinSVD exampleXb := Matrix.isOrderedThinSVD_canonicalThinSVD exampleXb
  let k : Fin (min 5 4) := ⟨j.1, by omega⟩
  have hk : (toEuclideanLin exampleXb).singularValues k = D.s k := (hD.singularValues_eq k).symm
  change 0 < (toEuclideanLin exampleXb).singularValues k
  rw [hk, hD.singularValues_pos_iff_lt_rank, exampleXb_rank]; exact j.isLt

/-- The fourth singular value of `exampleXb` equals `0`. -/
theorem exampleXb_singularValues_three_eq_zero :
    (toEuclideanLin exampleXb).singularValues 3 = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, exampleXb_rank]

/-- The trace of `exampleXbᵀ * exampleXb` equals `775`. -/
theorem exampleXb_transpose_mul_self_trace : (exampleXbᵀ * exampleXb).trace = 775 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, Fin.sum_univ_five]
  simp [exampleXb]; norm_num

/-- The sum of squared singular values of `exampleXb` equals `775`. -/
theorem exampleXb_sum_sq_singularValues :
    (∑ j : Fin 4, (toEuclideanLin exampleXb).singularValues j ^ 2) = 775 := by
  let D := Matrix.canonicalThinSVD exampleXb
  have hD : D.IsOrderedThinSVD exampleXb := Matrix.isOrderedThinSVD_canonicalThinSVD exampleXb
  have hsum : (∑ j : Fin 4, (toEuclideanLin exampleXb).singularValues j ^ 2) =
      ∑ j : Fin (min 5 4), D.s j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hD.singularValues_eq j).symm
  rw [hsum, hD.1.sum_sq_eq_trace_transpose_mul_self, exampleXb_transpose_mul_self_trace]

/-- Third academic test matrix `X_c ∈ ℝ^{8 × 5}`. -/
def exampleXc : Matrix (Fin 8) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => (![(22 : ℝ), 10, 2, 3, 7]) j
    | 1 => (![(14 : ℝ), 7, 10, 0, 8]) j
    | 2 => (![(-1 : ℝ), 13, -1, -11, 3]) j
    | 3 => (![(-3 : ℝ), -2, 13, -2, 4]) j
    | 4 => (![(9 : ℝ), 8, 1, -2, 4]) j
    | 5 => (![(9 : ℝ), 1, -7, 5, -1]) j
    | 6 => (![(2 : ℝ), -6, 6, 5, 1]) j
    | 7 => (![(4 : ℝ), 5, 0, -2, 2]) j

/-- Definitional expansion of `exampleXc`. -/
theorem exampleXc_def :
    exampleXc = Matrix.of fun i j ↦
      match i with
      | 0 => (![(22 : ℝ), 10, 2, 3, 7]) j
      | 1 => (![(14 : ℝ), 7, 10, 0, 8]) j
      | 2 => (![(-1 : ℝ), 13, -1, -11, 3]) j
      | 3 => (![(-3 : ℝ), -2, 13, -2, 4]) j
      | 4 => (![(9 : ℝ), 8, 1, -2, 4]) j
      | 5 => (![(9 : ℝ), 1, -7, 5, -1]) j
      | 6 => (![(2 : ℝ), -6, 6, 5, 1]) j
      | 7 => (![(4 : ℝ), 5, 0, -2, 2]) j := rfl

@[simp, grind =]
theorem exampleXc_apply (i : Fin 8) (j : Fin 5) :
    exampleXc i j =
      match i with
      | 0 => (![(22 : ℝ), 10, 2, 3, 7]) j
      | 1 => (![(14 : ℝ), 7, 10, 0, 8]) j
      | 2 => (![(-1 : ℝ), 13, -1, -11, 3]) j
      | 3 => (![(-3 : ℝ), -2, 13, -2, 4]) j
      | 4 => (![(9 : ℝ), 8, 1, -2, 4]) j
      | 5 => (![(9 : ℝ), 1, -7, 5, -1]) j
      | 6 => (![(2 : ℝ), -6, 6, 5, 1]) j
      | 7 => (![(4 : ℝ), 5, 0, -2, 2]) j := rfl

/-- Unnormalized orthogonal integer eigenvectors of `exampleXcᵀ * exampleXc`. -/
private def xcRawVec : Fin 5 → Fin 5 → ℝ
  | 0 => ![5, 3, 1, 0, 2]
  | 1 => ![1, -2, 1, 2, 0]
  | 2 => ![-1, 0, 3, -1, 1]
  | 3 => ![1, 0, 1, -1, -3]
  | 4 => ![-6, 12, 4, 13, -5]

/-- Exact eigenvalues `(1248, 400, 384, 0, 0)` of `exampleXcᵀ * exampleXc`. -/
private def xcEigval : Fin 5 → ℝ := ![1248, 400, 384, 0, 0]

/-- Squared Euclidean norms `(39, 10, 12, 12, 390)` of the vectors `xcRawVec`. -/
private def xcNormSq : Fin 5 → ℝ := ![39, 10, 12, 12, 390]

private lemma xcNormSq_pos (j : Fin 5) : 0 < xcNormSq j := by
  fin_cases j <;> simp [xcNormSq]

private lemma dotProduct_xcRawVec (j k : Fin 5) :
    dotProduct (xcRawVec j) (xcRawVec k) = if j = k then xcNormSq j else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [xcRawVec, xcNormSq, dotProduct, Fin.sum_univ_five] <;>
    norm_num

private lemma exampleXc_mulVec_xcRawVec_three : exampleXc *ᵥ xcRawVec 3 = 0 := by
  ext i
  fin_cases i <;>
    simp [exampleXc, xcRawVec, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    norm_num

private lemma exampleXc_mulVec_xcRawVec_four : exampleXc *ᵥ xcRawVec 4 = 0 := by
  ext i
  fin_cases i <;>
    simp [exampleXc, xcRawVec, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    norm_num

private lemma exampleXc_transpose_mul_self_mulVec_xcRawVec (j : Fin 5) :
    (exampleXcᵀ * exampleXc) *ᵥ xcRawVec j = xcEigval j • xcRawVec j := by
  rw [← Matrix.mulVec_mulVec]
  fin_cases j <;> dsimp
  · let u₀ : Fin 8 → ℝ := ![4, 3, 1, 0, 2, 1, 0, 1]
    have h₁ : exampleXc *ᵥ xcRawVec 0 = 39 • u₀ := by
      ext i; fin_cases i <;>
        simp [exampleXc, xcRawVec, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    have h₂ : exampleXcᵀ *ᵥ u₀ = 32 • xcRawVec 0 := by
      ext k; fin_cases k <;>
        simp [exampleXc, xcRawVec, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num
    rw [h₁, Matrix.mulVec_smul, h₂, smul_smul]; ext k; simp [xcEigval]
  · let u₁ : Fin 8 → ℝ := ![1, 1, -5, 1, -1, 1, 3, -1]
    have h₁ : exampleXc *ᵥ xcRawVec 1 = 10 • u₁ := by
      ext i; fin_cases i <;>
        simp [exampleXc, xcRawVec, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    have h₂ : exampleXcᵀ *ᵥ u₁ = 40 • xcRawVec 1 := by
      ext k; fin_cases k <;>
        simp [exampleXc, xcRawVec, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num
    rw [h₁, Matrix.mulVec_smul, h₂, smul_smul]; ext k; simp [xcEigval]
  · let u₂ : Fin 8 → ℝ := ![-1, 2, 1, 4, 0, -3, 1, 0]
    have h₁ : exampleXc *ᵥ xcRawVec 2 = 12 • u₂ := by
      ext i; fin_cases i <;>
        simp [exampleXc, xcRawVec, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    have h₂ : exampleXcᵀ *ᵥ u₂ = 32 • xcRawVec 2 := by
      ext k; fin_cases k <;>
        simp [exampleXc, xcRawVec, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num
    rw [h₁, Matrix.mulVec_smul, h₂, smul_smul]; ext k; simp [xcEigval]
  · rw [exampleXc_mulVec_xcRawVec_three, Matrix.mulVec_zero]; ext k; simp [xcEigval]
  · rw [exampleXc_mulVec_xcRawVec_four, Matrix.mulVec_zero]; ext k; simp [xcEigval]

/-- Orthonormal eigenbasis of `EuclideanSpace ℝ (Fin 5)` for `exampleXcᵀ * exampleXc`. -/
private noncomputable def xcOrthoBasis : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  let v : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
    fun j ↦ (Real.sqrt (xcNormSq j))⁻¹ • WithLp.toLp 2 (xcRawVec j)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    have hdot := dotProduct_xcRawVec j k
    have hjpos : 0 < xcNormSq j := xcNormSq_pos j
    have hinner : ⟪v j, v k⟫_ℝ =
        (Real.sqrt (xcNormSq j))⁻¹ * (Real.sqrt (xcNormSq k))⁻¹ *
          dotProduct (xcRawVec j) (xcRawVec k) := by
      simp only [v, inner_smul_left, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, dotProduct]
      simp_rw [mul_comm (xcRawVec k _)]
      ring_nf
    rw [hinner, hdot]
    split_ifs with hjk
    · subst hjk
      have hsq : Real.sqrt (xcNormSq j) ^ 2 = xcNormSq j := Real.sq_sqrt hjpos.le
      have hsne : Real.sqrt (xcNormSq j) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
      field_simp [hsne]
      rw [hsq]
    · simp
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  b0.toOrthonormalBasis (by
    have hb : (⇑b0) = v := funext fun j ↦ by simp [b0]
    rwa [hb])

private lemma xcOrthoBasis_eig (j : Fin 5) :
    (LinearMap.adjoint (toEuclideanLin exampleXc) ∘ₗ toEuclideanLin exampleXc)
      (xcOrthoBasis j) = xcEigval j • xcOrthoBasis j := by
  have hb : xcOrthoBasis j = (Real.sqrt (xcNormSq j))⁻¹ • WithLp.toLp 2 (xcRawVec j) := by
    simp [xcOrthoBasis]
  rw [hb, map_smul, LinearMap.comp_apply,
    ← toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext l
  have hmv := congrFun (exampleXc_transpose_mul_self_mulVec_xcRawVec j) l
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, smul_comm (xcEigval j)]
    using congrArg ((Real.sqrt (xcNormSq j))⁻¹ * ·) hmv

private lemma xcEigval_antitone : Antitone xcEigval := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [xcEigval] at hij ⊢ <;> norm_num at hij ⊢

/-- Exact squared singular values of `exampleXc`: `(1248, 400, 384, 0, 0)`. -/
theorem exampleXc_sq_singularValues (j : Fin 5) :
    (toEuclideanLin exampleXc).singularValues j ^ 2 = (![(1248 : ℝ), 400, 384, 0, 0]) j :=
  (toEuclideanLin exampleXc).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    xcOrthoBasis xcEigval_antitone xcOrthoBasis_eig j

/-- First singular value of `exampleXc` equals `Real.sqrt 1248`. -/
theorem exampleXc_singularValues_zero :
    (toEuclideanLin exampleXc).singularValues 0 = Real.sqrt 1248 := by
  have hsq : (toEuclideanLin exampleXc).singularValues 0 ^ 2 = 1248 := by
    simpa using exampleXc_sq_singularValues 0
  rw [← hsq, Real.sqrt_sq ((toEuclideanLin exampleXc).singularValues_nonneg 0)]

/-- Second singular value of `exampleXc` equals `20`. -/
theorem exampleXc_singularValues_one :
    (toEuclideanLin exampleXc).singularValues 1 = 20 := by
  have h1 := exampleXc_sq_singularValues 1; norm_num at h1
  exact (sq_eq_sq₀ ((toEuclideanLin exampleXc).singularValues_nonneg 1) (by norm_num)).mp
    (by linarith)

/-- Third singular value of `exampleXc` equals `Real.sqrt 384`. -/
theorem exampleXc_singularValues_two :
    (toEuclideanLin exampleXc).singularValues 2 = Real.sqrt 384 := by
  have hsq : (toEuclideanLin exampleXc).singularValues 2 ^ 2 = 384 := by
    simpa using exampleXc_sq_singularValues 2
  rw [← hsq, Real.sqrt_sq ((toEuclideanLin exampleXc).singularValues_nonneg 2)]

/-- Fourth singular value of `exampleXc` equals `0`. -/
theorem exampleXc_singularValues_three :
    (toEuclideanLin exampleXc).singularValues 3 = 0 :=
  sq_eq_zero_iff.mp (by simpa using exampleXc_sq_singularValues 3)

/-- Fifth singular value of `exampleXc` equals `0`. -/
theorem exampleXc_singularValues_four :
    (toEuclideanLin exampleXc).singularValues 4 = 0 :=
  sq_eq_zero_iff.mp (by simpa using exampleXc_sq_singularValues 4)

/-- Tight integer bracket `35 < σ₀(X_c) < 36` and `19 < σ₂(X_c) < 20`. -/
theorem exampleXc_singularValues_bounds :
    35 < (toEuclideanLin exampleXc).singularValues 0 ∧
      (toEuclideanLin exampleXc).singularValues 0 < 36 ∧
      19 < (toEuclideanLin exampleXc).singularValues 2 ∧
      (toEuclideanLin exampleXc).singularValues 2 < 20 := by
  rw [exampleXc_singularValues_zero, exampleXc_singularValues_two]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num),
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

/-- `exampleXc` has rank `3`. -/
theorem exampleXc_rank : exampleXc.rank = 3 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hge : 3 ≤ Module.finrank ℝ (LinearMap.range (toEuclideanLin exampleXc)) := by
    have hpos : 0 < (toEuclideanLin exampleXc).singularValues 2 := by
      rw [exampleXc_singularValues_two]
      exact Real.sqrt_pos.mpr (by norm_num)
    rwa [LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos
  have hle : Module.finrank ℝ (LinearMap.range (toEuclideanLin exampleXc)) ≤ 3 := by
    rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    exact exampleXc_singularValues_three
  omega

/-- The trace of `exampleXcᵀ * exampleXc` equals `2032`. -/
theorem exampleXc_transpose_mul_self_trace : (exampleXcᵀ * exampleXc).trace = 2032 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_five, Fin.sum_univ_eight]
  simp [exampleXc]
  norm_num

/-- The sum of squared singular values of `exampleXc` equals `2032`. -/
theorem exampleXc_sum_sq_singularValues :
    (∑ j : Fin 5, (toEuclideanLin exampleXc).singularValues j ^ 2) = 2032 := by
  simp only [Fin.sum_univ_five, exampleXc_sq_singularValues]
  norm_num

end AcademicExamples

section ScalingAndMetrics

/-- Scaling an entrywise nonnegative matrix bounded by `0 < s` by `s⁻¹` maps all entries into
`[0, 1]`. -/
theorem scaledEntries_mem_Icc {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ X i j) {s : ℝ} (hs : 0 < s) (hle : ∀ i j, X i j ≤ s)
    (i : Fin m) (j : Fin n) :
    (s⁻¹ • X) i j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Matrix.smul_apply, smul_eq_mul, Set.mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hs.le) (hnn i j), ?_⟩
  rw [← div_eq_inv_mul]
  exact (div_le_one hs).mpr (hle i j)

/-- Maximum entry of a nonempty `m × n` real matrix. -/
noncomputable def maxEntry {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m × Fin n)).sup'
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (fun p ↦ X p.1 p.2)

/-- Definitional expansion of `maxEntry`. -/
theorem maxEntry_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℝ) :
    maxEntry hm hn X =
      (Finset.univ : Finset (Fin m × Fin n)).sup'
        ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (fun p ↦ X p.1 p.2) := rfl

/-- Every matrix entry is bounded above by `maxEntry`. -/
theorem apply_le_maxEntry {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    X i j ≤ maxEntry hm hn X :=
  Finset.le_sup' (f := fun p : Fin m × Fin n ↦ X p.1 p.2) (Finset.mem_univ (i, j))

/-- For a nonzero entrywise nonnegative matrix, `maxEntry` is strictly positive. -/
theorem maxEntry_pos_of_nonneg_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Matrix (Fin m) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ X i j) (hne : X ≠ 0) :
    0 < maxEntry hm hn X := by
  by_contra hle; push Not at hle; apply hne; ext i j
  exact le_antisymm ((apply_le_maxEntry hm hn X i j).trans hle) (hnn i j)

/-- Dividing a nonzero entrywise nonnegative matrix by its maximum entry yields entries in
`[0, 1]`. -/
theorem maxEntry_inv_smul_mem_Icc {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Matrix (Fin m) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ X i j) (hne : X ≠ 0)
    (i : Fin m) (j : Fin n) :
    ((maxEntry hm hn X)⁻¹ • X) i j ∈ Set.Icc (0 : ℝ) 1 :=
  scaledEntries_mem_Icc X hnn (maxEntry_pos_of_nonneg_ne_zero hm hn hnn hne)
    (apply_le_maxEntry hm hn X) i j

/-- Positive entry scaling divides all singular values by the same scalar:
`σᵢ(s⁻¹ • X) = s⁻¹ * σᵢ(X)`. -/
theorem singularValues_inv_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (i : ℕ) :
    (toEuclideanLin (s⁻¹ • X)).singularValues i = s⁻¹ * (toEuclideanLin X).singularValues i := by
  rw [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hs)]

/-- Ordered thin SVD transforms directly under scaling by `s⁻¹` (`0 ≤ s`). -/
theorem isOrderedThinSVD_inv_smul {m n : ℕ} {D : CompactSVD m n (min m n)}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD X) {s : ℝ} (hs : 0 ≤ s) :
    (⟨D.U, fun k ↦ s⁻¹ * D.s k, D.V⟩ : CompactSVD m n (min m n)).IsOrderedThinSVD (s⁻¹ • X) := by
  refine ⟨⟨hD.1.1, hD.1.2.1, fun k ↦ mul_nonneg (inv_nonneg.mpr hs) (hD.1.2.2.1 k), ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, CompactSVD.eval_apply]
    conv_lhs => rw [hD.1.2.2.2, CompactSVD.eval_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  · exact fun a b hab ↦ mul_le_mul_of_nonneg_left (hD.2 hab) (inv_nonneg.mpr hs)

/-- Percentage reconstruction rate captured by the top `r` singular values of `X`. -/
noncomputable def reconstrRate {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : ℝ :=
  100 * (∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j) /
    (∑ j ∈ Finset.range (min m n), (toEuclideanLin X).singularValues j)

/-- Definitional expansion of `reconstrRate`. -/
theorem reconstrRate_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    reconstrRate X r =
      100 * (∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j) /
        (∑ j ∈ Finset.range (min m n), (toEuclideanLin X).singularValues j) := rfl

@[simp, grind =]
theorem reconstrRate_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : reconstrRate X 0 = 0 := by
  simp [reconstrRate_def]

/-- Nonnegativity of `reconstrRate`. -/
theorem reconstrRate_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    0 ≤ reconstrRate X r := by
  rw [reconstrRate_def]
  exact div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ ↦ (toEuclideanLin X).singularValues_nonneg j))
    (Finset.sum_nonneg fun j _ ↦ (toEuclideanLin X).singularValues_nonneg j)

/-- Monotonicity of `reconstrRate` in the truncation rank `r`. -/
theorem reconstrRate_monotone {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Monotone (reconstrRate X) := by
  intro r₁ r₂ hr; rw [reconstrRate_def, reconstrRate_def]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
      fun j _ _ ↦ (toEuclideanLin X).singularValues_nonneg j) (by norm_num))
    (Finset.sum_nonneg fun j _ ↦ (toEuclideanLin X).singularValues_nonneg j)

/-- Upper bound `reconstrRate X r ≤ 100`. -/
theorem reconstrRate_le_hundred {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    reconstrRate X r ≤ 100 := by
  rw [reconstrRate_def]
  have hden_nn : 0 ≤ ∑ j ∈ Finset.range (min m n), (toEuclideanLin X).singularValues j :=
    Finset.sum_nonneg fun j _ ↦ (toEuclideanLin X).singularValues_nonneg j
  have hnum_le : ∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j ≤
      ∑ j ∈ Finset.range (min m n), (toEuclideanLin X).singularValues j := by
    have hsplit : ∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j =
        ∑ j ∈ (Finset.range r ∩ Finset.range (min m n)), (toEuclideanLin X).singularValues j := by
      refine (Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ ?_).symm
      rw [Finset.mem_inter, Finset.mem_range, Finset.mem_range, not_and, not_lt] at hnot
      have hge : min m n ≤ j := hnot (Finset.mem_range.mp hj)
      rcases le_total m n with hmn | hnm
      · rw [min_eq_left hmn] at hge
        exact (toEuclideanLin X).singularValues_of_finrank_le_right
          (by simpa [finrank_euclideanSpace_fin] using hge)
      · rw [min_eq_right hnm] at hge
        exact (toEuclideanLin X).singularValues_of_finrank_le
          (by simpa [finrank_euclideanSpace_fin] using hge)
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun j _ _ ↦ (toEuclideanLin X).singularValues_nonneg j
  rcases hden_nn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Full-spectrum reconstruction rate `reconstrRate X (min m n) = 100` for any nonzero `m × n`
matrix with `0 < m` and `0 < n`. -/
theorem reconstrRate_full {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m) (hn : 0 < n)
    (hne : X ≠ 0) :
    reconstrRate X (min m n) = 100 := by
  rw [reconstrRate_def]
  have hpos0 : 0 < (toEuclideanLin X).singularValues 0 := by
    refine lt_of_le_of_ne ((toEuclideanLin X).singularValues_nonneg 0) (fun h0 ↦ hne ?_)
    have hzero : (toEuclideanLin X).singularValues = 0 := by
      ext i; exact le_antisymm
        (((toEuclideanLin X).singularValues_antitone (Nat.zero_le i)).trans h0.symm.le)
        ((toEuclideanLin X).singularValues_nonneg i)
    rw [LinearMap.singularValues_eq_zero_iff] at hzero
    exact toEuclideanLin.injective (by simpa using hzero)
  have hden_pos : 0 < ∑ j ∈ Finset.range (min m n), (toEuclideanLin X).singularValues j :=
    lt_of_lt_of_le hpos0
      (Finset.single_le_sum (fun j _ ↦ (toEuclideanLin X).singularValues_nonneg j)
        (Finset.mem_range.mpr (lt_min hm hn)))
  rw [mul_div_cancel_right₀ _ hden_pos.ne']

/-- Reconstruction rate is invariant under positive matrix entry scaling `s⁻¹ • X`. -/
theorem reconstrRate_inv_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {s : ℝ} (hs : 0 < s)
    (r : ℕ) :
    reconstrRate (s⁻¹ • X) r = reconstrRate X r := by
  simp only [reconstrRate_def, singularValues_inv_smul X hs.le, ← Finset.mul_sum]
  rw [show 100 * (s⁻¹ * ∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j) =
      s⁻¹ * (100 * ∑ j ∈ Finset.range r, (toEuclideanLin X).singularValues j) by ring]
  exact mul_div_mul_left _ _ (inv_ne_zero hs.ne')

/-- Mean squared error between the first `r` singular values of two sequences. -/
noncomputable def singularValueMSE (s₁ s₂ : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ j ∈ Finset.range r, (s₁ j - s₂ j) ^ 2

/-- Definitional expansion of `singularValueMSE`. -/
theorem singularValueMSE_def (s₁ s₂ : ℕ → ℝ) (r : ℕ) :
    singularValueMSE s₁ s₂ r = (r : ℝ)⁻¹ * ∑ j ∈ Finset.range r, (s₁ j - s₂ j) ^ 2 := rfl

/-- Nonnegativity of `singularValueMSE`. -/
theorem singularValueMSE_nonneg (s₁ s₂ : ℕ → ℝ) (r : ℕ) : 0 ≤ singularValueMSE s₁ s₂ r :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-MSE characterization on the first `r > 0` singular values. -/
theorem singularValueMSE_eq_zero_iff (s₁ s₂ : ℕ → ℝ) {r : ℕ} (hr : 0 < r) :
    singularValueMSE s₁ s₂ r = 0 ↔ ∀ j < r, s₁ j = s₂ j := by
  rw [singularValueMSE_def, mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_pos.mpr hr).ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end ScalingAndMetrics

/-! ### Section 2: Principal Component Analysis (§4.1) -/

section PrincipalComponentAnalysis

/-- Empirical sample mean vector across the `m` rows of `X : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def sampleMean {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X i j

/-- Definitional expansion of `sampleMean`. -/
theorem sampleMean_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sampleMean X = fun j ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X i j := rfl

@[simp, grind =]
theorem sampleMean_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    sampleMean X j = (m : ℝ)⁻¹ * ∑ i : Fin m, X i j := rfl

/-- Bessel-corrected sample variance of each column of `X : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def sampleVariance {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦ ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, (X i j - sampleMean X j) ^ 2

/-- Definitional expansion of `sampleVariance`. -/
theorem sampleVariance_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sampleVariance X = fun j ↦ ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, (X i j - sampleMean X j) ^ 2 :=
  rfl

@[simp, grind =]
theorem sampleVariance_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    sampleVariance X j = ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, (X i j - sampleMean X j) ^ 2 := rfl

/-- Nonnegativity of `sampleVariance`. -/
theorem sampleVariance_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ sampleVariance X j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Column-centered data matrix `X_c` with entries `X i j - sampleMean X j`. -/
noncomputable def centeredMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ X i j - sampleMean X j

/-- Definitional expansion of `centeredMatrix`. -/
theorem centeredMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    centeredMatrix X = Matrix.of fun i j ↦ X i j - sampleMean X j := rfl

@[simp, grind =]
theorem centeredMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    centeredMatrix X i j = X i j - sampleMean X j := rfl

/-- Column-standardized data matrix `X_s` with entries `(X i j - sampleMean X j) / √(s_j^2)`. -/
noncomputable def standardizedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (X i j - sampleMean X j) / Real.sqrt (sampleVariance X j)

/-- Definitional expansion of `standardizedMatrix`. -/
theorem standardizedMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    standardizedMatrix X =
      Matrix.of fun i j ↦ (X i j - sampleMean X j) / Real.sqrt (sampleVariance X j) := rfl

@[simp, grind =]
theorem standardizedMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    standardizedMatrix X i j = (X i j - sampleMean X j) / Real.sqrt (sampleVariance X j) := rfl

/-- Sample covariance matrix `(1 / m) * X_cᵀ * X_c`. -/
noncomputable def sampleCovariance {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ((centeredMatrix X)ᵀ * centeredMatrix X)

/-- Definitional expansion of `sampleCovariance`. -/
theorem sampleCovariance_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sampleCovariance X = (m : ℝ)⁻¹ • ((centeredMatrix X)ᵀ * centeredMatrix X) := rfl

/-- Sample correlation-scaled matrix `(1 / m) * X_sᵀ * X_s`. -/
noncomputable def sampleCorrelation {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ((standardizedMatrix X)ᵀ * standardizedMatrix X)

/-- Definitional expansion of `sampleCorrelation`. -/
theorem sampleCorrelation_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sampleCorrelation X = (m : ℝ)⁻¹ • ((standardizedMatrix X)ᵀ * standardizedMatrix X) := rfl

/-- Every column sum of `centeredMatrix X` is `0` when `0 < m`. -/
theorem sum_col_centeredMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (j : Fin n) :
    ∑ i : Fin m, centeredMatrix X i j = 0 := by
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [centeredMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sampleMean_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hmne, one_mul, sub_self]

/-- The sample mean of `centeredMatrix X` vanishes when `0 < m`. -/
@[simp, grind =]
theorem sampleMean_centeredMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    sampleMean (centeredMatrix X) = 0 := by
  ext j
  rw [sampleMean_apply, sum_col_centeredMatrix X hm j, mul_zero, Pi.zero_apply]

/-- Centering is idempotent when `0 < m`. -/
theorem centeredMatrix_centeredMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    centeredMatrix (centeredMatrix X) = centeredMatrix X := by
  ext i j
  rw [centeredMatrix_apply, sampleMean_centeredMatrix X hm, Pi.zero_apply, sub_zero]

/-- Every column sum of `standardizedMatrix X` is `0` when `0 < m`. -/
theorem sum_col_standardizedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (j : Fin n) :
    ∑ i : Fin m, standardizedMatrix X i j = 0 := by
  simp only [standardizedMatrix_apply, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ i : Fin m, (X i j - sampleMean X j) = 0 := by
    simpa only [centeredMatrix_apply] using sum_col_centeredMatrix X hm j
  rw [hsum, zero_mul]

/-- When `1 < m` and `0 < sampleVariance X j`, the sum of squared entries in column `j` of
`standardizedMatrix X` equals `((m - 1 : ℕ) : ℝ)`. -/
theorem sum_sq_col_standardizedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 1 < m)
    {j : Fin n} (hvar : 0 < sampleVariance X j) :
    ∑ i : Fin m, standardizedMatrix X i j ^ 2 = ((m - 1 : ℕ) : ℝ) := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : Real.sqrt (sampleVariance X j) ^ 2 = sampleVariance X j := Real.sq_sqrt hvar.le
  simp only [standardizedMatrix_apply, div_pow, ← Finset.sum_div, hsq]
  have hnum : ∑ i : Fin m, (X i j - sampleMean X j) ^ 2 =
      ((m - 1 : ℕ) : ℝ) * sampleVariance X j := by
    rw [sampleVariance_apply, ← mul_assoc, mul_inv_cancel₀ hm1, one_mul]
  rw [hnum, mul_div_cancel_right₀ _ hvar.ne']

/-- The sample covariance matrix is positive semidefinite. -/
theorem sampleCovariance_posSemidef {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCovariance X).PosSemidef := by
  rw [sampleCovariance_def]
  exact (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (centeredMatrix X) :
    ((centeredMatrix X)ᵀ * centeredMatrix X).PosSemidef).smul
    (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- The sample covariance matrix is symmetric. -/
theorem sampleCovariance_isSymm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCovariance X).IsSymm :=
  (sampleCovariance_posSemidef X).isHermitian

/-- The sample correlation-scaled matrix is positive semidefinite. -/
theorem sampleCorrelation_posSemidef {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCorrelation X).PosSemidef := by
  rw [sampleCorrelation_def]
  exact (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (standardizedMatrix X) :
    ((standardizedMatrix X)ᵀ * standardizedMatrix X).PosSemidef).smul
    (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- The sample correlation-scaled matrix is symmetric. -/
theorem sampleCorrelation_isSymm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCorrelation X).IsSymm :=
  (sampleCorrelation_posSemidef X).isHermitian

/-- Diagonal entries of `sampleCovariance X` relate to `sampleVariance X` by `(m - 1) / m`. -/
theorem sampleCovariance_diag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 1 < m) (j : Fin n) :
    sampleCovariance X j j = (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * sampleVariance X j := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sampleCovariance_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq]
  have hsum :
      ∑ i : Fin m, centeredMatrix X i j ^ 2 = ((m - 1 : ℕ) : ℝ) * sampleVariance X j := by
    simp only [centeredMatrix_apply, sampleVariance_apply, ← mul_assoc, mul_inv_cancel₀ hm1,
      one_mul]
  rw [hsum]
  ring

/-- Under Bessel-corrected `sampleVariance`, each diagonal entry of `sampleCorrelation X` equals
`((m - 1 : ℕ) : ℝ) / (m : ℝ)`. -/
theorem sampleCorrelation_diag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 1 < m)
    {j : Fin n} (hvar : 0 < sampleVariance X j) :
    sampleCorrelation X j j = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
  simp only [sampleCorrelation_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq, sum_sq_col_standardizedMatrix X hm hvar]
  ring

/-- Cauchy–Schwarz bound for entries of `sampleCorrelation X`. -/
theorem abs_sampleCorrelation_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 1 < m)
    {j k : Fin n} (hj : 0 < sampleVariance X j) (hk : 0 < sampleVariance X k) :
    |sampleCorrelation X j k| ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ standardizedMatrix X i j) (fun i ↦ standardizedMatrix X i k)
  rw [sum_sq_col_standardizedMatrix X hm hj, sum_sq_col_standardizedMatrix X hm hk, ← sq] at hcs
  have habs : |∑ i : Fin m, standardizedMatrix X i j * standardizedMatrix X i k| ≤
      ((m - 1 : ℕ) : ℝ) :=
    (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp <| by
      simpa only [sq_abs] using hcs
  simp only [sampleCorrelation_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
  calc (m : ℝ)⁻¹ * |∑ i : Fin m, standardizedMatrix X i j * standardizedMatrix X i k|
      ≤ (m : ℝ)⁻¹ * ((m - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by ring

/-- Spectral relation between a compact SVD of the centered data matrix `X_c` and eigenvectors of
`sampleCovariance X`: `(sampleCovariance X) *ᵥ v_k = (s_k² / m) • v_k`. -/
theorem sampleCovariance_mulVec_svd {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : CompactSVD m n r} (hD : D.IsCompactSVD (centeredMatrix X)) (k : Fin r) :
    sampleCovariance X *ᵥ (fun j ↦ D.V j k) =
      ((m : ℝ)⁻¹ * D.s k ^ 2) • (fun j ↦ D.V j k) := by
  rw [sampleCovariance_def, Matrix.smul_mulVec, hD.transpose_mul_self_mulVec_col_V k, smul_smul]

/-- Dual Gram eigenvector correspondence: if `(Xᵀ * X) *ᵥ v = lam • v`, then `X *ᵥ v` is an
eigenvector of `X * Xᵀ` with the same eigenvalue `lam`. -/
theorem mul_transpose_mulVec_of_transpose_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} {lam : ℝ} (hv : (Xᵀ * X) *ᵥ v = lam • v) :
    (X * Xᵀ) *ᵥ (X *ᵥ v) = lam • (X *ᵥ v) := by
  calc (X * Xᵀ) *ᵥ (X *ᵥ v) = (X * (Xᵀ * X)) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = X *ᵥ ((Xᵀ * X) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = X *ᵥ (lam • v) := by rw [hv]
    _ = lam • (X *ᵥ v) := Matrix.mulVec_smul X lam v

/-- Converse dual Gram eigenvector correspondence: if `(X * Xᵀ) *ᵥ u = lam • u`, then `Xᵀ *ᵥ u` is
an eigenvector of `Xᵀ * X` with the same eigenvalue `lam`. -/
theorem transpose_mul_mulVec_of_mul_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin m → ℝ} {lam : ℝ} (hu : (X * Xᵀ) *ᵥ u = lam • u) :
    (Xᵀ * X) *ᵥ (Xᵀ *ᵥ u) = lam • (Xᵀ *ᵥ u) := by
  simpa only [Matrix.transpose_transpose] using
    mul_transpose_mulVec_of_transpose_mul Xᵀ (by simpa only [Matrix.transpose_transpose] using hu)

/-- Squared Euclidean norm of `X *ᵥ v` for an eigenvector `v` of `Xᵀ * X`:
`dotProduct (X *ᵥ v) (X *ᵥ v) = lam * dotProduct v v`. -/
theorem dotProduct_mulVec_self_of_eigenvector {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} {lam : ℝ} (hv : (Xᵀ * X) *ᵥ v = lam • v) :
    dotProduct (X *ᵥ v) (X *ᵥ v) = lam * dotProduct v v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hv,
    smul_dotProduct, smul_eq_mul]

/-- Unit-norm left singular vector constructed from a unit eigenvector `v` of `Xᵀ * X` with
positive eigenvalue `lam > 0`: `u = (√lam)⁻¹ • (X *ᵥ v)` is a unit eigenvector of `X * Xᵀ` and
satisfies `Xᵀ *ᵥ u = √lam • v`. -/
theorem dualLeftEigenvector_unit {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} {lam : ℝ} (hv_norm : dotProduct v v = 1) (hv : (Xᵀ * X) *ᵥ v = lam • v)
    (hlam : 0 < lam) :
    let u := (Real.sqrt lam)⁻¹ • (X *ᵥ v)
    dotProduct u u = 1 ∧ (X * Xᵀ) *ᵥ u = lam • u ∧ Xᵀ *ᵥ u = Real.sqrt lam • v := by
  intro u
  have hsne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  refine ⟨?_, ?_, ?_⟩
  · dsimp [u]
    rw [dotProduct_smul, smul_dotProduct, dotProduct_mulVec_self_of_eigenvector X hv, hv_norm,
      mul_one, smul_eq_mul, smul_eq_mul]
    field_simp [hsne]
    rw [hsq]
  · dsimp [u]
    rw [Matrix.mulVec_smul, mul_transpose_mulVec_of_transpose_mul X hv, smul_comm]
  · dsimp [u]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul]
    congr 1
    field_simp [hsne]
    exact hsq.symm

/-- `m × r` normalized attribute matrix `U_r = X * V_r * diag (lam_r^{-1/2})` in `m`-dimensional
space associated with `r` right eigenvectors `V_r` of `Xᵀ * X`. -/
noncomputable def pcaAttributeMatrix {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℝ) (lamr : Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹)

/-- Definitional expansion of `pcaAttributeMatrix`. -/
theorem pcaAttributeMatrix_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℝ) (lamr : Fin r → ℝ) :
    pcaAttributeMatrix X Vr lamr = X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) :=
  rfl

@[simp, grind =]
theorem pcaAttributeMatrix_apply {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℝ) (lamr : Fin r → ℝ) (i : Fin m) (k : Fin r) :
    pcaAttributeMatrix X Vr lamr i k = (X * Vr) i k * (Real.sqrt (lamr k))⁻¹ := by
  rw [pcaAttributeMatrix_def, Matrix.mul_diagonal]

/-- When `V_r` has orthonormal columns satisfying `(Xᵀ * X) * V_r = V_r * diagonal lam_r` with
`lam_r > 0`, the attribute matrix `U_r = X * V_r * diag (lam_r^{-1/2})` has orthonormal columns. -/
theorem isOrthonormalCols_pcaAttributeMatrix {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {Vr : Matrix (Fin n) (Fin r) ℝ} {lamr : Fin r → ℝ} (hV : Vr.IsOrthonormalCols)
    (heig : (Xᵀ * X) * Vr = Vr * Matrix.diagonal lamr) (hpos : ∀ k, 0 < lamr k) :
    (pcaAttributeMatrix X Vr lamr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, pcaAttributeMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hVtV : Vrᵀ * Vr = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hgram : Vrᵀ * (Xᵀ * X) * Vr = Matrix.diagonal lamr := by
    rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  calc Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) * (Vrᵀ * Xᵀ) *
        (X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹))
      = Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) * (Vrᵀ * (Xᵀ * X) * Vr) *
          Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) * Matrix.diagonal lamr *
          Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) := by rw [hgram]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext k
        have hsq : Real.sqrt (lamr k) ^ 2 = lamr k := Real.sq_sqrt (hpos k).le
        have hsne : Real.sqrt (lamr k) ≠ 0 := (Real.sqrt_pos.mpr (hpos k)).ne'
        field_simp [hsne]; exact hsq.symm

/-- `pcaAttributeMatrix X Vr lamr` satisfies `(X * Xᵀ) * U_r = U_r * diagonal lam_r`. -/
theorem mul_transpose_mul_pcaAttributeMatrix {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℝ) (lamr : Fin r → ℝ)
    (heig : (Xᵀ * X) * Vr = Vr * Matrix.diagonal lamr) :
    (X * Xᵀ) * pcaAttributeMatrix X Vr lamr =
      pcaAttributeMatrix X Vr lamr * Matrix.diagonal lamr := by
  rw [pcaAttributeMatrix_def]
  calc (X * Xᵀ) * (X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹))
      = X * ((Xᵀ * X) * Vr) * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = X * (Vr * Matrix.diagonal lamr) * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) := by
        rw [heig]
    _ = X * Vr * (Matrix.diagonal lamr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹)) := by
        simp only [Matrix.mul_assoc]
    _ = X * Vr * (Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) * Matrix.diagonal lamr) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 2; funext k; ring
    _ = X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) * Matrix.diagonal lamr := by
        simp only [Matrix.mul_assoc]

/-- Dual action `Xᵀ * U_r = V_r * diagonal (√lam_r)` when `lam_r > 0`. -/
theorem transpose_mul_pcaAttributeMatrix {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℝ) {lamr : Fin r → ℝ}
    (heig : (Xᵀ * X) * Vr = Vr * Matrix.diagonal lamr) (hpos : ∀ k, 0 < lamr k) :
    Xᵀ * pcaAttributeMatrix X Vr lamr = Vr * Matrix.diagonal (fun k ↦ Real.sqrt (lamr k)) := by
  rw [pcaAttributeMatrix_def]
  calc Xᵀ * (X * Vr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹))
      = ((Xᵀ * X) * Vr) * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = Vr * (Matrix.diagonal lamr * Matrix.diagonal (fun k ↦ (Real.sqrt (lamr k))⁻¹)) := by
        rw [heig, Matrix.mul_assoc]
    _ = Vr * Matrix.diagonal (fun k ↦ Real.sqrt (lamr k)) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 2; funext k
        have hsne : Real.sqrt (lamr k) ≠ 0 := (Real.sqrt_pos.mpr (hpos k)).ne'
        have hsq : Real.sqrt (lamr k) ^ 2 = lamr k := Real.sq_sqrt (hpos k).le
        field_simp [hsne]; exact hsq.symm

/-- Sample projections `X * V_r` factor through `U_r` via `X * V_r = U_r * diagonal (√lam_r)`. -/
theorem sampleProjection_eq_pcaAttributeMatrix_mul_diagonal {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Vr : Matrix (Fin n) (Fin r) ℝ) {lamr : Fin r → ℝ}
    (hpos : ∀ k, 0 < lamr k) :
    X * Vr = pcaAttributeMatrix X Vr lamr * Matrix.diagonal (fun k ↦ Real.sqrt (lamr k)) := by
  rw [pcaAttributeMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (Matrix.diagonal fun k ↦ (Real.sqrt (lamr k))⁻¹ * Real.sqrt (lamr k)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext k
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos k)).ne'
  rw [h1, Matrix.mul_one]

/-- `(U_r, √lam_r, V_r)` forms a valid `Matrix.CompactSVD` of the rank-`≤ r` subspace projection
`X * V_r * V_rᵀ`. -/
theorem isCompactSVD_pca {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {Vr : Matrix (Fin n) (Fin r) ℝ} {lamr : Fin r → ℝ} (hV : Vr.IsOrthonormalCols)
    (heig : (Xᵀ * X) * Vr = Vr * Matrix.diagonal lamr) (hpos : ∀ k, 0 < lamr k) :
    (⟨pcaAttributeMatrix X Vr lamr, fun k ↦ Real.sqrt (lamr k), Vr⟩ : CompactSVD m n r).IsCompactSVD
      (X * Vr * Vrᵀ) := by
  rw [CompactSVD.isCompactSVD_def]
  refine ⟨isOrthonormalCols_pcaAttributeMatrix X hV heig hpos, hV, fun k ↦ Real.sqrt_nonneg _, ?_⟩
  rw [CompactSVD.eval_def, ← sampleProjection_eq_pcaAttributeMatrix_mul_diagonal X Vr hpos]

end PrincipalComponentAnalysis

/-! ### Section 3: Neural Network Autoencoders (§4.2) -/

section Autoencoders

/-- Two-layer feedforward neural network autoencoder `ℝ^n → ℝ^r → ℝ^n` built on
`NeuralNetwork.ANN`. -/
def twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk n n
    (NeuralNetwork.ANNChain.cons ⟨We, be⟩ (NeuralNetwork.ANNChain.single ⟨Wd, bd⟩))

/-- Definitional expansion of `twoLayerAutoencoder`. -/
theorem twoLayerAutoencoder_def {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    twoLayerAutoencoder We be Wd bd =
      NeuralNetwork.ANN.mk n n
        (NeuralNetwork.ANNChain.cons ⟨We, be⟩ (NeuralNetwork.ANNChain.single ⟨Wd, bd⟩)) := rfl

@[simp, grind =]
theorem inDim_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).inDim = n := rfl

@[simp, grind =]
theorem outDim_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).outDim = n := rfl

@[simp, grind =]
theorem length_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).length = 2 := rfl

@[simp, grind =]
theorem hiddenLength_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).hiddenLength = 1 := rfl

@[simp, grind =]
theorem dims_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).dims = [n, r, n] := rfl

@[simp, grind =]
theorem hiddenDim_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).hiddenDim = [r] := rfl

@[simp, grind =]
theorem dimAt_twoLayerAutoencoder_one {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).dimAt 1 = r := rfl

@[simp, grind =]
theorem paramCount_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).paramCount = r * (n + 1) + n * (r + 1) := rfl

@[simp, grind =]
theorem hasPosDims_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).HasPosDims ↔ 0 < n ∧ 0 < r := by
  simp only [twoLayerAutoencoder_def, NeuralNetwork.ANN.hasPosDims_mk,
    NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
  tauto

/-- Coordinate realization of `twoLayerAutoencoder` under activation `act`. -/
@[simp, grind =]
theorem realize_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) (act : ℝ → ℝ) (x : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).realize act x =
      Wd *ᵥ (NeuralNetwork.multidimAct act (We *ᵥ x + be)) + bd := by
  dsimp only [twoLayerAutoencoder]
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def,
    NeuralNetwork.AffineLayer.eval_def]

@[simp, grind =]
theorem realizeAt_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ) (be : Fin r → ℝ)
    (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) (act : ℝ → ℝ) (x : Fin n → ℝ) :
    (twoLayerAutoencoder We be Wd bd).realizeAt act (m := n) (n := n) rfl rfl x =
      Wd *ᵥ (NeuralNetwork.multidimAct act (We *ᵥ x + be)) + bd := by
  dsimp only [twoLayerAutoencoder]
  rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def]

/-- Row-vector (`vecMul`) form of `twoLayerAutoencoder` with transposed weights
`We_p : Matrix (Fin n) (Fin r) ℝ` and `Wd_p : Matrix (Fin r) (Fin n) ℝ`:
`(act (x ᵥ* We_p + be)) ᵥ* Wd_p + bd`. -/
theorem realize_twoLayerAutoencoder_transpose_vecMul {n r : ℕ}
    (We_p : Matrix (Fin n) (Fin r) ℝ) (be : Fin r → ℝ)
    (Wd_p : Matrix (Fin r) (Fin n) ℝ) (bd : Fin n → ℝ) (act : ℝ → ℝ) (x : Fin n → ℝ) :
    (twoLayerAutoencoder We_pᵀ be Wd_pᵀ bd).realize act x =
      (NeuralNetwork.multidimAct act (x ᵥ* We_p + be) ᵥ* Wd_p) + bd := by
  rw [realize_twoLayerAutoencoder, Matrix.mulVec_transpose, Matrix.mulVec_transpose]

/-- Outer-activated autoencoder output `act ((act (x ᵥ* We_p + be)) ᵥ* Wd_p + bd)`. -/
theorem multidimAct_realize_twoLayerAutoencoder_transpose_vecMul {n r : ℕ}
    (We_p : Matrix (Fin n) (Fin r) ℝ) (be : Fin r → ℝ)
    (Wd_p : Matrix (Fin r) (Fin n) ℝ) (bd : Fin n → ℝ) (act : ℝ → ℝ) (x : Fin n → ℝ) :
    NeuralNetwork.multidimAct act ((twoLayerAutoencoder We_pᵀ be Wd_pᵀ bd).realize act x) =
      NeuralNetwork.multidimAct act
        ((NeuralNetwork.multidimAct act (x ᵥ* We_p + be) ᵥ* Wd_p) + bd) := by
  rw [realize_twoLayerAutoencoder_transpose_vecMul]
  rfl

/-- Continuity of `twoLayerAutoencoder` realization for any continuous activation `act`. -/
theorem continuous_realize_twoLayerAutoencoder {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ)
    (be : Fin r → ℝ) (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ)
    {act : ℝ → ℝ} (hact : Continuous act) :
    Continuous ((twoLayerAutoencoder We be Wd bd).realize act) :=
  (twoLayerAutoencoder We be Wd bd).continuous_realize hact

/-- Continuity of the sigmoid two-layer autoencoder on coordinate and Euclidean spaces. -/
theorem continuous_realize_twoLayerAutoencoder_sigmoid {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ)
    (be : Fin r → ℝ) (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    Continuous ((twoLayerAutoencoder We be Wd bd).realize Real.sigmoid) ∧
      Continuous
        ((twoLayerAutoencoder We be Wd bd).realizeEuclidVec Real.sigmoid (d := n) rfl rfl) :=
  ⟨continuous_realize_twoLayerAutoencoder We be Wd bd continuous_sigmoid,
    (twoLayerAutoencoder We be Wd bd).continuous_realizeEuclidVec continuous_sigmoid rfl rfl⟩

/-- Continuity of the ReLU two-layer autoencoder on coordinate and Euclidean spaces. -/
theorem continuous_realize_twoLayerAutoencoder_relu {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ)
    (be : Fin r → ℝ) (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    Continuous ((twoLayerAutoencoder We be Wd bd).realize NeuralNetwork.relu) ∧
      Continuous
        ((twoLayerAutoencoder We be Wd bd).realizeEuclidVec NeuralNetwork.relu (d := n) rfl rfl) :=
  ⟨continuous_realize_twoLayerAutoencoder We be Wd bd NeuralNetwork.continuous_relu,
    (twoLayerAutoencoder We be Wd bd).continuous_realizeEuclidVec
      NeuralNetwork.continuous_relu rfl rfl⟩

/-- Continuity of the identity-activation two-layer autoencoder on coordinate and Euclidean
spaces. -/
theorem continuous_realize_twoLayerAutoencoder_id {n r : ℕ} (We : Matrix (Fin r) (Fin n) ℝ)
    (be : Fin r → ℝ) (Wd : Matrix (Fin n) (Fin r) ℝ) (bd : Fin n → ℝ) :
    Continuous ((twoLayerAutoencoder We be Wd bd).realize id) ∧
      Continuous ((twoLayerAutoencoder We be Wd bd).realizeEuclidVec id (d := n) rfl rfl) :=
  ⟨continuous_realize_twoLayerAutoencoder We be Wd bd continuous_id,
    (twoLayerAutoencoder We be Wd bd).continuous_realizeEuclidVec continuous_id rfl rfl⟩

/-- Linear (identity activation) autoencoder with encoder `Wᵀ`, decoder `W`, and zero biases maps
`x` to `(W * Wᵀ) *ᵥ x`. -/
theorem realize_twoLayerAutoencoder_id_orthoWeights {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) :
    (twoLayerAutoencoder Wᵀ 0 W 0).realize id x = (W * Wᵀ) *ᵥ x := by
  rw [realize_twoLayerAutoencoder, add_zero, NeuralNetwork.multidimAct_id, add_zero,
    Matrix.mulVec_mulVec]

/-- Euclidean-space realization of the linear autoencoder `(twoLayerAutoencoder Wᵀ 0 W 0)` equals
`(W * Wᵀ).toEuclideanLin`. -/
theorem realizeEuclidVec_twoLayerAutoencoder_id_orthoWeights {n r : ℕ}
    (W : Matrix (Fin n) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (twoLayerAutoencoder Wᵀ 0 W 0).realizeEuclidVec id (d := n) rfl rfl x =
      (W * Wᵀ).toEuclideanLin x := by
  trans WithLp.toLp 2 ((twoLayerAutoencoder Wᵀ 0 W 0).realize id x.ofLp)
  · rw [← NeuralNetwork.ANN.realizeAt_rfl (twoLayerAutoencoder Wᵀ 0 W 0) id x.ofLp]
    exact NeuralNetwork.ANN.realizeEuclidVec_def _ _ _ _ _
  · rw [realize_twoLayerAutoencoder_id_orthoWeights]; rfl

/-- Applying the linear autoencoder `(twoLayerAutoencoder Wᵀ 0 W 0)` row-wise to `X` yields
`X * W * Wᵀ`. -/
theorem batchRealize_twoLayerAutoencoder_id {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    (Matrix.of fun i : Fin m ↦
      (twoLayerAutoencoder Wᵀ 0 W 0).realizeAt id (m := n) (n := n) rfl rfl (X i)) =
      X * W * Wᵀ := by
  have hsym : (W * Wᵀ)ᵀ = W * Wᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hreal : ∀ i,
      (twoLayerAutoencoder Wᵀ 0 W 0).realizeAt id (m := n) (n := n) rfl rfl (X i) =
        (W * Wᵀ) *ᵥ X i := by
    intro i
    rw [realizeAt_twoLayerAutoencoder, add_zero, NeuralNetwork.multidimAct_id, add_zero,
      Matrix.mulVec_mulVec]
  ext i j
  rw [Matrix.of_apply, hreal i]
  have hrow : ((W * Wᵀ) *ᵥ X i) j = (X * (W * Wᵀ)) i j := by
    conv_lhs => rw [← hsym, Matrix.mulVec_transpose]
    rw [Matrix.mul_apply]
    simp [Matrix.vecMul, dotProduct]
  rw [hrow, Matrix.mul_assoc]

/-- The linear autoencoder reconstruction `X * W * Wᵀ` has rank at most `r`. -/
theorem rank_batchRealize_twoLayerAutoencoder_id_le {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    (Matrix.of fun i : Fin m ↦
      (twoLayerAutoencoder Wᵀ 0 W 0).realizeAt id (m := n) (n := n) rfl rfl (X i)).rank ≤ r := by
  rw [batchRealize_twoLayerAutoencoder_id]
  exact (Matrix.rank_mul_le_left (X * W) Wᵀ).trans
    (by simpa only [Fintype.card_fin] using (X * W).rank_le_card_width)

open scoped Matrix.Norms.Frobenius in
/-- Sum of squared Euclidean reconstruction errors across rows equals `‖X - X * W * Wᵀ‖ ^ 2`. -/
theorem frobenius_sub_batchRealize_eq_sum_norm_sq {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    ∑ i : Fin m,
      ‖WithLp.toLp 2 (X i) -
        (twoLayerAutoencoder Wᵀ 0 W 0).realizeEuclidVec id (d := n) rfl rfl
          (WithLp.toLp 2 (X i))‖ ^ 2 =
      ‖X - X * W * Wᵀ‖ ^ 2 := by
  have hsym : (W * Wᵀ)ᵀ = W * Wᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrow (i : Fin m) :
      ‖WithLp.toLp 2 (X i) -
        (twoLayerAutoencoder Wᵀ 0 W 0).realizeEuclidVec id (d := n) rfl rfl
          (WithLp.toLp 2 (X i))‖ ^ 2 =
        ∑ j : Fin n, (X i j - (X * W * Wᵀ) i j) ^ 2 := by
    rw [realizeEuclidVec_twoLayerAutoencoder_id_orthoWeights, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hact : ((W * Wᵀ) *ᵥ X i) j = (X * W * Wᵀ) i j := by
      conv_lhs => rw [← hsym, Matrix.mulVec_transpose]
      rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [Matrix.vecMul, dotProduct]
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs,
      sq_abs, hact]
  simp_rw [hrow]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- Trace formula for the Frobenius autoencoder error when `W.IsOrthonormalCols`:
`‖X - X * W * Wᵀ‖ ^ 2 = (X * Xᵀ).trace - (X * W * Wᵀ * Xᵀ).trace`. -/
theorem frobenius_sub_orthoProj_eq_trace_sub {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    ‖X - X * W * Wᵀ‖ ^ 2 = (X * Xᵀ).trace - (X * W * Wᵀ * Xᵀ).trace := by
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hnorm : ‖X - X * W * Wᵀ‖ ^ 2 = ((X - X * W * Wᵀ) * (X - X * W * Wᵀ)ᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  have hidem : (X * W * Wᵀ) * (X * W * Wᵀ)ᵀ = X * W * Wᵀ * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc X * W * Wᵀ * (W * (Wᵀ * Xᵀ))
        = X * W * (Wᵀ * W) * Wᵀ * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = X * W * Wᵀ * Xᵀ := by rw [hWtW, Matrix.mul_one]
  have hcross₁ : X * (X * W * Wᵀ)ᵀ = X * W * Wᵀ * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hnorm, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hidem,
    hcross₁, sub_self, sub_zero, Matrix.trace_sub]

private lemma sum_tail_singularValues_cast {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
      ((toEuclideanLin X).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ r ≤ (j : ℕ)),
        ((toEuclideanLin X).singularValues j) ^ 2 :=
  Finset.sum_bij (fun j _ ↦ Fin.cast (by simp) j)
    (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
    (fun j hj ↦ ⟨Fin.cast (by simp) j, by simpa using hj, by ext; rfl⟩) (fun _ _ ↦ rfl)

open scoped Matrix.Norms.Frobenius in
/-- Every linear two-layer autoencoder with bottleneck width `r` has squared Frobenius
reconstruction error bounded below by the SVD tail `∑_{j ≥ r} σ_j(X) ^ 2`. -/
theorem sum_sq_singularValues_le_autoencoder_error {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
      ((toEuclideanLin X).singularValues j) ^ 2 ≤ ‖X - X * W * Wᵀ‖ ^ 2 := by
  have hrk : (X * W * Wᵀ).rank ≤ r := by
    rw [← batchRealize_twoLayerAutoencoder_id X W]
    exact rank_batchRealize_twoLayerAutoencoder_id_le X W
  rw [sum_tail_singularValues_cast]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X hrk

open scoped Matrix.Norms.Frobenius in
/-- Eckart–Young optimality of the linear SVD autoencoder: for `r ≤ n`, choosing `W` to hold
the first `r` right singular vectors of `X` satisfies `X * W * Wᵀ = X.truncatedSVD r`, attaining
the exact minimum squared Frobenius reconstruction error `∑_{j ≥ r} σ_j(X) ^ 2`. -/
theorem exists_autoencoder_weight_eq_truncatedSVD {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hr : r ≤ n) :
    ∃ W : Matrix (Fin n) (Fin r) ℝ,
      W.IsOrthonormalCols ∧
      X * W * Wᵀ = X.truncatedSVD r ∧
      ‖X - X * W * Wᵀ‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
          ((toEuclideanLin X).singularValues j) ^ 2 := by
  let v := X.toEuclideanLin.rightSingularBasis
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let castIdx : Fin r → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    fun k ↦ Fin.cast hfin.symm (Fin.castLE hr k)
  have hcast_inj : Function.Injective castIdx :=
    (Fin.cast_injective hfin.symm).comp (Fin.castLE_injective hr)
  let W : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j k ↦ v (castIdx k) j
  have hW_ortho : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin n, v (castIdx a) i * v (castIdx b) i =
        ⟪v (castIdx b), v (castIdx a)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hinner, orthonormal_iff_ite.mp v.orthonormal (castIdx b) (castIdx a)]
    simp [hcast_inj.eq_iff, eq_comm]
  let V := v.spanIndices {i | (i : ℕ) < r}
  have hproj_lin : (W * Wᵀ).toEuclideanLin = V.starProjection.toLinearMap := by
    refine v.toBasis.ext fun idx ↦ ?_
    have hvec : (W * Wᵀ).toEuclideanLin (v idx) =
        ∑ k : Fin r, ⟪v (castIdx k), v idx⟫_ℝ • v (castIdx k) := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc ∑ x : Fin n, (∑ k : Fin r, v (castIdx k) i * v (castIdx k) x) * v idx x
          = ∑ x : Fin n, ∑ k : Fin r, (v (castIdx k) i * v (castIdx k) x) * v idx x := by
            simp_rw [Finset.sum_mul]
        _ = ∑ k : Fin r, ∑ x : Fin n, (v (castIdx k) i * v (castIdx k) x) * v idx x :=
            Finset.sum_comm
        _ = (∑ k : Fin r, (∑ x : Fin n, v idx x * v (castIdx k) x) • v (castIdx k)).ofLp i := by
            simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [OrthonormalBasis.coe_toBasis, hvec, ContinuousLinearMap.coe_coe]
    by_cases hidx : (idx : ℕ) < r
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hidx)]
      let k₀ : Fin r := ⟨idx.1, hidx⟩
      have hk₀ : castIdx k₀ = idx := Fin.ext rfl
      rw [Finset.sum_eq_single k₀]
      · rw [hk₀, inner_self_eq_norm_sq_to_K, v.orthonormal.norm_eq_one]; simp
      · intro k _ hk
        have hne : castIdx k ≠ idx := fun h ↦ hk (hcast_inj (h.trans hk₀.symm))
        simp [orthonormal_iff_ite.mp v.orthonormal (castIdx k) idx, hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · have horth : v idx ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hidx
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : castIdx k ≠ idx := fun h ↦ hidx (h ▸ k.isLt)
      simp [orthonormal_iff_ite.mp v.orthonormal (castIdx k) idx, hne]
  have htrunc : X * W * Wᵀ = X.truncatedSVD r := by
    refine Matrix.toEuclideanLin.injective ?_
    rw [Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply, Matrix.mul_assoc]
    ext y i
    have hcomp : Matrix.toEuclideanLin (X * (W * Wᵀ)) =
        Matrix.toEuclideanLin X ∘ₗ Matrix.toEuclideanLin (W * Wᵀ) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hproj_lin, ContinuousLinearMap.coe_coe]
  refine ⟨W, hW_ortho, htrunc, ?_⟩
  rw [htrunc, sum_tail_singularValues_cast, Matrix.frobenius_norm_sub_truncatedSVD_sq]

/-- Nonlinear sigmoid autoencoder non-reduced-rank counterexample (`n = 2`, `r = 1 < 2`):
both the affine-output and outer-sigmoid realizations on `1 : Matrix (Fin 2) (Fin 2) ℝ` produce
a full-rank (`rank = 2 > 1`) reconstructed matrix despite bottleneck width `r = 1`. -/
theorem exists_sigmoid_autoencoder_full_rank :
    ∃ (We : Matrix (Fin 1) (Fin 2) ℝ) (be : Fin 1 → ℝ)
      (Wd : Matrix (Fin 2) (Fin 1) ℝ) (bd : Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.of fun i ↦
        (twoLayerAutoencoder We be Wd bd).realizeAt Real.sigmoid (m := 2) (n := 2) rfl rfl
          (X i)).rank = 2 ∧
      (Matrix.of fun i ↦
        NeuralNetwork.multidimAct Real.sigmoid
          ((twoLayerAutoencoder We be Wd bd).realizeAt Real.sigmoid (m := 2) (n := 2) rfl rfl
            (X i))).rank = 2 := by
  let We : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let be : Fin 1 → ℝ := 0
  let Wd : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let bd : Fin 2 → ℝ := ![0, 1]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hWe0 : We *ᵥ X 0 = ![1] := by ext k; fin_cases k; simp [We, X, Matrix.mulVec, dotProduct]
  have hWe1 : We *ᵥ X 1 = ![0] := by ext k; fin_cases k; simp [We, X, Matrix.mulVec, dotProduct]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i ↦
      (twoLayerAutoencoder We be Wd bd).realizeAt Real.sigmoid (m := 2) (n := 2) rfl rfl (X i)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i ↦
      NeuralNetwork.multidimAct Real.sigmoid
        ((twoLayerAutoencoder We be Wd bd).realizeAt Real.sigmoid (m := 2) (n := 2) rfl rfl (X i))
  have hreal : ∀ i,
      (twoLayerAutoencoder We be Wd bd).realizeAt Real.sigmoid (m := 2) (n := 2) rfl rfl (X i) =
        Wd *ᵥ NeuralNetwork.multidimAct Real.sigmoid (We *ᵥ X i + be) + bd :=
    fun i ↦ realizeAt_twoLayerAutoencoder We be Wd bd Real.sigmoid (X i)
  have hM₁_entry (i j : Fin 2) :
      M₁ i j = (Wd *ᵥ NeuralNetwork.multidimAct Real.sigmoid (We *ᵥ X i + be) + bd) j := by
    dsimp only [M₁]; rw [Matrix.of_apply, hreal i]
  have hM₂_entry (i j : Fin 2) :
      M₂ i j =
        Real.sigmoid ((Wd *ᵥ NeuralNetwork.multidimAct Real.sigmoid (We *ᵥ X i + be) + bd) j) := by
    dsimp only [M₂]; rw [Matrix.of_apply, NeuralNetwork.multidimAct_apply, hreal i]
  have hdet1 : M₁.det = Real.sigmoid 1 - Real.sigmoid 0 := by
    rw [Matrix.det_fin_two]
    simp [hM₁_entry, be, Wd, bd, hWe0, hWe1, Matrix.mulVec, dotProduct]
  have hM₁ : M₁.det ≠ 0 := by
    rw [hdet1]; exact sub_ne_zero.mpr (Real.sigmoid_strictMono zero_lt_one).ne'
  have hdet2 : M₂.det =
      Real.sigmoid (Real.sigmoid 1) * Real.sigmoid 1 -
        Real.sigmoid 1 * Real.sigmoid (Real.sigmoid 0) := by
    rw [Matrix.det_fin_two]
    simp [hM₂_entry, be, Wd, bd, hWe0, hWe1, Matrix.mulVec, dotProduct]
  have hM₂ : M₂.det ≠ 0 := by
    have hlt : Real.sigmoid (Real.sigmoid 0) < Real.sigmoid (Real.sigmoid 1) :=
      Real.sigmoid_strictMono (Real.sigmoid_strictMono zero_lt_one)
    rw [hdet2, show Real.sigmoid (Real.sigmoid 1) * Real.sigmoid 1 -
        Real.sigmoid 1 * Real.sigmoid (Real.sigmoid 0) =
        (Real.sigmoid (Real.sigmoid 1) - Real.sigmoid (Real.sigmoid 0)) * Real.sigmoid 1 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hlt.ne') (Real.sigmoid_pos 1).ne'
  have hrank : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 → M.rank = 2 := fun M hdet ↦ by
    have hinj : Function.Injective M.mulVecLin := fun x y hxy ↦ by
      have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv] using congrArg (M⁻¹ *ᵥ ·) hxy
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  exact ⟨We, be, Wd, bd, X, hrank M₁ hM₁, hrank M₂ hM₂⟩

/-- Nonlinear ReLU autoencoder non-reduced-rank counterexample (`n = 2`, `r = 1 < 2`):
both realizations on `1 : Matrix (Fin 2) (Fin 2) ℝ` recover the full-rank identity matrix `1`
(`rank = 2 > 1`). -/
theorem exists_relu_autoencoder_full_rank :
    ∃ (We : Matrix (Fin 1) (Fin 2) ℝ) (be : Fin 1 → ℝ)
      (Wd : Matrix (Fin 2) (Fin 1) ℝ) (bd : Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.of fun i ↦
        (twoLayerAutoencoder We be Wd bd).realizeAt NeuralNetwork.relu (m := 2) (n := 2) rfl rfl
          (X i)).rank = 2 ∧
      (Matrix.of fun i ↦
        NeuralNetwork.multidimAct NeuralNetwork.relu
          ((twoLayerAutoencoder We be Wd bd).realizeAt NeuralNetwork.relu (m := 2) (n := 2) rfl rfl
            (X i))).rank = 2 := by
  let We : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let be : Fin 1 → ℝ := 0
  let Wd : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let bd : Fin 2 → ℝ := ![0, 1]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hWe0 : We *ᵥ X 0 = ![1] := by ext k; fin_cases k; simp [We, X, Matrix.mulVec, dotProduct]
  have hWe1 : We *ᵥ X 1 = ![-1] := by ext k; fin_cases k; simp [We, X, Matrix.mulVec, dotProduct]
  have hreal : ∀ i,
      (twoLayerAutoencoder We be Wd bd).realizeAt NeuralNetwork.relu (m := 2) (n := 2) rfl rfl
          (X i) =
        Wd *ᵥ NeuralNetwork.multidimAct NeuralNetwork.relu (We *ᵥ X i + be) + bd :=
    fun i ↦ realizeAt_twoLayerAutoencoder We be Wd bd NeuralNetwork.relu (X i)
  have hM₁ : (Matrix.of fun i ↦
      (twoLayerAutoencoder We be Wd bd).realizeAt NeuralNetwork.relu (m := 2) (n := 2) rfl rfl
        (X i)) = 1 := by
    ext i j; rw [Matrix.of_apply, hreal i]
    fin_cases i <;> fin_cases j <;>
      simp [be, Wd, bd, hWe0, hWe1, Matrix.mulVec, dotProduct,
        NeuralNetwork.relu_eq_self_of_nonneg, NeuralNetwork.relu_eq_zero_of_nonpos]
  have hM₂ : (Matrix.of fun i ↦
      NeuralNetwork.multidimAct NeuralNetwork.relu
        ((twoLayerAutoencoder We be Wd bd).realizeAt NeuralNetwork.relu (m := 2) (n := 2) rfl rfl
          (X i))) = 1 := by
    ext i j
    have hentry := congrFun (congrFun hM₁ i) j
    simp only [Matrix.of_apply, NeuralNetwork.multidimAct_apply] at hentry ⊢
    rw [hentry]; fin_cases i <;> fin_cases j <;> simp [NeuralNetwork.relu_eq_self_of_nonneg]
  refine ⟨We, be, Wd, bd, X, ?_, ?_⟩
  · rw [hM₁, Matrix.rank_one, Fintype.card_fin]
  · rw [hM₂, Matrix.rank_one, Fintype.card_fin]

end Autoencoders

end Papers.arxiv_2410_23999
