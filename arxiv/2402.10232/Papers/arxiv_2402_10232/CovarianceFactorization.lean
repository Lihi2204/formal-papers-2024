module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import Papers.arxiv_2402_10232.BetaSphere
public import Papers.arxiv_2402_10232.HansonWright
public import Papers.arxiv_2402_10232.SphereNet
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Incremental Covariance Matrix Factorization Guarantees for `arXiv:2402.10232v1`

Section 5 (`\label{sec:streaming}`, `sections/cov-factor.tex`) of Yingru Li, *"Simple, unified
analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v1`): sphere covering
(`lem:covering-sphere-1`), repaired spectral norm net bound (`lem:spectral-norm-eps-net`,
`1 ≤ d`, `0 < ε < 1 / 2`), covariance factorization (`eq:factor`, `eq:approximation`,
`eq:goal-approximation`, `eq:eps-delta`), statistics-computation tradeoff
(`prop:statistics-computation-tradeoff`, constant `64`) for `(1/√M)`-sub-Gaussian columns and
spherical JL (`uniformSphereMeasure`, `sphericalJLMatrixMeasure`), and non-vacuity witness.

## Formalization notes
* `lem:spectral-norm-eps-net` (`sections/cov-factor.tex`) states `ε ∈ (0, 1)`, where
  `(1 - 2 ε)⁻¹ ≤ 0` for `ε ≥ 1 / 2`. We formalize `0 < ε < 1 / 2` (with `1 ≤ d` entailed by
  a nonempty cover `C ⊆ sphere 0 1`, and directly for all `d` in the `sSup` variant).
-/

public section

namespace Papers.arxiv_2402_10232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped RealInnerProductSpace InnerProductSpace

/-! ### 2. Covariance Matrix Factorization and Whitening Identities -/
section FactorizationAlgebra

private lemma norm_toEuclideanLin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.toEuclideanCLM_apply]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) u

/-- Inverse posterior covariance matrix `Σ⁻¹ = Σ₀⁻¹ + σ⁻² ∑_{t=1}^T x_t x_tᵀ`. -/
@[expose] noncomputable def posteriorCovInv {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  S₀⁻¹ + (σ ^ 2)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (x t).ofLp (x t).ofLp
/-- Definitional unfolding of `posteriorCovInv`. -/
lemma posteriorCovInv_def {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : posteriorCovInv S₀ σ x =
      S₀⁻¹ + (σ ^ 2)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (x t).ofLp (x t).ofLp := rfl
/-- Posterior covariance matrix `Σ = (Σ₀⁻¹ + σ⁻² ∑_{t=1}^T x_t x_tᵀ)⁻¹`. -/
@[expose] noncomputable def posteriorCov {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (posteriorCovInv S₀ σ x)⁻¹
/-- Definitional unfolding of `posteriorCov`. -/
lemma posteriorCov_def {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : posteriorCov S₀ σ x = (posteriorCovInv S₀ σ x)⁻¹ := rfl
/-- Incremental covariance factor `A = Σ (Σ₀⁻¹/² Z₀ + σ⁻¹ ∑_{t=1}^T x_t z_tᵀ)` (`eq:factor`). -/
@[expose] noncomputable def covFactorMatrix {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : Matrix (Fin d) (Fin M) ℝ :=
  posteriorCov S₀ σ x *
    ((CFC.sqrt S₀)⁻¹ * Z₀ + σ⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (x t).ofLp (z t).ofLp)
/-- Definitional unfolding of `covFactorMatrix`. -/
lemma covFactorMatrix_def {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : covFactorMatrix S₀ σ x Z₀ z = posteriorCov S₀ σ x *
      ((CFC.sqrt S₀)⁻¹ * Z₀ + σ⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (x t).ofLp (z t).ofLp) := rfl
/-- Stacked data matrix `X = (Σ₀⁻¹/², x₁/σ, ..., x_T/σ)ᵀ ∈ ℝ^{(d + T) × d}`. -/
@[expose] noncomputable def dataDesignMatrix {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d ⊕ Fin T) (Fin d) ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ (CFC.sqrt S₀)⁻¹ i j) (fun t j ↦ σ⁻¹ * x t j))
/-- Top `d × d` block of `dataDesignMatrix`. -/
@[simp] lemma dataDesignMatrix_inl {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dataDesignMatrix S₀ σ x (Sum.inl i) j = (CFC.sqrt S₀)⁻¹ i j := rfl
/-- Bottom `T × d` block of `dataDesignMatrix`. -/
@[simp] lemma dataDesignMatrix_inr {d T : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin d) :
    dataDesignMatrix S₀ σ x (Sum.inr t) j = σ⁻¹ * x t j := rfl
/-- Stacked noise matrix `Z ∈ ℝ^{(d + T) × M}` whose transpose is `(Z₀ᵀ, z₁, ..., z_T)`. -/
@[expose] noncomputable def factorNoiseMatrix {d T M : ℕ} (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : Matrix (Fin d ⊕ Fin T) (Fin M) ℝ :=
  Matrix.of (Sum.elim (fun i k ↦ Z₀ i k) (fun t k ↦ z t k))
/-- Top `d × M` block of `factorNoiseMatrix`. -/
@[simp] lemma factorNoiseMatrix_inl {d T M : ℕ} (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) (i : Fin d) (k : Fin M) :
    factorNoiseMatrix Z₀ z (Sum.inl i) k = Z₀ i k := rfl
/-- Bottom `T × M` block of `factorNoiseMatrix`. -/
@[simp] lemma factorNoiseMatrix_inr {d T M : ℕ} (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) (t : Fin T) (k : Fin M) :
    factorNoiseMatrix Z₀ z (Sum.inr t) k = z t k := rfl
/-- Whitened factorization error matrix `E = (X Σ¹/²)ᵀ (Z Zᵀ - 1) (X Σ¹/²)`. -/
@[expose] noncomputable def whitenedErrorMatrix {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : Matrix (Fin d) (Fin d) ℝ :=
  let W := dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)
  Wᵀ * (factorNoiseMatrix Z₀ z * (factorNoiseMatrix Z₀ z)ᵀ - 1) * W
/-- Definitional unfolding of `whitenedErrorMatrix`. -/
lemma whitenedErrorMatrix_def {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : whitenedErrorMatrix S₀ σ x Z₀ z =
      (dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x))ᵀ *
        (factorNoiseMatrix Z₀ z * (factorNoiseMatrix Z₀ z)ᵀ - 1) *
        (dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)) := rfl
/-- Top `d × M` prior noise matrix `Z₀` extracted from `d + T` noise vectors in `ℝ^M`. -/
@[expose] noncomputable def noiseRowsToMatrix {d T M : ℕ}
    (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M)) : Matrix (Fin d) (Fin M) ℝ :=
  Matrix.of fun i k ↦ Z (Fin.castAdd T i) k
/-- Entry evaluation of `noiseRowsToMatrix`. -/
@[simp] lemma noiseRowsToMatrix_apply {d T M : ℕ} (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M))
    (i : Fin d) (k : Fin M) : noiseRowsToMatrix Z i k = Z (Fin.castAdd T i) k := rfl
/-- Tail `T` data-stream noise vectors `z_1, ..., z_T ∈ ℝ^M` extracted from `d + T` vectors. -/
@[expose] noncomputable def noiseRowsTail {d T M : ℕ}
    (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M)) : Fin T → EuclideanSpace ℝ (Fin M) :=
  fun t ↦ Z (Fin.natAdd d t)
/-- Evaluation of `noiseRowsTail`. -/
@[simp] lemma noiseRowsTail_apply {d T M : ℕ} (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M))
    (t : Fin T) : noiseRowsTail Z t = Z (Fin.natAdd d t) := rfl

private lemma cfc_sqrt_transpose {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
private lemma cfc_sqrt_inv_transpose {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, cfc_sqrt_transpose]
private lemma inner_transpose_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, (Bᵀ * B).toEuclideanLin v⟫_ℝ = ‖B.toEuclideanLin v‖ ^ 2 := by
  classical
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix κ κ ℝ) v
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at h
  exact h.symm
private lemma scaled_gram_eq {d T : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun t j ↦ σ⁻¹ * x t j)ᵀ * (Matrix.of fun t j ↦ σ⁻¹ * x t j) =
      (σ ^ 2)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
  ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← show σ⁻¹ * σ⁻¹ = (σ ^ 2)⁻¹ by field_simp [hσ.ne']]; ring

/-- `posteriorCovInv S₀ σ x` is positive definite whenever `S₀.PosDef` and `0 < σ`. -/
theorem posteriorCovInv_posDef {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    (posteriorCovInv S₀ σ x).PosDef := by
  rw [posteriorCovInv_def, ← scaled_gram_eq hσ x]
  exact hS₀.inv.add_posSemidef (Matrix.posSemidef_transpose_mul_self _)

/-- `posteriorCov S₀ σ x` is positive definite whenever `S₀.PosDef` and `0 < σ`. -/
theorem posteriorCov_posDef {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) : (posteriorCov S₀ σ x).PosDef :=
  (posteriorCovInv_posDef hS₀ hσ x).inv

/-- `posteriorCov S₀ σ x * posteriorCovInv S₀ σ x = 1`. -/
theorem posteriorCov_mul_posteriorCovInv {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    posteriorCov S₀ σ x * posteriorCovInv S₀ σ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posteriorCovInv_posDef hS₀ hσ x).det_pos.ne')

/-- **Inverse posterior covariance factorization**: `Σ⁻¹ = Xᵀ X` for `X = dataDesignMatrix`. -/
theorem posteriorCovInv_eq_transpose_mul_self {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    posteriorCovInv S₀ σ x = (dataDesignMatrix S₀ σ x)ᵀ * dataDesignMatrix S₀ σ x := by
  ext j k; rw [posteriorCovInv_def, ← scaled_gram_eq hσ x, Matrix.mul_apply, Fintype.sum_sum_type]
  have hmul : (CFC.sqrt S₀)⁻¹ * (CFC.sqrt S₀)⁻¹ = S₀⁻¹ := by
    simpa using (hS₀.inv_sub_eq_conjugate (0 : Matrix (Fin d) (Fin d) ℝ)).symm
  rw [show (∑ i : Fin d, (dataDesignMatrix S₀ σ x)ᵀ j (Sum.inl i) *
      dataDesignMatrix S₀ σ x (Sum.inl i) k) = (((CFC.sqrt S₀)⁻¹)ᵀ * (CFC.sqrt S₀)⁻¹) j k by
    simp [Matrix.mul_apply], cfc_sqrt_inv_transpose, hmul]
  simp [Matrix.mul_apply]

/-- **Stacked covariance factor identity**: `A = Σ Xᵀ Z` (`eq:factor`). -/
theorem covFactorMatrix_eq_posteriorCov_mul {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : covFactorMatrix S₀ σ x Z₀ z =
      posteriorCov S₀ σ x * ((dataDesignMatrix S₀ σ x)ᵀ * factorNoiseMatrix Z₀ z) := by
  rw [covFactorMatrix_def]; congr 1; ext j k; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [show (∑ i : Fin d, (dataDesignMatrix S₀ σ x)ᵀ j (Sum.inl i) *
      factorNoiseMatrix Z₀ z (Sum.inl i) k) = (((CFC.sqrt S₀)⁻¹)ᵀ * Z₀) j k by
    simp [Matrix.mul_apply], cfc_sqrt_inv_transpose]
  simp only [Matrix.transpose_apply, dataDesignMatrix_inr, factorNoiseMatrix_inr,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Posterior covariance Gram identity**: `Σ = (X Σ)ᵀ (X Σ)`. -/
theorem posteriorCov_eq_transpose_mul_self {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    posteriorCov S₀ σ x = (dataDesignMatrix S₀ σ x * posteriorCov S₀ σ x)ᵀ *
      (dataDesignMatrix S₀ σ x * posteriorCov S₀ σ x) := by
  have hsym : (posteriorCov S₀ σ x)ᵀ = posteriorCov S₀ σ x := by
    simpa using (posteriorCov_posDef hS₀ hσ x).isHermitian.eq
  rw [Matrix.transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (dataDesignMatrix S₀ σ x)ᵀ,
    ← posteriorCovInv_eq_transpose_mul_self hS₀ hσ x, ← Matrix.mul_assoc,
    posteriorCov_mul_posteriorCovInv hS₀ hσ x, Matrix.one_mul]

/-- **Approximating quadratic form (`eq:eps-delta`)**: `⟪v, (A * Aᵀ) v⟫_ℝ = ‖(Zᵀ * X * Σ) v‖²`. -/
theorem covFactorMatrix_quadForm_eq {d T M : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (Z₀ : Matrix (Fin d) (Fin M) ℝ) (z : Fin T → EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (covFactorMatrix S₀ σ x Z₀ z * (covFactorMatrix S₀ σ x Z₀ z)ᵀ).toEuclideanLin v⟫_ℝ =
      ‖((factorNoiseMatrix Z₀ z)ᵀ * dataDesignMatrix S₀ σ x *
        posteriorCov S₀ σ x).toEuclideanLin v‖ ^ 2 := by
  have hsym : (posteriorCov S₀ σ x)ᵀ = posteriorCov S₀ σ x := by
    simpa using (posteriorCov_posDef hS₀ hσ x).isHermitian.eq
  rw [← inner_transpose_mul_self]
  simp only [covFactorMatrix_eq_posteriorCov_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsym, Matrix.mul_assoc]

/-- **Target quadratic form (`eq:eps-delta`)**: `⟪v, Σ v⟫_ℝ = ‖(X * Σ) v‖²`. -/
theorem posteriorCov_quadForm_eq {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (posteriorCov S₀ σ x).toEuclideanLin v⟫_ℝ =
      ‖(dataDesignMatrix S₀ σ x * posteriorCov S₀ σ x).toEuclideanLin v‖ ^ 2 := by
  conv_lhs => rw [posteriorCov_eq_transpose_mul_self hS₀ hσ x]
  exact inner_transpose_mul_self _ v

/-- **Whitening matrix isometry**: `(X * CFC.sqrt Σ)ᵀ * (X * CFC.sqrt Σ) = 1`. -/
theorem whiteningMatrix_transpose_mul_self {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    (dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x))ᵀ *
        (dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)) = 1 := by
  have hS := posteriorCov_posDef hS₀ hσ x
  have hdet : IsUnit (CFC.sqrt (posteriorCov S₀ σ x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt (posteriorCov S₀ σ x))
  have hinv : CFC.sqrt (posteriorCov S₀ σ x) * posteriorCovInv S₀ σ x =
      (CFC.sqrt (posteriorCov S₀ σ x))⁻¹ := by
    calc _ = (CFC.sqrt (posteriorCov S₀ σ x))⁻¹ * ((CFC.sqrt (posteriorCov S₀ σ x) *
          CFC.sqrt (posteriorCov S₀ σ x)) * posteriorCovInv S₀ σ x) := by
          rw [Matrix.mul_assoc (CFC.sqrt (posteriorCov S₀ σ x)),
            ← Matrix.mul_assoc (CFC.sqrt (posteriorCov S₀ σ x))⁻¹,
            Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg,
          posteriorCov_mul_posteriorCovInv hS₀ hσ x, Matrix.mul_one]
  rw [Matrix.transpose_mul, cfc_sqrt_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dataDesignMatrix S₀ σ x)ᵀ, ← posteriorCovInv_eq_transpose_mul_self hS₀ hσ x,
    ← Matrix.mul_assoc, hinv, Matrix.nonsing_inv_mul _ hdet]

/-- `dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)` preserves Euclidean norms. -/
theorem norm_whiteningMatrix_toEuclideanLin {d T : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖(dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)).toEuclideanLin y‖ = ‖y‖ := by
  have h := inner_transpose_mul_self (dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)) y
  rw [whiteningMatrix_transpose_mul_self hS₀ hσ x] at h
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

/-- `whitenedErrorMatrix S₀ σ x Z₀ z` is real symmetric (`IsHermitian`). -/
theorem whitenedErrorMatrix_isHermitian {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) : (whitenedErrorMatrix S₀ σ x Z₀ z).IsHermitian := by
  rw [whitenedErrorMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.isHermitian_conjTranspose_mul_mul _ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Sandwich identity**: `CFC.sqrt Σ * whitenedErrorMatrix * CFC.sqrt Σ = A * Aᵀ - Σ`. -/
theorem cfcSqrt_posteriorCov_mul_whitenedErrorMatrix_mul {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) :
    CFC.sqrt (posteriorCov S₀ σ x) * whitenedErrorMatrix S₀ σ x Z₀ z *
        CFC.sqrt (posteriorCov S₀ σ x) =
      covFactorMatrix S₀ σ x Z₀ z * (covFactorMatrix S₀ σ x Z₀ z)ᵀ - posteriorCov S₀ σ x := by
  have hS := posteriorCov_posDef hS₀ hσ x
  have hsym : (posteriorCov S₀ σ x)ᵀ = posteriorCov S₀ σ x := by simpa using hS.isHermitian.eq
  rw [covFactorMatrix_eq_posteriorCov_mul, whitenedErrorMatrix_def, Matrix.transpose_mul,
    cfc_sqrt_transpose]
  calc _ = (CFC.sqrt (posteriorCov S₀ σ x) * CFC.sqrt (posteriorCov S₀ σ x)) *
        (dataDesignMatrix S₀ σ x)ᵀ * (factorNoiseMatrix Z₀ z * (factorNoiseMatrix Z₀ z)ᵀ - 1) *
        dataDesignMatrix S₀ σ x * (CFC.sqrt (posteriorCov S₀ σ x) *
          CFC.sqrt (posteriorCov S₀ σ x)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg]
      conv_rhs => rhs; rw [posteriorCov_eq_transpose_mul_self hS₀ hσ x]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]

/-- Quadratic form of `whitenedErrorMatrix` at `y` as `‖Zᵀ (W y)‖² - ‖W y‖²`. -/
theorem inner_whitenedErrorMatrix_eq {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, (whitenedErrorMatrix S₀ σ x Z₀ z).toEuclideanLin y⟫_ℝ =
      ‖(factorNoiseMatrix Z₀ z)ᵀ.toEuclideanLin
          ((dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)).toEuclideanLin y)‖ ^ 2 -
        ‖(dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)).toEuclideanLin y‖ ^ 2 := by
  let W := dataDesignMatrix S₀ σ x * CFC.sqrt (posteriorCov S₀ σ x)
  let Z := factorNoiseMatrix Z₀ z
  rw [whitenedErrorMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.inner_toEuclideanLin_toEuclideanLin, map_sub Matrix.toEuclideanLin,
    LinearMap.sub_apply, inner_sub_right,
    show Z * Zᵀ = (Zᵀ)ᵀ * Zᵀ by rw [Matrix.transpose_transpose],
    inner_transpose_mul_self]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, Z]

/-- Reduction of `xᵀ A Aᵀ x - xᵀ Σ x` to `whitenedErrorMatrix` at `Σ¹/² x` and `xᵀ Σ x = ‖Σ¹/² x‖²`.
-/
theorem quadForm_sub_posteriorCov_eq_inner_whitenedErrorMatrix {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (covFactorMatrix S₀ σ xs Z₀ z * (covFactorMatrix S₀ σ xs Z₀ z)ᵀ).toEuclideanLin x⟫_ℝ -
        ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ =
      ⟪(CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin x,
        (whitenedErrorMatrix S₀ σ xs Z₀ z).toEuclideanLin
          ((CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin x)⟫_ℝ ∧
      ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ =
        ‖(CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin x‖ ^ 2 := by
  have hsq := CFC.sqrt_mul_sqrt_self (posteriorCov S₀ σ xs)
    (posteriorCov_posDef hS₀ hσ xs).posSemidef.nonneg
  refine ⟨?_, ?_⟩
  · rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin,
      ← cfcSqrt_posteriorCov_mul_whitenedErrorMatrix_mul hS₀ hσ xs Z₀ z,
      ← Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin, Matrix.toEuclideanCLM_apply]
  · conv_lhs => rw [show posteriorCov S₀ σ xs = (CFC.sqrt (posteriorCov S₀ σ xs))ᵀ *
      CFC.sqrt (posteriorCov S₀ σ xs) by rw [cfc_sqrt_transpose, hsq]]
    exact inner_transpose_mul_self (CFC.sqrt (posteriorCov S₀ σ xs)) x

/-- `‖whitenedErrorMatrix‖ ≤ ε` implies `(1 - ε) xᵀ Σ x ≤ xᵀ A Aᵀ x ≤ (1 + ε) xᵀ Σ x`
(`eq:goal-approximation`) for all `x`. -/
theorem covFactor_quadForm_bounds_of_l2_opNorm_whitenedErrorMatrix_le {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (Z₀ : Matrix (Fin d) (Fin M) ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin M)) {ε : ℝ}
    (hE : ‖whitenedErrorMatrix S₀ σ xs Z₀ z‖ ≤ ε) (x : EuclideanSpace ℝ (Fin d)) :
    (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (covFactorMatrix S₀ σ xs Z₀ z *
        (covFactorMatrix S₀ σ xs Z₀ z)ᵀ).toEuclideanLin x⟫_ℝ ∧
      ⟪x, (covFactorMatrix S₀ σ xs Z₀ z * (covFactorMatrix S₀ σ xs Z₀ z)ᵀ).toEuclideanLin x⟫_ℝ ≤
        (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ := by
  obtain ⟨hdiff, hnorm⟩ := quadForm_sub_posteriorCov_eq_inner_whitenedErrorMatrix hS₀ hσ xs Z₀ z x
  let y := (CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin x
  have hcs : |⟪y, (whitenedErrorMatrix S₀ σ xs Z₀ z).toEuclideanLin y⟫_ℝ| ≤ ε * ‖y‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      ((norm_toEuclideanLin_le _ y).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg y)))
      (norm_nonneg y)).trans_eq (by ring)
  rw [← hdiff] at hcs; rw [hnorm]; have := abs_le.mp hcs; constructor <;> linarith

end FactorizationAlgebra

/-! ### 3. Statistics-Computation Tradeoff (`prop:statistics-computation-tradeoff`, constant `64`)
-/
section Tradeoff

private def covFactorApproxAt {d T M : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
  (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
    ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤ (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ

private lemma norm_sq_reindex_finSum {d T : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin T)) :
    ‖(WithLp.toLp 2 (u ∘ finSumFinEquiv.symm) : EuclideanSpace ℝ (Fin (d + T)))‖ ^ 2 =
      ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  exact finSumFinEquiv.symm.sum_comp (fun s ↦ u s ^ 2)

private lemma norm_sq_factorNoise_transpose_eq_jlProjApply {d T M : ℕ}
    (Z : Fin (d + T) → EuclideanSpace ℝ (Fin M)) (u : EuclideanSpace ℝ (Fin d ⊕ Fin T)) :
    ‖(factorNoiseMatrix (noiseRowsToMatrix Z) (noiseRowsTail Z))ᵀ.toEuclideanLin u‖ ^ 2 =
      ‖jlProjApply (matrixOfColumns Z) (WithLp.toLp 2 (u ∘ finSumFinEquiv.symm))‖ ^ 2 := by
  congr 2; ext k
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    jlProjApply_apply, matrixOfColumns_apply, Function.comp_apply]
  rw [← finSumFinEquiv.symm.sum_comp (fun s ↦
    factorNoiseMatrix (noiseRowsToMatrix Z) (noiseRowsTail Z) s k * u s)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases hr : finSumFinEquiv.symm r with i | t <;>
    simp [finSumFinEquiv.symm_apply_eq.mp hr, mul_comm]

private lemma quadForm_error_eq_vecQuadFormOffDiag {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {Z : Fin (d + T) → EuclideanSpace ℝ (Fin M)}
    (hunit : ∀ r, ‖Z r‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
    let w : EuclideanSpace ℝ (Fin (d + T)) := WithLp.toLp 2
      ((dataDesignMatrix S₀ σ xs * posteriorCov S₀ σ xs).toEuclideanLin x ∘ finSumFinEquiv.symm)
    ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ - ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ =
        vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) Z ∧
      ‖w‖ ^ 2 = ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ := by
  refine ⟨?_, (posteriorCov_quadForm_eq hS₀ hσ xs x).symm ▸ norm_sq_reindex_finSum _⟩
  rw [covFactorMatrix_quadForm_eq hS₀ hσ xs _ _ x, posteriorCov_quadForm_eq hS₀ hσ xs x,
    Matrix.mul_assoc, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    norm_sq_factorNoise_transpose_eq_jlProjApply, ← norm_sq_reindex_finSum]
  exact norm_sq_jlProjApply_sub_norm_sq_of_unit hunit _

private lemma inner_whitenedError_eq_vecQuadFormOffDiag {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {Z : Fin (d + T) → EuclideanSpace ℝ (Fin M)}
    (hunit : ∀ r, ‖Z r‖ = 1) (y : EuclideanSpace ℝ (Fin d)) :
    let w : EuclideanSpace ℝ (Fin (d + T)) := WithLp.toLp 2 ((dataDesignMatrix S₀ σ xs *
      CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin y ∘ finSumFinEquiv.symm)
    ⟪y, (whitenedErrorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)).toEuclideanLin y⟫_ℝ =
        vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) Z ∧ ‖w‖ = ‖y‖ := by
  refine ⟨?_, ?_⟩
  · rw [inner_whitenedErrorMatrix_eq, norm_sq_factorNoise_transpose_eq_jlProjApply,
      ← norm_sq_reindex_finSum]
    exact norm_sq_jlProjApply_sub_norm_sq_of_unit hunit _
  · have h1 := norm_sq_reindex_finSum ((dataDesignMatrix S₀ σ xs *
      CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin y)
    rw [norm_whiteningMatrix_toEuclideanLin hS₀ hσ xs y] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

private lemma rankOne_hdhw_tail_of_le {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (hM_pos : 0 < M) {P : Measure Ω} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin M)}
    (hindep : iIndepFun Z P)
    (hsubg : ∀ r, IsSubgaussianVecK (Z r) ⟨1 / Real.sqrt M, by positivity⟩ P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη4 : η ≤ 4) :
    P.real {ω | η * ‖w‖ ^ 2 ≤
        |vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) (fun r ↦ Z r ω)|} ≤
      2 * Real.exp (-((M : ℝ) * η ^ 2 / 16)) := by
  let K : ℝ≥0 := ⟨1 / Real.sqrt M, by positivity⟩
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hK2 : (K : ℝ) ^ 2 = (M : ℝ)⁻¹ := by
    change (1 / Real.sqrt M) ^ 2 = (M : ℝ)⁻¹; rw [div_pow, one_pow, Real.sq_sqrt hM.le, one_div]
  have hK4 : (K : ℝ) ^ 4 = ((M : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hK2, inv_pow]
  have hmin : (M : ℝ) * η ^ 2 / 16 ≤
      min ((η * ‖w‖ ^ 2) ^ 2 / (16 * (M : ℝ) * (K : ℝ) ^ 4 * ‖w‖ ^ 4))
        (η * ‖w‖ ^ 2 / (4 * (K : ℝ) ^ 2 * ‖w‖ ^ 2)) := by
    rw [hK4, hK2]; refine le_min (le_of_eq (by field_simp [hM.ne', hw0.ne'])) ?_
    rw [show η * ‖w‖ ^ 2 / (4 * (M : ℝ)⁻¹ * ‖w‖ ^ 2) = (M : ℝ) * η / 4 by
      field_simp [hM.ne', hw0.ne']]
    have : η ^ 2 ≤ 4 * η := by nlinarith
    have := mul_le_mul_of_nonneg_left this hM.le; linarith
  exact (measureReal_abs_vecQuadFormOffDiag_vecMulVec_ge_le hindep hsubg (fun _ ↦ le_rfl) w
    (t := η * ‖w‖ ^ 2) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin)) zero_le_two)

private lemma probReal_good_of_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G B : Set Ω} {δ : ℝ} (hcompl : ∀ ω, ω ∉ B → ω ∈ G)
    (hB : P.real B ≤ δ) : 1 - δ ≤ P.real G := by
  have huniv : (Set.univ : Set Ω) ⊆ G ∪ B := fun ω _ ↦ by
    by_cases hω : ω ∈ B <;> [exact Or.inr hω; exact Or.inl (hcompl ω hω)]
  have h1 : (1 : ℝ) ≤ P.real G + P.real B := by
    rw [← probReal_univ (μ := P)]; exact (measureReal_mono huniv).trans (measureReal_union_le G B)
  linarith

private lemma exp_tradeoff_le {M : ℕ} {ε δ C : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (hM : 64 * ε⁻¹ ^ 2 * Real.log (2 * C / δ) ≤ M) :
    C * (2 * Real.exp (-((M : ℝ) * ε ^ 2 / 64))) ≤ δ := by
  have hmul : Real.log (2 * C / δ) ≤ (M : ℝ) * ε ^ 2 / 64 := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ ε ^ 2 / 64)
    calc Real.log (2 * C / δ) = (ε ^ 2 / 64) * (64 * ε⁻¹ ^ 2 * Real.log (2 * C / δ)) := by
            field_simp [hε.ne']
      _ ≤ _ := this.trans_eq (by ring)
  have hexp : Real.exp (-((M : ℝ) * ε ^ 2 / 64)) ≤ δ / (2 * C) :=
    (Real.exp_le_exp.mpr (neg_le_neg hmul)).trans_eq (by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hC.ne', hδ.ne'])
  calc C * (2 * Real.exp (-((M : ℝ) * ε ^ 2 / 64))) ≤ C * (2 * (δ / (2 * C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp zero_le_two) hC.le
    _ = δ := by field_simp [hC.ne']

/-- **Statistics-computation tradeoff for finite query sets (`prop:statistics-computation-tradeoff`,
exact constant `64`)**, general unit-norm `(1 / √M)`-sub-Gaussian noise columns. -/
theorem covFactor_finite_prob_ge_of_subgaussian {Ω : Type*} [MeasurableSpace Ω] {d T M : ℕ}
    {P : Measure Ω} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {Z : Fin (d + T) → Ω → EuclideanSpace ℝ (Fin M)}
    (hindep : iIndepFun Z P)
    (hsubg : ∀ r, IsSubgaussianVecK (Z r) ⟨1 / Real.sqrt M, by positivity⟩ P)
    (hunit : ∀ r ω, ‖Z r ω‖ = 1) (X : Finset (EuclideanSpace ℝ (Fin d)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 64 * ε⁻¹ ^ 2 * Real.log (2 * (max 1 X.card : ℝ) / δ) ≤ M) :
    1 - δ ≤ P.real {ω | ∀ x ∈ X,
      let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix (fun r ↦ Z r ω))
        (noiseRowsTail (fun r ↦ Z r ω))
      (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
        ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
          (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      probReal_univ]; linarith
  have hk : 1 ≤ X.card := Finset.Nonempty.card_pos hX_ne
  rw [max_eq_right (by exact_mod_cast hk : (1 : ℝ) ≤ X.card)] at hM
  have hM_pos : 0 < M := by
    have : 0 < Real.log (2 * (X.card : ℝ) / δ) := Real.log_pos (by
      have : (1 : ℝ) ≤ X.card := by exact_mod_cast hk
      rw [one_lt_div hδ0]; linarith)
    exact_mod_cast (lt_of_lt_of_le (by positivity) hM : (0 : ℝ) < M)
  let bad : EuclideanSpace ℝ (Fin d) → Set Ω := fun x ↦
    {ω | let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix (fun r ↦ Z r ω))
          (noiseRowsTail (fun r ↦ Z r ω));
      ε * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ <
        |⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ - ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ|}
  refine probReal_good_of_bad_le (B := ⋃ x ∈ X, bad x) (fun ω hω x hx ↦ ?_) ?_
  · have hnot : ω ∉ bad x := fun hmem ↦ hω (mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
    have := abs_le.mp hnot; constructor <;> linarith
  · refine (measureReal_biUnion_finset_le X bad).trans ?_
    have hpoint : ∀ x ∈ X, P.real (bad x) ≤ 2 * Real.exp (-((M : ℝ) * ε ^ 2 / 64)) := by
      intro x _
      let w : EuclideanSpace ℝ (Fin (d + T)) := WithLp.toLp 2
        ((dataDesignMatrix S₀ σ xs * posteriorCov S₀ σ xs).toEuclideanLin x ∘ finSumFinEquiv.symm)
      by_cases hw : w = 0
      · have hemp : bad x = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          obtain ⟨hdiff, hnorm⟩ :=
            quadForm_error_eq_vecQuadFormOffDiag hS₀ hσ xs (fun r ↦ hunit r ω) x
          change _ - _ = vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) (fun r ↦ Z r ω)
            at hdiff
          change ‖w‖ ^ 2 = _ at hnorm; rw [hw] at hdiff hnorm
          simp only [WithLp.ofLp_zero, Matrix.vecMulVec_zero, vecQuadFormOffDiag_def,
            Matrix.zero_apply, zero_mul, ite_self, Finset.sum_const_zero, norm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hdiff hnorm
          simp only [bad, Set.mem_ofPred_eq] at hω; rw [hdiff, ← hnorm] at hω; norm_num at hω
        rw [hemp, measureReal_empty]; positivity
      · have hsub : bad x ⊆ {ω | ε * ‖w‖ ^ 2 ≤
            |vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) (fun r ↦ Z r ω)|} :=
          fun ω hω ↦ by
            obtain ⟨hdiff, hnorm⟩ :=
              quadForm_error_eq_vecQuadFormOffDiag hS₀ hσ xs (fun r ↦ hunit r ω) x
            simp only [bad, Set.mem_ofPred_eq] at hω ⊢; rw [hnorm, ← hdiff]; exact hω.le
        exact (measureReal_mono hsub).trans ((rankOne_hdhw_tail_of_le hM_pos hindep hsubg hw
          hε0.le (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))))
            zero_le_two))
    have hsum := Finset.sum_le_sum hpoint; rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans (exp_tradeoff_le (by exact_mod_cast hk) hε0 hδ0 hM)

/-- **Statistics-computation tradeoff for nonempty finite query sets** (literal `X.card`). -/
theorem covFactor_finite_prob_ge_of_subgaussian' {Ω : Type*} [MeasurableSpace Ω] {d T M : ℕ}
    {P : Measure Ω} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {Z : Fin (d + T) → Ω → EuclideanSpace ℝ (Fin M)}
    (hindep : iIndepFun Z P)
    (hsubg : ∀ r, IsSubgaussianVecK (Z r) ⟨1 / Real.sqrt M, by positivity⟩ P)
    (hunit : ∀ r ω, ‖Z r ω‖ = 1) {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 64 * ε⁻¹ ^ 2 * Real.log (2 * (X.card : ℝ) / δ) ≤ M) :
    1 - δ ≤ P.real {ω | ∀ x ∈ X,
      let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix (fun r ↦ Z r ω))
        (noiseRowsTail (fun r ↦ Z r ω))
      (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
        ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
          (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} :=
  covFactor_finite_prob_ge_of_subgaussian hS₀ hσ xs hindep hsubg hunit X hε0 hε1 hδ0 hδ1
    (by rwa [max_eq_right (by exact_mod_cast Finset.Nonempty.card_pos hX : (1 : ℝ) ≤ X.card)])

/-- **Statistics-computation tradeoff on `Metric.sphere 0 1`**
(`prop:statistics-computation-tradeoff`, exact constant `64`, general unit-norm
`(1 / √M)`-sub-Gaussian noise columns including `d = 0`). -/
theorem covFactor_sphere_prob_ge_of_subgaussian {Ω : Type*} [MeasurableSpace Ω] {d T M : ℕ}
    {P : Measure Ω} {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {Z : Fin (d + T) → Ω → EuclideanSpace ℝ (Fin M)}
    (hindep : iIndepFun Z P)
    (hsubg : ∀ r, IsSubgaussianVecK (Z r) ⟨1 / Real.sqrt M, by positivity⟩ P)
    (hunit : ∀ r ω, ‖Z r ω‖ = 1) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hM : 64 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ)) ≤ M) :
    1 - δ ≤ P.real {ω | ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix (fun r ↦ Z r ω))
        (noiseRowsTail (fun r ↦ Z r ω))
      (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
        ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
          (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hs0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext x; simp [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0))]
    simp only [hs0, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      probReal_univ]; linarith
  have : NeZero d := ⟨hd.ne'⟩
  have hM_pos : 0 < M := by
    have : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have : 0 ≤ (d : ℝ) * Real.log 9 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    exact_mod_cast (lt_of_lt_of_le (by positivity) hM : (0 : ℝ) < M)
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :=
    exists_finset_isCover_sphere_card_le d (ε := 1 / 4) (by norm_num)
  have hC_ne : C.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    simpa [Finset.Nonempty] using hC_cov.nonempty ⟨e0, mem_sphere_zero_iff_norm.mpr (by simp [e0])⟩
  let bad : EuclideanSpace ℝ (Fin d) → Set Ω := fun y ↦
    {ω | ε / 2 ≤ |⟪y, (whitenedErrorMatrix S₀ σ xs (noiseRowsToMatrix (fun r ↦ Z r ω))
      (noiseRowsTail (fun r ↦ Z r ω))).toEuclideanLin y⟫_ℝ|}
  refine probReal_good_of_bad_le (B := ⋃ y ∈ C, bad y) (fun ω hω x _ ↦ ?_) ?_
  · have hnet := isHermitian_l2_opNorm_le_of_isCover (whitenedErrorMatrix_isHermitian S₀ σ xs
      (noiseRowsToMatrix (fun r ↦ Z r ω)) (noiseRowsTail (fun r ↦ Z r ω))) (ε := 1 / 4)
      (by norm_num) (by norm_num) hC_sub hC_cov hC_ne
    have hsup : (C.sup' hC_ne fun y ↦ (‖⟪y, (whitenedErrorMatrix S₀ σ xs
        (noiseRowsToMatrix (fun r ↦ Z r ω))
        (noiseRowsTail (fun r ↦ Z r ω))).toEuclideanLin y⟫_ℝ‖₊ : ℝ)) ≤ ε / 2 :=
      Finset.sup'_le hC_ne _ fun y hyC ↦ by
        have hnot : ω ∉ bad y := fun hmem ↦ hω (mem_iUnion₂.mpr ⟨y, hyC, hmem⟩)
        simp only [bad, Set.mem_ofPred_eq, not_le] at hnot
        rw [coe_nnNorm, Real.norm_eq_abs]; exact hnot.le
    exact covFactor_quadForm_bounds_of_l2_opNorm_whitenedErrorMatrix_le hS₀ hσ xs _ _
      (hnet.trans ((mul_le_mul_of_nonneg_left hsup (by norm_num)).trans_eq (by
        rw [show (1 - 2 * (1 / 4 : ℝ))⁻¹ = (2 : ℝ) by norm_num]; ring))) x
  · refine (measureReal_biUnion_finset_le C bad).trans ?_
    have hpoint : ∀ y ∈ C, P.real (bad y) ≤ 2 * Real.exp (-((M : ℝ) * ε ^ 2 / 64)) := by
      intro y hyC
      let w : EuclideanSpace ℝ (Fin (d + T)) := WithLp.toLp 2 ((dataDesignMatrix S₀ σ xs *
        CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin y ∘ finSumFinEquiv.symm)
      have hw1 : ‖w‖ = 1 := by
        have h1 := norm_sq_reindex_finSum ((dataDesignMatrix S₀ σ xs *
          CFC.sqrt (posteriorCov S₀ σ xs)).toEuclideanLin y)
        rw [norm_whiteningMatrix_toEuclideanLin hS₀ hσ xs y,
          mem_sphere_zero_iff_norm.mp (hC_sub hyC)] at h1
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1
      have hsub : bad y ⊆ {ω | (ε / 2) * ‖w‖ ^ 2 ≤
            |vecQuadFormOffDiag (Matrix.vecMulVec w.ofLp w.ofLp) (fun r ↦ Z r ω)|} :=
        fun ω hω ↦ by
          obtain ⟨hdiff, _⟩ :=
            inner_whitenedError_eq_vecQuadFormOffDiag hS₀ hσ xs (fun r ↦ hunit r ω) y
          simp only [bad, Set.mem_ofPred_eq] at hω ⊢; rw [hw1, one_pow, mul_one, ← hdiff]; exact hω
      exact ((measureReal_mono hsub).trans (rankOne_hdhw_tail_of_le hM_pos hindep hsubg
        (norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)) (η := ε / 2)
        (by positivity) (by linarith))).trans_eq (by ring_nf)
    have hsum := Finset.sum_le_sum hpoint; rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hlog9 : d * Real.log 9 + Real.log (2 / δ) = Real.log (2 * (9 : ℝ) ^ d / δ) := by
      rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    rw [hlog9] at hM
    exact hsum.trans ((mul_le_mul_of_nonneg_right (hC_card.trans_eq (by norm_num))
      (by positivity)).trans (exp_tradeoff_le (by positivity) hε0 hδ0 hM))

private lemma isSubgaussianVecK_uniformSphere_pi (n M : ℕ) [NeZero M] (r : Fin n) :
    IsSubgaussianVecK (fun ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 ↦
        (ω r : EuclideanSpace ℝ (Fin M))) ⟨1 / Real.sqrt M, by positivity⟩
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) :=
  isSubgaussianVecK_of_hasLaw_uniformSphereMeasure (measurePreserving_eval (fun _ : Fin n ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) r).hasLaw

/-- **Spherical JL statistics-computation tradeoff on finite `X`** (product measure over
`uniformSphereMeasure (EuclideanSpace ℝ (Fin M))`). -/
theorem covFactor_finite_prob_ge_uniformSphere {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (X : Finset (EuclideanSpace ℝ (Fin d)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 64 * ε⁻¹ ^ 2 * Real.log (2 * (max 1 X.card : ℝ) / δ) ≤ M) :
    1 - δ ≤ (Measure.pi fun _ : Fin (d + T) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).real
      {ω | ∀ x ∈ X,
        let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) := fun r ↦ (ω r : EuclideanSpace ℝ (Fin M))
        let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
        (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤
            ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
          ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
            (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  have hlog : 0 < Real.log (2 * (max 1 X.card : ℝ) / δ) := Real.log_pos (by
    have h1 : (1 : ℝ) ≤ (max 1 X.card : ℝ) := by exact_mod_cast le_max_left 1 X.card
    rw [one_lt_div hδ0]; linarith)
  have hM_pos : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM)
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  exact covFactor_finite_prob_ge_of_subgaussian hS₀ hσ xs
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_subtype_coe.aemeasurable)
    (isSubgaussianVecK_uniformSphere_pi (d + T) M)
    (fun r ω ↦ norm_coe_uniformSphere M (ω r)) X hε0 hε1 hδ0 hδ1 hM

/-- **Spherical JL statistics-computation tradeoff on `Metric.sphere 0 1`** (product measure over
`uniformSphereMeasure (EuclideanSpace ℝ (Fin M))`, exact constant `64`). -/
theorem covFactor_sphere_prob_ge_uniformSphere {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hM : 64 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ)) ≤ M) :
    1 - δ ≤ (Measure.pi fun _ : Fin (d + T) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).real
      {ω | ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) := fun r ↦ (ω r : EuclideanSpace ℝ (Fin M))
        let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
        (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤
            ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
          ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
            (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlog9 : 0 ≤ (d : ℝ) * Real.log 9 :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  have hM_pos : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM)
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  exact covFactor_sphere_prob_ge_of_subgaussian hS₀ hσ xs
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_subtype_coe.aemeasurable)
    (isSubgaussianVecK_uniformSphere_pi (d + T) M)
    (fun r ω ↦ norm_coe_uniformSphere M (ω r)) hε0 hε1 hδ0 hδ1 hM

private lemma sphericalJL_prob_ge_of_uniformSphere_pi {d T M : ℕ}
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (xs : Fin T → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (ε δ : ℝ)
    (hpi : 1 - δ ≤ (Measure.pi fun _ : Fin (d + T) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).real
      {ω | ∀ x ∈ S, covFactorApproxAt S₀ σ xs (fun r ↦ (ω r : EuclideanSpace ℝ (Fin M))) ε x}) :
    1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real {Pmat | ∀ x ∈ S,
      covFactorApproxAt S₀ σ xs (fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)) ε x} := by
  let f : (Fin (d + T) → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1) →
      Matrix (Fin M) (Fin (d + T)) ℝ :=
    fun ω ↦ matrixOfColumns (fun r ↦ (ω r : EuclideanSpace ℝ (Fin M)))
  let E : Set (Matrix (Fin M) (Fin (d + T)) ℝ) :=
    {Pmat | ∀ x ∈ S, covFactorApproxAt S₀ σ xs (fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)) ε x}
  have hf_meas : Measurable f := (measurable_matrixOfColumns M (d + T)).comp
    (Measurable.of_eval fun r ↦ measurable_subtype_coe.comp (measurable_pi_apply r))
  have hmeas : MeasurableSet E := by
    rw [show E = ⋂ x ∈ S, {Pmat : Matrix (Fin M) (Fin (d + T)) ℝ |
        covFactorApproxAt S₀ σ xs (fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)) ε x} by ext; simp [E]]
    refine IsClosed.measurableSet (isClosed_biInter fun x _ ↦ ?_)
    have hcont : Continuous (fun Pmat : Matrix (Fin M) (Fin (d + T)) ℝ ↦
        let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) := fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)
        let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
        ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, covFactorMatrix_def,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        noiseRowsToMatrix_apply, noiseRowsTail_apply]; fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  change 1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real E
  rw [sphericalJLMatrixMeasure_def, Measure.real_def, Measure.map_apply hf_meas hmeas]
  have hpre : f ⁻¹' E = {ω | ∀ x ∈ S,
      covFactorApproxAt S₀ σ xs (fun r ↦ (ω r : EuclideanSpace ℝ (Fin M))) ε x} := by
    ext ω
    have hZ : (fun r ↦ WithLp.toLp 2 (fun k ↦ f ω k r)) =
        fun r ↦ (ω r : EuclideanSpace ℝ (Fin M)) := by
      funext r; ext k; rfl
    change (∀ x ∈ S, covFactorApproxAt S₀ σ xs
        (fun r ↦ WithLp.toLp 2 (fun k ↦ f ω k r)) ε x) ↔
      (∀ x ∈ S, covFactorApproxAt S₀ σ xs (fun r ↦ (ω r : EuclideanSpace ℝ (Fin M))) ε x)
    rw [hZ]
  rwa [← Measure.real_def, hpre]

/-- **Spherical JL matrix-law statistics-computation tradeoff on finite `X`**
(`sphericalJLMatrixMeasure M (d + T)`). -/
theorem covFactor_finite_prob_ge_sphericalJL {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (X : Finset (EuclideanSpace ℝ (Fin d)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 64 * ε⁻¹ ^ 2 * Real.log (2 * (max 1 X.card : ℝ) / δ) ≤ M) :
    1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real {Pmat | ∀ x ∈ X,
      let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) := fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)
      let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
      (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤ ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
        ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
          (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  simpa only [Finset.mem_coe, covFactorApproxAt] using sphericalJL_prob_ge_of_uniformSphere_pi
    S₀ σ xs (X : Set _) ε δ (by simpa only [Finset.mem_coe, covFactorApproxAt] using
      covFactor_finite_prob_ge_uniformSphere hS₀ hσ xs X hε0 hε1 hδ0 hδ1 hM)

/-- **Spherical JL matrix-law statistics-computation tradeoff on `Metric.sphere 0 1`**
(`sphericalJLMatrixMeasure M (d + T)`, exact constant `64`). -/
theorem covFactor_sphere_prob_ge_sphericalJL {d T M : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hM : 64 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ)) ≤ M) :
    1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real
      {Pmat | ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) := fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)
        let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
        (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤
            ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
          ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
            (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  simpa only [covFactorApproxAt] using sphericalJL_prob_ge_of_uniformSphere_pi S₀ σ xs
    (Metric.sphere 0 1) ε δ (by simpa only [covFactorApproxAt] using
      covFactor_sphere_prob_ge_uniformSphere hS₀ hσ xs hε0 hε1 hδ0 hδ1 hM)

end Tradeoff

/-! ### 4. Non-Vacuity Witness (`d = 2, T = 1, Σ₀ = 1, σ = 1`) -/
section Witness

/-- Non-vacuity witness for `prop:statistics-computation-tradeoff` at `d = 2, T = 1, Σ₀ = 1, σ = 1`,
`ε = 1 / 2`, `δ = 1 / 2`, `M = 2048`. -/
theorem covFactor_nonvacuity_witness :
    let d : ℕ := 2; let T : ℕ := 1; let M : ℕ := 2048
    let S₀ : Matrix (Fin d) (Fin d) ℝ := 1; let σ : ℝ := 1
    let xs : Fin T → EuclideanSpace ℝ (Fin d) := fun _ ↦ EuclideanSpace.single 0 1
    let X : Finset (EuclideanSpace ℝ (Fin d)) :=
      {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}
    let ε : ℝ := 1 / 2; let δ : ℝ := 1 / 2
    S₀.PosDef ∧ 0 < σ ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      64 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ)) ≤ M ∧
      64 * ε⁻¹ ^ 2 * Real.log (2 * (max 1 X.card : ℝ) / δ) ≤ M ∧
      1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real
        {Pmat | ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) :=
            fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)
          let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
          (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤
              ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
            ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
              (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} ∧
      1 - δ ≤ (sphericalJLMatrixMeasure M (d + T)).real
        {Pmat | ∀ x ∈ X,
          let Z : Fin (d + T) → EuclideanSpace ℝ (Fin M) :=
            fun r ↦ WithLp.toLp 2 (fun k ↦ Pmat k r)
          let A := covFactorMatrix S₀ σ xs (noiseRowsToMatrix Z) (noiseRowsTail Z)
          (1 - ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ ≤
              ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ∧
            ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ ≤
              (1 + ε) * ⟪x, (posteriorCov S₀ σ xs).toEuclideanLin x⟫_ℝ} := by
  intro d T M S₀ σ xs X ε δ
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog : ∀ {a : ℝ} (k : ℕ), 0 < k → 0 < a → a < (2.7 : ℝ) ^ k → Real.log a < k :=
    fun k hk ha hp ↦ (Real.log_lt_iff_lt_exp ha).mpr <| hp.trans <|
      ((pow_lt_pow_left₀ hexp1 (by norm_num) hk.ne').trans_eq (by rw [← Real.exp_nat_mul, mul_one]))
  have hM_sph : 64 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ)) ≤ M := by
    have h9 : Real.log 9 < 3 := by simpa using hlog 3 (by omega) (by norm_num) (by norm_num)
    have h4 : Real.log (2 / δ) < 2 := by
      simpa using hlog 2 (by omega) (by dsimp [δ]; norm_num)
        (by show 2 / δ < (2.7 : ℝ) ^ 2; dsimp [δ]; norm_num)
    dsimp [d, M, ε]; norm_num; linarith
  have hM_fin : 64 * ε⁻¹ ^ 2 * Real.log (2 * (max 1 X.card : ℝ) / δ) ≤ M := by
    have hmax : (max 1 X.card : ℝ) ≤ 2 := by exact_mod_cast max_le (by omega) Finset.card_le_two
    have h1 : (1 : ℝ) ≤ max 1 X.card := by exact_mod_cast le_max_left 1 X.card
    have hX : Real.log (2 * (max 1 X.card : ℝ) / δ) < 3 := by
      simpa using hlog 3 (by omega) (by dsimp [δ]; positivity)
        (by show 2 * (max 1 X.card : ℝ) / δ < (2.7 : ℝ) ^ 3; dsimp [δ]; linarith)
    dsimp [M, ε] at hX ⊢; norm_num at hX ⊢; linarith
  exact ⟨Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hM_sph, hM_fin,
    covFactor_sphere_prob_ge_sphericalJL Matrix.PosDef.one (by norm_num) xs (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hM_sph,
    covFactor_finite_prob_ge_sphericalJL Matrix.PosDef.one (by norm_num) xs X (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hM_fin⟩

end Witness

end Papers.arxiv_2402_10232
