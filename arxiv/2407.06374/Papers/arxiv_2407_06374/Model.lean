module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional Brownian motion with
   dependent components: turning angle analysis", arXiv:2407.06374 (v1),
   https://arxiv.org/abs/2407.06374, DOI: https://doi.org/10.1063/5.0227369. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Moments.Covariance

/-!
# Two-Dimensional Correlated Brownian Motion Model and Second-Order Properties

Formalizes Sections 2 and 3 (equations (1)–(8)) and the coordinate standardization property of
Balcerek, Pacheco-Pozo, Wyłomanska, Burnecki, and Krapf (`arXiv:2407.06374v1`):
1. The Cholesky matrix `A` (`eq:bm_construction`), covariance matrix `Σ = A Aᵀ` (`eq:cov_matrix`),
   time-scaled covariance matrix `Σ(δ) = δ • Σ` (`eq:sigam_time`), and explicit inverse `Σ⁻¹`.
2. The correlated two-dimensional Brownian motion `R(t) = (B₁(t), B₂(t))ᵀ = A (W₁(t), W₂(t))ᵀ`
   built from two independent one-dimensional Brownian motions.
3. Increment autocovariance (`eq:vacf1`), cross-covariance (`eq:cross_cov`), multivariate Gaussian
   increment law (`eq:sigam_time`), independence of disjoint increments, and the ensemble mean
   square displacement `𝔼[R²(t)] = 2(D₁ + D₂)t`.
4. Sensitivity of the correlation parameter `ρ` under horizontal-axis reflection and frame
   rotation, as well as variance standardization (`D₁' = D₂' = 1/2`).

## Main declarations
- `choleskyMatrix`, `covMatrix`, `timeCovMatrix`, `invCovMatrix`
- `correlatedBM`, `bmIncrement`, `unitIncrement`, `planarRotateMatrix`
- `choleskyMatrix_mul_transpose`, `det_covMatrix`, `posDef_covMatrix`, `covMatrix_mul_invCovMatrix`
- `autocovariance_increment`, `unit_autocovariance_increment`, `crosscovariance_increment`
- `hasLaw_bmIncrement`, `indepFun_bmIncrement_of_le`, `mean_sq_displacement`
- `mirror_fst_negates_correlation`, `rotate_frame_crosscovariance`, `standardize_coords_eq`

## Source correspondence
Corresponds to `_2025-01-29_article_revised_nored.tex`, Sections 2–3 and Section 4 (coordinate
normalization).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2407_06374

/-! ### 1. Core Definitions (Section 2–3) -/

section Defs

variable {Ω : Type*}

/-- Lower-triangular Cholesky matrix `A` with entries `A₀₀ = √(2 D₁)`, `A₀₁ = 0`,
`A₁₀ = √(2 D₂) ρ`, and `A₁₁ = √(2 D₂ (1 - ρ²))` (eq. (2)). -/
def choleskyMatrix (D₁ D₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.sqrt (2 * D₁)
    | 0, 1 => 0
    | 1, 0 => Real.sqrt (2 * D₂) * ρ
    | 1, 1 => Real.sqrt (2 * D₂ * (1 - ρ ^ 2))

/-- Unit-time covariance matrix `Σ` with diagonal `(2 D₁, 2 D₂)` and off-diagonal
`2 ρ √(D₁ D₂)` (eq. (3)). -/
def covMatrix (D₁ D₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * D₁
    | 0, 1 => 2 * ρ * Real.sqrt (D₁ * D₂)
    | 1, 0 => 2 * ρ * Real.sqrt (D₁ * D₂)
    | 1, 1 => 2 * D₂

/-- Time-scaled covariance matrix `Σ(t) = t • Σ` for `t ≥ 0` (eq. (7)). -/
def timeCovMatrix (D₁ D₂ ρ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  t • covMatrix D₁ D₂ ρ

/-- Explicit inverse of `covMatrix D₁ D₂ ρ` when `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
def invCovMatrix (D₁ D₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * D₁ * D₂ * (1 - ρ ^ 2))) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 2 * D₂
    | 0, 1 => -2 * ρ * Real.sqrt (D₁ * D₂)
    | 1, 0 => -2 * ρ * Real.sqrt (D₁ * D₂)
    | 1, 1 => 2 * D₁

/-- Two-dimensional correlated Brownian motion `R(t) = A(D₁, D₂, ρ) W(t)` in
`EuclideanSpace ℝ (Fin 2)` built from independent 1D Brownian motions `W 0`, `W 1`
(eqs. (1)–(2)). -/
def correlatedBM (D₁ D₂ ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    match i with
    | 0 => Real.sqrt (2 * D₁) * W 0 t ω
    | 1 => Real.sqrt (2 * D₂) * (ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω)

/-- Increment `Δ^δ R(t) = R(t + δ) - R(t)` of a two-dimensional process over lag `δ`. -/
def bmIncrement (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  R (t + δ) ω - R t ω

/-- Unit-step increment `Δ¹ R(t) = R(t + 1) - R(t)`. -/
def unitIncrement (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  bmIncrement R 1 t ω

/-- Planar counter-clockwise rotation matrix by angle `ϑ`. -/
def planarRotateMatrix (ϑ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos ϑ
    | 0, 1 => -Real.sin ϑ
    | 1, 0 => Real.sin ϑ
    | 1, 1 => Real.cos ϑ

end Defs

end Papers.arxiv_2407_06374

end

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2407_06374

/-! ### 2. Definitional Lemmas and Matrix Identities -/

section Matrices

/-- Definitional characterization of `choleskyMatrix`. -/
theorem choleskyMatrix_def (D₁ D₂ ρ : ℝ) :
    choleskyMatrix D₁ D₂ ρ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.sqrt (2 * D₁)
      | 0, 1 => 0
      | 1, 0 => Real.sqrt (2 * D₂) * ρ
      | 1, 1 => Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) := rfl

@[simp]
theorem choleskyMatrix_zero_zero (D₁ D₂ ρ : ℝ) :
    choleskyMatrix D₁ D₂ ρ 0 0 = Real.sqrt (2 * D₁) := rfl

@[simp]
theorem choleskyMatrix_zero_one (D₁ D₂ ρ : ℝ) :
    choleskyMatrix D₁ D₂ ρ 0 1 = 0 := rfl

@[simp]
theorem choleskyMatrix_one_zero (D₁ D₂ ρ : ℝ) :
    choleskyMatrix D₁ D₂ ρ 1 0 = Real.sqrt (2 * D₂) * ρ := rfl

@[simp]
theorem choleskyMatrix_one_one (D₁ D₂ ρ : ℝ) :
    choleskyMatrix D₁ D₂ ρ 1 1 = Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) := rfl

/-- Definitional characterization of `covMatrix`. -/
theorem covMatrix_def (D₁ D₂ ρ : ℝ) :
    covMatrix D₁ D₂ ρ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2 * D₁
      | 0, 1 => 2 * ρ * Real.sqrt (D₁ * D₂)
      | 1, 0 => 2 * ρ * Real.sqrt (D₁ * D₂)
      | 1, 1 => 2 * D₂ := rfl

@[simp]
theorem covMatrix_zero_zero (D₁ D₂ ρ : ℝ) : covMatrix D₁ D₂ ρ 0 0 = 2 * D₁ := rfl

@[simp]
theorem covMatrix_zero_one (D₁ D₂ ρ : ℝ) :
    covMatrix D₁ D₂ ρ 0 1 = 2 * ρ * Real.sqrt (D₁ * D₂) := rfl

@[simp]
theorem covMatrix_one_zero (D₁ D₂ ρ : ℝ) :
    covMatrix D₁ D₂ ρ 1 0 = 2 * ρ * Real.sqrt (D₁ * D₂) := rfl

@[simp]
theorem covMatrix_one_one (D₁ D₂ ρ : ℝ) : covMatrix D₁ D₂ ρ 1 1 = 2 * D₂ := rfl

/-- Definitional characterization of `timeCovMatrix`. -/
theorem timeCovMatrix_def (D₁ D₂ ρ t : ℝ) :
    timeCovMatrix D₁ D₂ ρ t = t • covMatrix D₁ D₂ ρ := rfl

@[simp]
theorem timeCovMatrix_apply (D₁ D₂ ρ t : ℝ) (i j : Fin 2) :
    timeCovMatrix D₁ D₂ ρ t i j = t * covMatrix D₁ D₂ ρ i j := rfl

/-- Definitional characterization of `invCovMatrix`. -/
theorem invCovMatrix_def (D₁ D₂ ρ : ℝ) :
    invCovMatrix D₁ D₂ ρ = (1 / (4 * D₁ * D₂ * (1 - ρ ^ 2))) • Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => 2 * D₂
      | 0, 1 => -2 * ρ * Real.sqrt (D₁ * D₂)
      | 1, 0 => -2 * ρ * Real.sqrt (D₁ * D₂)
      | 1, 1 => 2 * D₁ := rfl

@[simp]
theorem invCovMatrix_zero_zero (D₁ D₂ ρ : ℝ) :
    invCovMatrix D₁ D₂ ρ 0 0 = (2 * D₂) / (4 * D₁ * D₂ * (1 - ρ ^ 2)) := by
  simp [invCovMatrix, div_eq_inv_mul, mul_comm]

@[simp]
theorem invCovMatrix_zero_one (D₁ D₂ ρ : ℝ) :
    invCovMatrix D₁ D₂ ρ 0 1 = (-2 * ρ * Real.sqrt (D₁ * D₂)) / (4 * D₁ * D₂ * (1 - ρ ^ 2)) := by
  simp [invCovMatrix, div_eq_inv_mul, mul_comm]

@[simp]
theorem invCovMatrix_one_zero (D₁ D₂ ρ : ℝ) :
    invCovMatrix D₁ D₂ ρ 1 0 = (-2 * ρ * Real.sqrt (D₁ * D₂)) / (4 * D₁ * D₂ * (1 - ρ ^ 2)) := by
  simp [invCovMatrix, div_eq_inv_mul, mul_comm]

@[simp]
theorem invCovMatrix_one_one (D₁ D₂ ρ : ℝ) :
    invCovMatrix D₁ D₂ ρ 1 1 = (2 * D₁) / (4 * D₁ * D₂ * (1 - ρ ^ 2)) := by
  simp [invCovMatrix, div_eq_inv_mul, mul_comm]

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

/-- Cholesky factorization identity `A Aᵀ = Σ` for `D₁, D₂ ≥ 0` and `ρ ∈ [-1, 1]` (eq. (3)). -/
theorem choleskyMatrix_mul_transpose {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    choleskyMatrix D₁ D₂ ρ * (choleskyMatrix D₁ D₂ ρ)ᵀ = covMatrix D₁ D₂ ρ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, choleskyMatrix_zero_zero, choleskyMatrix_zero_one,
      choleskyMatrix_one_zero, choleskyMatrix_one_one, covMatrix_zero_zero, covMatrix_zero_one,
      covMatrix_one_zero, covMatrix_one_one]
  · rw [← sq, Real.sq_sqrt (by linarith)]; ring
  · have hmul : Real.sqrt (2 * D₁) * (Real.sqrt (2 * D₂) * ρ) =
        2 * ρ * Real.sqrt (D₁ * D₂) := by
      have h1 : Real.sqrt (2 * D₂) * Real.sqrt (2 * D₁) =
          Real.sqrt ((2 * D₂) * (2 * D₁)) :=
        (Real.sqrt_mul (by linarith) _).symm
      have h2 : (2 * D₂) * (2 * D₁) = 2 ^ 2 * (D₁ * D₂) := by ring
      rw [mul_left_comm, ← mul_assoc, h1, h2, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
      ring
    linarith
  · have hmul : Real.sqrt (2 * D₂) * ρ * Real.sqrt (2 * D₁) =
        2 * ρ * Real.sqrt (D₁ * D₂) := by
      have h1 : Real.sqrt (2 * D₂) * Real.sqrt (2 * D₁) =
          Real.sqrt ((2 * D₂) * (2 * D₁)) :=
        (Real.sqrt_mul (by linarith) _).symm
      have h2 : (2 * D₂) * (2 * D₁) = 2 ^ 2 * (D₁ * D₂) := by ring
      rw [mul_right_comm, h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    linarith
  · calc Real.sqrt (2 * D₂) * ρ * (Real.sqrt (2 * D₂) * ρ) +
        Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) * Real.sqrt (2 * D₂ * (1 - ρ ^ 2))
      _ = (Real.sqrt (2 * D₂)) ^ 2 * ρ ^ 2 + (Real.sqrt (2 * D₂ * (1 - ρ ^ 2))) ^ 2 := by ring
      _ = 2 * D₂ * ρ ^ 2 + 2 * D₂ * (1 - ρ ^ 2) := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (mul_nonneg (by linarith) h1ρ)]
      _ = 2 * D₂ := by ring

/-- Determinant of `covMatrix D₁ D₂ ρ` when `D₁, D₂ ≥ 0`. -/
theorem det_covMatrix {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    (covMatrix D₁ D₂ ρ).det = 4 * D₁ * D₂ * (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [covMatrix_zero_zero, covMatrix_zero_one, covMatrix_one_zero, covMatrix_one_one]
  calc 2 * D₁ * (2 * D₂) - 2 * ρ * Real.sqrt (D₁ * D₂) * (2 * ρ * Real.sqrt (D₁ * D₂))
    _ = 4 * D₁ * D₂ - 4 * ρ ^ 2 * (Real.sqrt (D₁ * D₂)) ^ 2 := by ring
    _ = 4 * D₁ * D₂ - 4 * ρ ^ 2 * (D₁ * D₂) := by rw [Real.sq_sqrt (mul_nonneg hD₁ hD₂)]
    _ = 4 * D₁ * D₂ * (1 - ρ ^ 2) := by ring

/-- Positivity of `det (covMatrix D₁ D₂ ρ)` for `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
theorem det_covMatrix_pos {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : 0 < (covMatrix D₁ D₂ ρ).det := by
  rw [det_covMatrix hD₁.le hD₂.le]
  have h1ρ := one_sub_sq_pos hρ
  positivity

/-- Determinant of `timeCovMatrix D₁ D₂ ρ t`. -/
theorem det_timeCovMatrix {D₁ D₂ ρ t : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    (timeCovMatrix D₁ D₂ ρ t).det = 4 * t ^ 2 * D₁ * D₂ * (1 - ρ ^ 2) := by
  rw [timeCovMatrix_def, Matrix.det_smul, Fintype.card_fin, det_covMatrix hD₁ hD₂]
  ring

/-- Positivity of `det (timeCovMatrix D₁ D₂ ρ t)` for `D₁, D₂, t > 0` and `ρ ∈ (-1, 1)`. -/
theorem det_timeCovMatrix_pos {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) : 0 < (timeCovMatrix D₁ D₂ ρ t).det := by
  rw [det_timeCovMatrix hD₁.le hD₂.le]
  have h1ρ := one_sub_sq_pos hρ
  positivity

/-- Symmetry of `covMatrix D₁ D₂ ρ`. -/
theorem isSymm_covMatrix (D₁ D₂ ρ : ℝ) : (covMatrix D₁ D₂ ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of `timeCovMatrix D₁ D₂ ρ t`. -/
theorem isSymm_timeCovMatrix (D₁ D₂ ρ t : ℝ) : (timeCovMatrix D₁ D₂ ρ t).IsSymm :=
  (isSymm_covMatrix D₁ D₂ ρ).smul t

/-- Positive definiteness of `covMatrix D₁ D₂ ρ` for `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
theorem posDef_covMatrix {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : (covMatrix D₁ D₂ ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_covMatrix D₁ D₂ ρ, fun x hx ↦ ?_⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsq : Real.sqrt (D₁ * D₂) = Real.sqrt D₁ * Real.sqrt D₂ := Real.sqrt_mul hD₁.le D₂
  have hquad : star x ⬝ᵥ (covMatrix D₁ D₂ ρ).mulVec x =
      2 * (x 0 * Real.sqrt D₁ + ρ * x 1 * Real.sqrt D₂) ^ 2 +
        2 * (1 - ρ ^ 2) * D₂ * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      covMatrix_zero_zero, covMatrix_zero_one, covMatrix_one_zero, covMatrix_one_one, hsq]
    calc x 0 * (2 * D₁ * x 0 + 2 * ρ * (Real.sqrt D₁ * Real.sqrt D₂) * x 1) +
          x 1 * (2 * ρ * (Real.sqrt D₁ * Real.sqrt D₂) * x 0 + 2 * D₂ * x 1)
      _ = 2 * ((x 0 * Real.sqrt D₁) ^ 2 +
            2 * (x 0 * Real.sqrt D₁) * (ρ * x 1 * Real.sqrt D₂) +
            ρ ^ 2 * x 1 ^ 2 * (Real.sqrt D₂) ^ 2) +
          2 * (1 - ρ ^ 2) * D₂ * x 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hD₁.le, Real.sq_sqrt hD₂.le]; ring
      _ = 2 * (x 0 * Real.sqrt D₁ + ρ * x 1 * Real.sqrt D₂) ^ 2 +
            2 * (1 - ρ ^ 2) * D₂ * x 1 ^ 2 := by ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, hx1]
    simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have : 0 < (x 0 * Real.sqrt D₁) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hx0 (Real.sqrt_pos.mpr hD₁).ne')
    linarith
  · have hpos1 : 0 ≤ 2 * (x 0 * Real.sqrt D₁ + ρ * x 1 * Real.sqrt D₂) ^ 2 := by positivity
    have hpos2 : 0 < 2 * (1 - ρ ^ 2) * D₂ * x 1 ^ 2 := by positivity
    linarith

/-- Positive semidefiniteness of `covMatrix D₁ D₂ ρ` for `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
theorem posSemidef_covMatrix {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : (covMatrix D₁ D₂ ρ).PosSemidef :=
  (posDef_covMatrix hD₁ hD₂ hρ).posSemidef

/-- Positive definiteness of `timeCovMatrix D₁ D₂ ρ t` for `D₁, D₂, t > 0` and `ρ ∈ (-1, 1)`. -/
theorem posDef_timeCovMatrix {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) : (timeCovMatrix D₁ D₂ ρ t).PosDef :=
  (posDef_covMatrix hD₁ hD₂ hρ).smul ht

/-- Positive semidefiniteness of `timeCovMatrix D₁ D₂ ρ t` for `D₁, D₂ > 0`, `ρ ∈ (-1, 1)`,
`0 ≤ t`. -/
theorem posSemidef_timeCovMatrix {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 ≤ t) : (timeCovMatrix D₁ D₂ ρ t).PosSemidef := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [timeCovMatrix, Matrix.PosSemidef.zero]
  · exact (posDef_timeCovMatrix hD₁ hD₂ hρ ht').posSemidef

/-- Matrix product `covMatrix * invCovMatrix = 1` for `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
theorem covMatrix_mul_invCovMatrix {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    covMatrix D₁ D₂ ρ * invCovMatrix D₁ D₂ ρ = 1 := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
  have hsq : Real.sqrt (D₁ * D₂) ^ 2 = D₁ * D₂ := Real.sq_sqrt (mul_nonneg hD₁.le hD₂.le)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, covMatrix_zero_zero, covMatrix_zero_one,
      covMatrix_one_zero, covMatrix_one_one, invCovMatrix_zero_zero, invCovMatrix_zero_one,
      invCovMatrix_one_zero, invCovMatrix_one_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte]
  · field_simp [hD₁.ne', hD₂.ne', h1ρ]
    nlinarith [hsq]
  · field_simp [hD₁.ne', hD₂.ne', h1ρ]
    ring
  · field_simp [hD₁.ne', hD₂.ne', h1ρ]
    ring
  · field_simp [hD₁.ne', hD₂.ne', h1ρ]
    nlinarith [hsq]

/-- `(covMatrix D₁ D₂ ρ)⁻¹ = invCovMatrix D₁ D₂ ρ` for `D₁, D₂ > 0` and `ρ ∈ (-1, 1)`. -/
theorem covMatrix_inv_eq {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (covMatrix D₁ D₂ ρ)⁻¹ = invCovMatrix D₁ D₂ ρ :=
  Matrix.inv_eq_right_inv (covMatrix_mul_invCovMatrix hD₁ hD₂ hρ)

/-- `(timeCovMatrix D₁ D₂ ρ t)⁻¹ = t⁻¹ • invCovMatrix D₁ D₂ ρ` for `D₁, D₂, t > 0` and
`ρ ∈ (-1, 1)`. -/
theorem timeCovMatrix_inv_eq {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    (timeCovMatrix D₁ D₂ ρ t)⁻¹ = t⁻¹ • invCovMatrix D₁ D₂ ρ := by
  rw [timeCovMatrix_def]
  exact Matrix.inv_eq_right_inv
    (by rw [smul_mul_smul_comm, mul_inv_cancel₀ ht.ne', one_smul,
      covMatrix_mul_invCovMatrix hD₁ hD₂ hρ])

end Matrices

/-! ### 3. Process Evaluation Lemmas -/

section ProcessSimp

variable {Ω : Type*}

/-- Definitional characterization of `correlatedBM`. -/
theorem correlatedBM_def (D₁ D₂ ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    correlatedBM D₁ D₂ ρ W = fun t ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      match i with
      | 0 => Real.sqrt (2 * D₁) * W 0 t ω
      | 1 => Real.sqrt (2 * D₂) * (ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω) := rfl

@[simp]
theorem correlatedBM_apply_zero (D₁ D₂ ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedBM D₁ D₂ ρ W t ω 0 = Real.sqrt (2 * D₁) * W 0 t ω := rfl

@[simp]
theorem correlatedBM_apply_one (D₁ D₂ ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedBM D₁ D₂ ρ W t ω 1 =
      Real.sqrt (2 * D₂) * (ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω) := rfl

/-- Express `correlatedBM` via the matrix action of `choleskyMatrix D₁ D₂ ρ` on
`(W 0 t ω, W 1 t ω)`. -/
theorem correlatedBM_eq_toEuclideanCLM {D₁ D₂ ρ : ℝ} (hD₂ : 0 ≤ D₂)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedBM D₁ D₂ ρ W t ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (choleskyMatrix D₁ D₂ ρ)
        (WithLp.toLp 2 fun i : Fin 2 ↦ W i t ω) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, correlatedBM_apply_zero, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, choleskyMatrix_zero_zero,
      choleskyMatrix_zero_one, zero_mul, add_zero]
  · simp only [Fin.mk_one, Fin.isValue, correlatedBM_apply_one, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, choleskyMatrix_one_zero,
      choleskyMatrix_one_one]
    rw [Real.sqrt_mul (mul_nonneg zero_le_two hD₂)]
    ring

/-- Definitional characterization of `bmIncrement`. -/
theorem bmIncrement_def (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) :
    bmIncrement R δ t = fun ω ↦ R (t + δ) ω - R t ω := rfl

@[simp]
theorem bmIncrement_apply (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) (ω : Ω) :
    bmIncrement R δ t ω = R (t + δ) ω - R t ω := rfl

/-- Definitional characterization of `unitIncrement`. -/
theorem unitIncrement_def (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    unitIncrement R t = bmIncrement R 1 t := rfl

@[simp]
theorem unitIncrement_apply (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    unitIncrement R t ω = R (t + 1) ω - R t ω := rfl

/-- Definitional characterization of `planarRotateMatrix`. -/
theorem planarRotateMatrix_def (ϑ : ℝ) :
    planarRotateMatrix ϑ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos ϑ
      | 0, 1 => -Real.sin ϑ
      | 1, 0 => Real.sin ϑ
      | 1, 1 => Real.cos ϑ := rfl

@[simp]
theorem planarRotateMatrix_zero_zero (ϑ : ℝ) : planarRotateMatrix ϑ 0 0 = Real.cos ϑ := rfl

@[simp]
theorem planarRotateMatrix_zero_one (ϑ : ℝ) : planarRotateMatrix ϑ 0 1 = -Real.sin ϑ := rfl

@[simp]
theorem planarRotateMatrix_one_zero (ϑ : ℝ) : planarRotateMatrix ϑ 1 0 = Real.sin ϑ := rfl

@[simp]
theorem planarRotateMatrix_one_one (ϑ : ℝ) : planarRotateMatrix ϑ 1 1 = Real.cos ϑ := rfl

end ProcessSimp

/-! ### 4. Covariance, Gaussian Increments, MSD, and Frame Sensitivity (Section 3) -/

section SecondOrderProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

private lemma memLp_eval_of_isPreBrownianReal
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  ((hB.hasLaw_eval t).hasGaussianLaw).memLp_two

private lemma memLp_correlated_snd
    (hW : IsIndepPreBrownian W P) (ρ : ℝ) (t : ℝ≥0) :
    MemLp (fun ω ↦ ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω) 2 P :=
  ((memLp_eval_of_isPreBrownianReal (hW.coord 0) t).const_mul ρ).add
    ((memLp_eval_of_isPreBrownianReal (hW.coord 1) t).const_mul _)

private lemma cov_correlated_fst_snd [IsProbabilityMeasure P]
    (hW : IsIndepPreBrownian W P) (ρ : ℝ) (u v : ℝ≥0) :
    cov[W 0 u, fun ω ↦ ρ * W 0 v ω + Real.sqrt (1 - ρ ^ 2) * W 1 v ω; P] =
      ρ * min (u : ℝ) (v : ℝ) := by
  have hm0 : MemLp (W 0 u) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 0) u
  have hm1 : MemLp (W 0 v) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 0) v
  have hm2 : MemLp (W 1 v) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 1) v
  have heq : (fun ω ↦ ρ * W 0 v ω + Real.sqrt (1 - ρ ^ 2) * W 1 v ω) =
      ρ • W 0 v + Real.sqrt (1 - ρ ^ 2) • W 1 v := by ext ω; simp
  rw [heq, covariance_add_right hm0 (hm1.const_smul ρ) (hm2.const_smul _),
    covariance_smul_right, covariance_smul_right, (hW.coord 0).covariance_eval u v,
    hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide) u v]
  simp

private lemma cov_correlated_snd_snd [IsProbabilityMeasure P]
    (hW : IsIndepPreBrownian W P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : ℝ≥0) :
    cov[fun ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω,
        fun ω ↦ ρ * W 0 v ω + Real.sqrt (1 - ρ ^ 2) * W 1 v ω; P] =
      min (u : ℝ) (v : ℝ) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hm0u : MemLp (W 0 u) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 0) u
  have hm1u : MemLp (W 1 u) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 1) u
  have hm0v : MemLp (W 0 v) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 0) v
  have hm1v : MemLp (W 1 v) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 1) v
  have hequ : (fun ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω) =
      ρ • W 0 u + Real.sqrt (1 - ρ ^ 2) • W 1 u := by ext ω; simp
  have heqv : (fun ω ↦ ρ * W 0 v ω + Real.sqrt (1 - ρ ^ 2) * W 1 v ω) =
      ρ • W 0 v + Real.sqrt (1 - ρ ^ 2) • W 1 v := by ext ω; simp
  rw [hequ, heqv,
    covariance_add_left (hm0u.const_smul _) (hm1u.const_smul _)
      ((hm0v.const_smul _).add (hm1v.const_smul _)),
    covariance_add_right (hm0u.const_smul _) (hm0v.const_smul _) (hm1v.const_smul _),
    covariance_add_right (hm1u.const_smul _) (hm0v.const_smul _) (hm1v.const_smul _),
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    (hW.coord 0).covariance_eval u v, (hW.coord 1).covariance_eval u v,
    hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide) u v,
    hW.covariance_eval_of_ne (show (1 : Fin 2) ≠ 0 by decide) u v]
  simp only [NNReal.coe_min, mul_zero, add_zero, zero_add]
  calc ρ * (ρ * min (u : ℝ) (v : ℝ)) +
        Real.sqrt (1 - ρ ^ 2) * (Real.sqrt (1 - ρ ^ 2) * min (u : ℝ) (v : ℝ))
    _ = (ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2) * min (u : ℝ) (v : ℝ) := by ring
    _ = (ρ ^ 2 + (1 - ρ ^ 2)) * min (u : ℝ) (v : ℝ) := by rw [Real.sq_sqrt h1ρ]
    _ = min (u : ℝ) (v : ℝ) := by ring

private lemma covariance_increment_of_cov_min [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hX : ∀ u, MemLp (X u) 2 P) (hY : ∀ v, MemLp (Y v) 2 P)
    {c : ℝ} (hcov : ∀ u v : ℝ≥0, cov[X u, Y v; P] = c * min (u : ℝ) (v : ℝ))
    (t δ h : ℝ≥0) :
    cov[fun ω ↦ X (t + δ) ω - X t ω, fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω; P] =
      if h < δ then c * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have hsub := covariance_sub_sub (hX (t + δ)) (hX t) (hY (t + h + δ)) (hY (t + h))
  have hlhs : cov[X (t + δ) - X t, Y (t + h + δ) - Y (t + h); P] =
      cov[fun ω ↦ X (t + δ) ω - X t ω, fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω; P] := rfl
  have hh0 : (0 : ℝ) ≤ h := h.coe_nonneg
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  rw [← hlhs, hsub, hcov, hcov, hcov, hcov]
  split_ifs with hlt
  · have hlt' : (h : ℝ) < (δ : ℝ) := hlt
    have h1 : min ((t + δ : ℝ≥0) : ℝ) ((t + h + δ : ℝ≥0) : ℝ) = (t : ℝ) + δ :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    have h2 : min ((t + δ : ℝ≥0) : ℝ) ((t + h : ℝ≥0) : ℝ) = (t : ℝ) + h :=
      min_eq_right (by simp only [NNReal.coe_add]; linarith)
    have h3 : min (t : ℝ) ((t + h + δ : ℝ≥0) : ℝ) = (t : ℝ) :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    have h4 : min (t : ℝ) ((t + h : ℝ≥0) : ℝ) = (t : ℝ) :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    rw [h1, h2, h3, h4]
    ring
  · have hle : (δ : ℝ) ≤ (h : ℝ) := not_lt.mp hlt
    have h1 : min ((t + δ : ℝ≥0) : ℝ) ((t + h + δ : ℝ≥0) : ℝ) = (t : ℝ) + δ :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    have h2 : min ((t + δ : ℝ≥0) : ℝ) ((t + h : ℝ≥0) : ℝ) = (t : ℝ) + δ :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    have h3 : min (t : ℝ) ((t + h + δ : ℝ≥0) : ℝ) = (t : ℝ) :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    have h4 : min (t : ℝ) ((t + h : ℝ≥0) : ℝ) = (t : ℝ) :=
      min_eq_left (by simp only [NNReal.coe_add]; linarith)
    rw [h1, h2, h3, h4]
    ring

/-- Autocovariance of increments `Δ^δ B_j(t)` for `j ∈ {0, 1}` (eq. (4), `eq:vacf1`):
equals `2 D_j (δ - h)` for `h < δ` and `0` for `h ≥ δ`. -/
theorem autocovariance_increment (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (j : Fin 2) (t δ h : ℝ≥0) :
    cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω j,
        fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω j; P] =
      if h < δ then 2 * (if j = 0 then D₁ else D₂) * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have := hW.isProbabilityMeasure
  fin_cases j <;> dsimp only
  · have hcov : ∀ u v : ℝ≥0, cov[W 0 u, W 0 v; P] = 1 * min (u : ℝ) (v : ℝ) := fun u v ↦ by
      rw [(hW.coord 0).covariance_eval u v, NNReal.coe_min, one_mul]
    have hinc := covariance_increment_of_cov_min
      (fun u ↦ memLp_eval_of_isPreBrownianReal (hW.coord 0) u)
      (fun v ↦ memLp_eval_of_isPreBrownianReal (hW.coord 0) v) hcov t δ h
    have hscale :
        cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (0 : Fin 2),
            fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (0 : Fin 2); P] =
          Real.sqrt (2 * D₁) * (Real.sqrt (2 * D₁) *
            cov[fun ω ↦ W 0 (t + δ) ω - W 0 t ω,
                fun ω ↦ W 0 (t + h + δ) ω - W 0 (t + h) ω; P]) := by
      have hf1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (0 : Fin 2)) =
          Real.sqrt (2 * D₁) • (fun ω ↦ W 0 (t + δ) ω - W 0 t ω) := by
        ext ω; simp [mul_sub]
      have hf2 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (0 : Fin 2)) =
          Real.sqrt (2 * D₁) • (fun ω ↦ W 0 (t + h + δ) ω - W 0 (t + h) ω) := by
        ext ω; simp [mul_sub]
      rw [hf1, hf2, covariance_smul_left, covariance_smul_right]
    change cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (0 : Fin 2),
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (0 : Fin 2); P] = _
    rw [hscale, hinc]
    simp only [Fin.zero_eta, ↓reduceIte]
    split_ifs
    · simp only [← mul_assoc]
      rw [Real.mul_self_sqrt (by linarith : 0 ≤ 2 * D₁)]
      ring
    · simp
  · let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω
    have hcov : ∀ u v : ℝ≥0, cov[Y u, Y v; P] = 1 * min (u : ℝ) (v : ℝ) := fun u v ↦ by
      rw [cov_correlated_snd_snd hW hρ u v, one_mul]
    have hinc := covariance_increment_of_cov_min
      (memLp_correlated_snd hW ρ) (memLp_correlated_snd hW ρ) hcov t δ h
    have hscale :
        cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (1 : Fin 2),
            fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (1 : Fin 2); P] =
          Real.sqrt (2 * D₂) * (Real.sqrt (2 * D₂) *
            cov[fun ω ↦ Y (t + δ) ω - Y t ω,
                fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω; P]) := by
      have hf1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (1 : Fin 2)) =
          Real.sqrt (2 * D₂) • (fun ω ↦ Y (t + δ) ω - Y t ω) := by
        ext ω; simp [Y, mul_sub]
      have hf2 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (1 : Fin 2)) =
          Real.sqrt (2 * D₂) • (fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω) := by
        ext ω; simp [Y, mul_sub]
      rw [hf1, hf2, covariance_smul_left, covariance_smul_right]
    change cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (1 : Fin 2),
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω (1 : Fin 2); P] = _
    rw [hscale, hinc]
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    split_ifs
    · simp only [← mul_assoc]
      rw [Real.mul_self_sqrt (by linarith : 0 ≤ 2 * D₂)]
      ring
    · simp

/-- Discrete unit-step (`δ = 1`, `h : ℕ`) autocovariance specialization (eq. (5)):
equals `2 D_j` for `h = 0` and `0` for `h ≠ 0`. -/
theorem unit_autocovariance_increment (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (j : Fin 2) (t : ℝ≥0) (h : ℕ) :
    cov[fun ω ↦ unitIncrement (correlatedBM D₁ D₂ ρ W) t ω j,
        fun ω ↦ unitIncrement (correlatedBM D₁ D₂ ρ W) (t + (h : ℝ≥0)) ω j; P] =
      if h = 0 then 2 * (if j = 0 then D₁ else D₂) else 0 := by
  have hac := autocovariance_increment hW hD₁ hD₂ hρ j t 1 (h : ℝ≥0)
  rw [unitIncrement_def]
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [Nat.cast_zero, zero_lt_one, ↓reduceIte] at hac
    simpa using hac
  · have hge : (1 : ℝ≥0) ≤ (h : ℝ≥0) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hh)
    simp only [not_lt.mpr hge, ↓reduceIte] at hac
    simpa [hh] using hac

/-- Cross-covariance of increments `Δ^δ B₁(t)` and `Δ^δ B₂(t + h)` (eq. (6), `eq:cross_cov`):
equals `2 ρ √(D₁ D₂) (δ - h)` for `h < δ` and `0` for `h ≥ δ`. -/
theorem crosscovariance_increment (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (ρ : ℝ) (t δ h : ℝ≥0) :
    cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0,
        fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 1; P] =
      if h < δ then 2 * ρ * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have := hW.isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω
  have hinc := covariance_increment_of_cov_min
    (fun u ↦ memLp_eval_of_isPreBrownianReal (hW.coord 0) u)
    (memLp_correlated_snd hW ρ) (cov_correlated_fst_snd hW ρ) t δ h
  have hscale :
      cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0,
          fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 1; P] =
        Real.sqrt (2 * D₁) * (Real.sqrt (2 * D₂) *
          cov[fun ω ↦ W 0 (t + δ) ω - W 0 t ω,
              fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω; P]) := by
    have hf1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0) =
        Real.sqrt (2 * D₁) • (fun ω ↦ W 0 (t + δ) ω - W 0 t ω) := by
      ext ω; simp [mul_sub]
    have hf2 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 1) =
        Real.sqrt (2 * D₂) • (fun ω ↦ Y (t + h + δ) ω - Y (t + h) ω) := by
      ext ω; simp [Y, mul_sub]
    rw [hf1, hf2, covariance_smul_left, covariance_smul_right]
  rw [hscale, hinc]
  have hsq : Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂) = 2 * Real.sqrt (D₁ * D₂) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
      mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two, ← Real.sqrt_mul hD₁,
      Real.sqrt_mul hD₁, mul_comm (Real.sqrt D₁) (Real.sqrt D₂),
      ← Real.sqrt_mul hD₂, mul_comm D₂ D₁]
  split_ifs
  · calc Real.sqrt (2 * D₁) * (Real.sqrt (2 * D₂) * (ρ * ((δ : ℝ) - (h : ℝ))))
      _ = (Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂)) * (ρ * ((δ : ℝ) - (h : ℝ))) := by ring
      _ = 2 * Real.sqrt (D₁ * D₂) * (ρ * ((δ : ℝ) - (h : ℝ))) := by rw [hsq]
      _ = 2 * ρ * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ)) := by ring
  · simp

/-- Symmetry of the cross-covariance function `γ_{Δ^δ B₁, Δ^δ B₂}(h) = γ_{Δ^δ B₂, Δ^δ B₁}(h)`. -/
theorem crosscovariance_increment_symm (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (ρ : ℝ) (t δ h : ℝ≥0) :
    cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0,
        fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 1; P] =
      cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1,
          fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 0; P] := by
  have := hW.isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω
  have hcov21 : ∀ u v : ℝ≥0, cov[Y u, W 0 v; P] = ρ * min (u : ℝ) (v : ℝ) := fun u v ↦ by
    rw [covariance_comm, cov_correlated_fst_snd hW ρ v u, min_comm]
  have hinc21 := covariance_increment_of_cov_min
    (memLp_correlated_snd hW ρ)
    (fun v ↦ memLp_eval_of_isPreBrownianReal (hW.coord 0) v) hcov21 t δ h
  have hs2 :
      cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1,
          fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 0; P] =
        Real.sqrt (2 * D₂) * (Real.sqrt (2 * D₁) *
          cov[fun ω ↦ Y (t + δ) ω - Y t ω,
              fun ω ↦ W 0 (t + h + δ) ω - W 0 (t + h) ω; P]) := by
    have hf1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1) =
        Real.sqrt (2 * D₂) • (fun ω ↦ Y (t + δ) ω - Y t ω) := by
      ext ω; simp [Y, mul_sub]
    have hf2 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 0) =
        Real.sqrt (2 * D₁) • (fun ω ↦ W 0 (t + h + δ) ω - W 0 (t + h) ω) := by
      ext ω; simp [mul_sub]
    rw [hf1, hf2, covariance_smul_left, covariance_smul_right]
  rw [crosscovariance_increment hW hD₁ hD₂ ρ t δ h, hs2, hinc21]
  have hsq : Real.sqrt (2 * D₂) * Real.sqrt (2 * D₁) = 2 * Real.sqrt (D₁ * D₂) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * D₂),
      show (2 * D₂) * (2 * D₁) = 2 ^ 2 * (D₁ * D₂) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  split_ifs
  · calc 2 * ρ * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ))
      _ = (2 * Real.sqrt (D₁ * D₂)) * (ρ * ((δ : ℝ) - (h : ℝ))) := by ring
      _ = (Real.sqrt (2 * D₂) * Real.sqrt (2 * D₁)) * (ρ * ((δ : ℝ) - (h : ℝ))) := by rw [hsq]
      _ = Real.sqrt (2 * D₂) * (Real.sqrt (2 * D₁) * (ρ * ((δ : ℝ) - (h : ℝ)))) := by ring
  · simp

/-- Helper: mapping `stdGaussian (EuclideanSpace ℝ (Fin 2))` by a matrix `M` gives
`multivariateGaussian 0 (M * Mᵀ)` whenever `(M * Mᵀ).PosSemidef`. -/
private lemma map_toEuclideanCLM_stdGaussian (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMM : (M * Mᵀ).PosSemidef) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      multivariateGaussian 0 (M * Mᵀ) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  apply Measure.ext_of_charFun
  ext x
  have hadj : charFun ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map L) x =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin 2))) (L.adjoint x) := by
    rw [charFun_map_eq_charFun_map_inner_one (ContinuousLinearMap.measurable L).aemeasurable x]
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (L y) x) =
        fun y ↦ inner ℝ (id y) (L.adjoint x) :=
      funext (fun y ↦ (ContinuousLinearMap.adjoint_inner_right L y x).symm)
    rw [hfn, ← charFun_map_eq_charFun_map_inner_one aemeasurable_id (L.adjoint x), Measure.map_id]
  change charFun ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map L) x =
      charFun (multivariateGaussian 0 (M * Mᵀ)) x
  rw [hadj, charFun_stdGaussian, charFun_multivariateGaussian hMM]
  have hadj_mul : L.adjoint x = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ x := by
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]
    ring
  have hnorm : ‖L.adjoint x‖ ^ 2 = x.ofLp ⬝ᵥ (M * Mᵀ) *ᵥ x.ofLp := by
    rw [hadj_mul, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Complex.ofReal_pow, hnorm, neg_div]

/-- Centered 2D multivariate Gaussian law of `bmIncrement (correlatedBM D₁ D₂ ρ W) δ t`
with covariance matrix `timeCovMatrix D₁ D₂ ρ δ = δ • Σ` (eq. (7), `eq:sigam_time`). -/
theorem hasLaw_bmIncrement (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (t δ : ℝ≥0) :
    HasLaw (bmIncrement (correlatedBM D₁ D₂ ρ W) δ t)
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ δ)) P where
  aemeasurable := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp_aemeasurable ?_
    rw [aemeasurable_pi_iff]
    intro i
    fin_cases i
    · have h0 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (0 : Fin 2)) =
          fun ω ↦ Real.sqrt (2 * D₁) * (W 0 (t + δ) ω - W 0 t ω) := by
        ext ω; simp [mul_sub]
      change AEMeasurable (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (0 : Fin 2)) P
      rw [h0]
      exact (((hW.coord 0).aemeasurable (t + δ)).sub ((hW.coord 0).aemeasurable t)).const_mul _
    · have h1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (1 : Fin 2)) =
          fun ω ↦ Real.sqrt (2 * D₂) *
            (ρ * (W 0 (t + δ) ω - W 0 t ω) +
              Real.sqrt (1 - ρ ^ 2) * (W 1 (t + δ) ω - W 1 t ω)) := by
        ext ω; simp; ring
      change AEMeasurable (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω (1 : Fin 2)) P
      rw [h1]
      exact (((((hW.coord 0).aemeasurable (t + δ)).sub
          ((hW.coord 0).aemeasurable t)).const_mul _).add
        ((((hW.coord 1).aemeasurable (t + δ)).sub
          ((hW.coord 1).aemeasurable t)).const_mul _)).const_mul _
  map_eq := by
    have := hW.isProbabilityMeasure
    have hρcc : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ δ from bot_le) with hδ0 | hδ
    · rw [← hδ0]
      change Measure.map (bmIncrement (correlatedBM D₁ D₂ ρ W) 0 t) P =
          multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ ((0 : ℝ≥0) : ℝ))
      have hzero : bmIncrement (correlatedBM D₁ D₂ ρ W) 0 t = fun _ ↦ 0 := by
        ext ω; simp
      have hmg0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (0 : Matrix (Fin 2) (Fin 2) ℝ) = .dirac 0 := by
        apply Measure.ext_of_charFun
        ext x
        rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
        simp
      rw [hzero, Measure.map_const, measure_univ, one_smul]
      simp [timeCovMatrix, hmg0]
    · have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
      let Z : Ω → Fin 2 → ℝ := fun ω i ↦ (Real.sqrt δ)⁻¹ * (W i (t + δ) ω - W i t ω)
      have hZ_law : ∀ i : Fin 2, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P := by
        intro i
        have hsub : HasLaw (fun ω ↦ (W i (t + δ) - W i t) ω)
            (gaussianReal 0 (nndist ((t + δ : ℝ≥0) : ℝ) (t : ℝ))) P :=
          (hW.coord i).hasLaw_sub (t + δ) t
        have hnnd : nndist ((t + δ : ℝ≥0) : ℝ) (t : ℝ) = δ := by
          ext; simp [Real.nndist_eq]
        rw [hnnd] at hsub
        have hmul : HasLaw (fun ω ↦ (Real.sqrt δ)⁻¹ * (W i (t + δ) - W i t) ω)
            ((gaussianReal 0 δ).map ((Real.sqrt δ)⁻¹ * ·)) P :=
          (hasLaw_map (measurable_const_mul (Real.sqrt δ)⁻¹).aemeasurable).comp hsub
        rw [gaussianReal_map_const_mul] at hmul
        have hvar : (.mk ((Real.sqrt δ)⁻¹ ^ 2) (sq_nonneg _) * δ : ℝ≥0) = 1 := by
          ext
          simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt hδpos.le]
          exact inv_mul_cancel₀ hδpos.ne'
        rw [mul_zero, hvar] at hmul
        exact hmul
      have hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P :=
        (hW.iIndepFun_sub t (t + δ)).comp (fun _ x ↦ (Real.sqrt δ)⁻¹ * x)
          (fun _ ↦ measurable_const_mul _)
      have hZ_pi : HasLaw Z (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P :=
        (iIndepFun_iff_hasLaw_pi_pi hZ_law).mp hZ_indep
      have hZ_std : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω))
          (stdGaussian (EuclideanSpace ℝ (Fin 2))) P := by
        have h1 : HasLaw (WithLp.toLp 2 ∘ Z)
            ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2)) P :=
          (hasLaw_map (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable).comp hZ_pi
        rwa [map_pi_eq_stdGaussian] at h1
      let M : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt δ • choleskyMatrix D₁ D₂ ρ
      have hinc_eq : bmIncrement (correlatedBM D₁ D₂ ρ W) δ t =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M) ∘ (fun ω ↦ WithLp.toLp 2 (Z ω)) := by
        ext ω i
        simp only [bmIncrement_apply, Function.comp_apply, Matrix.ofLp_toEuclideanCLM, M, Z]
        have hsqrt : Real.sqrt δ * ((Real.sqrt δ)⁻¹ * (W 0 (t + δ) ω - W 0 t ω)) =
            W 0 (t + δ) ω - W 0 t ω := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hδpos).ne', one_mul]
        have hsqrt1 : Real.sqrt δ * ((Real.sqrt δ)⁻¹ * (W 1 (t + δ) ω - W 1 t ω)) =
            W 1 (t + δ) ω - W 1 t ω := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hδpos).ne', one_mul]
        fin_cases i <;> dsimp only
        · simp only [Fin.zero_eta, PiLp.sub_apply, correlatedBM_apply_zero, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            choleskyMatrix_zero_zero, choleskyMatrix_zero_one, mul_zero, zero_mul, add_zero]
          calc Real.sqrt (2 * D₁) * W 0 (t + δ) ω - Real.sqrt (2 * D₁) * W 0 t ω
            _ = Real.sqrt (2 * D₁) * (W 0 (t + δ) ω - W 0 t ω) := by ring
            _ = Real.sqrt (2 * D₁) *
                  (Real.sqrt δ * ((Real.sqrt δ)⁻¹ * (W 0 (t + δ) ω - W 0 t ω))) := by
              rw [hsqrt]
            _ = Real.sqrt δ * Real.sqrt (2 * D₁) *
                  ((Real.sqrt δ)⁻¹ * (W 0 (t + δ) ω - W 0 t ω)) := by ring
        · simp only [Fin.mk_one, PiLp.sub_apply, correlatedBM_apply_one, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            choleskyMatrix_one_zero, choleskyMatrix_one_one]
          have hsq2 : Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) =
              Real.sqrt (2 * D₂) * Real.sqrt (1 - ρ ^ 2) := Real.sqrt_mul (by linarith) _
          calc Real.sqrt (2 * D₂) * (ρ * W 0 (t + δ) ω + Real.sqrt (1 - ρ ^ 2) * W 1 (t + δ) ω) -
                Real.sqrt (2 * D₂) * (ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω)
            _ = Real.sqrt (2 * D₂) * ρ * (W 0 (t + δ) ω - W 0 t ω) +
                  Real.sqrt (2 * D₂) * Real.sqrt (1 - ρ ^ 2) * (W 1 (t + δ) ω - W 1 t ω) := by
              ring
            _ = Real.sqrt (2 * D₂) * ρ *
                  (Real.sqrt δ * ((Real.sqrt δ)⁻¹ * (W 0 (t + δ) ω - W 0 t ω))) +
                Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) *
                  (Real.sqrt δ * ((Real.sqrt δ)⁻¹ * (W 1 (t + δ) ω - W 1 t ω))) := by
              rw [hsqrt, hsqrt1, hsq2]
            _ = Real.sqrt δ * (Real.sqrt (2 * D₂) * ρ) *
                  ((Real.sqrt δ)⁻¹ * (W 0 (t + δ) ω - W 0 t ω)) +
                Real.sqrt δ * Real.sqrt (2 * D₂ * (1 - ρ ^ 2)) *
                  ((Real.sqrt δ)⁻¹ * (W 1 (t + δ) ω - W 1 t ω)) := by ring
      have hMM : M * Mᵀ = timeCovMatrix D₁ D₂ ρ δ := by
        simp only [M, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul,
          Real.mul_self_sqrt hδpos.le, choleskyMatrix_mul_transpose hD₁.le hD₂.le hρcc,
          timeCovMatrix_def]
      rw [hinc_eq, ← (ContinuousLinearMap.measurable _).aemeasurable.map_map_of_aemeasurable
          hZ_std.aemeasurable, hZ_std.map_eq,
        map_toEuclideanCLM_stdGaussian M (hMM ▸ posSemidef_timeCovMatrix hD₁ hD₂ hρ hδpos.le),
        hMM]

/-- Centered 2D multivariate Gaussian law of `correlatedBM D₁ D₂ ρ W t` at time `t`
with covariance matrix `timeCovMatrix D₁ D₂ ρ t` (Section 3.1, line 252). -/
theorem hasLaw_correlatedBM (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (t : ℝ≥0) :
    HasLaw (correlatedBM D₁ D₂ ρ W t)
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)) P := by
  have := hW.isProbabilityMeasure
  have h0 := hasLaw_bmIncrement hW hD₁ hD₂ hρ 0 t
  have hae : correlatedBM D₁ D₂ ρ W t =ᵐ[P] bmIncrement (correlatedBM D₁ D₂ ρ W) t 0 := by
    have hW0 : ∀ᵐ ω ∂P, W 0 0 ω = 0 := (hW.coord 0).eval_zero_ae_eq_zero
    have hW1 : ∀ᵐ ω ∂P, W 1 0 ω = 0 := (hW.coord 1).eval_zero_ae_eq_zero
    filter_upwards [hW0, hW1] with ω h0ω h1ω
    ext i
    fin_cases i <;> simp [h0ω, h1ω]
  exact h0.congr hae

/-- Disjoint increments `Δ^δ R(t)` and `Δ^δ R(t + h)` (`δ ≤ h`) are mutually independent. -/
theorem indepFun_bmIncrement_of_le (hW : IsIndepPreBrownian W P)
    (D₁ D₂ ρ : ℝ) {t δ h : ℝ≥0} (hle : δ ≤ h) :
    IndepFun (bmIncrement (correlatedBM D₁ D₂ ρ W) δ t)
      (bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h)) P := by
  classical
  have := hW.isProbabilityMeasure
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun v ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      match i with
      | 0 => Real.sqrt (2 * D₁) * v.1
      | 1 => Real.sqrt (2 * D₂) * (ρ * v.1 + Real.sqrt (1 - ρ ^ 2) * v.2)
  have hf_meas : Measurable f := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> fun_prop
  let X0 : Ω → ℝ := fun ω ↦ W 0 (t + δ) ω - W 0 t ω
  let Y0 : Ω → ℝ := fun ω ↦ W 0 (t + h + δ) ω - W 0 (t + h) ω
  let X1 : Ω → ℝ := fun ω ↦ W 1 (t + δ) ω - W 1 t ω
  let Y1 : Ω → ℝ := fun ω ↦ W 1 (t + h + δ) ω - W 1 (t + h) ω
  have hX0 : AEMeasurable X0 P :=
    ((hW.coord 0).aemeasurable (t + δ)).sub ((hW.coord 0).aemeasurable t)
  have hY0 : AEMeasurable Y0 P :=
    ((hW.coord 0).aemeasurable (t + h + δ)).sub ((hW.coord 0).aemeasurable (t + h))
  have hX1 : AEMeasurable X1 P :=
    ((hW.coord 1).aemeasurable (t + δ)).sub ((hW.coord 1).aemeasurable t)
  have hY1 : AEMeasurable Y1 P :=
    ((hW.coord 1).aemeasurable (t + h + δ)).sub ((hW.coord 1).aemeasurable (t + h))
  have h1 : bmIncrement (correlatedBM D₁ D₂ ρ W) δ t = f ∘ (fun ω ↦ (X0 ω, X1 ω)) := by
    ext ω i
    fin_cases i <;> simp [f, X0, X1] <;> ring
  have h2 : bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) = f ∘ (fun ω ↦ (Y0 ω, Y1 ω)) := by
    ext ω i
    fin_cases i <;> simp [f, Y0, Y1] <;> ring
  rw [h1, h2]
  have hind0 : IndepFun X0 Y0 P := by
    have h4 := (hW.coord 0).hasIndepIncrements 3 (fun k ↦ ![t, t + δ, t + h, t + h + δ] k)
      (Fin.monotone_iff_le_succ.mpr fun k ↦ by fin_cases k <;> simp [hle])
    exact h4.indepFun (show (0 : Fin 3) ≠ 2 by decide)
  have hind1 : IndepFun X1 Y1 P := by
    have h4 := (hW.coord 1).hasIndepIncrements 3 (fun k ↦ ![t, t + δ, t + h, t + h + δ] k)
      (Fin.monotone_iff_le_succ.mpr fun k ↦ by fin_cases k <;> simp [hle])
    exact h4.indepFun (show (0 : Fin 3) ≠ 2 by decide)
  have hind_pair : IndepFun (fun ω ↦ (X0 ω, Y0 ω)) (fun ω ↦ (X1 ω, Y1 ω)) P :=
    (hW.iIndepFun.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
      (φ := fun (g : ℝ≥0 → ℝ) ↦ (g (t + δ) - g t, g (t + h + δ) - g (t + h)))
      (ψ := fun (g : ℝ≥0 → ℝ) ↦ (g (t + δ) - g t, g (t + h + δ) - g (t + h)))
      (by fun_prop) (by fun_prop)
  have hind_XY : IndepFun (fun ω ↦ (X0 ω, X1 ω)) (fun ω ↦ (Y0 ω, Y1 ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hX0.prodMk hX1) (hY0.prodMk hY1)]
    have hmap0 : P.map (fun ω ↦ (X0 ω, Y0 ω)) = (P.map X0).prod (P.map Y0) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX0 hY0).mp hind0
    have hmap1 : P.map (fun ω ↦ (X1 ω, Y1 ω)) = (P.map X1).prod (P.map Y1) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX1 hY1).mp hind1
    have hmap01 : P.map (fun ω ↦ ((X0 ω, Y0 ω), (X1 ω, Y1 ω))) =
        ((P.map X0).prod (P.map Y0)).prod ((P.map X1).prod (P.map Y1)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hX0.prodMk hY0) (hX1.prodMk hY1)).mp hind_pair,
        hmap0, hmap1]
    let swapMid : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hswap : Measurable swapMid := by fun_prop
    have hcomp : P.map (fun ω ↦ ((X0 ω, X1 ω), (Y0 ω, Y1 ω))) =
        (P.map (fun ω ↦ ((X0 ω, Y0 ω), (X1 ω, Y1 ω)))).map swapMid := by
      rw [hswap.aemeasurable.map_map_of_aemeasurable
        ((hX0.prodMk hY0).prodMk (hX1.prodMk hY1))]
      rfl
    rw [hcomp, hmap01]
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hswap (hs.prod ht), Measure.prod_apply]
    swap
    · exact hswap (hs.prod ht)
    have hpre : ∀ a : ℝ × ℝ, Prod.mk a ⁻¹' (swapMid ⁻¹' (s ×ˢ t)) =
        {b : ℝ × ℝ | (a.1, b.1) ∈ s ∧ (a.2, b.2) ∈ t} := fun _ ↦ rfl
    simp_rw [hpre]
    have hproj1 : P.map (fun ω ↦ (X0 ω, X1 ω)) = (P.map X0).prod (P.map X1) := by
      let proj1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1.1, p.2.1)
      have hm1 : P.map (fun ω ↦ (X0 ω, X1 ω)) =
          (P.map (fun ω ↦ ((X0 ω, Y0 ω), (X1 ω, Y1 ω)))).map proj1 := by
        rw [(by fun_prop : Measurable proj1).aemeasurable.map_map_of_aemeasurable
          ((hX0.prodMk hY0).prodMk (hX1.prodMk hY1))]
        rfl
      rw [hm1, hmap01]
      symm
      refine Measure.prod_eq fun s0 s1 hs0 hs1 ↦ ?_
      rw [Measure.map_apply (by fun_prop) (hs0.prod hs1), Measure.prod_apply]
      swap
      · exact (by fun_prop : Measurable proj1) (hs0.prod hs1)
      have hp1 : ∀ a : ℝ × ℝ, Prod.mk a ⁻¹' (proj1 ⁻¹' (s0 ×ˢ s1)) =
          if a.1 ∈ s0 then s1 ×ˢ Set.univ else ∅ := fun a ↦ by
        ext b; simp [proj1]
      simp_rw [hp1]
      have hsect : ∀ a : ℝ × ℝ, ((P.map X1).prod (P.map Y1))
          (if a.1 ∈ s0 then s1 ×ˢ Set.univ else ∅) =
          s0.indicator (fun _ ↦ (P.map X1) s1) a.1 := fun a ↦ by
        by_cases ha : a.1 ∈ s0
        · simp only [ha, ↓reduceIte, Set.indicator_of_mem, Measure.prod_prod, measure_univ,
            mul_one]
        · simp only [ha, ↓reduceIte, measure_empty]
          exact (Set.indicator_of_notMem ha _).symm
      rw [show (∫⁻ a, ((P.map X1).prod (P.map Y1))
            (if a.1 ∈ s0 then s1 ×ˢ Set.univ else ∅) ∂(P.map X0).prod (P.map Y0)) =
          ∫⁻ a, s0.indicator (fun _ ↦ (P.map X1) s1) a.1 ∂(P.map X0).prod (P.map Y0) by
        refine lintegral_congr fun a ↦ hsect a]
      have hind_eq : (∫⁻ a, s0.indicator (fun _ ↦ (P.map X1) s1) a.1 ∂(P.map X0).prod (P.map Y0)) =
          ((P.map X0).prod (P.map Y0)) (s0 ×ˢ Set.univ) * (P.map X1) s1 := by
        have hcomp_ind : (fun a : ℝ × ℝ ↦ s0.indicator (fun _ ↦ (P.map X1) s1) a.1) =
            (s0 ×ˢ Set.univ).indicator (fun _ ↦ (P.map X1) s1) := by
          ext a
          by_cases ha : a.1 ∈ s0 <;> simp [ha]
        rw [hcomp_ind, lintegral_indicator (hs0.prod MeasurableSet.univ), setLIntegral_const,
          mul_comm]
      rw [hind_eq, Measure.prod_prod, measure_univ, mul_one]
    have hproj2 : P.map (fun ω ↦ (Y0 ω, Y1 ω)) = (P.map Y0).prod (P.map Y1) := by
      let proj2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1.2, p.2.2)
      have hm2 : P.map (fun ω ↦ (Y0 ω, Y1 ω)) =
          (P.map (fun ω ↦ ((X0 ω, Y0 ω), (X1 ω, Y1 ω)))).map proj2 := by
        rw [(by fun_prop : Measurable proj2).aemeasurable.map_map_of_aemeasurable
          ((hX0.prodMk hY0).prodMk (hX1.prodMk hY1))]
        rfl
      rw [hm2, hmap01]
      symm
      refine Measure.prod_eq fun s0 s1 hs0 hs1 ↦ ?_
      rw [Measure.map_apply (by fun_prop) (hs0.prod hs1), Measure.prod_apply]
      swap
      · exact (by fun_prop : Measurable proj2) (hs0.prod hs1)
      have hp1 : ∀ a : ℝ × ℝ, Prod.mk a ⁻¹' (proj2 ⁻¹' (s0 ×ˢ s1)) =
          if a.2 ∈ s0 then Set.univ ×ˢ s1 else ∅ := fun a ↦ by
        ext b; simp [proj2]
      simp_rw [hp1]
      have hsect : ∀ a : ℝ × ℝ, ((P.map X1).prod (P.map Y1))
          (if a.2 ∈ s0 then Set.univ ×ˢ s1 else ∅) =
          s0.indicator (fun _ ↦ (P.map Y1) s1) a.2 := fun a ↦ by
        by_cases ha : a.2 ∈ s0
        · simp only [ha, ↓reduceIte, Set.indicator_of_mem, Measure.prod_prod, measure_univ,
            one_mul]
        · simp only [ha, ↓reduceIte, measure_empty]
          exact (Set.indicator_of_notMem ha _).symm
      rw [show (∫⁻ a, ((P.map X1).prod (P.map Y1))
            (if a.2 ∈ s0 then Set.univ ×ˢ s1 else ∅) ∂(P.map X0).prod (P.map Y0)) =
          ∫⁻ a, s0.indicator (fun _ ↦ (P.map Y1) s1) a.2 ∂(P.map X0).prod (P.map Y0) by
        refine lintegral_congr fun a ↦ hsect a]
      have hind_eq : (∫⁻ a, s0.indicator (fun _ ↦ (P.map Y1) s1) a.2 ∂(P.map X0).prod (P.map Y0)) =
          ((P.map X0).prod (P.map Y0)) (Set.univ ×ˢ s0) * (P.map Y1) s1 := by
        have hcomp_ind : (fun a : ℝ × ℝ ↦ s0.indicator (fun _ ↦ (P.map Y1) s1) a.2) =
            (Set.univ ×ˢ s0).indicator (fun _ ↦ (P.map Y1) s1) := by
          ext a
          by_cases ha : a.2 ∈ s0 <;> simp [ha]
        rw [hcomp_ind, lintegral_indicator (MeasurableSet.univ.prod hs0), setLIntegral_const,
          mul_comm]
      rw [hind_eq, Measure.prod_prod, measure_univ, one_mul]
    rw [hproj1, hproj2, Measure.prod_apply hs, Measure.prod_apply ht]
    have hinner : ∀ a : ℝ × ℝ, ((P.map X1).prod (P.map Y1))
        {b : ℝ × ℝ | (a.1, b.1) ∈ s ∧ (a.2, b.2) ∈ t} =
        ((P.map X1) (Prod.mk a.1 ⁻¹' s)) * ((P.map Y1) (Prod.mk a.2 ⁻¹' t)) := by
      intro a
      have heq : {b : ℝ × ℝ | (a.1, b.1) ∈ s ∧ (a.2, b.2) ∈ t} =
          (Prod.mk a.1 ⁻¹' s) ×ˢ (Prod.mk a.2 ⁻¹' t) := rfl
      rw [heq, Measure.prod_prod]
    simp_rw [hinner]
    rw [lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
      (measurable_measure_prodMk_left ht).aemeasurable]
  exact hind_XY.comp hf_meas hf_meas

/-- Ensemble Mean Square Displacement (MSD, eq. (8)):
`𝔼[‖R(t)‖²] = 𝔼[B₁(t)² + B₂(t)²] = 2 (D₁ + D₂) t`, independent of `ρ`. -/
theorem mean_sq_displacement (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (t : ℝ≥0) :
    ∫ ω, ‖correlatedBM D₁ D₂ ρ W t ω‖ ^ 2 ∂P = 2 * (D₁ + D₂) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ ρ * W 0 u ω + Real.sqrt (1 - ρ ^ 2) * W 1 u ω
  have hmem1 : MemLp (W 0 t) 2 P := memLp_eval_of_isPreBrownianReal (hW.coord 0) t
  have hmem2 : MemLp (Y t) 2 P := memLp_correlated_snd hW ρ t
  have hsq1 : ∫ ω, (W 0 t ω) ^ 2 ∂P = (t : ℝ) := by
    have hv := variance_eq_sub hmem1
    rw [((hW.coord 0).hasLaw_eval t).variance_eq, variance_id_gaussianReal,
      (hW.coord 0).integral_eval] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
    exact hv.symm
  have hsq2 : ∫ ω, (Y t ω) ^ 2 ∂P = (t : ℝ) := by
    have hv := variance_eq_sub hmem2
    have hmeanY : ∫ ω, Y t ω ∂P = 0 := by
      have hm := integral_add (((hW.coord 0).integrable_eval t).const_mul ρ)
        (((hW.coord 1).integrable_eval t).const_mul (Real.sqrt (1 - ρ ^ 2)))
      rw [integral_const_mul, integral_const_mul, (hW.coord 0).integral_eval,
        (hW.coord 1).integral_eval] at hm
      simpa [Y] using hm
    have hvarY : Var[Y t; P] = (t : ℝ) := by
      rw [← covariance_self hmem2.aemeasurable, cov_correlated_snd_snd hW hρ t t, min_self]
    rw [hvarY, hmeanY] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
    exact hv.symm
  have hnorm : ∀ ω, ‖correlatedBM D₁ D₂ ρ W t ω‖ ^ 2 =
      2 * D₁ * (W 0 t ω) ^ 2 + 2 * D₂ * (Y t ω) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, correlatedBM_apply_zero, correlatedBM_apply_one, Y,
      mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * D₁), Real.sq_sqrt (by linarith : 0 ≤ 2 * D₂)]
  simp_rw [hnorm]
  rw [integral_add (hmem1.integrable_sq.const_mul _) (hmem2.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, hsq1, hsq2]
  ring

/-- Mirroring the horizontal axis `(B₁, B₂) ↦ (-B₁, B₂)` negates the correlation `ρ ↦ -ρ`
(Section 3, line 228). -/
theorem mirror_fst_negates_correlation (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (ρ : ℝ) (t δ h : ℝ≥0) :
    cov[fun ω ↦ -bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0,
        fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ (t + h) ω 1; P] =
      if h < δ then 2 * (-ρ) * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have := hW.isProbabilityMeasure
  have hneg : (fun ω ↦ -bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0) =
      -(fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0) := rfl
  rw [hneg, covariance_neg_left, crosscovariance_increment hW hD₁ hD₂ ρ t δ h]
  split_ifs <;> ring

/-- Rotating the coordinate frame by angle `ϑ` transforms the unit-time cross-covariance to
`2 ρ √(D₁ D₂) cos(2ϑ) + (D₁ - D₂) sin(2ϑ)`. In particular, even for uncorrelated components
(`ρ = 0`) with unequal diffusivities (`D₁ ≠ D₂`), any rotation with `sin(2ϑ) ≠ 0` induces
nonzero cross-covariance (Section 3, line 228). -/
theorem rotate_frame_crosscovariance (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (ϑ : ℝ) (t : ℝ≥0) :
    cov[fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
          (correlatedBM D₁ D₂ ρ W t ω)) 0,
        fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
          (correlatedBM D₁ D₂ ρ W t ω)) 1; P] =
      (2 * ρ * Real.sqrt (D₁ * D₂) * Real.cos (2 * ϑ) +
        (D₁ - D₂) * Real.sin (2 * ϑ)) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  have hm1 : MemLp (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2)) 2 P :=
    (memLp_eval_of_isPreBrownianReal (hW.coord 0) t).const_mul _
  have hm2 : MemLp (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2)) 2 P :=
    (memLp_correlated_snd hW ρ t).const_mul _
  have hrot0 : (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
      (correlatedBM D₁ D₂ ρ W t ω)) (0 : Fin 2)) =
      Real.cos ϑ • (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2)) +
        (-Real.sin ϑ) • (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2)) := by
    ext ω
    simp [Matrix.mulVec]
  have hrot1 : (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
      (correlatedBM D₁ D₂ ρ W t ω)) (1 : Fin 2)) =
      Real.sin ϑ • (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2)) +
        Real.cos ϑ • (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2)) := by
    ext ω
    simp [Matrix.mulVec]
  change cov[fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
      (correlatedBM D₁ D₂ ρ W t ω)) (0 : Fin 2),
    fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
      (correlatedBM D₁ D₂ ρ W t ω)) (1 : Fin 2); P] = _
  rw [hrot0, hrot1, covariance_add_left (hm1.const_smul _) (hm2.const_smul _)
      ((hm1.const_smul _).add (hm2.const_smul _)),
    covariance_add_right (hm1.const_smul _) (hm1.const_smul _) (hm2.const_smul _),
    covariance_add_right (hm2.const_smul _) (hm1.const_smul _) (hm2.const_smul _),
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right]
  have hv1 : cov[fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2),
      fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2); P] = 2 * D₁ * (t : ℝ) := by
    have h0 : (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2)) =
        Real.sqrt (2 * D₁) • W 0 t := by ext ω; simp
    rw [h0, covariance_smul_left, covariance_smul_right,
      covariance_self ((hW.coord 0).aemeasurable t), ((hW.coord 0).hasLaw_eval t).variance_eq,
      variance_id_gaussianReal]
    simp only [← mul_assoc, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * D₁)]
  have hv2 : cov[fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2),
      fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2); P] = 2 * D₂ * (t : ℝ) := by
    have h1 : (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2)) =
        Real.sqrt (2 * D₂) •
          (fun ω ↦ ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω) := by ext ω; simp
    have hvar : Var[fun ω ↦ ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω; P] = (t : ℝ) := by
      rw [← covariance_self (memLp_correlated_snd hW ρ t).aemeasurable,
        cov_correlated_snd_snd hW hρ t t, min_self]
    rw [h1, covariance_smul_left, covariance_smul_right,
      covariance_self (memLp_correlated_snd hW ρ t).aemeasurable, hvar]
    simp only [← mul_assoc, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * D₂)]
  have hc12 : cov[fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2),
      fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2); P] =
      2 * ρ * Real.sqrt (D₁ * D₂) * (t : ℝ) := by
    have h0 : (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2)) =
        Real.sqrt (2 * D₁) • W 0 t := by ext ω; simp
    have h1 : (fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2)) =
        Real.sqrt (2 * D₂) •
          (fun ω ↦ ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω) := by ext ω; simp
    rw [h0, h1, covariance_smul_left, covariance_smul_right,
      cov_correlated_fst_snd hW ρ t t, min_self]
    have hsq : Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂) = 2 * Real.sqrt (D₁ * D₂) := by
      rw [← Real.sqrt_mul (by linarith),
        show (2 * D₁) * (2 * D₂) = 2 ^ 2 * (D₁ * D₂) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (2 * D₁) * (Real.sqrt (2 * D₂) * (ρ * (t : ℝ)))
      _ = (Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂)) * (ρ * (t : ℝ)) := by ring
      _ = 2 * Real.sqrt (D₁ * D₂) * (ρ * (t : ℝ)) := by rw [hsq]
      _ = 2 * ρ * Real.sqrt (D₁ * D₂) * (t : ℝ) := by ring
  have hc21 : cov[fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (1 : Fin 2),
      fun ω ↦ correlatedBM D₁ D₂ ρ W t ω (0 : Fin 2); P] =
      2 * ρ * Real.sqrt (D₁ * D₂) * (t : ℝ) := by
    rw [covariance_comm, hc12]
  rw [hv1, hv2, hc12, hc21, Real.cos_two_mul', Real.sin_two_mul]
  ring

/-- Coordinate standardization (Section 4, line 403): normalizing each coordinate by its unit-time
standard deviation `(√(2 D₁), √(2 D₂))` transforms `correlatedBM D₁ D₂ ρ W` into
`correlatedBM (1 / 2) (1 / 2) ρ W`, preserving `ρ` with unit variances. -/
theorem standardize_coords_eq {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (WithLp.toLp 2 fun i : Fin 2 ↦
      correlatedBM D₁ D₂ ρ W t ω i /
        Real.sqrt (2 * (if i = 0 then D₁ else D₂))) =
      correlatedBM (1 / 2) (1 / 2) ρ W t ω := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, correlatedBM_apply_zero, ↓reduceIte]
    have hne : Real.sqrt (2 * D₁) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2, Real.sqrt_one, one_mul, mul_div_cancel_left₀ _ hne]
  · simp only [Fin.mk_one, Fin.isValue, correlatedBM_apply_one, one_ne_zero, ↓reduceIte]
    have hne : Real.sqrt (2 * D₂) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2, Real.sqrt_one, one_mul, mul_div_cancel_left₀ _ hne]

end SecondOrderProperties

end Papers.arxiv_2407_06374
