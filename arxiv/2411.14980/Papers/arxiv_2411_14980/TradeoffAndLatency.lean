module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu,
   Deniz Gündüz, "Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix
   Multiplication", arXiv:2411.14980 (v1), https://arxiv.org/abs/2411.14980v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2411_14980.BivariateCodes
public import Papers.arxiv_2411_14980.BlockPartition
public import Papers.arxiv_2411_14980.TrivariateCodes
public import Papers.arxiv_2411_14980.UnivariateEPC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Scheme Curve Specialization, Overhead Trade-offs, and Latency Model

This module formalizes the cross-scheme comparison, communication–computation trade-offs,
shifted-exponential subtask completion time CDF model, and concrete end-to-end decoding witnesses
for generalized multivariate polynomial codes from `arXiv:2411.14980v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14980.triCurveEval_triEncodePoly₀_eq_epc`,
  `Papers.arxiv_2411_14980.triCurveEval_triEncodePoly₁_eq_epc`,
  `Papers.arxiv_2411_14980.triCurveEval_triProdPoly_eq_epc`: recovery of the univariate `epc`
  encoding and product polynomials by specializing `Tri` along `(x, y, z) = (y^(p₁ p₂), y, y^p₁)`.
- `Papers.arxiv_2411_14980.bi0ComplexityOverhead_eq_p₀_mul_epc`,
  `Papers.arxiv_2411_14980.bi2ComplexityOverhead_eq_p₂_mul_epc`,
  `Papers.arxiv_2411_14980.triComplexityOverhead_eq_p₀_mul_p₂_mul_epc`: exact computation
  complexity overhead scaling laws across `epc`, `Bi0`, `Bi2`, and `Tri`.
- `Papers.arxiv_2411_14980.triUploadOverhead₀_le_epc`,
  `Papers.arxiv_2411_14980.triUploadOverhead₁_le_epc`: upload communication overhead dominance
  of `Tri` over `epc` when `1 < p₂` and `1 < p₀`, respectively.
- `Papers.arxiv_2411_14980.shiftedExpMeasure`,
  `Papers.arxiv_2411_14980.cdf_shiftedExpMeasure_eq`,
  `Papers.arxiv_2411_14980.subtaskCompletionMeasure`,
  `Papers.arxiv_2411_14980.cdf_subtaskCompletionMeasure_eq`,
  `Papers.arxiv_2411_14980.IsFeasibleOverhead`: shifted-exponential subtask completion time
  distribution and communication-constrained partition feasibility.
- `Papers.arxiv_2411_14980.witnessM₀`, `Papers.arxiv_2411_14980.witnessM₁`,
  `Papers.arxiv_2411_14980.witness_tri_recovery`,
  `Papers.arxiv_2411_14980.witness_tri_feasible_joint`: non-commuting `4 × 4` rational matrix
  decoding and feasibility witnesses across all four schemes.

## Source correspondence

- Curve specialization from `Tri` to `epc` (Section IV-B, lines 660–670):
  `triCurveEval_triEncodePoly₀_eq_epc`, `triCurveEval_triEncodePoly₁_eq_epc`,
  `triCurveEval_triProdPoly_eq_epc`, `triEval₀_curve_eq_epc`, `triEval₁_curve_eq_epc`.
- Overhead scaling and dominance inequalities (Sections II–IV, Table I):
  `bi0ComplexityOverhead_eq_p₀_mul_epc`, `bi2ComplexityOverhead_eq_p₂_mul_epc`,
  `triComplexityOverhead_eq_p₀_mul_p₂_mul_epc`, `bi0ComplexityOverhead_nonneg`,
  `bi2ComplexityOverhead_nonneg`, `triComplexityOverhead_nonneg`,
  `bi0ComplexityOverhead_eq_zero_iff`, `bi2ComplexityOverhead_eq_zero_iff`,
  `triComplexityOverhead_eq_zero_iff`, `epcComplexityOverhead_le_bi0`,
  `epcComplexityOverhead_le_bi2`, `bi0ComplexityOverhead_le_tri`,
  `bi2ComplexityOverhead_le_tri`, `epcDownloadOverhead_le_bi0`, `epcDownloadOverhead_le_bi2`,
  `bi0DownloadOverhead_le_tri`, `bi2DownloadOverhead_le_tri`, `bi2UploadOverhead₀_le_tri`,
  `bi2UploadOverhead₀_le_epc`, `triUploadOverhead₀_le_bi0`, `triUploadOverhead₀_le_epc`,
  `bi0UploadOverhead₁_le_tri`, `bi0UploadOverhead₁_le_epc`, `triUploadOverhead₁_le_bi2`,
  `triUploadOverhead₁_le_epc`.
- Shifted-exponential subtask completion time model and Problem (6) feasibility (Section V,
  `eq:problem`, lines 730–762): `shiftedExpMeasure`, `shiftedExpMeasure_def`,
  `isProbabilityMeasure_shiftedExpMeasure`, `cdf_shiftedExpMeasure_eq`,
  `subtaskCompletionMeasure`, `subtaskCompletionMeasure_def`,
  `isProbabilityMeasure_subtaskCompletionMeasure`, `cdf_subtaskCompletionMeasure_eq`,
  `cdf_subtaskCompletionMeasure_of_ge`, `IsFeasibleOverhead`, `isFeasibleOverhead_iff`.
- Concrete `4 × 4` rational matrix witnesses: `witnessM₀`, `witnessM₁`, `witness_mul_noncomm`,
  `witness_epc_recovery`, `witness_bi0_recovery`, `witness_bi2_recovery`,
  `witness_tri_recovery`, `witness_tri_feasible_joint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14980

/-! ### Cross-Scheme Curve Specialization (`Tri` to `epc`) -/

section CurveSpecialization

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]

/-- Specializing `triEncodePoly₀ M₀` along `(x, y, z) = (y ^ (p₁ * p₂), y, y ^ p₁)` yields
`epcEncodePoly₀ p₂ M₀`. -/
theorem triCurveEval_triEncodePoly₀_eq_epc
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    (triEncodePoly₀ M₀).map (triCurveEval p₁ p₂) = epcEncodePoly₀ p₂ M₀ := by
  rw [triCurveEval_triEncodePoly₀ (p₂ := p₂), epcEncodePoly₀_def]

/-- Specializing `triEncodePoly₁ M₁` along `(x, y, z) = (y ^ (p₁ * p₂), y, y ^ p₁)` yields
`epcEncodePoly₁ M₁`. -/
theorem triCurveEval_triEncodePoly₁_eq_epc
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (triEncodePoly₁ M₁).map (triCurveEval p₁ p₂) = epcEncodePoly₁ M₁ := by
  rw [triCurveEval_triEncodePoly₁, epcEncodePoly₁_def]

/-- Specializing `triProdPoly M₀ M₁` along `(x, y, z) = (y ^ (p₁ * p₂), y, y ^ p₁)` yields
`epcProdPoly M₀ M₁`. -/
theorem triCurveEval_triProdPoly_eq_epc
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (triProdPoly M₀ M₁).map (triCurveEval p₁ p₂) = epcProdPoly M₀ M₁ := by
  rw [triCurveEval_triProdPoly, ← epcEncodePoly₀_def p₂ M₀, ← epcEncodePoly₁_def M₁,
    ← epcProdPoly_def]

/-- Pointwise curve identity `triEval₀ M₀ (y ^ (p₁ * p₂)) y = epcEval₀ p₂ M₀ y`. -/
theorem triEval₀_curve_eq_epc
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (y : R) :
    triEval₀ M₀ (y ^ (p₁ * p₂)) y = epcEval₀ p₂ M₀ y := by
  ext i j
  rw [← eval_triEncodePoly₀ M₀ (y ^ (p₁ * p₂)) y (y ^ p₁) i j,
    ← eval_triCurveEval p₁ p₂ (triEncodePoly₀ M₀ i j) y,
    triCurveEval_triEncodePoly₀_apply (p₂ := p₂) M₀ i j,
    epcEval₀_apply p₂ M₀ y i j, epcEncodePoly₀_apply p₂ M₀ i j]

/-- Pointwise curve identity `triEval₁ M₁ y (y ^ p₁) = epcEval₁ M₁ y`. -/
theorem triEval₁_curve_eq_epc
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y : R) :
    triEval₁ M₁ y (y ^ p₁) = epcEval₁ M₁ y := by
  ext i j
  rw [← eval_triEncodePoly₁ M₁ (y ^ (p₁ * p₂)) y (y ^ p₁) i j,
    ← eval_triCurveEval p₁ p₂ (triEncodePoly₁ M₁ i j) y,
    triCurveEval_triEncodePoly₁_apply M₁ i j,
    epcEval₁_apply M₁ y i j, epcEncodePoly₁_apply M₁ i j]

end CurveSpecialization

/-! ### Overhead Scaling Laws and Cross-Scheme Dominance -/

section OverheadComparison

variable {p₀ p₁ p₂ : ℕ}

/-- Computation complexity overhead under `Bi0` equals `p₀` times that of `epc`. -/
theorem bi0ComplexityOverhead_eq_p₀_mul_epc (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) =
      (p₀ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0ComplexityOverhead_eq hp₀ hp₁ hp₂, epcComplexityOverhead_eq hp₀ hp₁ hp₂]
  have : (p₀ : ℚ) ≠ 0 := by positivity
  field_simp

/-- Computation complexity overhead under `Bi2` equals `p₂` times that of `epc`. -/
theorem bi2ComplexityOverhead_eq_p₂_mul_epc (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) =
      (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi2ComplexityOverhead_eq hp₀ hp₁ hp₂, epcComplexityOverhead_eq hp₀ hp₁ hp₂]
  have : (p₂ : ℚ) ≠ 0 := by positivity
  field_simp

/-- Computation complexity overhead under `Tri` equals `p₀ * p₂` times that of `epc`. -/
theorem triComplexityOverhead_eq_p₀_mul_p₂_mul_epc
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) =
      (p₀ : ℚ) * (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  rw [triComplexityOverhead_eq hp₀ hp₁ hp₂, epcComplexityOverhead_eq hp₀ hp₁ hp₂]
  have ⟨_, _⟩ : (p₀ : ℚ) ≠ 0 ∧ (p₂ : ℚ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp

/-- Computation complexity overhead under `Bi0` is nonnegative for positive partitions. -/
theorem bi0ComplexityOverhead_nonneg (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 ≤ complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂]
  exact mul_nonneg (by positivity) (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂)

/-- Computation complexity overhead under `Bi2` is nonnegative for positive partitions. -/
theorem bi2ComplexityOverhead_nonneg (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 ≤ complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂]
  exact mul_nonneg (by positivity) (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂)

/-- Computation complexity overhead under `Tri` is nonnegative for positive partitions. -/
theorem triComplexityOverhead_nonneg (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 ≤ complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  rw [triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂]
  exact mul_nonneg (by positivity) (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂)

/-- Zero computation complexity overhead under `Bi0` holds if and only if `p₁ = 1`. -/
theorem bi0ComplexityOverhead_eq_zero_iff (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) = 0 ↔ p₁ = 1 := by
  rw [bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂, mul_eq_zero,
    or_iff_right (by positivity : (p₀ : ℚ) ≠ 0), epcComplexityOverhead_eq_zero_iff hp₀ hp₁ hp₂]

/-- Zero computation complexity overhead under `Bi2` holds if and only if `p₁ = 1`. -/
theorem bi2ComplexityOverhead_eq_zero_iff (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) = 0 ↔ p₁ = 1 := by
  rw [bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂, mul_eq_zero,
    or_iff_right (by positivity : (p₂ : ℚ) ≠ 0), epcComplexityOverhead_eq_zero_iff hp₀ hp₁ hp₂]

/-- Zero computation complexity overhead under `Tri` holds if and only if `p₁ = 1`. -/
theorem triComplexityOverhead_eq_zero_iff (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) = 0 ↔ p₁ = 1 := by
  rw [triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂, mul_eq_zero,
    or_iff_right (by positivity : (p₀ : ℚ) * (p₂ : ℚ) ≠ 0),
    epcComplexityOverhead_eq_zero_iff hp₀ hp₁ hp₂]

/-- Complexity overhead ordering `δ^{epc} ≤ δ^{Bi0}`. -/
theorem epcComplexityOverhead_le_bi0 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) ≤
      complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂]
  exact le_mul_of_one_le_left (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂) (by exact_mod_cast hp₀)

/-- Complexity overhead ordering `δ^{epc} ≤ δ^{Bi2}`. -/
theorem epcComplexityOverhead_le_bi2 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) ≤
      complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂]
  exact le_mul_of_one_le_left (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂) (by exact_mod_cast hp₂)

/-- Complexity overhead ordering `δ^{Bi0} ≤ δ^{Tri}`. -/
theorem bi0ComplexityOverhead_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) ≤
      complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂,
    triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂,
    show (p₀ : ℚ) * (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) =
      (p₂ : ℚ) * ((p₀ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂)) by ring]
  exact le_mul_of_one_le_left
    (mul_nonneg (by positivity) (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂))
    (by exact_mod_cast hp₂)

/-- Complexity overhead ordering `δ^{Bi2} ≤ δ^{Tri}`. -/
theorem bi2ComplexityOverhead_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) ≤
      complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂,
    triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂,
    show (p₀ : ℚ) * (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) =
      (p₀ : ℚ) * ((p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂)) by ring]
  exact le_mul_of_one_le_left
    (mul_nonneg (by positivity) (epcComplexityOverhead_nonneg hp₀ hp₁ hp₂))
    (by exact_mod_cast hp₀)

/-- Download overhead ordering `δ_d^{epc} ≤ δ_d^{Bi0}`. -/
theorem epcDownloadOverhead_le_bi0 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) ≤
      downloadOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) := by
  rw [epcDownloadOverhead_eq hp₀ hp₁ hp₂, bi0DownloadOverhead_eq hp₀ hp₁ hp₂]
  gcongr
  exact epcComplexityOverhead_le_bi0 hp₀ hp₁ hp₂

/-- Download overhead ordering `δ_d^{epc} ≤ δ_d^{Bi2}`. -/
theorem epcDownloadOverhead_le_bi2 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) ≤
      downloadOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) := by
  rw [epcDownloadOverhead_eq hp₀ hp₁ hp₂, bi2DownloadOverhead_eq hp₀ hp₁ hp₂]
  gcongr
  exact epcComplexityOverhead_le_bi2 hp₀ hp₁ hp₂

/-- Download overhead ordering `δ_d^{Bi0} ≤ δ_d^{Tri}`. -/
theorem bi0DownloadOverhead_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) ≤
      downloadOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0DownloadOverhead_eq hp₀ hp₁ hp₂, triDownloadOverhead_eq hp₀ hp₁ hp₂]
  gcongr
  exact bi0ComplexityOverhead_le_tri hp₀ hp₁ hp₂

/-- Download overhead ordering `δ_d^{Bi2} ≤ δ_d^{Tri}`. -/
theorem bi2DownloadOverhead_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) ≤
      downloadOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  rw [bi2DownloadOverhead_eq hp₀ hp₁ hp₂, triDownloadOverhead_eq hp₀ hp₁ hp₂]
  gcongr
  exact bi2ComplexityOverhead_le_tri hp₀ hp₁ hp₂

/-- Upload overhead comparison on `M₀`: `δ_{u,0}^{Bi2} ≤ δ_{u,0}^{Tri}`. -/
theorem bi2UploadOverhead₀_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (bi2UploadCount₀ p₀ p₁) ≤
      uploadOverhead₀ p₀ p₁ p₂ (triUploadCount₀ p₀ p₁) := by
  rw [bi2UploadOverhead₀_eq hp₀ hp₁ hp₂, triUploadOverhead₀_eq hp₀ hp₁ hp₂]
  exact bi2ComplexityOverhead_le_tri hp₀ hp₁ hp₂

/-- Upload overhead comparison on `M₀`: `δ_{u,0}^{Bi2} ≤ δ_{u,0}^{epc}` (eliminating `p₂ - 1`). -/
theorem bi2UploadOverhead₀_le_epc (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (bi2UploadCount₀ p₀ p₁) ≤
      uploadOverhead₀ p₀ p₁ p₂ (epcUploadCount₀ p₀ p₁ p₂) := by
  rw [bi2UploadOverhead₀_eq hp₀ hp₁ hp₂, bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂,
    epcUploadOverhead₀_eq hp₀ hp₁ hp₂]
  have : (1 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast hp₂
  linarith

/-- Upload overhead comparison on `M₀`: `δ_{u,0}^{Tri} ≤ δ_{u,0}^{Bi0}` (eliminating `p₂ - 1`). -/
theorem triUploadOverhead₀_le_bi0 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (triUploadCount₀ p₀ p₁) ≤
      uploadOverhead₀ p₀ p₁ p₂ (bi0UploadCount₀ p₀ p₁ p₂) := by
  rw [triUploadOverhead₀_eq hp₀ hp₁ hp₂, bi0UploadOverhead₀_eq hp₀ hp₁ hp₂,
    triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂,
    bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂]
  have h1 : (1 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast hp₂
  have hring : (p₂ : ℚ) * ((p₀ : ℚ) *
      complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂)) =
      (p₀ : ℚ) * (p₂ : ℚ) *
      complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by ring
  linarith

/-- Upload overhead comparison on `M₀`: `δ_{u,0}^{Tri} ≤ δ_{u,0}^{epc}` whenever `M₁` is
partitioned along columns (`1 < p₂`, eliminating the `p₂ - 1` penalty). -/
theorem triUploadOverhead₀_le_epc (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 1 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (triUploadCount₀ p₀ p₁) ≤
      uploadOverhead₀ p₀ p₁ p₂ (epcUploadCount₀ p₀ p₁ p₂) := by
  have hp₂' : 0 < p₂ := Nat.zero_lt_of_lt hp₂
  rw [triUploadOverhead₀_eq hp₀ hp₁ hp₂', triComplexityOverhead_eq hp₀ hp₁ hp₂',
    epcUploadOverhead₀_eq hp₀ hp₁ hp₂', epcComplexityOverhead_eq hp₀ hp₁ hp₂']
  have hden₁ : (0 : ℚ) < (p₁ : ℚ) := by positivity
  have htri_le_one : ((p₁ : ℚ) - 1) / (p₁ : ℚ) ≤ 1 := by
    rw [div_le_one hden₁]; linarith
  have hp₂_ge_two : (2 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast hp₂
  have hepc_nn : 0 ≤ (p₂ : ℚ) * (((p₁ : ℚ) - 1) / ((p₀ : ℚ) * (p₁ : ℚ) * (p₂ : ℚ))) := by
    refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
    have : (1 : ℚ) ≤ (p₁ : ℚ) := by exact_mod_cast hp₁
    linarith
  linarith

/-- Upload overhead comparison on `M₁`: `δ_{u,1}^{Bi0} ≤ δ_{u,1}^{Tri}`. -/
theorem bi0UploadOverhead₁_le_tri (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (bi0UploadCount₁ p₁ p₂) ≤
      uploadOverhead₁ p₀ p₁ p₂ (triUploadCount₁ p₁ p₂) := by
  rw [bi0UploadOverhead₁_eq hp₀ hp₁ hp₂, triUploadOverhead₁_eq hp₀ hp₁ hp₂]
  exact bi0ComplexityOverhead_le_tri hp₀ hp₁ hp₂

/-- Upload overhead comparison on `M₁`: `δ_{u,1}^{Bi0} ≤ δ_{u,1}^{epc}` (eliminating `p₀ - 1`). -/
theorem bi0UploadOverhead₁_le_epc (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (bi0UploadCount₁ p₁ p₂) ≤
      uploadOverhead₁ p₀ p₁ p₂ (epcUploadCount₁ p₀ p₁ p₂) := by
  rw [bi0UploadOverhead₁_eq hp₀ hp₁ hp₂, bi0ComplexityOverhead_eq_p₀_mul_epc hp₀ hp₁ hp₂,
    epcUploadOverhead₁_eq hp₀ hp₁ hp₂]
  have : (1 : ℚ) ≤ (p₀ : ℚ) := by exact_mod_cast hp₀
  linarith

/-- Upload overhead comparison on `M₁`: `δ_{u,1}^{Tri} ≤ δ_{u,1}^{Bi2}` (eliminating `p₀ - 1`). -/
theorem triUploadOverhead₁_le_bi2 (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (triUploadCount₁ p₁ p₂) ≤
      uploadOverhead₁ p₀ p₁ p₂ (bi2UploadCount₁ p₀ p₁ p₂) := by
  rw [triUploadOverhead₁_eq hp₀ hp₁ hp₂, bi2UploadOverhead₁_eq hp₀ hp₁ hp₂,
    triComplexityOverhead_eq_p₀_mul_p₂_mul_epc hp₀ hp₁ hp₂,
    bi2ComplexityOverhead_eq_p₂_mul_epc hp₀ hp₁ hp₂]
  have h1 : (1 : ℚ) ≤ (p₀ : ℚ) := by exact_mod_cast hp₀
  have hring : (p₀ : ℚ) * ((p₂ : ℚ) *
      complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂)) =
      (p₀ : ℚ) * (p₂ : ℚ) *
      complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by ring
  linarith

/-- Upload overhead comparison on `M₁`: `δ_{u,1}^{Tri} ≤ δ_{u,1}^{epc}` whenever `M₀` is
partitioned along rows (`1 < p₀`, eliminating the `p₀ - 1` penalty). -/
theorem triUploadOverhead₁_le_epc (hp₀ : 1 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (triUploadCount₁ p₁ p₂) ≤
      uploadOverhead₁ p₀ p₁ p₂ (epcUploadCount₁ p₀ p₁ p₂) := by
  have hp₀' : 0 < p₀ := Nat.zero_lt_of_lt hp₀
  rw [triUploadOverhead₁_eq hp₀' hp₁ hp₂, triComplexityOverhead_eq hp₀' hp₁ hp₂,
    epcUploadOverhead₁_eq hp₀' hp₁ hp₂, epcComplexityOverhead_eq hp₀' hp₁ hp₂]
  have hden₁ : (0 : ℚ) < (p₁ : ℚ) := by positivity
  have htri_le_one : ((p₁ : ℚ) - 1) / (p₁ : ℚ) ≤ 1 := by
    rw [div_le_one hden₁]; linarith
  have hp₀_ge_two : (2 : ℚ) ≤ (p₀ : ℚ) := by exact_mod_cast hp₀
  have hepc_nn : 0 ≤ (p₀ : ℚ) * (((p₁ : ℚ) - 1) / ((p₀ : ℚ) * (p₁ : ℚ) * (p₂ : ℚ))) := by
    refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
    have : (1 : ℚ) ≤ (p₁ : ℚ) := by exact_mod_cast hp₁
    linarith
  linarith

end OverheadComparison

/-! ### Shifted-Exponential Subtask Completion Time Model and Problem (6) Feasibility -/

section LatencyModel

/-- Shifted exponential probability measure on `ℝ` with shift parameter `shift` and rate `rate`,
defined as the pushforward of `ProbabilityTheory.expMeasure rate` under `x ↦ shift + x`. -/
noncomputable def shiftedExpMeasure (shift rate : ℝ) : MeasureTheory.Measure ℝ :=
  (ProbabilityTheory.expMeasure rate).map (fun x ↦ shift + x)

/-- Definition lemma for `shiftedExpMeasure`. -/
theorem shiftedExpMeasure_def (shift rate : ℝ) :
    shiftedExpMeasure shift rate =
      (ProbabilityTheory.expMeasure rate).map (fun x ↦ shift + x) := by rfl

/-- For `0 < rate`, `shiftedExpMeasure shift rate` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_shiftedExpMeasure {shift rate : ℝ} (hr : 0 < rate) :
    MeasureTheory.IsProbabilityMeasure (shiftedExpMeasure shift rate) := by
  have hprob := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  refine ⟨?_⟩
  rw [shiftedExpMeasure_def,
    MeasureTheory.Measure.map_apply (measurable_const_add shift) MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.measure_univ]

/-- Closed-form CDF of `shiftedExpMeasure shift rate` for `0 < rate`:
`F(t) = 1 - exp(-(rate * (t - shift)))` for `shift ≤ t`, and `0` otherwise. -/
theorem cdf_shiftedExpMeasure_eq {shift rate : ℝ} (hr : 0 < rate) (t : ℝ) :
    ProbabilityTheory.cdf (shiftedExpMeasure shift rate) t =
      if shift ≤ t then 1 - Real.exp (-(rate * (t - shift))) else 0 := by
  have hprob := isProbabilityMeasure_shiftedExpMeasure (shift := shift) hr
  have hprob₀ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hpre : (fun x : ℝ ↦ shift + x) ⁻¹' Set.Iic t = Set.Iic (t - shift) := by
    ext x
    simp [le_sub_iff_add_le']
  rw [ProbabilityTheory.cdf_eq_real, shiftedExpMeasure_def, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.map_apply (measurable_const_add shift) measurableSet_Iic, hpre,
    ← MeasureTheory.Measure.real_def, ← ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_expMeasure_eq hr (t - shift)]
  simp only [sub_nonneg]

/-- Subtask completion time distribution `T_i` when a full task with shift `T₀` and rate `lam` is
partitioned into `K` subtasks (`shift = T₀ / K`, `rate = lam * K`). -/
noncomputable def subtaskCompletionMeasure (T₀ lam : ℝ) (K : ℕ) : MeasureTheory.Measure ℝ :=
  shiftedExpMeasure (T₀ / (K : ℝ)) (lam * (K : ℝ))

/-- Definition lemma for `subtaskCompletionMeasure`. -/
theorem subtaskCompletionMeasure_def (T₀ lam : ℝ) (K : ℕ) :
    subtaskCompletionMeasure T₀ lam K = shiftedExpMeasure (T₀ / (K : ℝ)) (lam * (K : ℝ)) := by rfl

/-- For `0 < lam` and `0 < K`, `subtaskCompletionMeasure T₀ lam K` is a probability measure. -/
theorem isProbabilityMeasure_subtaskCompletionMeasure {T₀ lam : ℝ} {K : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) :
    MeasureTheory.IsProbabilityMeasure (subtaskCompletionMeasure T₀ lam K) :=
  isProbabilityMeasure_shiftedExpMeasure (mul_pos hlam (Nat.cast_pos.mpr hK))

/-- Cumulative distribution function `F_i(t)` of an individual subtask completion time `T_i`
when partitioning into `K > 0` subtasks under rate `lam > 0`. -/
theorem cdf_subtaskCompletionMeasure_eq {T₀ lam : ℝ} {K : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (t : ℝ) :
    ProbabilityTheory.cdf (subtaskCompletionMeasure T₀ lam K) t =
      if T₀ / (K : ℝ) ≤ t then 1 - Real.exp (-(lam * (K : ℝ) * (t - T₀ / (K : ℝ)))) else 0 :=
  cdf_shiftedExpMeasure_eq (mul_pos hlam (Nat.cast_pos.mpr hK)) t

/-- For `T₀ / K ≤ t`, `F_i(t) = 1 - exp(-(lam * K * (t - T₀ / K)))`. -/
theorem cdf_subtaskCompletionMeasure_of_ge {T₀ lam : ℝ} {K : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (t : ℝ) (ht : T₀ / (K : ℝ) ≤ t) :
    ProbabilityTheory.cdf (subtaskCompletionMeasure T₀ lam K) t =
      1 - Real.exp (-(lam * (K : ℝ) * (t - T₀ / (K : ℝ)))) := by
  rw [cdf_subtaskCompletionMeasure_eq hlam hK t, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Communication overhead feasibility predicate
`δ_{u,0} ≤ hatδ_{u,0} ∧ δ_{u,1} ≤ hatδ_{u,1} ∧ δ_d ≤ hatδ_d`. -/
def IsFeasibleOverhead (δu₀ δu₁ δd hatδu₀ hatδu₁ hatδd : ℚ) : Prop :=
  δu₀ ≤ hatδu₀ ∧ δu₁ ≤ hatδu₁ ∧ δd ≤ hatδd

/-- Characterization lemma for `IsFeasibleOverhead`. -/
@[simp] theorem isFeasibleOverhead_iff (δu₀ δu₁ δd hatδu₀ hatδu₁ hatδd : ℚ) :
    IsFeasibleOverhead δu₀ δu₁ δd hatδu₀ hatδu₁ hatδd ↔
      δu₀ ≤ hatδu₀ ∧ δu₁ ≤ hatδu₁ ∧ δd ≤ hatδd := Iff.rfl

end LatencyModel

/-! ### Concrete Non-Commuting `4 × 4` Rational Matrix Witnesses at `(p₀, p₁, p₂) = (2, 2, 2)` -/

section ConcreteWitnesses

/-- Concrete `4 × 4` rational left factor for `(p₀, p₁, p₂) = (2, 2, 2)` and
`(m₀, m₁, m₂) = (2, 2, 2)`. -/
def witnessM₀ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ :=
  !![1, 2, 0, 1;
     0, 1, 3, 0;
     2, 0, 1, 2;
     1, 1, 0, 1]

/-- Concrete `4 × 4` rational right factor for `(p₀, p₁, p₂) = (2, 2, 2)` and
`(m₀, m₁, m₂) = (2, 2, 2)`. -/
def witnessM₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ :=
  !![2, 0, 1, 0;
     1, 3, 0, 1;
     0, 1, 2, 1;
     1, 0, 1, 2]

/-- The witness matrices `witnessM₀` and `witnessM₁` do not commute. -/
theorem witness_mul_noncomm : witnessM₀ * witnessM₁ ≠ witnessM₁ * witnessM₀ := by
  intro h
  have h00 : (witnessM₀ * witnessM₁) 0 0 = (witnessM₁ * witnessM₀) 0 0 := by rw [h]
  norm_num [witnessM₀, witnessM₁, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- End-to-end `epc` decoding witness at `(p₀, p₁, p₂) = (2, 2, 2)` (`R_th^{epc} = 9`). -/
theorem witness_epc_recovery :
    epcDecodeMatrix 2 2 2 (Finset.Icc 1 9) (Nat.cast : ℕ → ℚ)
      (fun i ↦ epcEval₀ 2 witnessM₀ (i : ℚ) * epcEval₁ witnessM₁ (i : ℚ)) =
      witnessM₀ * witnessM₁ := by
  have h9 : (9 : ℕ) = epcRecoveryThreshold 2 2 2 := by simp [epcRecoveryThreshold_apply]
  rw [h9]
  exact epcDecodeMatrix_canonical_eq_mul witnessM₀ witnessM₁
    (fun i ↦ epcEval₀ 2 witnessM₀ (i : ℚ) * epcEval₁ witnessM₁ (i : ℚ))
    (fun _ _ ↦ rfl)

/-- End-to-end `Bi0` decoding witness at `(p₀, p₁, p₂) = (2, 2, 2)` (`R_th^{Bi0} = 10`). -/
theorem witness_bi0_recovery :
    bi0DecodeMatrix 2 2 2 (Finset.range 2) (Finset.range 5)
      (Nat.cast : ℕ → ℚ) (Nat.cast : ℕ → ℚ)
      (fun x y ↦ bi0Eval₀ witnessM₀ (x : ℚ) (y : ℚ) * bi0Eval₁ witnessM₁ (y : ℚ)) =
      witnessM₀ * witnessM₁ :=
  bi0DecodeMatrix_eq_mul (by decide) (by decide) (by decide)
    (by decide) (by decide) Nat.cast_injective.injOn Nat.cast_injective.injOn
    witnessM₀ witnessM₁

/-- End-to-end `Bi2` decoding witness at `(p₀, p₁, p₂) = (2, 2, 2)` (`R_th^{Bi2} = 10`). -/
theorem witness_bi2_recovery :
    bi2DecodeMatrix 2 2 2 (Finset.range 2) (Finset.range 5)
      (Nat.cast : ℕ → ℚ) (Nat.cast : ℕ → ℚ)
      (fun z y ↦ bi2Eval₀ witnessM₀ (y : ℚ) * bi2Eval₁ witnessM₁ (z : ℚ) (y : ℚ)) =
      witnessM₀ * witnessM₁ :=
  bi2DecodeMatrix_eq_mul (by decide) (by decide) (by decide)
    (by decide) (by decide) Nat.cast_injective.injOn Nat.cast_injective.injOn
    witnessM₀ witnessM₁

/-- End-to-end `Tri` decoding witness at `(p₀, p₁, p₂) = (2, 2, 2)` (`R_th^{Tri} = 12`). -/
theorem witness_tri_recovery :
    triDecodeMatrix 2 2 2 (Finset.range 2) (Finset.range 3) (Finset.range 2)
      (Nat.cast : ℕ → ℚ) (Nat.cast : ℕ → ℚ) (Nat.cast : ℕ → ℚ)
      (fun x y z ↦ triEval₀ witnessM₀ (x : ℚ) (y : ℚ) *
        triEval₁ witnessM₁ (y : ℚ) (z : ℚ)) =
      witnessM₀ * witnessM₁ :=
  triDecodeMatrix_eq_mul (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    Nat.cast_injective.injOn Nat.cast_injective.injOn Nat.cast_injective.injOn
    witnessM₀ witnessM₁

/-- At `(p₀, p₁, p₂) = (2, 2, 2)`, `Tri` satisfies the overhead budget `(1/2, 1/2, 2)`
(`δ_{u,0}^{Tri} = δ_{u,1}^{Tri} = 1/2`, `δ_d^{Tri} = 2`), whereas `epc` fails upload feasibility
(`δ_{u,0}^{epc} = 5/4 > 1/2`). -/
theorem witness_tri_feasible_joint :
    IsFeasibleOverhead
      (uploadOverhead₀ 2 2 2 (triUploadCount₀ 2 2))
      (uploadOverhead₁ 2 2 2 (triUploadCount₁ 2 2))
      (downloadOverhead 2 2 2 (triRecoveryThreshold 2 2 2))
      (1 / 2) (1 / 2) 2 ∧
    ¬ IsFeasibleOverhead
      (uploadOverhead₀ 2 2 2 (epcUploadCount₀ 2 2 2))
      (uploadOverhead₁ 2 2 2 (epcUploadCount₁ 2 2 2))
      (downloadOverhead 2 2 2 (epcRecoveryThreshold 2 2 2))
      (1 / 2) (1 / 2) 2 := by
  norm_num [isFeasibleOverhead_iff, uploadOverhead₀_apply, uploadOverhead₁_apply,
    downloadOverhead_apply, triUploadCount₀_apply, triUploadCount₁_apply,
    triRecoveryThreshold_apply, epcUploadCount₀_apply, epcUploadCount₁_apply,
    epcRecoveryThreshold_apply]

end ConcreteWitnesses

end Papers.arxiv_2411_14980
