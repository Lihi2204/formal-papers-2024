module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Variance

/-!
# Covariance Eigen-Decomposition and Karhunen–Loève Quadratic Truncation

This module develops the canonical covariance eigen-decomposition on `EuclideanSpace ℝ (Fin m)`,
standardized principal-component coordinates, fourth-moment bounds for sums of independent
zero-mean random variables, and Karhunen–Loève characteristic-function truncation bounds for both
i.i.d. sample-mean quadratic forms (Lemma `\label{lemma_gaussian}`) and general finite sums of
independent random vectors (Theorem `\label{thm:1}`) from `arXiv:2403.16328` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2403_16328.sampleMeanNormSqStat`,
  `Papers.arxiv_2403_16328.sampleMeanNormSqStatUncentered`,
  `Papers.arxiv_2403_16328.sampleMeanNormSqStatUnscaled`: centered, uncentered, and unscaled
  quadratic forms of the sample mean.
* `Papers.arxiv_2403_16328.covEigenvalues`, `Papers.arxiv_2403_16328.covEigenbasis`:
  decreasingly ordered eigenvalues and orthonormal eigenbasis of `TauCeti.covMatrix μ`, with
  `integral_norm_sq_eq_sum_eigenvalues`.
* `Papers.arxiv_2403_16328.stdPrincipalComp`: standardized principal-component projections with
  mean zero, unit variance, and fourth-moment bounds.
* `Papers.arxiv_2403_16328.norm_charFun_indep_norm_sq_sub_trunc_le`,
  `Papers.arxiv_2403_16328.norm_charFun_sample_sub_trunc_le`: Karhunen–Loève
  characteristic-function truncation error bounds.

## Source correspondence

Supports Lemma and Theorem of `arXiv:2403.16328` under
standard Lean axioms.

## Formalization Notes

In the proof of `\label{lemma_gaussian}` in `arXiv:2403.16328`, the Karhunen–Loève summands are
`n * (V̄_{p,k})² - 1` with bounded variance `≤ M + 2` (derived here in
`integral_sq_sub_one_sq_indep_sum_le`), rather than `(V̄_{p,k})² - 1` with variance `≤ M / n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

/-! ### 1. Sample-Mean Quadratic Form Statistics -/

section SampleMeanStats

/-- Centered quadratic-form sample-mean statistic normalized by `√(2 * ∑ k, (δ k) ^ 2)`. -/
def sampleMeanNormSqStat {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2 - ∑ k : Fin m, δ k) /
    √(2 * ∑ k : Fin m, (δ k) ^ 2)

/-- Definitional unfolding of `sampleMeanNormSqStat`. -/
theorem sampleMeanNormSqStat_def {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    sampleMeanNormSqStat δ n z =
      (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2 - ∑ k : Fin m, δ k) /
        √(2 * ∑ k : Fin m, (δ k) ^ 2) := by rfl

/-- Uncentered quadratic-form sample-mean statistic normalized by `√(2 * ∑ k, (δ k) ^ 2)`. -/
def sampleMeanNormSqStatUncentered {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2) /
    √(2 * ∑ k : Fin m, (δ k) ^ 2)

/-- Definitional unfolding of `sampleMeanNormSqStatUncentered`. -/
theorem sampleMeanNormSqStatUncentered_def {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    sampleMeanNormSqStatUncentered δ n z =
      (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2) /
        √(2 * ∑ k : Fin m, (δ k) ^ 2) := by rfl

/-- Centered quadratic-form sample-mean statistic normalized by `√(∑ k, (δ k) ^ 2)` (without the
`√2` factor, matching the literal display of Lemma `\label{lemma_gaussian}`). -/
def sampleMeanNormSqStatUnscaled {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2 - ∑ k : Fin m, δ k) /
    √(∑ k : Fin m, (δ k) ^ 2)

/-- Definitional unfolding of `sampleMeanNormSqStatUnscaled`. -/
theorem sampleMeanNormSqStatUnscaled_def {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    sampleMeanNormSqStatUnscaled δ n z =
      (((n : ℝ) + 1) * ‖(((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i)‖ ^ 2 - ∑ k : Fin m, δ k) /
        √(∑ k : Fin m, (δ k) ^ 2) := by rfl

/-- Exact scaling relation
`sampleMeanNormSqStatUnscaled δ n z = √2 * sampleMeanNormSqStat δ n z`. -/
theorem sampleMeanNormSqStatUnscaled_eq_sqrt_two_mul {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    sampleMeanNormSqStatUnscaled δ n z = √2 * sampleMeanNormSqStat δ n z := by
  rw [sampleMeanNormSqStatUnscaled_def, sampleMeanNormSqStat_def, Real.sqrt_mul zero_le_two,
    ← mul_div_assoc, mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Relationship between centered and uncentered sample-mean quadratic forms. -/
theorem sampleMeanNormSqStat_eq_sub {m : ℕ} (δ : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    sampleMeanNormSqStat δ n z =
      sampleMeanNormSqStatUncentered δ n z - ∑ k : Fin m, normalizedWeights δ k := by
  rw [sampleMeanNormSqStat_def, sampleMeanNormSqStatUncentered_def, sum_normalizedWeights_eq,
    sub_div]

/-- Measurability of `sampleMeanNormSqStat`. -/
@[fun_prop] theorem measurable_sampleMeanNormSqStat {m : ℕ} (δ : Fin m → ℝ) (n : ℕ) :
    Measurable (sampleMeanNormSqStat δ n) := by
  unfold sampleMeanNormSqStat; fun_prop

/-- Measurability of `sampleMeanNormSqStatUncentered`. -/
@[fun_prop] theorem measurable_sampleMeanNormSqStatUncentered {m : ℕ} (δ : Fin m → ℝ) (n : ℕ) :
    Measurable (sampleMeanNormSqStatUncentered δ n) := by
  unfold sampleMeanNormSqStatUncentered; fun_prop

/-- Measurability of `sampleMeanNormSqStatUnscaled`. -/
@[fun_prop] theorem measurable_sampleMeanNormSqStatUnscaled {m : ℕ} (δ : Fin m → ℝ) (n : ℕ) :
    Measurable (sampleMeanNormSqStatUnscaled δ n) := by
  unfold sampleMeanNormSqStatUnscaled; fun_prop

end SampleMeanStats

/-! ### 2. Canonical Covariance Eigen-Decomposition and Principal Components -/

section EigenDecomposition

/-- Decreasingly ordered eigenvalues of `TauCeti.covMatrix μ`. -/
def covEigenvalues {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) : Fin m → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ)).eigenvalues
    finrank_euclideanSpace_fin

/-- Definitional unfolding of `covEigenvalues`. -/
theorem covEigenvalues_def {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    covEigenvalues μ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ)).eigenvalues
        finrank_euclideanSpace_fin := by rfl

/-- Orthonormal eigenbasis of `TauCeti.covMatrix μ` ordered to match `covEigenvalues μ`. -/
def covEigenbasis {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ)).eigenvectorBasis
    finrank_euclideanSpace_fin

/-- Definitional unfolding of `covEigenbasis`. -/
theorem covEigenbasis_def {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    covEigenbasis μ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (TauCeti.isHermitian_covMatrix μ)).eigenvectorBasis finrank_euclideanSpace_fin := by rfl

/-- `covEigenvalues μ` is antitone (decreasingly ordered). -/
theorem covEigenvalues_antitone {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    Antitone (covEigenvalues μ) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ)).eigenvalues_antitone
    finrank_euclideanSpace_fin

/-- Eigenvalue relation between `TauCeti.covMatrix μ`, `covEigenbasis μ`, and `covEigenvalues μ`. -/
theorem toEuclideanLin_covMatrix_covEigenbasis {m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (k : Fin m) :
    (TauCeti.covMatrix μ).toEuclideanLin (covEigenbasis μ k) =
      covEigenvalues μ k • covEigenbasis μ k :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (TauCeti.isHermitian_covMatrix μ)).apply_eigenvectorBasis finrank_euclideanSpace_fin k

/-- Any eigenvalue of `TauCeti.covMatrix μ` on an orthonormal basis vector is nonnegative. -/
theorem eigenvalue_nonneg_of_memLp {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {δ : Fin m → ℝ}
    (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k) (k : Fin m) :
    0 ≤ δ k := by
  have hnn : 0 ≤ covarianceBilin μ (b k) (b k) := covarianceBilin_self_nonneg (b k)
  rw [TauCeti.covarianceBilin_eq_covMatrix μ h2 (b k) (b k), heig k, real_inner_smul_right,
    b.inner_eq_one k, mul_one] at hnn
  exact hnn

/-- Nonnegativity of `covEigenvalues μ` when `μ` has finite second moment. -/
theorem covEigenvalues_nonneg {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (k : Fin m) : 0 ≤ covEigenvalues μ k :=
  eigenvalue_nonneg_of_memLp h2 (toEuclideanLin_covMatrix_covEigenbasis μ) k

/-- Strict positivity of `∑ k, (covEigenvalues μ k) ^ 2` when `TauCeti.covMatrix μ ≠ 0`. -/
theorem sum_sq_covEigenvalues_pos_of_ne_zero {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hne : TauCeti.covMatrix μ ≠ 0) : 0 < ∑ k : Fin m, (covEigenvalues μ k) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hne ?_
  have hzero : ∀ k : Fin m, covEigenvalues μ k = 0 := fun k ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm k (Finset.mem_univ k))
  apply Matrix.toEuclideanLin.injective; apply (covEigenbasis μ).toBasis.ext; intro k
  simp [toEuclideanLin_covMatrix_covEigenbasis, hzero k]

/-- Inner product with any fixed vector integrates to zero under a mean-zero `L²` probability
measure. -/
theorem integral_inner_eigenbasis_eq_zero {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) (v : EuclideanSpace ℝ (Fin m)) : ∫ z, ⟪z, v⟫ ∂μ = 0 := by
  rw [show (fun z ↦ ⟪z, v⟫) = fun z ↦ (innerSL ℝ v) z from funext fun z ↦ real_inner_comm v z,
    (innerSL ℝ v).integral_comp_id_comm (h2.integrable one_le_two), hmean, map_zero]

/-- Second-moment orthogonality of eigenbasis coordinates under a mean-zero `L²` probability
measure. -/
theorem integral_inner_eigenbasis_mul_eq {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k)
    (k l : Fin m) : ∫ z, ⟪z, b k⟫ * ⟪z, b l⟫ ∂μ = if k = l then δ k else 0 := by
  have hmem : ∀ j : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b j, z⟫) 2 μ := fun j ↦
    ((innerSL ℝ (b j)).comp_memLp' h2).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have h0 : ∀ j : Fin m, ∫ z, ⟪b j, z⟫ ∂μ = 0 := fun j ↦ by
    rw [show (fun z ↦ ⟪b j, z⟫) = fun z ↦ ⟪z, b j⟫ from funext fun z ↦ real_inner_comm z (b j)]
    exact integral_inner_eigenbasis_eq_zero h2 hmean (b j)
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b k, z⟫,
      fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b l, z⟫; μ] = ∫ z, ⟪z, b k⟫ * ⟪z, b l⟫ ∂μ := by
    rw [covariance_eq_sub (hmem k) (hmem l), h0 k, h0 l, mul_zero, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [Pi.mul_apply, real_inner_comm (b k) z, real_inner_comm (b l) z])
  rw [← hcov, ← covarianceBilin_apply_eq_cov h2,
    TauCeti.covarianceBilin_eq_covMatrix μ h2 (b k) (b l), heig l, real_inner_smul_right,
    b.inner_eq_ite]
  split_ifs with h <;> simp [h]

/-- Expected squared norm of a mean-zero `L²` random vector equals the sum of its covariance
eigenvalues. -/
theorem integral_norm_sq_eq_sum_eigenvalues {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k) :
    ∫ z, ‖z‖ ^ 2 ∂μ = ∑ k : Fin m, δ k := by
  have hint : ∀ k : Fin m, Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, b k⟫ ^ 2) μ :=
    fun k ↦ (((innerSL ℝ (b k)).comp_memLp' h2).ae_eq
      (ae_of_all _ fun z ↦ real_inner_comm z (b k))).integrable_sq
  have hpt : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ k : Fin m, ⟪z, b k⟫ ^ 2 := funext fun z ↦ by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  rw [hpt, integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [sq] using integral_inner_eigenbasis_mul_eq h2 hmean heig k k

/-- Standardized principal-component coordinate `⟪z, b k⟫ / √(δ k)` (and `0` when `δ k = 0`). -/
def stdPrincipalComp {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if δ k = 0 then 0 else ⟪z, b k⟫ / √(δ k)

/-- Definitional unfolding of `stdPrincipalComp`. -/
theorem stdPrincipalComp_def {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    stdPrincipalComp b δ k z = if δ k = 0 then 0 else ⟪z, b k⟫ / √(δ k) := by rfl

/-- Linearity of `stdPrincipalComp` on finite sums. -/
theorem stdPrincipalComp_sum {m : ℕ} {ι₀ : Type*} (s : Finset ι₀)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) (f : ι₀ → EuclideanSpace ℝ (Fin m)) :
    stdPrincipalComp b δ k (∑ i ∈ s, f i) = ∑ i ∈ s, stdPrincipalComp b δ k (f i) := by
  simp only [stdPrincipalComp_def]
  split_ifs
  · simp
  · rw [sum_inner, Finset.sum_div]

/-- Scalar-multiplication linearity of `stdPrincipalComp`. -/
theorem stdPrincipalComp_smul {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) (c : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    stdPrincipalComp b δ k (c • z) = c * stdPrincipalComp b δ k z := by
  simp only [stdPrincipalComp_def]
  split_ifs
  · simp
  · rw [real_inner_smul_left, mul_div_assoc]

/-- Measurability of `stdPrincipalComp b δ k`. -/
@[fun_prop] theorem measurable_stdPrincipalComp {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) : Measurable (stdPrincipalComp b δ k) := by
  unfold stdPrincipalComp
  split_ifs
  · exact measurable_const
  · exact ((continuous_id.inner continuous_const).measurable).div_const _

/-- Almost-everywhere coordinate recovery `⟪z, b k⟫ = √(δ k) * stdPrincipalComp b δ k z`. -/
theorem ae_inner_eq_sqrt_mul_stdPrincipalComp {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k)
    (k : Fin m) : ∀ᵐ z ∂μ, ⟪z, b k⟫ = √(δ k) * stdPrincipalComp b δ k z := by
  by_cases h0 : δ k = 0
  · have hm : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, b k⟫) 2 μ :=
      ((innerSL ℝ (b k)).comp_memLp' h2).ae_eq (ae_of_all _ fun z ↦ real_inner_comm z (b k))
    have hsq0 : ∫ z, ⟪z, b k⟫ ^ 2 ∂μ = 0 := by
      simpa [sq, h0] using integral_inner_eigenbasis_mul_eq h2 hmean heig k k
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hm.integrable_sq).mp
      hsq0] with z hz
    simp [stdPrincipalComp_def, h0, sq_eq_zero_iff.mp hz]
  · have hpos : 0 < δ k := (eigenvalue_nonneg_of_memLp h2 heig k).lt_of_ne' h0
    exact ae_of_all _ fun _ ↦ by
      simp [stdPrincipalComp_def, h0, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']

/-- `L⁴` integrability of `stdPrincipalComp b δ k` under `MemLp id 4 μ`. -/
theorem memLp_stdPrincipalComp {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h4 : MemLp id 4 μ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) : MemLp (stdPrincipalComp b δ k) 4 μ := by
  rw [show stdPrincipalComp b δ k = fun z ↦ if δ k = 0 then 0 else ⟪z, b k⟫ / √(δ k) from
    funext (stdPrincipalComp_def b δ k)]
  split_ifs
  · exact memLp_const 0
  · have hm : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, b k⟫) 4 μ :=
      ((innerSL ℝ (b k)).comp_memLp' h4).ae_eq (ae_of_all _ fun z ↦ real_inner_comm z (b k))
    exact (hm.const_mul (√(δ k))⁻¹).ae_eq (ae_of_all _ fun _ ↦ by ring)

/-- Mean zero of `stdPrincipalComp b δ k`. -/
theorem integral_stdPrincipalComp_eq_zero {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (δ : Fin m → ℝ) (k : Fin m) : ∫ z, stdPrincipalComp b δ k z ∂μ = 0 := by
  simp only [stdPrincipalComp_def]
  split_ifs
  · simp
  · rw [integral_div, integral_inner_eigenbasis_eq_zero h2 hmean (b k), zero_div]

/-- Unit second moment of `stdPrincipalComp b δ k` when `δ k ≠ 0`. -/
theorem integral_sq_stdPrincipalComp_of_ne_zero {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (hmean : ∫ z, z ∂μ = 0) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k)
    {k : Fin m} (hk : δ k ≠ 0) : ∫ z, (stdPrincipalComp b δ k z) ^ 2 ∂μ = 1 := by
  have hpos : 0 < δ k := (eigenvalue_nonneg_of_memLp h2 heig k).lt_of_ne' hk
  simp only [stdPrincipalComp_def, hk, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le, integral_div]
  rw [show ∫ z, ⟪z, b k⟫ ^ 2 ∂μ = δ k by
    simpa [sq] using integral_inner_eigenbasis_mul_eq h2 hmean heig k k, div_self hk]

/-- Fourth-moment bound `∫ (stdPrincipalComp b δ k z) ^ 4 ∂μ ≤ M` when `δ k ≠ 0`. -/
theorem integral_pow_four_stdPrincipalComp_le {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k)
    {M : ℝ} (hmom4 : ∀ k, ∫ z, ⟪z, b k⟫ ^ 4 ∂μ ≤ M * (δ k) ^ 2) {k : Fin m} (hk : δ k ≠ 0) :
    ∫ z, (stdPrincipalComp b δ k z) ^ 4 ∂μ ≤ M := by
  have hpos : 0 < δ k := (eigenvalue_nonneg_of_memLp h2 heig k).lt_of_ne' hk
  have hsq4 : (√(δ k)) ^ 4 = (δ k) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
  simp only [stdPrincipalComp_def, hk, ↓reduceIte, div_pow, hsq4, integral_div]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hk)).mpr (hmom4 k)

end EigenDecomposition

/-! ### 3. Independent-Sum Fourth Moments and Karhunen–Loève Truncation -/

section MomentsAndTruncation

/-- Integrability of `x ↦ f x ^ k` (`k ≤ 4`) for any `L⁴` function on a finite measure space. -/
theorem integrable_pow_of_memLp_four {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f : α → ℝ} (hf : MemLp f 4 P) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ f x ^ k) P :=
  (hf.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow'.mono'
    (hf.aestronglyMeasurable.pow k) (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

/-- Second-moment additivity for a finite sum of mutually independent zero-mean `L²` random
variables. -/
theorem integral_finsetSum_sq_of_indep {Ω ι₀ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ι₀ → Ω → ℝ} (hind : iIndepFun Z P)
    (h2 : ∀ i, MemLp (Z i) 2 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) (s : Finset ι₀) :
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂P := by
  have hsum2 : MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 P :=
    (memLp_finsetSum' s fun i _ ↦ h2 i).ae_eq (ae_of_all _ fun _ ↦ by simp [Finset.sum_apply])
  have hT1 : ∫ ω, ∑ i ∈ s, Z i ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (h2 i).integrable one_le_two]
    simp [hmean]
  have hvar_eq := variance_eq_integral hsum2.aemeasurable
  change Var[fun ω ↦ ∑ i ∈ s, Z i ω; P] =
    ∫ ω, (∑ i ∈ s, Z i ω - ∫ ω', ∑ i ∈ s, Z i ω' ∂P) ^ 2 ∂P at hvar_eq
  rw [hT1] at hvar_eq
  simp only [sub_zero] at hvar_eq
  have hvar_i : ∀ i : ι₀, Var[Z i; P] = ∫ ω, (Z i ω) ^ 2 ∂P := fun i ↦ by
    have hv := variance_eq_integral (h2 i).aemeasurable
    simpa [hmean i] using hv
  rw [← hvar_eq, show (fun ω ↦ ∑ i ∈ s, Z i ω) = ∑ i ∈ s, Z i from
      funext fun _ ↦ by simp [Finset.sum_apply],
    IndepFun.variance_sum (s := s) (fun i _ ↦ h2 i) (fun _ _ _ _ hij ↦ hind.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ ↦ hvar_i i

/-- Fourth-moment Rosenthal-type inequality for mutually independent zero-mean `L⁴` random
variables: `E[(∑ i ∈ s, Z i) ^ 4] ≤ ∑ i ∈ s, E[Z i ^ 4] + 3 * (∑ i ∈ s, E[Z i ^ 2]) ^ 2`. -/
theorem integral_finsetSum_pow_four_le_of_indep {Ω ι₀ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι₀ → Ω → ℝ}
    (hind : iIndepFun Z P) (h4 : ∀ i, MemLp (Z i) 4 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (s : Finset ι₀) :
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂P ≤
      (∑ i ∈ s, ∫ ω, (Z i ω) ^ 4 ∂P) + 3 * (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂P) ^ 2 := by
  classical
  have h2 : ∀ i, MemLp (Z i) 2 P := fun i ↦ (h4 i).mono_exponent (by norm_num)
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    let Y : Ω → ℝ := Z i
    let T : Ω → ℝ := fun ω ↦ ∑ j ∈ s, Z j ω
    have hY4 : MemLp Y 4 P := h4 i
    have hT4 : MemLp T 4 P :=
      (memLp_finsetSum' s fun j _ ↦ h4 j).ae_eq (ae_of_all _ fun _ ↦ by simp [T, Finset.sum_apply])
    have hYT : IndepFun Y T P :=
      (show (∑ j ∈ s, Z j) = T from funext fun _ ↦ by simp [T, Finset.sum_apply]) ▸
        (hind.indepFun_finsetSum_of_notMem₀ (fun j ↦ (h4 j).aemeasurable) hi).symm
    have hci : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → Integrable (fun ω ↦ Y ω ^ a * T ω ^ b) P :=
      fun a b ha hb ↦ (hYT.comp (measurable_id.pow_const a)
        (measurable_id.pow_const b)).integrable_mul
        (integrable_pow_of_memLp_four hY4 ha) (integrable_pow_of_memLp_four hT4 hb)
    have hcm : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
        ∫ ω, Y ω ^ a * T ω ^ b ∂P = (∫ ω, Y ω ^ a ∂P) * ∫ ω, T ω ^ b ∂P := fun a b ha hb ↦
      (hYT.comp (measurable_id.pow_const a)
        (measurable_id.pow_const b)).integral_mul_eq_mul_integral
        (integrable_pow_of_memLp_four hY4 ha).aestronglyMeasurable
        (integrable_pow_of_memLp_four hT4 hb).aestronglyMeasurable
    have hY1 : ∫ ω, Y ω ∂P = 0 := hmean i
    have hT1 : ∫ ω, T ω ∂P = 0 := by
      dsimp only [T]
      rw [integral_finsetSum s fun j _ ↦ (h2 j).integrable one_le_two]
      simp [hmean]
    have hT2 : ∫ ω, T ω ^ 2 ∂P = ∑ j ∈ s, ∫ ω, (Z j ω) ^ 2 ∂P :=
      integral_finsetSum_sq_of_indep hind h2 hmean s
    have hi1 := integrable_pow_of_memLp_four hY4 le_rfl
    have hi2 := (hci 3 1 (by omega) (by omega)).const_mul 4
    have hi3 := (hci 2 2 (by omega) (by omega)).const_mul 6
    have hi4 := (hci 1 3 (by omega) (by omega)).const_mul 4
    have hint_eq : ∫ ω, (∑ j ∈ insert i s, Z j ω) ^ 4 ∂P =
        (∫ ω, Y ω ^ 4 ∂P) + 4 * ∫ ω, Y ω ^ 3 * T ω ^ 1 ∂P +
          6 * ∫ ω, Y ω ^ 2 * T ω ^ 2 ∂P + 4 * ∫ ω, Y ω ^ 1 * T ω ^ 3 ∂P +
          ∫ ω, T ω ^ 4 ∂P := by
      calc ∫ ω, (∑ j ∈ insert i s, Z j ω) ^ 4 ∂P
        _ = ∫ ω, (((Y ω ^ 4 + 4 * (Y ω ^ 3 * T ω ^ 1)) + 6 * (Y ω ^ 2 * T ω ^ 2)) +
            4 * (Y ω ^ 1 * T ω ^ 3)) + T ω ^ 4 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only [Y, T]; rw [Finset.sum_insert hi, pow_one]; ring)
        _ = (∫ ω, ((Y ω ^ 4 + 4 * (Y ω ^ 3 * T ω ^ 1)) + 6 * (Y ω ^ 2 * T ω ^ 2)) +
            4 * (Y ω ^ 1 * T ω ^ 3) ∂P) + ∫ ω, T ω ^ 4 ∂P :=
          integral_add (((hi1.add hi2).add hi3).add hi4)
            (integrable_pow_of_memLp_four hT4 le_rfl)
        _ = ((∫ ω, (Y ω ^ 4 + 4 * (Y ω ^ 3 * T ω ^ 1)) + 6 * (Y ω ^ 2 * T ω ^ 2) ∂P) +
            ∫ ω, 4 * (Y ω ^ 1 * T ω ^ 3) ∂P) + ∫ ω, T ω ^ 4 ∂P :=
          congrArg (· + ∫ ω, T ω ^ 4 ∂P) (integral_add ((hi1.add hi2).add hi3) hi4)
        _ = ((∫ ω, Y ω ^ 4 + 4 * (Y ω ^ 3 * T ω ^ 1) ∂P) +
            ∫ ω, 6 * (Y ω ^ 2 * T ω ^ 2) ∂P) + (∫ ω, 4 * (Y ω ^ 1 * T ω ^ 3) ∂P) +
            ∫ ω, T ω ^ 4 ∂P :=
          congrArg (fun a ↦ a + (∫ ω, 4 * (Y ω ^ 1 * T ω ^ 3) ∂P) + ∫ ω, T ω ^ 4 ∂P)
            (integral_add (hi1.add hi2) hi3)
        _ = _ := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hint_eq, hcm 3 1 (by omega) (by omega), hcm 2 2 (by omega) (by omega),
      hcm 1 3 (by omega) (by omega)]
    simp_rw [pow_one]
    rw [hT1, hY1, hT2, Finset.sum_insert hi, Finset.sum_insert hi]
    simp only [mul_zero, zero_mul, add_zero]
    have hvY_sq : 0 ≤ (∫ ω, Y ω ^ 2 ∂P) ^ 2 := sq_nonneg _
    nlinarith [ih]

/-- Variance bound `E[((∑ i ∈ s, Z i) ^ 2 - 1) ^ 2] ≤ M + 2` for unit-variance sums of mutually
independent zero-mean `L⁴` random variables. -/
theorem integral_sq_sub_one_sq_indep_sum_le {Ω ι₀ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι₀ → Ω → ℝ}
    (hind : iIndepFun Z P) (h4 : ∀ i, MemLp (Z i) 4 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {s : Finset ι₀} (hvar : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂P = 1)
    {M : ℝ} (hM4 : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 4 ∂P ≤ M) :
    ∫ ω, ((∑ i ∈ s, Z i ω) ^ 2 - 1) ^ 2 ∂P ≤ M + 2 := by
  have h2 : ∀ i, MemLp (Z i) 2 P := fun i ↦ (h4 i).mono_exponent (by norm_num)
  have hS4 : MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 4 P :=
    (memLp_finsetSum' s fun i _ ↦ h4 i).ae_eq (ae_of_all _ fun _ ↦ by simp [Finset.sum_apply])
  have hS2 : ∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂P = 1 :=
    (integral_finsetSum_sq_of_indep hind h2 hmean s).trans hvar
  have hS_pow4 : ∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂P ≤ M + 3 := by
    have h4b := integral_finsetSum_pow_four_le_of_indep hind h4 hmean s
    rw [hvar, one_pow, mul_one] at h4b
    linarith
  have hint4 := integrable_pow_of_memLp_four hS4 le_rfl
  have hint2 := (integrable_pow_of_memLp_four hS4 (by omega : 2 ≤ 4)).const_mul 2
  have hsub_int : ∫ ω, ((∑ i ∈ s, Z i ω) ^ 2 - 1) ^ 2 ∂P =
      (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂P) - 2 * (∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂P) +
        ∫ _ω : Ω, (1 : ℝ) ∂P := by
    calc ∫ ω, ((∑ i ∈ s, Z i ω) ^ 2 - 1) ^ 2 ∂P
      _ = ∫ ω, ((∑ i ∈ s, Z i ω) ^ 4 - 2 * (∑ i ∈ s, Z i ω) ^ 2) + 1 ∂P :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
      _ = (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 - 2 * (∑ i ∈ s, Z i ω) ^ 2 ∂P) + ∫ _ω : Ω, (1 : ℝ) ∂P :=
        integral_add (hint4.sub hint2) (integrable_const (1 : ℝ))
      _ = _ := by rw [integral_sub hint4 hint2, integral_const_mul]
  rw [hsub_int, integral_const, probReal_univ, one_smul, hS2]
  linarith

/-- Karhunen–Loève characteristic-function truncation bound for the centered quadratic form of a
finite sum `∑ i : I, Z i ω` of mutually independent zero-mean `L⁴` random vectors. -/
theorem norm_charFun_indep_norm_sq_sub_trunc_le {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype I] {m : ℕ}
    {Z : I → Ω → EuclideanSpace ℝ (Fin m)} (hZ_meas : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (h4 : ∀ i, MemLp (Z i) 4 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {δ : Fin m → ℝ}
    (hδ_nn : ∀ k, 0 ≤ δ k) (hvar : ∀ k, ∑ i : I, ∫ ω, ⟪Z i ω, b k⟫ ^ 2 ∂P = δ k)
    {M : ℝ} (hmom4 : ∀ k, ∑ i : I, ∫ ω, ⟪Z i ω, b k⟫ ^ 4 ∂P ≤ M * (δ k) ^ 2) (q : ℕ) (t : ℝ) :
    let w := normalizedWeights δ
    let U : Ω → ℝ := fun ω ↦
      (‖∑ i : I, Z i ω‖ ^ 2 - ∑ k : Fin m, δ k) / √(2 * ∑ k : Fin m, (δ k) ^ 2)
    let Uq : Ω → ℝ := fun ω ↦ ∑ k : Fin m with k.1 < q,
      w k * ((∑ i : I, stdPrincipalComp b δ k (Z i ω)) ^ 2 - 1)
    ‖charFun (P.map U) t - charFun (P.map Uq) t‖ ≤
      |t| * √(max M 0 + 2) * ∑ k : Fin m with q ≤ k.1, w k := by
  intro w U Uq
  have hw_nn : ∀ k, 0 ≤ w k := normalizedWeights_nonneg hδ_nn
  let Sk : Fin m → Ω → ℝ := fun k ω ↦ ∑ i : I, stdPrincipalComp b δ k (Z i ω)
  have hZk4 : ∀ (k : Fin m) (i : I), MemLp (fun ω ↦ stdPrincipalComp b δ k (Z i ω)) 4 P :=
    fun k i ↦ by
      simp_rw [stdPrincipalComp_def]
      split_ifs
      · exact memLp_const 0
      · have hm : MemLp (fun ω ↦ ⟪Z i ω, b k⟫) 4 P :=
          ((innerSL ℝ (b k)).comp_memLp' (h4 i)).ae_eq
            (ae_of_all _ fun ω ↦ real_inner_comm (Z i ω) (b k))
        exact (hm.const_mul (√(δ k))⁻¹).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have hae_coord : ∀ᵐ ω ∂P, ∀ k : Fin m, ⟪∑ i : I, Z i ω, b k⟫ = √(δ k) * Sk k ω := by
    refine ae_all_iff.mpr fun k ↦ ?_
    by_cases h0 : δ k = 0
    · have hsum0 : ∑ i : I, ∫ ω, ⟪Z i ω, b k⟫ ^ 2 ∂P = 0 := (hvar k).trans h0
      have hi_zero : ∀ i : I, ∀ᵐ ω ∂P, ⟪Z i ω, b k⟫ = 0 := fun i ↦ by
        have hm2 : MemLp (fun ω ↦ ⟪Z i ω, b k⟫) 2 P :=
          (((innerSL ℝ (b k)).comp_memLp' ((h4 i).mono_exponent (by norm_num)))).ae_eq
            (ae_of_all _ fun ω ↦ real_inner_comm (Z i ω) (b k))
        have hi_eq0 : ∫ ω, ⟪Z i ω, b k⟫ ^ 2 ∂P = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).mp
            hsum0 i (Finset.mem_univ i)
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hm2.integrable_sq).mp
          hi_eq0] with ω hω using sq_eq_zero_iff.mp hω
      filter_upwards [ae_all_iff.mpr hi_zero] with ω hω
      simp [h0, sum_inner, hω]
    · exact ae_of_all _ fun ω ↦ by
        have hpos : 0 < δ k := (hδ_nn k).lt_of_ne' h0
        dsimp only [Sk]
        rw [← stdPrincipalComp_sum, stdPrincipalComp_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  have hae_U : ∀ᵐ ω ∂P, U ω = ∑ k : Fin m, w k * (Sk k ω ^ 2 - 1) := by
    filter_upwards [hae_coord] with ω hω
    have hparseval : ‖∑ i : I, Z i ω‖ ^ 2 = ∑ k : Fin m, δ k * Sk k ω ^ 2 := by
      rw [← b.sum_sq_inner_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, hω k, mul_pow, Real.sq_sqrt (hδ_nn k)]
    dsimp only [U]
    rw [hparseval, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_sub_one, mul_div_right_comm, ← normalizedWeights_def]
  have hU_meas : Measurable U :=
    (((Finset.measurable_sum _ fun i _ ↦ hZ_meas i).norm.pow_const 2).sub
      measurable_const).div_const _
  have hS_meas : ∀ k : Fin m, Measurable (Sk k) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦ (measurable_stdPrincipalComp b δ k).comp (hZ_meas i)
  have hS_mem4 : ∀ k : Fin m, MemLp (Sk k) 4 P := fun k ↦
    (memLp_finsetSum' Finset.univ fun i _ ↦ hZk4 k i).ae_eq
      (ae_of_all _ fun _ ↦ by simp [Sk, Finset.sum_apply])
  have hres := norm_charFun_sum_sub_trunc_le (X := fun k ω ↦ Sk k ω ^ 2 - 1) (B := √(max M 0 + 2))
    hU_meas (fun k ↦ ((hS_meas k).pow_const 2).sub measurable_const) hae_U
    (fun k ↦ ((integrable_pow_of_memLp_four (hS_mem4 k) (by omega : 2 ≤ 4)).sub
      (integrable_const 1)).norm.const_mul _) (fun k ↦ ?_) q t
  · simpa only [abs_of_nonneg (hw_nn _)] using hres
  · by_cases hk : δ k = 0
    · simp [w, normalizedWeights_def, hk]
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hpos : 0 < δ k := (hδ_nn k).lt_of_ne' hk
      have hsub_mem : MemLp (fun ω ↦ Sk k ω ^ 2 - 1) 2 P := by
        refine (memLp_two_iff_integrable_sq (f := fun ω ↦ Sk k ω ^ 2 - 1)
          (((hS_mem4 k).aestronglyMeasurable.pow 2).sub aestronglyMeasurable_const)).mpr ?_
        rw [show (fun ω ↦ (Sk k ω ^ 2 - 1) ^ 2) = fun ω ↦ Sk k ω ^ 4 - 2 * Sk k ω ^ 2 + 1 from
          funext fun _ ↦ by ring]
        exact ((integrable_pow_of_memLp_four (hS_mem4 k) le_rfl).sub
          ((integrable_pow_of_memLp_four (hS_mem4 k) (by omega : 2 ≤ 4)).const_mul 2)).add
          (integrable_const 1)
      have hcs : ∫ ω, |Sk k ω ^ 2 - 1| ∂P ≤ √(∫ ω, (Sk k ω ^ 2 - 1) ^ 2 ∂P) := by
        simpa only [Pi.abs_apply, sq_abs] using integral_le_sqrt_integral_sq hsub_mem.abs
      have hind_k : iIndepFun (fun i ω ↦ stdPrincipalComp b δ k (Z i ω)) P :=
        hind.comp (fun _ ↦ stdPrincipalComp b δ k) fun _ ↦ measurable_stdPrincipalComp b δ k
      have hmean_k : ∀ i : I, ∫ ω, stdPrincipalComp b δ k (Z i ω) ∂P = 0 := fun i ↦ by
        simp only [stdPrincipalComp_def, hk, ↓reduceIte, integral_div]
        have hi_int : Integrable (Z i) P := (h4 i).integrable (by norm_num)
        rw [show (fun ω ↦ ⟪Z i ω, b k⟫) = fun ω ↦ (innerSL ℝ (b k)) (Z i ω) from
            funext fun ω ↦ real_inner_comm (b k) (Z i ω),
          (innerSL ℝ (b k)).integral_comp_comm hi_int, hmean i, map_zero, zero_div]
      have hvar_k : ∑ i : I, ∫ ω, (stdPrincipalComp b δ k (Z i ω)) ^ 2 ∂P = 1 := by
        simp only [stdPrincipalComp_def, hk, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le,
          integral_div]
        rw [← Finset.sum_div, hvar k, div_self hk]
      have hmom4_k : ∑ i : I, ∫ ω, (stdPrincipalComp b δ k (Z i ω)) ^ 4 ∂P ≤ max M 0 := by
        have hsq4 : (√(δ k)) ^ 4 = (δ k) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
        simp only [stdPrincipalComp_def, hk, ↓reduceIte, div_pow, hsq4, integral_div]
        rw [← Finset.sum_div]
        exact ((div_le_iff₀ (sq_pos_of_ne_zero hk)).mpr (hmom4 k)).trans (le_max_left M 0)
      exact hcs.trans (Real.sqrt_le_sqrt <|
        integral_sq_sub_one_sq_indep_sum_le hind_k (hZk4 k) hmean_k hvar_k hmom4_k)

/-- Single-sample i.i.d. Karhunen–Loève characteristic-function truncation bound for
`sampleMeanNormSqStat`. -/
theorem norm_charFun_sample_sub_trunc_le {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] (h4 : MemLp id 4 μ)
    (hmean : ∫ z, z ∂μ = 0) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {δ : Fin m → ℝ} (heig : ∀ k, (TauCeti.covMatrix μ).toEuclideanLin (b k) = δ k • b k)
    {M : ℝ} (hmom4 : ∀ k, ∫ z, ⟪z, b k⟫ ^ 4 ∂μ ≤ M * (δ k) ^ 2) (n q : ℕ) (t : ℝ) :
    let P := Measure.pi fun _ : Fin (n + 1) ↦ μ
    let w := normalizedWeights δ
    let Uq : (Fin (n + 1) → EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ∑ k : Fin m with k.1 < q,
      w k * (((√((n : ℝ) + 1))⁻¹ * ∑ i : Fin (n + 1), stdPrincipalComp b δ k (z i)) ^ 2 - 1)
    ‖charFun (P.map (sampleMeanNormSqStat δ n)) t - charFun (P.map Uq) t‖ ≤
      |t| * √(max M 0 + 2) * ∑ k : Fin m with q ≤ k.1, w k := by
  intro P w Uq
  have h2 : MemLp id 2 μ := h4.mono_exponent (by norm_num)
  have hδ_nn : ∀ k, 0 ≤ δ k := eigenvalue_nonneg_of_memLp h2 heig
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let c : ℝ := (√((n : ℝ) + 1))⁻¹
  let Z : Fin (n + 1) → (Fin (n + 1) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
    fun i z ↦ c • z i
  have hc2 : c ^ 2 = ((n : ℝ) + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn1_pos.le]
  have hind : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ z₀ ↦ c • z₀) fun _ ↦ (measurable_id.const_smul c).aemeasurable
  have hZ4 : ∀ i, MemLp (Z i) 4 P := fun i ↦
    (h4.comp_measurePreserving (measurePreserving_eval _ i)).const_smul c
  have hZ_mean : ∀ i, ∫ z, Z i z ∂P = 0 := fun i ↦ by
    dsimp only [Z]
    rw [integral_smul, show ∫ z, z i ∂P = ∫ z, id (z i) ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)
      from rfl, integral_comp_eval (μ := fun _ : Fin (n + 1) ↦ μ) (f := id) h4.aestronglyMeasurable]
    simp [hmean]
  have hZ_var : ∀ k, ∑ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 2 ∂P = δ k := fun k ↦ by
    have hk2 : Integrable (fun z₀ : EuclideanSpace ℝ (Fin m) ↦ ⟪z₀, b k⟫ ^ 2) μ :=
      (((innerSL ℝ (b k)).comp_memLp' h2).ae_eq
        (ae_of_all _ fun z₀ ↦ real_inner_comm z₀ (b k))).integrable_sq
    have hi_eq : ∀ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 2 ∂P = c ^ 2 * δ k := fun i ↦ by
      simp_rw [Z, real_inner_smul_left, mul_pow, integral_const_mul]
      rw [integral_comp_eval (μ := fun _ : Fin (n + 1) ↦ μ) hk2.aestronglyMeasurable,
        show ∫ z₀, ⟪z₀, b k⟫ ^ 2 ∂μ = δ k by
          simpa [sq] using integral_inner_eigenbasis_mul_eq h2 hmean heig k k]
    simp_rw [hi_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      hc2]
    field_simp [hn1_pos.ne']
  have hZ_mom4 : ∀ k, ∑ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 4 ∂P ≤ M * (δ k) ^ 2 := fun k ↦ by
    have hk4 : Integrable (fun z₀ : EuclideanSpace ℝ (Fin m) ↦ ⟪z₀, b k⟫ ^ 4) μ :=
      integrable_pow_of_memLp_four (((innerSL ℝ (b k)).comp_memLp' h4).ae_eq
        (ae_of_all _ fun z₀ ↦ real_inner_comm z₀ (b k))) le_rfl
    have hc4 : c ^ 4 = (((n : ℝ) + 1) ^ 2)⁻¹ := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2, inv_pow]
    have hi_le : ∀ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 4 ∂P ≤
        (((n : ℝ) + 1) ^ 2)⁻¹ * (max M 0 * (δ k) ^ 2) := fun i ↦ by
      simp_rw [Z, real_inner_smul_left, mul_pow, integral_const_mul, hc4]
      rw [integral_comp_eval (μ := fun _ : Fin (n + 1) ↦ μ) hk4.aestronglyMeasurable]
      refine mul_le_mul_of_nonneg_left ((hmom4 k).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg _)
    by_cases hk0 : δ k = 0
    · have h0 : ∀ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 4 ∂P = 0 := fun i ↦
        le_antisymm (by simpa [hk0] using hi_le i) (integral_nonneg fun _ ↦ by positivity)
      simp [h0, hk0]
    · have hM_nn : 0 ≤ M := by
        have hnn : 0 ≤ M * (δ k) ^ 2 := (integral_nonneg fun _ ↦ by positivity).trans (hmom4 k)
        exact nonneg_of_mul_nonneg_left hnn (sq_pos_of_ne_zero hk0)
      calc ∑ i : Fin (n + 1), ∫ z, ⟪Z i z, b k⟫ ^ 4 ∂P
        _ ≤ ∑ _i : Fin (n + 1), (((n : ℝ) + 1) ^ 2)⁻¹ * (max M 0 * (δ k) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = (max M 0 / ((n : ℝ) + 1)) * (δ k) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hn1_pos.ne']
        _ ≤ max M 0 * (δ k) ^ 2 := mul_le_mul_of_nonneg_right
          (div_le_self (le_max_right M 0) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (sq_nonneg _)
        _ = M * (δ k) ^ 2 := by rw [max_eq_left hM_nn]
  have hgen := norm_charFun_indep_norm_sq_sub_trunc_le (Z := Z)
    (fun i ↦ (measurable_pi_apply i).const_smul c) hind hZ4 hZ_mean hδ_nn hZ_var hZ_mom4 q t
  dsimp only at hgen
  have hU_eq : (fun z ↦ (‖∑ i : Fin (n + 1), Z i z‖ ^ 2 - ∑ k : Fin m, δ k) /
      √(2 * ∑ k : Fin m, (δ k) ^ 2)) = sampleMeanNormSqStat δ n := by
    ext z
    rw [sampleMeanNormSqStat_def]
    congr 2
    simp_rw [Z, ← Finset.smul_sum, norm_smul, mul_pow,
      Real.norm_of_nonneg (by positivity : 0 ≤ c),
      Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹), hc2]
    field_simp [hn1_pos.ne']
  have hUq_eq : (fun z ↦ ∑ k : Fin m with k.1 < q,
      normalizedWeights δ k *
        ((∑ i : Fin (n + 1), stdPrincipalComp b δ k (Z i z)) ^ 2 - 1)) = Uq := by
    ext z
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Z, stdPrincipalComp_smul, ← Finset.mul_sum]
    rfl
  rwa [hU_eq, hUq_eq] at hgen

end MomentsAndTruncation

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

private example :
    covEigenvalues (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have h2 : MemLp id 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id 0 (by simp [μ])
  have hmean : ∫ z, z ∂μ = 0 := by simp [μ]
  have hsum := integral_norm_sq_eq_sum_eigenvalues h2 hmean
    (toEuclideanLin_covMatrix_covEigenbasis μ)
  simpa [μ] using hsum.symm

end NonVacuity

end Papers.arxiv_2403_16328
