module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Johnson-Vázquez, Alexander W.
   Hsu, Peng Zheng, Aleksandr Aravkin, "Corrected Correlation Estimates for Meta-Analysis",
   arXiv:2404.11678 (v2), https://arxiv.org/abs/2404.11678v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares

/-!
# Motivation for Within-Study Correlation Correction and Meta-Analysis

Shared-reference mean-difference covariance and Pearson correlation, GLS vs. OLS/WLS efficiency,
sharp single-regressor strict Gauss–Markov dominance, and multi-study Gaussian random-effects
meta-analysis (`arXiv:2404.11678v2`, standard Lean axioms).

## Main declarations

* `Papers.arxiv_2404_11678.groupMeanDiff`,
  `Papers.arxiv_2404_11678.meanDiffEstimator`, `Papers.arxiv_2404_11678.meanDiffCovMatrix`,
  `Papers.arxiv_2404_11678.inducedMeanDiffCorr`,
  `Papers.arxiv_2404_11678.gaussianGroupMeasure`,
  `Papers.arxiv_2404_11678.covariance_meanDiffEstimator`,
  `Papers.arxiv_2404_11678.pearsonCorr_meanDiffEstimator_offDiag`,
  `Papers.arxiv_2404_11678.gaussianTwoGroup_meanDiff_summary`: shared-reference mean
  differences, induced positive covariance and correlation, and Gaussian two-group summary.
* `Papers.arxiv_2404_11678.olsDispersionMatrix`, `Papers.arxiv_2404_11678.wlsEstimator`,
  `Papers.arxiv_2404_11678.wlsDispersionMatrix`,
  `Papers.arxiv_2404_11678.posSemidef_olsDispersionMatrix_sub_glsDispersionMatrix`,
  `Papers.arxiv_2404_11678.posSemidef_wlsDispersionMatrix_sub_glsDispersionMatrix`,
  `Papers.arxiv_2404_11678.glsDispersionMatrix_replicateCol_lt_olsDispersionMatrix_iff`,
  `Papers.arxiv_2404_11678.motivation_errata_nondiag_ols_eq_gls`: GLS vs. OLS/WLS
  unbiasedness, dispersion dominance, sharp eigenvector condition, and non-diagonal counterexample.
* `Papers.arxiv_2404_11678.metaRandomEffectsCov`,
  `Papers.arxiv_2404_11678.metaGaussianNegLogLik`,
  `Papers.arxiv_2404_11678.metaPooledGlsEstimator`,
  `Papers.arxiv_2404_11678.isMinOn_metaGaussianNegLogLik_iff`,
  `Papers.arxiv_2404_11678.motivation_errata_uninverted_meta_objective`: random-effects
  meta-analysis likelihood, pooled GLS optimality, and uninverted-covariance counterexample.

## Source correspondence

From `main.tex` (`arXiv:2404.11678v2`):
Lines 226–257 (Theoretical Motivation), 258–324 (GLS vs. OLS/WLS), and 326–352 (Meta-Analysis).

## Formalization Notes

* Line 274 claims strict variance inequality whenever $C$ is not diagonal; for single-regressor
  $X = x \neq 0$, strict inequality holds iff $x$ is not an eigenvector of $C$
  (`motivation_errata_nondiag_ols_eq_gls`).
* Line 345 omits the matrix inverse and $1/2$ factor on the quadratic form; `metaGaussianNegLogLik`
  restores the Gaussian objective and `motivation_errata_uninverted_meta_objective` gives a
  single-study counterexample.
-/

public section

namespace Papers.arxiv_2404_11678

open MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory ENNReal NNReal

/-! ### Part 1: Empirical Means, Shared-Reference Mean Differences, and Induced Correlation -/

section SharedReferenceMeanDiff

/-- Empirical difference in sample means $\hat{\mu} - \hat{\mu}_0$. -/
noncomputable def groupMeanDiff {n₀ m : ℕ} (x₀ : Fin n₀ → ℝ) (x : Fin m → ℝ) : ℝ :=
  sampleMean x - sampleMean x₀

theorem groupMeanDiff_def {n₀ m : ℕ} (x₀ : Fin n₀ → ℝ) (x : Fin m → ℝ) :
    groupMeanDiff x₀ x = sampleMean x - sampleMean x₀ := by rfl

@[simp] theorem groupMeanDiff_apply {n₀ m : ℕ} (x₀ : Fin n₀ → ℝ) (x : Fin m → ℝ) :
    groupMeanDiff x₀ x = (∑ i, x i) / (m : ℝ) - (∑ i, x₀ i) / (n₀ : ℝ) := by
  simp [groupMeanDiff, sampleMean_apply]

/-- Vector of empirical mean-difference estimators $\hat{\eta}_k = \hat{\mu}_k - \hat{\mu}_0$. -/
noncomputable def meanDiffEstimator {n₀ K : ℕ} {nPos : Fin K → ℕ}
    (x₀ : Fin n₀ → ℝ) (x : ∀ k : Fin K, Fin (nPos k) → ℝ) : Fin K → ℝ :=
  fun k ↦ groupMeanDiff x₀ (x k)

theorem meanDiffEstimator_def {n₀ K : ℕ} {nPos : Fin K → ℕ}
    (x₀ : Fin n₀ → ℝ) (x : ∀ k : Fin K, Fin (nPos k) → ℝ) :
    meanDiffEstimator x₀ x = fun k ↦ groupMeanDiff x₀ (x k) := by rfl

@[simp] theorem meanDiffEstimator_apply {n₀ K : ℕ} {nPos : Fin K → ℕ}
    (x₀ : Fin n₀ → ℝ) (x : ∀ k : Fin K, Fin (nPos k) → ℝ) (k : Fin K) :
    meanDiffEstimator x₀ x k =
      (∑ i, x k i) / (nPos k : ℝ) - (∑ i, x₀ i) / (n₀ : ℝ) := by
  simp [meanDiffEstimator, groupMeanDiff, sampleMean_apply]

private lemma posSemidef_smul_allOnesMatrix {K : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (c • (Matrix.allOnesMatrix (Fin K) (Fin K) : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.allOnesMatrix_apply], fun v ↦ ?_⟩
  have hq : star v ⬝ᵥ
      ((c • (Matrix.allOnesMatrix (Fin K) (Fin K) : Matrix (Fin K) (Fin K) ℝ)) *ᵥ v) =
      c * (∑ i, v i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hq]; positivity

/-- Covariance matrix of the shared-reference mean-difference vector $\hat{\eta}$. -/
noncomputable def meanDiffCovMatrix {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ)
    (σ₀ : ℝ) (σ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    if j = k then σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ) else σ₀ ^ 2 / (n₀ : ℝ)

theorem meanDiffCovMatrix_def {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ) (σ₀ : ℝ) (σ : Fin K → ℝ) :
    meanDiffCovMatrix n₀ nPos σ₀ σ = Matrix.of fun j k ↦
      if j = k then σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ) else σ₀ ^ 2 / (n₀ : ℝ) := by
  rfl

theorem meanDiffCovMatrix_apply {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ)
    (σ₀ : ℝ) (σ : Fin K → ℝ) (j k : Fin K) : meanDiffCovMatrix n₀ nPos σ₀ σ j k =
      if j = k then σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ) else σ₀ ^ 2 / (n₀ : ℝ) := by
  rfl

@[simp] theorem meanDiffCovMatrix_diag {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ)
    (σ₀ : ℝ) (σ : Fin K → ℝ) (k : Fin K) :
    meanDiffCovMatrix n₀ nPos σ₀ σ k k = σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ) := by
  simp [meanDiffCovMatrix]

theorem meanDiffCovMatrix_offDiag {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ)
    (σ₀ : ℝ) (σ : Fin K → ℝ) {j k : Fin K} (hjk : j ≠ k) :
    meanDiffCovMatrix n₀ nPos σ₀ σ j k = σ₀ ^ 2 / (n₀ : ℝ) := by simp [meanDiffCovMatrix, hjk]

/-- Symmetry of `meanDiffCovMatrix`. -/
theorem isSymm_meanDiffCovMatrix {K : ℕ} (n₀ : ℕ) (nPos : Fin K → ℕ)
    (σ₀ : ℝ) (σ : Fin K → ℝ) : (meanDiffCovMatrix n₀ nPos σ₀ σ).IsSymm := by
  ext j k; by_cases hjk : j = k <;> simp [meanDiffCovMatrix_apply, hjk, Ne.symm]

/-- Positive definiteness of `meanDiffCovMatrix` for positive sizes and nonzero $\sigma_k$. -/
theorem posDef_meanDiffCovMatrix {K : ℕ} {n₀ : ℕ} {nPos : Fin K → ℕ} {σ₀ : ℝ} {σ : Fin K → ℝ}
    (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k) (hσ : ∀ k, σ k ≠ 0) :
    (meanDiffCovMatrix n₀ nPos σ₀ σ).PosDef := by
  have hd : meanDiffCovMatrix n₀ nPos σ₀ σ = Matrix.diagonal (fun k ↦ (σ k) ^ 2 / (nPos k : ℝ)) +
      (σ₀ ^ 2 / (n₀ : ℝ)) •
        (Matrix.allOnesMatrix (Fin K) (Fin K) : Matrix (Fin K) (Fin K) ℝ) := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [Matrix.diagonal, Matrix.allOnesMatrix_apply, add_comm]
    · simp [meanDiffCovMatrix_offDiag _ _ _ _ hjk, Matrix.diagonal, Matrix.allOnesMatrix_apply,
        hjk]
  rw [hd]; exact (Matrix.PosDef.diagonal fun k ↦ div_pos (sq_pos_of_ne_zero (hσ k))
    (Nat.cast_pos.mpr (hnPos k))).add_posSemidef (posSemidef_smul_allOnesMatrix (by positivity))

private lemma memLp_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℝ} (hMem : ∀ i, MemLp (X i) 2 P) :
    MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) 2 P := by
  simp only [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hMem i).const_mul _

/-- Unbiasedness of the empirical sample mean: $\mathbb{E}[\hat{\mu}] = \mu_0$. -/
theorem integral_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ} {μ₀ : ℝ}
    (hInt : ∀ i, Integrable (X i) P) (hMean : ∀ i, ∫ ω, X i ω ∂P = μ₀) :
    ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = μ₀ := by
  simp only [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hInt i]
  simp [hMean, Nat.cast_ne_zero.mpr hm.ne']

/-- Exact variance $\mathbb{V}[\hat{\mu}] = \sigma_0^2 / m$ of the empirical sample mean. -/
theorem variance_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ} {σ₀ : ℝ}
    (hMem : ∀ i, MemLp (X i) 2 P) (hIndep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hVar : ∀ i, Var[X i; P] = σ₀ ^ 2) :
    Var[fun ω ↦ sampleMean (fun i ↦ X i ω); P] = σ₀ ^ 2 / (m : ℝ) := by
  simp only [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  rw [variance_const_mul, variance_fun_sum hMem]
  have hinner : ∀ i : Fin m, (∑ j : Fin m, cov[X i, X j; P]) = σ₀ ^ 2 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ (hIndep hji.symm).covariance_eq_zero (hMem i)
      (hMem j)) fun hi ↦ absurd (Finset.mem_univ i) hi, covariance_self (hMem i).aemeasurable,
      hVar i]
  simp [hinner]; field_simp [Nat.cast_ne_zero.mpr hm.ne']

/-- Unbiasedness of `meanDiffEstimator`: $\mathbb{E}[\hat{\eta}_k] = \mu_k - \mu_0$. -/
theorem integral_meanDiffEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₀ K : ℕ} {nPos : Fin K → ℕ} (hn₀ : 0 < n₀)
    (hnPos : ∀ k, 0 < nPos k) {X₀ : Fin n₀ → Ω → ℝ} {X : ∀ k : Fin K, Fin (nPos k) → Ω → ℝ}
    {μ₀ : ℝ} {μ : Fin K → ℝ} (hInt₀ : ∀ i, Integrable (X₀ i) P) (hInt : ∀ k i, Integrable (X k i) P)
    (hMean₀ : ∀ i, ∫ ω, X₀ i ω ∂P = μ₀) (hMean : ∀ k i, ∫ ω, X k i ω ∂P = μ k) (k : Fin K) :
    ∫ ω, meanDiffEstimator (fun i ↦ X₀ i ω) (fun j i ↦ X j i ω) k ∂P = μ k - μ₀ := by
  have heq : (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun j i ↦ X j i ω) k) =
      fun ω ↦ sampleMean (fun i ↦ X k i ω) - sampleMean (fun i ↦ X₀ i ω) := rfl
  rw [heq, integral_sub (by simpa [sampleMean_apply, div_eq_inv_mul] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hInt k i).const_mul ((nPos k : ℝ)⁻¹))
    (by simpa [sampleMean_apply, div_eq_inv_mul] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hInt₀ i).const_mul ((n₀ : ℝ)⁻¹)),
    integral_sampleMean (hnPos k) (hInt k) (hMean k),
    integral_sampleMean hn₀ hInt₀ hMean₀]

private lemma cov_sampleMean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : ℕ} {Y₁ : Fin m₁ → Ω → ℝ} {Y₂ : Fin m₂ → Ω → ℝ}
    (hMem₁ : ∀ i, MemLp (Y₁ i) 2 P) (hMem₂ : ∀ j, MemLp (Y₂ j) 2 P)
    (hIndep : ∀ i j, Y₁ i ⟂ᵢ[P] Y₂ j) :
    cov[fun ω ↦ sampleMean (fun i ↦ Y₁ i ω),
      fun ω ↦ sampleMean (fun j ↦ Y₂ j ω); P] = 0 := by
  simp only [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum hMem₁ hMem₂]
  simp [fun i j ↦ (hIndep i j).covariance_eq_zero (hMem₁ i) (hMem₂ j)]

section MeanDiffMomentIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n₀ K : ℕ} {nPos : Fin K → ℕ} {X₀ : Fin n₀ → Ω → ℝ} {X : ∀ k : Fin K, Fin (nPos k) → Ω → ℝ}
  {σ₀ : ℝ} {σ : Fin K → ℝ}

/-- Exact covariance matrix identity $\mathrm{Cov}(\hat{\eta}_j, \hat{\eta}_k) = C_{jk}$. -/
theorem covariance_meanDiffEstimator (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (hMem₀ : ∀ i, MemLp (X₀ i) 2 P) (hMem : ∀ k i, MemLp (X k i) 2 P)
    (hIndep : iIndepFun (Sum.elim X₀ fun p : Σ k, Fin (nPos k) ↦ X p.1 p.2) P)
    (hVar₀ : ∀ i, Var[X₀ i; P] = σ₀ ^ 2) (hVar : ∀ k i, Var[X k i; P] = (σ k) ^ 2)
    (j k : Fin K) :
    cov[fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j,
      fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k; P] =
        meanDiffCovMatrix n₀ nPos σ₀ σ j k := by
  let μHat₀ : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ X₀ i ω)
  let μHat : Fin K → Ω → ℝ := fun r ω ↦ sampleMean (fun i ↦ X r i ω)
  have hM₀ := memLp_sampleMean hMem₀; have hM := fun r ↦ memLp_sampleMean (hMem r)
  have heq : ∀ r, (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun s i ↦ X s i ω) r) =
      μHat r - μHat₀ := fun _ ↦ rfl
  rw [heq j, heq k, covariance_sub_left (hM j) hM₀ ((hM k).sub hM₀),
    covariance_sub_right (hM j) (hM k) hM₀, covariance_sub_right hM₀ (hM k) hM₀,
    cov_sampleMean_zero (hMem j) hMem₀ fun a b ↦
      hIndep.indepFun (i := Sum.inr ⟨j, a⟩) (j := Sum.inl b) (by simp),
    cov_sampleMean_zero hMem₀ (hMem k) fun a b ↦
      hIndep.indepFun (i := Sum.inl a) (j := Sum.inr ⟨k, b⟩) (by simp),
    covariance_self hM₀.aemeasurable, variance_sampleMean hn₀ hMem₀
      (fun a b hab ↦ hIndep.indepFun (i := Sum.inl a) (j := Sum.inl b) (by simp [hab])) hVar₀]
  by_cases hjk : j = k
  · subst hjk; rw [covariance_self (hM j).aemeasurable, variance_sampleMean (hnPos j) (hMem j)
      (fun a b hab ↦ hIndep.indepFun (i := Sum.inr ⟨j, a⟩) (j := Sum.inr ⟨j, b⟩) (by simp [hab]))
      (hVar j), meanDiffCovMatrix_diag]; ring
  · rw [cov_sampleMean_zero (hMem j) (hMem k) fun a b ↦
      hIndep.indepFun (i := Sum.inr ⟨j, a⟩) (j := Sum.inr ⟨k, b⟩) (by simp [hjk]),
      meanDiffCovMatrix_offDiag _ _ _ _ hjk]; ring

/-- Off-diagonal covariance $\mathrm{Cov}(\hat{\eta}_j, \hat{\eta}_k) = \sigma_0^2 / n_0$. -/
theorem covariance_meanDiffEstimator_offDiag (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (hMem₀ : ∀ i, MemLp (X₀ i) 2 P) (hMem : ∀ k i, MemLp (X k i) 2 P)
    (hIndep : iIndepFun (Sum.elim X₀ fun p : Σ k, Fin (nPos k) ↦ X p.1 p.2) P)
    (hVar₀ : ∀ i, Var[X₀ i; P] = σ₀ ^ 2) (hVar : ∀ k i, Var[X k i; P] = (σ k) ^ 2)
    {j k : Fin K} (hjk : j ≠ k) :
    cov[fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j,
      fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k; P] =
        σ₀ ^ 2 / (n₀ : ℝ) := by
  rw [covariance_meanDiffEstimator hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar j k,
    meanDiffCovMatrix_offDiag _ _ _ _ hjk]

/-- Strict positivity of the induced off-diagonal covariance when $\sigma_0 \neq 0$. -/
theorem covariance_meanDiffEstimator_offDiag_pos (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (hσ₀ : σ₀ ≠ 0) (hMem₀ : ∀ i, MemLp (X₀ i) 2 P) (hMem : ∀ k i, MemLp (X k i) 2 P)
    (hIndep : iIndepFun (Sum.elim X₀ fun p : Σ k, Fin (nPos k) ↦ X p.1 p.2) P)
    (hVar₀ : ∀ i, Var[X₀ i; P] = σ₀ ^ 2) (hVar : ∀ k i, Var[X k i; P] = (σ k) ^ 2)
    {j k : Fin K} (hjk : j ≠ k) :
    0 < cov[fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j,
      fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k; P] :=
  (covariance_meanDiffEstimator_offDiag hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar hjk).symm ▸
    div_pos (sq_pos_of_ne_zero hσ₀) (Nat.cast_pos.mpr hn₀)

/-- Exact variance $\mathbb{V}[\hat{\eta}_k] = \sigma_0^2 / n_0 + \sigma_k^2 / n_k$. -/
theorem variance_meanDiffEstimator (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (hMem₀ : ∀ i, MemLp (X₀ i) 2 P) (hMem : ∀ k i, MemLp (X k i) 2 P)
    (hIndep : iIndepFun (Sum.elim X₀ fun p : Σ k, Fin (nPos k) ↦ X p.1 p.2) P)
    (hVar₀ : ∀ i, Var[X₀ i; P] = σ₀ ^ 2) (hVar : ∀ k i, Var[X k i; P] = (σ k) ^ 2) (k : Fin K) :
    Var[fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k; P] =
      σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ) := by
  have hMk : MemLp (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k) 2 P :=
    (memLp_sampleMean (hMem k)).sub (memLp_sampleMean hMem₀)
  rw [← covariance_self hMk.aemeasurable,
    covariance_meanDiffEstimator hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar k k,
    meanDiffCovMatrix_diag]

/-- Induced Pearson correlation $c_0 / (\sqrt{c_0 + d_1} \sqrt{c_0 + d_2})$. -/
noncomputable def inducedMeanDiffCorr (c₀ d₁ d₂ : ℝ) : ℝ :=
  c₀ / (Real.sqrt (c₀ + d₁) * Real.sqrt (c₀ + d₂))

theorem inducedMeanDiffCorr_def (c₀ d₁ d₂ : ℝ) :
    inducedMeanDiffCorr c₀ d₁ d₂ = c₀ / (Real.sqrt (c₀ + d₁) * Real.sqrt (c₀ + d₂)) := by rfl

@[simp] theorem inducedMeanDiffCorr_apply (c₀ d₁ d₂ : ℝ) :
    inducedMeanDiffCorr c₀ d₁ d₂ = c₀ / (Real.sqrt (c₀ + d₁) * Real.sqrt (c₀ + d₂)) := by rfl

theorem inducedMeanDiffCorr_mem_Ioo {c₀ d₁ d₂ : ℝ} (hc₀ : 0 < c₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    inducedMeanDiffCorr c₀ d₁ d₂ ∈ Set.Ioo 0 1 := by
  have hlt : c₀ < Real.sqrt (c₀ + d₁) * Real.sqrt (c₀ + d₂) := by
    calc c₀ = Real.sqrt c₀ * Real.sqrt c₀ := (Real.mul_self_sqrt hc₀.le).symm
      _ < Real.sqrt (c₀ + d₁) * Real.sqrt (c₀ + d₂) :=
        mul_lt_mul'' (Real.sqrt_lt_sqrt hc₀.le (by linarith))
          (Real.sqrt_lt_sqrt hc₀.le (by linarith))
          (Real.sqrt_pos.mpr hc₀).le (Real.sqrt_pos.mpr hc₀).le
  exact ⟨div_pos hc₀ (lt_trans hc₀ hlt), (div_lt_one (lt_trans hc₀ hlt)).mpr hlt⟩

/-- Strict monotonicity of `inducedMeanDiffCorr` in $c_0 > 0$ for fixed $d_1, d_2 > 0$. -/
theorem inducedMeanDiffCorr_strictMono_left {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    StrictMonoOn (fun c₀ ↦ inducedMeanDiffCorr c₀ d₁ d₂) (Set.Ioi 0) := by
  intro a ha b hb hab; change 0 < a at ha; change 0 < b at hb; simp only [inducedMeanDiffCorr_apply]
  have ha_pos : 0 < Real.sqrt (a + d₁) * Real.sqrt (a + d₂) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hb_pos : 0 < Real.sqrt (b + d₁) * Real.sqrt (b + d₂) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  rw [← sq_lt_sq₀ (div_nonneg ha.le ha_pos.le) (div_nonneg hb.le hb_pos.le), div_pow, div_pow,
    mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : 0 < (b - a) * (a * b * (d₁ + d₂) + (a + b) * d₁ * d₂) :=
    mul_pos (sub_pos.mpr hab) (by positivity)
  nlinarith

/-- Increasing $\sigma_0^2$ or decreasing $n_0$ strictly increases the induced correlation. -/
theorem inducedMeanDiffCorr_lt_of_var_and_sample_size {σ₀₁ σ₀₂ : ℝ} {n₀₁ n₀₂ : ℕ}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hn₀₁ : 0 < n₀₁) (hn₀ : n₀₁ ≤ n₀₂) (hσ₀₁ : 0 < σ₀₁ ^ 2) (hσ : σ₀₁ ^ 2 < σ₀₂ ^ 2) :
    inducedMeanDiffCorr (σ₀₁ ^ 2 / (n₀₂ : ℝ)) d₁ d₂ <
      inducedMeanDiffCorr (σ₀₂ ^ 2 / (n₀₁ : ℝ)) d₁ d₂ := by
  have hn₁ : (0 : ℝ) < n₀₁ := Nat.cast_pos.mpr hn₀₁
  have hle : (n₀₁ : ℝ) ≤ n₀₂ := Nat.cast_le.mpr hn₀
  exact inducedMeanDiffCorr_strictMono_left hd₁ hd₂ (div_pos hσ₀₁ (lt_of_lt_of_le hn₁ hle))
    (div_pos (lt_trans hσ₀₁ hσ) hn₁) <|
    (div_le_div_of_nonneg_left hσ₀₁.le hn₁ hle).trans_lt (div_lt_div_of_pos_right hσ hn₁)

/-- Exact Pearson correlation formula and $(0, 1)$-membership when $\sigma_0, \sigma_j, \sigma_k
\neq 0$. -/
theorem pearsonCorr_meanDiffEstimator_offDiag (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (hMem₀ : ∀ i, MemLp (X₀ i) 2 P) (hMem : ∀ k i, MemLp (X k i) 2 P)
    (hIndep : iIndepFun (Sum.elim X₀ fun p : Σ k, Fin (nPos k) ↦ X p.1 p.2) P)
    (hVar₀ : ∀ i, Var[X₀ i; P] = σ₀ ^ 2) (hVar : ∀ k i, Var[X k i; P] = (σ k) ^ 2)
    {j k : Fin K} (hjk : j ≠ k) :
    pearsonCorr (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j)
      (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k) P =
        (σ₀ ^ 2 / (n₀ : ℝ)) /
          (Real.sqrt (σ₀ ^ 2 / (n₀ : ℝ) + (σ j) ^ 2 / (nPos j : ℝ)) *
            Real.sqrt (σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ))) ∧
      (σ₀ ≠ 0 → σ j ≠ 0 → σ k ≠ 0 →
        pearsonCorr (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j)
          (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k) P ∈
            Set.Ioo 0 1) := by
  have hf : pearsonCorr (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) j)
      (fun ω ↦ meanDiffEstimator (fun i ↦ X₀ i ω) (fun r i ↦ X r i ω) k) P =
        (σ₀ ^ 2 / (n₀ : ℝ)) /
          (Real.sqrt (σ₀ ^ 2 / (n₀ : ℝ) + (σ j) ^ 2 / (nPos j : ℝ)) *
            Real.sqrt (σ₀ ^ 2 / (n₀ : ℝ) + (σ k) ^ 2 / (nPos k : ℝ))) := by
    rw [pearsonCorr_def,
      covariance_meanDiffEstimator_offDiag hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar hjk,
      variance_meanDiffEstimator hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar j,
      variance_meanDiffEstimator hn₀ hnPos hMem₀ hMem hIndep hVar₀ hVar k]
  exact ⟨hf, fun hσ₀ hσj hσk ↦ hf ▸ inducedMeanDiffCorr_mem_Ioo
    (div_pos (sq_pos_of_ne_zero hσ₀) (Nat.cast_pos.mpr hn₀))
    (div_pos (sq_pos_of_ne_zero hσj) (Nat.cast_pos.mpr (hnPos j)))
    (div_pos (sq_pos_of_ne_zero hσk) (Nat.cast_pos.mpr (hnPos k)))⟩

end MeanDiffMomentIdentities

/-- Disjoint index type for observations across the reference group and $K$ treatment groups. -/
abbrev SampleIdx (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ) : Type :=
  Fin n₀ ⊕ (Σ k : Fin K, Fin (nPos k))

private noncomputable def gaussianGroupComponent (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ)
    (μ₀ σ₀ : ℝ) (μ σ : Fin K → ℝ) : SampleIdx n₀ nPos → Measure ℝ
  | Sum.inl _ => gaussianReal μ₀ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  | Sum.inr p => gaussianReal (μ p.1) ⟨(σ p.1) ^ 2, sq_nonneg (σ p.1)⟩

/-- Canonical product Gaussian probability measure for independent observations
$x_0^l \sim \mathcal{N}(\mu_0, \sigma_0^2)$ and $x_k^i \sim \mathcal{N}(\mu_k, \sigma_k^2)$. -/
noncomputable def gaussianGroupMeasure (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ)
    (μ₀ σ₀ : ℝ) (μ σ : Fin K → ℝ) : Measure (SampleIdx n₀ nPos → ℝ) :=
  Measure.pi (gaussianGroupComponent n₀ nPos μ₀ σ₀ μ σ)

theorem gaussianGroupMeasure_def (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ)
    (μ₀ σ₀ : ℝ) (μ σ : Fin K → ℝ) :
    gaussianGroupMeasure n₀ nPos μ₀ σ₀ μ σ =
      Measure.pi fun idx ↦ match idx with
        | Sum.inl _ => gaussianReal μ₀ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
        | Sum.inr p => gaussianReal (μ p.1) ⟨(σ p.1) ^ 2, sq_nonneg (σ p.1)⟩ := by rfl

private instance instIsProbGaussianComp (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ)
    (μ₀ σ₀ : ℝ) (μ σ : Fin K → ℝ) (idx : SampleIdx n₀ nPos) :
    IsProbabilityMeasure (gaussianGroupComponent n₀ nPos μ₀ σ₀ μ σ idx) := by
  cases idx with
  | inl _ => exact instIsProbabilityMeasureGaussianReal μ₀ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  | inr p => exact instIsProbabilityMeasureGaussianReal (μ p.1) ⟨(σ p.1) ^ 2, sq_nonneg (σ p.1)⟩

private lemma pi_eval_gaussian_props {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ idx, IsProbabilityMeasure (ν idx)] (idx : ι) (m s : ℝ)
    (hν : ν idx = gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) :
    MemLp (fun ω : ι → ℝ ↦ ω idx) 2 (Measure.pi ν) ∧
      (∫ ω, ω idx ∂Measure.pi ν = m) ∧ Var[fun ω : ι → ℝ ↦ ω idx; Measure.pi ν] = s ^ 2 := by
  have hmp := measurePreserving_eval ν idx
  have hi := integral_id_gaussianReal (μ := m) (v := ⟨s ^ 2, sq_nonneg s⟩)
  have hv := variance_id_gaussianReal (μ := m) (v := ⟨s ^ 2, sq_nonneg s⟩)
  rw [← hν] at hi hv; change ∫ y : ℝ, id y ∂ν idx = m at hi; change Var[id; ν idx] = s ^ 2 at hv
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable]
    at hi
  rw [← hmp.map_eq, variance_map aemeasurable_id hmp.measurable.aemeasurable] at hv
  have hmem : MemLp id 2 (ν idx) := hν ▸ memLp_id_gaussianReal 2
  exact ⟨hmem.comp_measurePreserving hmp, hi, hv⟩

private lemma gaussianGroupMeasure_coord_props (n₀ : ℕ) {K : ℕ} (nPos : Fin K → ℕ)
    (μ₀ σ₀ : ℝ) (μ σ : Fin K → ℝ) :
    let P := gaussianGroupMeasure n₀ nPos μ₀ σ₀ μ σ
    (∀ i : Fin n₀, MemLp (fun ω ↦ ω (Sum.inl i)) 2 P ∧
      ∫ ω, ω (Sum.inl i) ∂P = μ₀ ∧ Var[fun ω ↦ ω (Sum.inl i); P] = σ₀ ^ 2) ∧
    (∀ k : Fin K, ∀ i : Fin (nPos k), MemLp (fun ω ↦ ω (Sum.inr ⟨k, i⟩)) 2 P ∧
      ∫ ω, ω (Sum.inr ⟨k, i⟩) ∂P = μ k ∧ Var[fun ω ↦ ω (Sum.inr ⟨k, i⟩); P] = (σ k) ^ 2) ∧
    iIndepFun (Sum.elim (fun (i : Fin n₀) (ω : SampleIdx n₀ nPos → ℝ) ↦ ω (Sum.inl i))
      fun (p : Σ k, Fin (nPos k)) (ω : SampleIdx n₀ nPos → ℝ) ↦ ω (Sum.inr p)) P := by
  let ν := gaussianGroupComponent n₀ nPos μ₀ σ₀ μ σ
  refine ⟨fun i ↦ pi_eval_gaussian_props ν (Sum.inl i) μ₀ σ₀ rfl,
    fun k i ↦ pi_eval_gaussian_props ν (Sum.inr ⟨k, i⟩) (μ k) (σ k) rfl, ?_⟩
  have hfun : (Sum.elim (fun (i : Fin n₀) (ω : SampleIdx n₀ nPos → ℝ) ↦ ω (Sum.inl i))
      fun (p : Σ k, Fin (nPos k)) (ω : SampleIdx n₀ nPos → ℝ) ↦ ω (Sum.inr p)) =
        fun idx ω ↦ id (ω idx) := by ext idx ω; cases idx <;> rfl
  rw [hfun]; exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Complete second-moment and correlation summary for the canonical two-treatment-group i.i.d.
Gaussian model $x_k^i \sim \mathcal{N}(\mu_k, \sigma_k^2)$ ($k \in \{0, 1, 2\}$) for arbitrary
means $\mu_k \in \mathbb{R}$ and nonzero standard deviations $\sigma_k \neq 0$. -/
theorem gaussianTwoGroup_meanDiff_summary {n₀ n₁ n₂ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {μ₀ μ₁ μ₂ σ₀ σ₁ σ₂ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    let nPos : Fin 2 → ℕ := ![n₁, n₂]
    let P := gaussianGroupMeasure n₀ nPos μ₀ σ₀ ![μ₁, μ₂] ![σ₁, σ₂]
    let ηHat : (SampleIdx n₀ nPos → ℝ) → Fin 2 → ℝ := fun ω ↦
      meanDiffEstimator (fun i ↦ ω (Sum.inl i)) (fun k i ↦ ω (Sum.inr ⟨k, i⟩))
    (∫ ω, ηHat ω 0 ∂P = μ₁ - μ₀) ∧ (∫ ω, ηHat ω 1 ∂P = μ₂ - μ₀) ∧
    (Var[fun ω ↦ ηHat ω 0; P] = σ₀ ^ 2 / (n₀ : ℝ) + σ₁ ^ 2 / (n₁ : ℝ)) ∧
    (Var[fun ω ↦ ηHat ω 1; P] = σ₀ ^ 2 / (n₀ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ)) ∧
    (cov[fun ω ↦ ηHat ω 0, fun ω ↦ ηHat ω 1; P] = σ₀ ^ 2 / (n₀ : ℝ)) ∧
    (0 < cov[fun ω ↦ ηHat ω 0, fun ω ↦ ηHat ω 1; P]) ∧
    pearsonCorr (fun ω ↦ ηHat ω 0) (fun ω ↦ ηHat ω 1) P ∈ Set.Ioo 0 1 := by
  intro nPos P ηHat
  have : IsProbabilityMeasure P := by dsimp [P, gaussianGroupMeasure]; infer_instance
  have hnPos : ∀ k : Fin 2, 0 < nPos k := fun k ↦ by fin_cases k <;> assumption
  obtain ⟨h0, hk, hIndep⟩ := gaussianGroupMeasure_coord_props n₀ nPos μ₀ σ₀ ![μ₁, μ₂] ![σ₁, σ₂]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨integral_meanDiffEstimator hn₀ hnPos (fun i ↦ (h0 i).1.integrable one_le_two)
      (fun k i ↦ (hk k i).1.integrable one_le_two) (fun i ↦ (h0 i).2.1)
      (fun k i ↦ (hk k i).2.1) 0,
    integral_meanDiffEstimator hn₀ hnPos (fun i ↦ (h0 i).1.integrable one_le_two)
      (fun k i ↦ (hk k i).1.integrable one_le_two) (fun i ↦ (h0 i).2.1)
      (fun k i ↦ (hk k i).2.1) 1,
    variance_meanDiffEstimator hn₀ hnPos (fun i ↦ (h0 i).1) (fun k i ↦ (hk k i).1)
      hIndep (fun i ↦ (h0 i).2.2) (fun k i ↦ (hk k i).2.2) 0,
    variance_meanDiffEstimator hn₀ hnPos (fun i ↦ (h0 i).1) (fun k i ↦ (hk k i).1)
      hIndep (fun i ↦ (h0 i).2.2) (fun k i ↦ (hk k i).2.2) 1,
    covariance_meanDiffEstimator_offDiag hn₀ hnPos (fun i ↦ (h0 i).1)
      (fun k i ↦ (hk k i).1) hIndep (fun i ↦ (h0 i).2.2) (fun k i ↦ (hk k i).2.2) h01,
    covariance_meanDiffEstimator_offDiag_pos hn₀ hnPos hσ₀ (fun i ↦ (h0 i).1)
      (fun k i ↦ (hk k i).1) hIndep (fun i ↦ (h0 i).2.2) (fun k i ↦ (hk k i).2.2) h01,
    (pearsonCorr_meanDiffEstimator_offDiag hn₀ hnPos (fun i ↦ (h0 i).1)
      (fun k i ↦ (hk k i).1) hIndep (fun i ↦ (h0 i).2.2) (fun k i ↦ (hk k i).2.2) h01).2
      hσ₀ hσ₁ hσ₂⟩

end SharedReferenceMeanDiff

/-! ### Part 2: GLS, OLS, and WLS Unbiasedness, Covariance, and Strict Dominance -/

section LeastSquaresComparison

/-- Exact sandwich dispersion matrix $(X^\top X)^{-1} (X^\top C X) (X^\top X)^{-1}$ of OLS. -/
noncomputable def olsDispersionMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (gramMatrix X)⁻¹ * (Xᵀ * C * X) * (gramMatrix X)⁻¹

theorem olsDispersionMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    olsDispersionMatrix C X = (gramMatrix X)⁻¹ * (Xᵀ * C * X) * (gramMatrix X)⁻¹ := by rfl

/-- Diagonal-variance weighted least squares (WLS) estimator. -/
noncomputable def wlsEstimator {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : ι → ℝ) (X : Matrix ι κ ℝ) (η : ι → ℝ) : κ → ℝ :=
  glsEstimator (Matrix.diagonal v) X η

theorem wlsEstimator_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : ι → ℝ) (X : Matrix ι κ ℝ) (η : ι → ℝ) :
    wlsEstimator v X η = glsEstimator (Matrix.diagonal v) X η := by rfl

/-- Exact sandwich dispersion matrix of WLS under true covariance $C$ and weights `v`. -/
noncomputable def wlsDispersionMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) (v : ι → ℝ) (X : Matrix ι κ ℝ) :
    Matrix κ κ ℝ :=
  glsDispersionMatrix (Matrix.diagonal v) X *
    (Xᵀ * (Matrix.diagonal v)⁻¹ * C * (Matrix.diagonal v)⁻¹ * X) *
      glsDispersionMatrix (Matrix.diagonal v) X

theorem wlsDispersionMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) (v : ι → ℝ) (X : Matrix ι κ ℝ) :
    wlsDispersionMatrix C v X = glsDispersionMatrix (Matrix.diagonal v) X *
      (Xᵀ * (Matrix.diagonal v)⁻¹ * C * (Matrix.diagonal v)⁻¹ * X) *
        glsDispersionMatrix (Matrix.diagonal v) X := by rfl

private lemma cov_mulVec_linearModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) (hLX : L * X = 1)
    (β : κ → ℝ) (Y ε : Ω → ι → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i) (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; P] = C i i') (j k : κ) :
    cov[fun ω ↦ (L *ᵥ Y ω) j, fun ω ↦ (L *ᵥ Y ω) k; P] = (L * C * Lᵀ) j k := by
  have hY_fn : ∀ ω, Y ω = X *ᵥ β + ε ω := fun ω ↦ funext fun i ↦ hY ω i
  have hLε_mem : ∀ r : κ, MemLp (fun ω ↦ (L *ᵥ ε ω) r) 2 P := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      memLp_finsetSum Finset.univ fun i _ ↦ (hε_mem i).const_mul (L r i)
  have hLY_eq : ∀ r : κ, (fun ω ↦ (L *ᵥ Y ω) r) = fun ω ↦ (L *ᵥ ε ω) r + β r := fun r ↦
    funext fun ω ↦ by
      rw [hY_fn ω, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, hLX,
        Matrix.one_mulVec, add_comm]
  have hsum : ∀ r : κ, (fun ω ↦ (L *ᵥ ε ω) r) = fun ω ↦ ∑ i : ι, L r i * ε ω i :=
    fun r ↦ funext fun ω ↦ by simp [Matrix.mulVec, dotProduct]
  rw [hLY_eq j, hLY_eq k, covariance_add_const_left ((hLε_mem j).integrable one_le_two) _,
    covariance_add_const_right ((hLε_mem k).integrable one_le_two) _, hsum j, hsum k,
    covariance_fun_sum_fun_sum (fun i ↦ (hε_mem i).const_mul (L j i))
      (fun i' ↦ (hε_mem i').const_mul (L k i'))]
  have hterm : ∀ i i' : ι,
      cov[fun ω ↦ L j i * ε ω i, fun ω ↦ L k i' * ε ω i'; P] = L j i * C i i' * L k i' :=
    fun i i' ↦ by rw [covariance_const_mul_left, covariance_const_mul_right, hε_cov i i']; ring
  simp_rw [hterm]; rw [Finset.sum_comm]; simp [Matrix.mul_apply, Finset.sum_mul]

/-- Unbiasedness of the ordinary least squares estimator in the correlated linear model. -/
theorem integral_multipleOlsEstimate_linearModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (Y ε : Ω → ι → ℝ) (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε_mean : ∀ i, ∫ ω, ε ω i ∂P = 0)
    (hX : Function.Injective X.mulVec) (j : κ) :
    ∫ ω, multipleOlsEstimate X (Y ω) j ∂P = β j := by
  classical
  have hdet := ((posDef_gramMatrix_iff_injective X).mpr hX).det_pos.ne'.isUnit
  simp_rw [fun ω ↦ show multipleOlsEstimate X (Y ω) j = glsEstimator (1 : Matrix ι ι ℝ) X (Y ω) j
    by simpa using (congr_fun (glsEstimator_smul_one one_ne_zero hdet (Y ω)) j).symm]
  exact integral_glsEstimator (1 : Matrix ι ι ℝ) X β Y ε hY hε_int hε_mean .one hX j

/-- Unbiasedness of the diagonal WLS estimator in the linear model with positive weights. -/
theorem integral_wlsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (Y ε : Ω → ι → ℝ) (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε_mean : ∀ i, ∫ ω, ε ω i ∂P = 0)
    (hX : Function.Injective X.mulVec) (j : κ) :
    ∫ ω, wlsEstimator v X (Y ω) j ∂P = β j :=
  integral_glsEstimator (Matrix.diagonal v) X β Y ε hY hε_int hε_mean (.diagonal hv) hX j

private lemma olsMatrix_sandwich {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    ((gramMatrix X)⁻¹ * Xᵀ) * C * ((gramMatrix X)⁻¹ * Xᵀ)ᵀ = olsDispersionMatrix C X := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, (gramMatrix_isSymm X).inv.eq,
    olsDispersionMatrix_def]; simp only [Matrix.mul_assoc]

private lemma wlsMatrix_sandwich {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) (v : ι → ℝ) (X : Matrix ι κ ℝ) :
    (glsDispersionMatrix (Matrix.diagonal v) X * Xᵀ * (Matrix.diagonal v)⁻¹) * C *
      (glsDispersionMatrix (Matrix.diagonal v) X * Xᵀ * (Matrix.diagonal v)⁻¹)ᵀ =
        wlsDispersionMatrix C v X := by
  have hVsymm := Matrix.isSymm_diagonal v
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hVsymm.inv.eq,
    (isSymm_glsDispersionMatrix hVsymm X).eq, wlsDispersionMatrix_def]; simp only [Matrix.mul_assoc]

/-- Exact covariance matrix of the OLS estimator under correlated errors with covariance `C`. -/
theorem cov_multipleOlsEstimate_linearModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (hX : Function.Injective X.mulVec)
    (β : κ → ℝ) (Y ε : Ω → ι → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i) (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; P] = C i i') (j k : κ) :
    cov[fun ω ↦ multipleOlsEstimate X (Y ω) j,
      fun ω ↦ multipleOlsEstimate X (Y ω) k; P] = olsDispersionMatrix C X j k := by
  have hdet := ((posDef_gramMatrix_iff_injective X).mpr hX).det_pos.ne'.isUnit
  have hLX : ((gramMatrix X)⁻¹ * Xᵀ) * X = 1 := by
    rw [Matrix.mul_assoc, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hdet]
  simp_rw [fun y ↦ show multipleOlsEstimate X y = ((gramMatrix X)⁻¹ * Xᵀ) *ᵥ y
    by rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec]]
  rw [cov_mulVec_linearModel C X ((gramMatrix X)⁻¹ * Xᵀ) hLX β Y ε hY hε_mem hε_cov j k,
    olsMatrix_sandwich]

/-- Exact sandwich covariance matrix of the WLS estimator under true observation covariance `C`. -/
theorem cov_wlsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (X : Matrix ι κ ℝ) (hX : Function.Injective X.mulVec) (β : κ → ℝ) (Y ε : Ω → ι → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i) (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; P] = C i i') (j k : κ) :
    cov[fun ω ↦ wlsEstimator v X (Y ω) j,
      fun ω ↦ wlsEstimator v X (Y ω) k; P] = wlsDispersionMatrix C v X j k := by
  let L : Matrix κ ι ℝ := glsDispersionMatrix (Matrix.diagonal v) X * Xᵀ * (Matrix.diagonal v)⁻¹
  have hLX : L * X = 1 := by
    dsimp [L]; rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← glsGramMatrix_def]
    exact glsDispersionMatrix_mul_glsGramMatrix (.diagonal hv) hX
  simp_rw [fun y ↦ show wlsEstimator v X y = L *ᵥ y by
    dsimp [L]; rw [wlsEstimator_def, glsEstimator_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]]
  rw [cov_mulVec_linearModel C X L hLX β Y ε hY hε_mem hε_cov j k, wlsMatrix_sandwich]

/-- Generalized Gauss–Markov Loewner dominance of GLS over OLS. -/
theorem posSemidef_olsDispersionMatrix_sub_glsDispersionMatrix
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    (olsDispersionMatrix C X - glsDispersionMatrix C X).PosSemidef := by
  have hdet := ((posDef_gramMatrix_iff_injective X).mpr hX).det_pos.ne'.isUnit
  have hL : ((gramMatrix X)⁻¹ * Xᵀ) * X = 1 := by
    rw [Matrix.mul_assoc, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hdet]
  rw [← olsMatrix_sandwich C X]; exact aitken_blue_cov_sub_posSemidef hC hX hL

/-- Generalized Gauss–Markov Loewner dominance of GLS over WLS for positive weights `v`. -/
theorem posSemidef_wlsDispersionMatrix_sub_glsDispersionMatrix
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    (wlsDispersionMatrix C v X - glsDispersionMatrix C X).PosSemidef := by
  have hL : (glsDispersionMatrix (Matrix.diagonal v) X * Xᵀ * (Matrix.diagonal v)⁻¹) * X = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← glsGramMatrix_def]
    exact glsDispersionMatrix_mul_glsGramMatrix (.diagonal hv) hX
  rw [← wlsMatrix_sandwich C v X]; exact aitken_blue_cov_sub_posSemidef hC hX hL

theorem injective_mulVec_replicateCol_iff {K : ℕ} {x : Fin K → ℝ} :
    Function.Injective (Matrix.replicateCol (Fin 1) x).mulVec ↔ x ≠ 0 := by
  refine ⟨fun hinj hx ↦ ?_, fun hx u v huv ↦ ?_⟩
  · subst hx
    have h01 : (0 : Fin 1 → ℝ) = fun _ ↦ 1 := hinj (by ext i; simp [Matrix.mulVec, dotProduct])
    exact absurd (congr_fun h01 0) (by norm_num)
  · obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx; ext j; fin_cases j
    exact mul_left_cancel₀ hxi (by simpa [Matrix.mulVec, dotProduct] using congr_fun huv i)

private lemma replicateCol_quad {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    ((Matrix.replicateCol (Fin 1) x)ᵀ * A * Matrix.replicateCol (Fin 1) x) 0 0 =
      x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar formula $\mathbb{V}\{\hat{\beta}_{\mathrm{cor}}\}_{0,0} = (x^\top C^{-1} x)^{-1}$. -/
theorem glsDispersionMatrix_replicateCol_apply {K : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.PosDef) {x : Fin K → ℝ} (hx : x ≠ 0) :
    glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 = (x ⬝ᵥ (C⁻¹ *ᵥ x))⁻¹ := by
  have hmul : (glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) *
      glsGramMatrix C (Matrix.replicateCol (Fin 1) x)) 0 0 = 1 := by
    rw [glsDispersionMatrix_mul_glsGramMatrix hC (injective_mulVec_replicateCol_iff.mpr hx)]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_one, glsGramMatrix_def, replicateCol_quad] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

/-- Scalar formula $\mathbb{V}\{\hat{\beta}_{\mathrm{OLS}}\}_{0,0} = (x^\top C x)/(x^\top x)^2$. -/
theorem olsDispersionMatrix_replicateCol_apply {K : ℕ}
    (C : Matrix (Fin K) (Fin K) ℝ) {x : Fin K → ℝ} (hx : x ≠ 0) :
    olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 =
      (x ⬝ᵥ (C *ᵥ x)) / (x ⬝ᵥ x) ^ 2 := by
  have hdet := ((posDef_gramMatrix_iff_injective (Matrix.replicateCol (Fin 1) x)).mpr
    (injective_mulVec_replicateCol_iff.mpr hx)).det_pos.ne'.isUnit
  have hmul : ((gramMatrix (Matrix.replicateCol (Fin 1) x))⁻¹ *
      gramMatrix (Matrix.replicateCol (Fin 1) x)) 0 0 = 1 := by
    rw [Matrix.nonsing_inv_mul _ hdet]; rfl
  have hgram : gramMatrix (Matrix.replicateCol (Fin 1) x) 0 0 = x ⬝ᵥ x := by
    simp [gramMatrix_apply, dotProduct]
  have hinv : (gramMatrix (Matrix.replicateCol (Fin 1) x))⁻¹ 0 0 = (x ⬝ᵥ x)⁻¹ := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, hgram] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hmid : ((Matrix.replicateCol (Fin 1) x)ᵀ * C * Matrix.replicateCol (Fin 1) x) 0 0 =
      x ⬝ᵥ (C *ᵥ x) := replicateCol_quad C x
  rw [olsDispersionMatrix_def, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_one, hinv, hmid]; ring

/-- Scalar Gauss–Markov variance bound $\mathbb{V}\{\hat{\beta}_{\mathrm{cor}}\}_{0,0} \le
\mathbb{V}\{\hat{\beta}_{\mathrm{OLS}}\}_{0,0}$. -/
theorem glsDispersionMatrix_replicateCol_le_olsDispersionMatrix {K : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.PosDef) {x : Fin K → ℝ} (hx : x ≠ 0) :
    glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 ≤
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 := by
  simpa [Matrix.mulVec, dotProduct] using (posSemidef_olsDispersionMatrix_sub_glsDispersionMatrix hC
    (injective_mulVec_replicateCol_iff.mpr hx)).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ 1)

/-- Sharp single-regressor strict Gauss–Markov inequality: strict variance reduction holds if and
only if $x$ is not an eigenvector of $C$. -/
theorem glsDispersionMatrix_replicateCol_lt_olsDispersionMatrix_iff {K : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.PosDef) {x : Fin K → ℝ} (hx : x ≠ 0) :
    glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 <
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 ↔
        ¬ ∃ lam : ℝ, C *ᵥ x = lam • x := by
  rw [glsDispersionMatrix_replicateCol_apply hC hx, olsDispersionMatrix_replicateCol_apply C hx]
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit
  set qxx : ℝ := x ⬝ᵥ x; set qinv : ℝ := x ⬝ᵥ (C⁻¹ *ᵥ x)
  have hqxx : 0 < qxx := not_le.mp fun hle ↦ hx (dotProduct_self_eq_zero.mp (le_antisymm hle
    (by
      have h1 := (Matrix.PosSemidef.one (n := Fin K) (R := ℝ)).dotProduct_mulVec_nonneg x
      simpa [qxx] using h1)))
  have hqinv : 0 < qinv := by simpa [qinv] using hC.inv.dotProduct_mulVec_pos hx
  set τ : ℝ := qxx / qinv; set z : Fin K → ℝ := x - τ • (C⁻¹ *ᵥ x)
  have hcross : (C⁻¹ *ᵥ x) ⬝ᵥ (C *ᵥ x) = qxx := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.isHermitian.isSymm.eq,
      Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec, dotProduct_comm]
  have hquad : z ⬝ᵥ (C *ᵥ z) = x ⬝ᵥ (C *ᵥ x) - qxx ^ 2 / qinv := by
    rw [show C *ᵥ z = C *ᵥ x - τ • x by
      simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCCinv]]
    have hexp : (x - τ • (C⁻¹ *ᵥ x)) ⬝ᵥ (C *ᵥ x - τ • x) = x ⬝ᵥ (C *ᵥ x) - τ * qxx -
        τ * ((C⁻¹ *ᵥ x) ⬝ᵥ (C *ᵥ x)) + τ ^ 2 * ((C⁻¹ *ᵥ x) ⬝ᵥ x) := by
      simp [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul]; ring
    rw [hexp, hcross, dotProduct_comm (C⁻¹ *ᵥ x) x]; dsimp [τ]; field_simp [hqinv.ne']; ring
  have hlt_iff_z : qinv⁻¹ < (x ⬝ᵥ (C *ᵥ x)) / qxx ^ 2 ↔ z ≠ 0 := by
    have h1 : qinv⁻¹ < (x ⬝ᵥ (C *ᵥ x)) / qxx ^ 2 ↔ 0 < z ⬝ᵥ (C *ᵥ z) := by
      rw [hquad, inv_eq_one_div, div_lt_div_iff₀ hqinv (sq_pos_of_pos hqxx), sub_pos,
        div_lt_iff₀ hqinv]; constructor <;> intro h <;> nlinarith
    exact h1.trans ⟨fun hz h0 ↦ by simp [h0] at hz,
      fun hz ↦ by simpa using hC.dotProduct_mulVec_pos hz⟩
  rw [hlt_iff_z, not_iff_not]; refine ⟨fun hz ↦ ⟨τ, ?_⟩, ?_⟩
  · calc C *ᵥ x = C *ᵥ (τ • (C⁻¹ *ᵥ x)) := by rw [← sub_eq_zero.mp hz]
      _ = τ • x := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec]
  · rintro ⟨lam, hlam⟩
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hx (by
      calc x = (C⁻¹ * C) *ᵥ x := by rw [hCinvC, Matrix.one_mulVec]
        _ = C⁻¹ *ᵥ (C *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by simp [hlam, h0])
    have hCinv_x : C⁻¹ *ᵥ x = lam⁻¹ • x := by
      calc C⁻¹ *ᵥ x = lam⁻¹ • (C⁻¹ *ᵥ (lam • x)) := by
            rw [Matrix.mulVec_smul, inv_smul_smul₀ hlam_ne]
        _ = lam⁻¹ • (C⁻¹ *ᵥ (C *ᵥ x)) := by rw [← hlam]
        _ = lam⁻¹ • x := by rw [Matrix.mulVec_mulVec, hCinvC, Matrix.one_mulVec]
    have hτ_eq : τ = lam := by
      have hqinv_eq : qinv = lam⁻¹ * qxx := by simp [qinv, hCinv_x, dotProduct_smul, qxx]
      dsimp [τ]; rw [hqinv_eq]; field_simp [hlam_ne, hqxx.ne']
    simp [z, hτ_eq, hCinv_x, smul_inv_smul₀ hlam_ne]

/-- Under equal treatment sample sizes and variances, any exposure vector $x$ with
$\sum_i x_i \neq 0$ and two distinct values achieves strictly smaller variance under GLS
than OLS. -/
theorem glsDispersionMatrix_lt_olsDispersionMatrix_equivariant {K : ℕ}
    {n₀ m₁ : ℕ} {σ₀ σ₁ : ℝ} (hn₀ : 0 < n₀) (hm₁ : 0 < m₁) (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0)
    {x : Fin K → ℝ} (hsum : ∑ i, x i ≠ 0) (hne : ∃ i j, x i ≠ x j) :
    let C := meanDiffCovMatrix n₀ (fun _ ↦ m₁) σ₀ (fun _ ↦ σ₁)
    glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 <
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 := by
  intro C; have hx : x ≠ 0 := fun h0 ↦ by subst h0; simp at hsum
  rw [glsDispersionMatrix_replicateCol_lt_olsDispersionMatrix_iff
    (posDef_meanDiffCovMatrix hn₀ (fun _ ↦ hm₁) (fun _ ↦ hσ₁)) hx]
  rintro ⟨lam, hlam⟩; obtain ⟨i, j, hij⟩ := hne
  set c₀ := σ₀ ^ 2 / (n₀ : ℝ); set d₁ := σ₁ ^ 2 / (m₁ : ℝ)
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ₀) (Nat.cast_ne_zero.mpr hn₀.ne')
  have hrow : ∀ r : Fin K, d₁ * x r + c₀ * (∑ s, x s) = lam * x r := fun r ↦ by
    have hmul : (C *ᵥ x) r = d₁ * x r + c₀ * (∑ s, x s) := by
      rw [Matrix.mulVec, dotProduct]
      have hsplit : ∀ s : Fin K, C r s * x s = (if r = s then d₁ * x s else 0) + c₀ * x s :=
        fun s ↦ by by_cases hrs : r = s <;>
          simp [C, hrs, meanDiffCovMatrix_diag, meanDiffCovMatrix_offDiag, c₀, d₁]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]; simp
    have hr := congr_fun hlam r; rwa [hmul] at hr
  have hdiff_ne : lam - d₁ ≠ 0 := fun hd ↦ by
    have hi := hrow i; rw [sub_eq_zero.mp hd] at hi; exact mul_ne_zero hc₀_ne hsum (by linarith)
  exact hij (mul_left_cancel₀ hdiff_ne (by linarith [hrow i, hrow j]))

/-- Concrete four-exposure numerical-simulation instantiation ($K = 4$, $n_0 = 1$, $m_1 = 10$,
$x = (1, 2, 3, 4)$): GLS has strictly smaller slope variance than OLS. -/
theorem simulation_four_exposure_gls_lt_ols {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) :
    let C := meanDiffCovMatrix 1 (fun _ : Fin 4 ↦ 10) σ₀ (fun _ : Fin 4 ↦ σ₁)
    let x : Fin 4 → ℝ := ![1, 2, 3, 4]
    glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 <
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 :=
  glsDispersionMatrix_lt_olsDispersionMatrix_equivariant Nat.one_pos (by decide) hσ₀ hσ₁
    (by simp [Fin.sum_univ_four]; norm_num) ⟨0, 1, by norm_num⟩

/-- Genuine two-group shared-reference Gaussian counterexample refuting strict inequality from
non-diagonality of $C$ alone: $C_{0,1} = 2 \neq 0$ while both GLS and OLS variances equal $7/5$. -/
theorem motivation_errata_nondiag_ols_eq_gls :
    let C := meanDiffCovMatrix 1 ![1, 1] (Real.sqrt 2) ![1, 2]
    let x : Fin 2 → ℝ := ![1, 2]
    C.PosDef ∧ C 0 1 = 2 ∧ ¬ C.IsDiag ∧
      Function.Injective (Matrix.replicateCol (Fin 1) x).mulVec ∧
      glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 = 7 / 5 ∧
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 = 7 / 5 ∧
      glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 =
        olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 := by
  intro C x
  have hC : C.PosDef := posDef_meanDiffCovMatrix Nat.one_pos
    (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> norm_num)
  have hC01 : C 0 1 = 2 := by
    dsimp [C]; rw [meanDiffCovMatrix_offDiag _ _ _ _ (by decide)]; norm_num
  have hC10 : C 1 0 = 2 := by
    dsimp [C]; rw [meanDiffCovMatrix_offDiag _ _ _ _ (by decide)]; norm_num
  have hC00 : C 0 0 = 3 := by dsimp [C]; rw [meanDiffCovMatrix_diag]; norm_num
  have hC11 : C 1 1 = 6 := by dsimp [C]; rw [meanDiffCovMatrix_diag]; norm_num
  have hNotDiag : ¬ Matrix.IsDiag C := fun hd ↦ by
    have := hd (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide); linarith
  have hx : x ≠ 0 := fun h0 ↦ by have : x 0 = 0 := congr_fun h0 0; norm_num [x] at this
  have heig : C *ᵥ x = (7 : ℝ) • x := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, hC00, hC01, hC10, hC11] <;> norm_num
  have hols : olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 = 7 / 5 := by
    rw [olsDispersionMatrix_replicateCol_apply C hx, heig]; simp [dotProduct, Fin.sum_univ_two, x]
    norm_num
  have hgls_eq_ols : glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 =
      olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 := by
    have hnlt : ¬ glsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 <
        olsDispersionMatrix C (Matrix.replicateCol (Fin 1) x) 0 0 := by
      rw [glsDispersionMatrix_replicateCol_lt_olsDispersionMatrix_iff hC hx]
      exact not_not.mpr ⟨7, heig⟩
    exact le_antisymm (glsDispersionMatrix_replicateCol_le_olsDispersionMatrix hC hx)
      (not_lt.mp hnlt)
  exact ⟨hC, hC01, hNotDiag, injective_mulVec_replicateCol_iff.mpr hx,
    hgls_eq_ols.trans hols, hols, hgls_eq_ols⟩

end LeastSquaresComparison

/-! ### Part 3: Multi-Study Random-Effects Meta-Analysis Model -/

section MetaAnalysisRandomEffects

/-- Composite random-effects covariance matrix $V + \gamma \mathbf{1}\mathbf{1}^\top$. -/
def metaRandomEffectsCov {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (γ : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := V + γ • Matrix.allOnesMatrix (Fin K) (Fin K)

theorem metaRandomEffectsCov_def {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (γ : ℝ) :
    metaRandomEffectsCov V γ = V + γ • Matrix.allOnesMatrix (Fin K) (Fin K) := by rfl

@[simp] theorem metaRandomEffectsCov_apply {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (γ : ℝ)
    (i j : Fin K) : metaRandomEffectsCov V γ i j = V i j + γ := by
  simp [metaRandomEffectsCov, Matrix.allOnesMatrix_apply]

/-- Positive definiteness of $V + \gamma \mathbf{1}\mathbf{1}^\top$ for $V \succ 0$,
$\gamma \ge 0$. -/
theorem posDef_metaRandomEffectsCov {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) {γ : ℝ} (hγ : 0 ≤ γ) : (metaRandomEffectsCov V γ).PosDef :=
  metaRandomEffectsCov_def V γ ▸ hV.add_posSemidef (posSemidef_smul_allOnesMatrix hγ)

/-- Exact composite covariance identity $\mathrm{Cov}(u + \varepsilon_j, u + \varepsilon_k) =
V_{jk} + \gamma$ for a study random effect $u$ independent of $\varepsilon$. -/
theorem covariance_add_randomEffect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {u : Ω → ℝ} {ε : Ω → Fin K → ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {γ : ℝ}
    (hu : MemLp u 2 P) (hVar_u : Var[u; P] = γ) (hε : ∀ j, MemLp (fun ω ↦ ε ω j) 2 P)
    (hCov_ε : ∀ j k, cov[fun ω ↦ ε ω j, fun ω ↦ ε ω k; P] = V j k)
    (hIndep : ∀ j, u ⟂ᵢ[P] (fun ω ↦ ε ω j)) (j k : Fin K) :
    cov[fun ω ↦ u ω + ε ω j, fun ω ↦ u ω + ε ω k; P] = metaRandomEffectsCov V γ j k := by
  have heq : ∀ r : Fin K, (fun ω ↦ u ω + ε ω r) = u + fun ω ↦ ε ω r := fun _ ↦ rfl
  rw [heq j, heq k, covariance_add_left hu (hε j) (hu.add (hε k)),
    covariance_add_right hu hu (hε k), covariance_add_right (hε j) hu (hε k),
    covariance_self hu.aemeasurable, hVar_u, (hIndep k).covariance_eq_zero hu (hε k),
    (hIndep j).symm.covariance_eq_zero (hε j) hu, hCov_ε j k, metaRandomEffectsCov_apply]; ring

/-- Canonical product-Gaussian realization of $\mathbf{1} u + \varepsilon$ combining an independent
study effect $u \sim \mathcal{N}(0, \gamma)$ with shared-reference errors. -/
theorem covariance_add_randomEffect_gaussian {n₀ K : ℕ} {nPos : Fin K → ℕ}
    (hn₀ : 0 < n₀) (hnPos : ∀ k, 0 < nPos k)
    (σ₀ : ℝ) (σ : Fin K → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (j k : Fin K) :
    let vγ : ℝ≥0 := ⟨γ, hγ⟩
    let P₀ := gaussianReal 0 vγ
    let P₁ := gaussianGroupMeasure n₀ nPos 0 σ₀ 0 σ
    let P := P₀.prod P₁
    cov[fun p : ℝ × (SampleIdx n₀ nPos → ℝ) ↦
        p.1 + meanDiffEstimator (fun i ↦ p.2 (Sum.inl i)) (fun r i ↦ p.2 (Sum.inr ⟨r, i⟩)) j,
      fun p : ℝ × (SampleIdx n₀ nPos → ℝ) ↦
        p.1 + meanDiffEstimator (fun i ↦ p.2 (Sum.inl i)) (fun r i ↦ p.2 (Sum.inr ⟨r, i⟩)) k;
          P] = metaRandomEffectsCov (meanDiffCovMatrix n₀ nPos σ₀ σ) γ j k := by
  intro vγ P₀ P₁ P
  have : IsProbabilityMeasure P₀ := instIsProbabilityMeasureGaussianReal 0 vγ
  have : IsProbabilityMeasure P₁ := by dsimp [P₁, gaussianGroupMeasure]; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  obtain ⟨h0, hk, hIndep₁⟩ := gaussianGroupMeasure_coord_props n₀ nPos 0 σ₀ 0 σ
  have hmp₁ := measurePreserving_fst (μ := P₀) (ν := P₁)
  have hmp₂ := measurePreserving_snd (μ := P₀) (ν := P₁)
  have hVar_u : Var[Prod.fst; P] = γ := by
    have hv := variance_id_gaussianReal (μ := 0) (v := vγ); change Var[id; P₀] = γ at hv
    rwa [← hmp₁.map_eq, variance_map aemeasurable_id measurable_fst.aemeasurable] at hv
  let η₁ : (SampleIdx n₀ nPos → ℝ) → Fin K → ℝ := fun ω r ↦
    meanDiffEstimator (fun i ↦ ω (Sum.inl i)) (fun s i ↦ ω (Sum.inr ⟨s, i⟩)) r
  have hη₁_mem : ∀ r, MemLp (fun ω ↦ η₁ ω r) 2 P₁ := fun r ↦
    (memLp_sampleMean fun i ↦ (hk r i).1).sub (memLp_sampleMean fun i ↦ (h0 i).1)
  have hCov_ε : ∀ r s, cov[fun p : ℝ × _ ↦ η₁ p.2 r, fun p : ℝ × _ ↦ η₁ p.2 s; P] =
      meanDiffCovMatrix n₀ nPos σ₀ σ r s := fun r s ↦ by
    have hc := covariance_meanDiffEstimator hn₀ hnPos (fun i ↦ (h0 i).1) (fun r i ↦ (hk r i).1)
      hIndep₁ (fun i ↦ (h0 i).2.2) (fun r i ↦ (hk r i).2.2) r s
    have hcomp : cov[fun p : ℝ × _ ↦ η₁ p.2 r, fun p : ℝ × _ ↦ η₁ p.2 s; P] =
        cov[(fun ω ↦ η₁ ω r) ∘ Prod.snd, (fun ω ↦ η₁ ω s) ∘ Prod.snd; P] := rfl
    rw [hcomp, ← covariance_map (hmp₂.map_eq ▸ (hη₁_mem r).aestronglyMeasurable)
      (hmp₂.map_eq ▸ (hη₁_mem s).aestronglyMeasurable) measurable_snd.aemeasurable, hmp₂.map_eq]
    exact hc
  have hMeas_η : ∀ r, Measurable (fun ω ↦ η₁ ω r) := fun r ↦ by
    simp only [η₁, meanDiffEstimator_apply]
    exact ((Finset.measurable_sum _ fun i _ ↦
      measurable_pi_apply (δ := SampleIdx n₀ nPos) (Sum.inr ⟨r, i⟩)).div_const _).sub
      ((Finset.measurable_sum _ fun i _ ↦
        measurable_pi_apply (δ := SampleIdx n₀ nPos) (Sum.inl i)).div_const _)
  exact covariance_add_randomEffect ((memLp_id_gaussianReal 2).comp_measurePreserving hmp₁)
    hVar_u (fun r ↦ (hη₁_mem r).comp_measurePreserving hmp₂) hCov_ε
    (fun r ↦ indepFun_prod measurable_id (hMeas_η r)) j k

/-- Multi-study Gaussian random-effects negative log-likelihood objective (up to constants). -/
noncomputable def metaGaussianNegLogLik {S p : ℕ} {K : Fin S → ℕ}
    (V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ) (X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ)
    (η : ∀ s, Fin (K s) → ℝ) (β : Fin p → ℝ) (γ : ℝ) : ℝ :=
  ∑ s, (1 / 2 * glsResidualSq (metaRandomEffectsCov (V s) γ) (X s) (η s) β +
    1 / 2 * Real.log (metaRandomEffectsCov (V s) γ).det)

theorem metaGaussianNegLogLik_def {S p : ℕ} {K : Fin S → ℕ}
    (V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ) (X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ)
    (η : ∀ s, Fin (K s) → ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    metaGaussianNegLogLik V X η β γ =
      ∑ s, (1 / 2 * glsResidualSq (metaRandomEffectsCov (V s) γ) (X s) (η s) β +
        1 / 2 * Real.log (metaRandomEffectsCov (V s) γ).det) := by rfl

/-- Pooled multi-study GLS fixed-effect estimator. -/
noncomputable def metaPooledGlsEstimator {S p : ℕ} {K : Fin S → ℕ}
    (V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ) (X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ)
    (η : ∀ s, Fin (K s) → ℝ) (γ : ℝ) : Fin p → ℝ :=
  (∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s))⁻¹ *ᵥ
    ∑ s, (X s)ᵀ *ᵥ ((metaRandomEffectsCov (V s) γ)⁻¹ *ᵥ η s)

theorem metaPooledGlsEstimator_def {S p : ℕ} {K : Fin S → ℕ}
    (V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ) (X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ)
    (η : ∀ s, Fin (K s) → ℝ) (γ : ℝ) :
    metaPooledGlsEstimator V X η γ =
      (∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s))⁻¹ *ᵥ
        ∑ s, (X s)ᵀ *ᵥ ((metaRandomEffectsCov (V s) γ)⁻¹ *ᵥ η s) := by rfl

/-- For a single study ($S = 1$), `metaPooledGlsEstimator` coincides with `glsEstimator`. -/
theorem metaPooledGlsEstimator_fin_one {p : ℕ} {K : Fin 1 → ℕ}
    (V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ) (X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ)
    (η : ∀ s, Fin (K s) → ℝ) (γ : ℝ) :
    metaPooledGlsEstimator V X η γ = glsEstimator (metaRandomEffectsCov (V 0) γ) (X 0) (η 0) := by
  simp [metaPooledGlsEstimator_def, glsEstimator_def, glsDispersionMatrix_def]

private lemma glsResidualSq_expand {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : (W⁻¹)ᵀ = W⁻¹) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b d : Fin p → ℝ) :
    glsResidualSq W X y (b + d) = glsResidualSq W X y b -
      2 * (d ⬝ᵥ (Xᵀ *ᵥ (W⁻¹ *ᵥ (y - X *ᵥ b)))) + d ⬝ᵥ (glsGramMatrix W X *ᵥ d) := by
  set r : Fin n → ℝ := y - X *ᵥ b
  have hsymm_dot : (X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ r) = r ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm, dotProduct_comm]
  have hcross : r ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d)) = d ⬝ᵥ (Xᵀ *ᵥ (W⁻¹ *ᵥ r)) := by
    rw [← hsymm_dot, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  have hquad : (X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d)) = d ⬝ᵥ (glsGramMatrix W X *ᵥ d) := by
    calc (X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d))
        = (d ᵥ* Xᵀ) ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d)) := by rw [Matrix.vecMul_transpose]
      _ = d ⬝ᵥ (Xᵀ *ᵥ (W⁻¹ *ᵥ (X *ᵥ d))) := by rw [← Matrix.dotProduct_mulVec]
      _ = d ⬝ᵥ (glsGramMatrix W X *ᵥ d) := by
        simp [glsGramMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [glsResidualSq_def, glsResidualSq_def,
    show y - X *ᵥ (b + d) = r - X *ᵥ d by ext i; simp [r, Matrix.mulVec_add]; ring]
  have hexp : (r - X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ (r - X *ᵥ d)) = r ⬝ᵥ (W⁻¹ *ᵥ r) - (X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ r) -
      (r ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d)) - (X *ᵥ d) ⬝ᵥ (W⁻¹ *ᵥ (X *ᵥ d))) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hexp, hsymm_dot, hcross, hquad]; ring

/-- Exact quadratic decomposition of `metaGaussianNegLogLik` around `metaPooledGlsEstimator`. -/
theorem metaGaussianNegLogLik_eq_add_quadForm {S p : ℕ} {K : Fin S → ℕ}
    {V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ} {X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ}
    (η : ∀ s, Fin (K s) → ℝ) (β : Fin p → ℝ) {γ : ℝ} (hV : ∀ s, (V s).PosDef) (hγ : 0 ≤ γ)
    (hG : (∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s)).PosDef) :
    let βHat := metaPooledGlsEstimator V X η γ
    let G := ∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s)
    metaGaussianNegLogLik V X η β γ =
      metaGaussianNegLogLik V X η βHat γ + 1 / 2 * ((β - βHat) ⬝ᵥ (G *ᵥ (β - βHat))) := by
  intro βHat G
  let W : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ := fun s ↦ metaRandomEffectsCov (V s) γ
  let d : Fin p → ℝ := β - βHat
  have hnorm : G *ᵥ βHat = ∑ s, (X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ η s) := by
    change G *ᵥ (G⁻¹ *ᵥ ∑ s, (X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ η s)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have horth : (∑ s : Fin S, d ⬝ᵥ ((X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ (η s - X s *ᵥ βHat)))) = 0 := by
    rw [← dotProduct_sum, show (∑ s : Fin S, (X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ (η s - X s *ᵥ βHat))) = 0 by
      have hs : ∀ s : Fin S, (X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ (η s - X s *ᵥ βHat)) =
          (X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ η s) - glsGramMatrix (W s) (X s) *ᵥ βHat := fun s ↦ by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, glsGramMatrix_def, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp_rw [hs, Finset.sum_sub_distrib, ← Matrix.sum_mulVec]; exact sub_eq_zero.mpr hnorm.symm,
      dotProduct_zero]
  have hterm : ∀ s : Fin S, 1 / 2 * glsResidualSq (W s) (X s) (η s) β +
      1 / 2 * Real.log (W s).det = (1 / 2 * glsResidualSq (W s) (X s) (η s) βHat +
        1 / 2 * Real.log (W s).det) - d ⬝ᵥ ((X s)ᵀ *ᵥ ((W s)⁻¹ *ᵥ (η s - X s *ᵥ βHat))) +
        1 / 2 * (d ⬝ᵥ (glsGramMatrix (W s) (X s) *ᵥ d)) := fun s ↦ by
    have hβ : β = βHat + d := by simp [d]
    rw [hβ, glsResidualSq_expand ((posDef_metaRandomEffectsCov (hV s) hγ).inv.isHermitian.isSymm.eq)
      (X s) (η s) βHat d]; ring
  rw [metaGaussianNegLogLik_def, metaGaussianNegLogLik_def]
  change (∑ s : Fin S, (1 / 2 * glsResidualSq (W s) (X s) (η s) β + 1 / 2 * Real.log (W s).det)) =
    ∑ s : Fin S, (1 / 2 * glsResidualSq (W s) (X s) (η s) βHat + 1 / 2 * Real.log (W s).det) +
      1 / 2 * (d ⬝ᵥ (G *ᵥ d))
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, horth,
    ← dotProduct_sum, ← Matrix.sum_mulVec, sub_zero]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Unique global minimization of `metaGaussianNegLogLik` at `metaPooledGlsEstimator`. -/
theorem isMinOn_metaGaussianNegLogLik_iff {S p : ℕ} {K : Fin S → ℕ}
    {V : ∀ s, Matrix (Fin (K s)) (Fin (K s)) ℝ} {X : ∀ s, Matrix (Fin (K s)) (Fin p) ℝ}
    (η : ∀ s, Fin (K s) → ℝ) {γ : ℝ} (hV : ∀ s, (V s).PosDef) (hγ : 0 ≤ γ)
    (hG : (∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s)).PosDef) (β : Fin p → ℝ) :
    IsMinOn (fun b ↦ metaGaussianNegLogLik V X η b γ) Set.univ β ↔
      β = metaPooledGlsEstimator V X η γ := by
  let βHat := metaPooledGlsEstimator V X η γ
  let G := ∑ s, glsGramMatrix (metaRandomEffectsCov (V s) γ) (X s)
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun b _ ↦ ?_⟩
  · have hle := hmin (Set.mem_univ βHat)
    change metaGaussianNegLogLik V X η β γ ≤ metaGaussianNegLogLik V X η βHat γ at hle
    rw [metaGaussianNegLogLik_eq_add_quadForm η β hV hγ hG] at hle
    by_contra hne
    have hpos : 0 < (β - βHat) ⬝ᵥ (G *ᵥ (β - βHat)) := by
      simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · change metaGaussianNegLogLik V X η βHat γ ≤ metaGaussianNegLogLik V X η b γ
    rw [metaGaussianNegLogLik_eq_add_quadForm η b hV hγ hG]
    have hnn : 0 ≤ (b - βHat) ⬝ᵥ (G *ᵥ (b - βHat)) := by
      simpa using hG.posSemidef.dotProduct_mulVec_nonneg (b - βHat)
    linarith

/-- Concrete single-study ($S = 1$, $K = 2$) counterexample showing that omitting the matrix
inverse on $(V_s + \gamma\mathbf{1}\mathbf{1}^\top)$ changes the $\beta$-minimizer ($5/13 \neq
4/5$). -/
theorem motivation_errata_uninverted_meta_objective :
    let V := meanDiffCovMatrix 2 ![2, 1] (Real.sqrt 2) ![Real.sqrt 2, 2]
    let γ : ℝ := 1
    let W := metaRandomEffectsCov V γ
    let X := Matrix.replicateCol (Fin 1) (![1, 1] : Fin 2 → ℝ)
    let η : Fin 2 → ℝ := ![1, 0]
    let uninvObj : (Fin 1 → ℝ) → ℝ := fun β ↦
      (X *ᵥ β - η) ⬝ᵥ (W *ᵥ (X *ᵥ β - η)) + 1 / 2 * Real.log W.det
    V.PosDef ∧ 0 < γ ∧ Function.Injective X.mulVec ∧ glsEstimator W X η 0 = 4 / 5 ∧
      IsMinOn uninvObj Set.univ (fun _ ↦ 5 / 13) ∧
      ¬ IsMinOn uninvObj Set.univ (glsEstimator W X η) := by
  intro V γ W X η uninvObj
  have hV : V.PosDef := posDef_meanDiffCovMatrix (by decide)
    (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> norm_num)
  have hW : W.PosDef := posDef_metaRandomEffectsCov hV (by norm_num [γ])
  have hW00 : W 0 0 = 3 := by simp [W, V, γ]; norm_num
  have hW01 : W 0 1 = 2 := by
    dsimp [W, V, γ]; rw [metaRandomEffectsCov_apply, meanDiffCovMatrix_offDiag _ _ _ _ (by decide)]
    norm_num
  have hW10 : W 1 0 = 2 := by
    dsimp [W, V, γ]; rw [metaRandomEffectsCov_apply, meanDiffCovMatrix_offDiag _ _ _ _ (by decide)]
    norm_num
  have hW11 : W 1 1 = 6 := by simp [W, V, γ]; norm_num
  have hW_mul : ∀ a b : ℝ, W *ᵥ ![a, b] = ![3 * a + 2 * b, 2 * a + 6 * b] := fun a b ↦ by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hW00, hW01, hW10, hW11]
  have hWinvC : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul _ hW.det_pos.ne'.isUnit
  have hWinv11 : W⁻¹ *ᵥ ![1, 1] = ![2 / 7, 1 / 14] := by
    have hmul : W *ᵥ ![2 / 7, 1 / 14] = ![1, 1] := by rw [hW_mul]; ext i; fin_cases i <;> norm_num
    rw [← hmul, Matrix.mulVec_mulVec, hWinvC, Matrix.one_mulVec]
  have hWinv10 : W⁻¹ *ᵥ ![1, 0] = ![3 / 7, -1 / 7] := by
    have hmul : W *ᵥ ![3 / 7, -1 / 7] = ![1, 0] := by rw [hW_mul]; ext i; fin_cases i <;> norm_num
    rw [← hmul, Matrix.mulVec_mulVec, hWinvC, Matrix.one_mulVec]
  have h11 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have : (![1, 1] : Fin 2 → ℝ) 0 = 0 := congr_fun h0 0; norm_num at this
  have hgls : glsEstimator W X η 0 = 4 / 5 := by
    have hdisp : glsDispersionMatrix W X 0 0 = 14 / 5 := by
      rw [glsDispersionMatrix_replicateCol_apply hW h11, hWinv11]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hXeta : (Xᵀ *ᵥ (W⁻¹ *ᵥ η)) 0 = 2 / 7 := by
      change (Xᵀ *ᵥ (W⁻¹ *ᵥ ![1, 0])) 0 = 2 / 7
      rw [hWinv10]; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [glsEstimator_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    change glsDispersionMatrix W X 0 0 * (Xᵀ *ᵥ (W⁻¹ *ᵥ η)) 0 = 4 / 5; rw [hdisp, hXeta]; norm_num
  have huninv_eval : ∀ β : Fin 1 → ℝ,
      uninvObj β = 13 * (β 0 - 5 / 13) ^ 2 + 14 / 13 + 1 / 2 * Real.log W.det := fun β ↦ by
    have hdiff : X *ᵥ β - η = ![β 0 - 1, β 0] := by
      ext i; fin_cases i <;> simp [X, η, Matrix.mulVec, dotProduct]
    dsimp [uninvObj]; rw [hdiff, hW_mul]; simp [dotProduct, Fin.sum_univ_two]; ring
  have hmin : IsMinOn uninvObj Set.univ (fun _ ↦ 5 / 13) := fun b _ ↦ by
    change uninvObj (fun _ ↦ 5 / 13) ≤ uninvObj b
    rw [huninv_eval b, huninv_eval (fun _ ↦ 5 / 13)]; linarith [sq_nonneg (b 0 - 5 / 13)]
  have hnotmin : ¬ IsMinOn uninvObj Set.univ (glsEstimator W X η) := fun hm ↦ by
    have hle := hm (Set.mem_univ (fun _ : Fin 1 ↦ (5 / 13 : ℝ)))
    change uninvObj (glsEstimator W X η) ≤ uninvObj (fun _ ↦ 5 / 13) at hle
    rw [huninv_eval (glsEstimator W X η), huninv_eval (fun _ ↦ 5 / 13), hgls] at hle
    norm_num at hle
  exact ⟨hV, by norm_num [γ], injective_mulVec_replicateCol_iff.mpr h11, hgls, hmin, hnotmin⟩

end MetaAnalysisRandomEffects

end Papers.arxiv_2404_11678
