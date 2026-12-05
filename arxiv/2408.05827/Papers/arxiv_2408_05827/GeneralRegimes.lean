module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biao Chen, Joshua Kortje, "Divergence
   Maximizing Linear Projection for Supervised Dimension Reduction", arXiv:2408.05827,
   https://arxiv.org/abs/2408.05827, DOI: https://doi.org/10.1109/tit.2025.3528340. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LQFactorization
public import Papers.arxiv_2408_05827.Defs

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# General-Regime Linear Projections and Channel Data Processing (`arxiv-2408.05827`)

Formalization of Section 5 (Large-`μ` and Small-`μ` regimes, Algorithms 1 and 2, additivity
theorem, regime selection rule of thumb) and Section 7.1 (linear Gaussian channel data
processing inequality) of Chen and Kortje, *Divergence Maximizing Linear Projection for
Supervised Dimension Reduction* (`arXiv:2408.05827`, DOI `10.1109/tit.2025.3528340`), under
standard Lean axioms on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2408_05827.toReal_klDiv_split`,
  `Papers.arxiv_2408_05827.kldCovTerm_self`: KLD decomposition `D_μ + D_Σ` and vanishing of
  `D_Σ` for equal covariances.
* `Papers.arxiv_2408_05827.kldMeanTerm_projected_eq_of_mem_range`,
  `Papers.arxiv_2408_05827.alg1Matrix_rank1_kldMeanTerm_eq`,
  `Papers.arxiv_2408_05827.alg1Matrix_kldMeanTerm_eq`,
  `Papers.arxiv_2408_05827.alg1Matrix_row_succ_isPencilEigenpair`,
  `Papers.arxiv_2408_05827.alg1Matrix_d3_r2_nonvacuous_witness`: Algorithm 1 mean-term
  preservation, rank-1 LDA recovery, generalized eigenvector rows ordered by descending `gFun`,
  LQ orthonormalization, and a `d = 3, r = 2` non-vacuity witness.
* `Papers.arxiv_2408_05827.toReal_klDiv_eq_sum_univariate`,
  `Papers.arxiv_2408_05827.toReal_klDiv_whitened_proj_eigenvectorBasis`: additivity theorem
  decomposing multivariate Gaussian KLD into `d` univariate whitened-eigenvector KLDs.
* `Papers.arxiv_2408_05827.toReal_klDiv_gaussianReal_whitened_eq_alg2CompScore`,
  `Papers.arxiv_2408_05827.isUnitaryRows_alg2Matrix`,
  `Papers.arxiv_2408_05827.projectedGaussian_alg2Matrix_zero_one`,
  `Papers.arxiv_2408_05827.toReal_klDiv_projectedGaussian_alg2Matrix`,
  `Papers.arxiv_2408_05827.alg2CompScore_same_mean`,
  `Papers.arxiv_2408_05827.toReal_klDiv_projectedGaussian_alg2Matrix_same_mean`: Algorithm 2
  component scores, unitary-row isotropic preservation, achieved projected KLD, full recovery at
  `r = d`, equal-covariance specialization, and equal-mean reduction to Lemma 3.
* `Papers.arxiv_2408_05827.kldMeanTerm_ge_inv_card_toReal_klDiv_iff`: regime selection rule
  of thumb comparing `D_μ` with `(r - 1)⁻¹ * D_Σ`.
* `Papers.arxiv_2408_05827.HasLaw.linearGaussianChannel`,
  `Papers.arxiv_2408_05827.klDiv_channel_dpi`: linear Gaussian channel laws and KLD data
  processing chain `D_y ≤ D_x ≤ D_s`.

## Source correspondence

* `arxiv.tex`: `\label{eq:kldmu}`,
  Algorithm 1 (Section 5.1), Algorithm 2
  (Section 5.2), Section 5.3 rule of thumb, `\label{eq:KLDy}` (Section 7.1).

## Formalization Notes

None.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set PaperLib
open scoped ENNReal NNReal Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2408_05827

/-! ### 1. Section 5.1: The Large-`μ` Regime and Algorithm 1 -/

section LargeMuRegime

private lemma isUnit_det_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit S.det :=
  isUnit_iff_ne_zero.mpr hS.det_pos.ne'

/-- Splitting the multivariate Gaussian KLD into the mean-separation term `kldMeanTerm` and the
covariance-separation term `kldCovTerm` (`eq:kldmu`, `eq:kldSigma`). -/
theorem toReal_klDiv_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal =
      kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂ := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂,
    kldMeanTerm_add_kldCovTerm]

/-- Extended-nonnegative split of multivariate Gaussian KLD into `kldMeanTerm + kldCovTerm`. -/
theorem klDiv_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ENNReal.ofReal (kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂) := by
  rw [InformationTheory.klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂,
    kldMeanTerm_add_kldCovTerm]

/-- For equal positive-definite covariance matrices `S₁ = S₂ = S`, the covariance contribution
`kldCovTerm S S` vanishes identically. -/
theorem kldCovTerm_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    kldCovTerm S S = 0 := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_posDef hS)
  rw [kldCovTerm_def, div_self hS.det_pos.ne', Real.log_one, hinv, Matrix.trace_one]
  ring

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

private lemma ofLp_toEuclideanLin_eq_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp :=
  rfl

/-- Any linear projection `A : Matrix κ ι ℝ` whose range of `Aᵀ` contains `S₂⁻¹ (μ₂ - μ₁)` and
for which `A S₂ Aᵀ` is positive definite preserves `kldMeanTerm` completely. -/
theorem kldMeanTerm_projected_eq_of_mem_range {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef)
    {A : Matrix κ ι ℝ} (hAS₂ : (A * S₂ * Aᵀ).PosDef)
    {c : κ → ℝ} (hc : S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp = Aᵀ *ᵥ c) :
    kldMeanTerm (A.toEuclideanLin μ₁) (A.toEuclideanLin μ₂) (A * S₂ * Aᵀ) =
      kldMeanTerm μ₁ μ₂ S₂ := by
  have hμ : (μ₂ - μ₁).ofLp = S₂ *ᵥ (Aᵀ *ᵥ c) := by
    calc (μ₂ - μ₁).ofLp = (S₂ * S₂⁻¹) *ᵥ (μ₂ - μ₁).ofLp := by
          rw [Matrix.mul_nonsing_inv S₂ (isUnit_det_of_posDef hS₂), Matrix.one_mulVec]
      _ = S₂ *ᵥ (S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = S₂ *ᵥ (Aᵀ *ᵥ c) := by rw [hc]
  have hAμ : (A.toEuclideanLin (μ₂ - μ₁)).ofLp = (A * S₂ * Aᵀ) *ᵥ c := by
    rw [ofLp_toEuclideanLin_eq_mulVec, hμ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hinvAμ : (A * S₂ * Aᵀ)⁻¹ *ᵥ (A.toEuclideanLin (μ₂ - μ₁)).ofLp = c := by
    rw [hAμ, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (A * S₂ * Aᵀ) (isUnit_det_of_posDef hAS₂), Matrix.one_mulVec]
  rw [kldMeanTerm_def, kldMeanTerm_def, ← map_sub, inner_toEuclideanLin_eq_dotProduct,
    hinvAμ, ofLp_toEuclideanLin_eq_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    ← hc, ← inner_toEuclideanLin_eq_dotProduct]

/-- For positive-definite `S₂`, `alg1Matrix * S₂ * (alg1Matrix)ᵀ` is positive definite if and
only if `alg1Matrix` has full row rank `r`. -/
theorem alg1Matrix_mul_posDef_iff_rank_eq {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
      (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ).PosDef ↔
      (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).rank = r := by
  simpa only [Fintype.card_fin] using
    hS₂.mul_mul_transpose_same_iff_rank_eq_card (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂)

/-- **Algorithm 1 retention of `D_μ`**: for `0 < r ≤ d`, whenever `alg1Matrix` has full row rank
(equivalently `(A * S₂ * Aᵀ).PosDef`), projecting along `alg1Matrix` preserves `kldMeanTerm`
completely. -/
theorem alg1Matrix_kldMeanTerm_eq {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hPos : (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
      (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ).PosDef) :
    kldMeanTerm ((alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₁)
      ((alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₂)
      (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
        (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ) =
      kldMeanTerm μ₁ μ₂ S₂ := by
  set A := alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  have hc : S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp = Aᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ) := by
    rw [Matrix.mulVec_single_one]
    change S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp = fun j ↦ Aᵀ j ⟨0, hr⟩
    ext j
    have hrow := congrFun (alg1Matrix_row_zero hr hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂) j
    exact hrow.symm
  exact kldMeanTerm_projected_eq_of_mem_range μ₁ μ₂ hS₂ hPos hc

/-- For `r = 1` and distinct means `μ₁ ≠ μ₂`, the `1 × 1` projected covariance of Algorithm 1
is automatically positive definite. -/
theorem alg1Matrix_rank1_posDef {d : ℕ} (hd : 1 ≤ d)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ : μ₁ ≠ μ₂)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
      (alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ).PosDef := by
  set A := alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  set a₁ : Fin d → ℝ := S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp
  have ha₁ : a₁ ≠ 0 := by
    intro h0
    have hdiff : (μ₂ - μ₁).ofLp = 0 := by
      calc (μ₂ - μ₁).ofLp = (S₂ * S₂⁻¹) *ᵥ (μ₂ - μ₁).ofLp := by
            rw [Matrix.mul_nonsing_inv S₂ (isUnit_det_of_posDef hS₂), Matrix.one_mulVec]
        _ = S₂ *ᵥ a₁ := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hμ (sub_eq_zero.mp (WithLp.ofLp_injective 2 hdiff)).symm
  have hrow0 : A 0 = a₁ := alg1Matrix_row_zero (by omega) hd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  have hinj : Function.Injective A.vecMul := fun x y hxy ↦ by
    have h0 : x ᵥ* A = x 0 • a₁ := by ext j; simp [Matrix.vecMul, dotProduct, hrow0]
    have h1 : y ᵥ* A = y 0 • a₁ := by ext j; simp [Matrix.vecMul, dotProduct, hrow0]
    dsimp only at hxy
    have hsub : (x 0 - y 0) • a₁ = 0 := by rw [sub_smul, ← h0, ← h1, hxy, sub_self]
    rcases smul_eq_zero.mp hsub with hxy0 | ha0
    · ext i; fin_cases i; exact sub_eq_zero.mp hxy0
    · exact absurd ha0 ha₁
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₂.mul_mul_conjTranspose_same hinj

/-- For `r = 1` and distinct means `μ₁ ≠ μ₂`, Algorithm 1 preserves `kldMeanTerm`
unconditionally. -/
theorem alg1Matrix_rank1_kldMeanTerm_eq {d : ℕ} (hd : 1 ≤ d)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ : μ₁ ≠ μ₂)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    kldMeanTerm ((alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₁)
      ((alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₂)
      (alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
        (alg1Matrix hd μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ) =
      kldMeanTerm μ₁ μ₂ S₂ :=
  alg1Matrix_kldMeanTerm_eq (by omega) hd μ₁ μ₂ hS₁ hS₂
    (alg1Matrix_rank1_posDef hd hμ hS₁ hS₂)

/-- For equal covariance `S₁ = S₂ = S` and distinct means `μ₁ ≠ μ₂`, the `r = 1` Algorithm 1
projection coincides with two-class LDA along `S⁻¹ (μ₂ - μ₁)` and preserves the entire KLD. -/
theorem klDiv_projectedGaussian_alg1Matrix_rank1_same_cov {d : ℕ} (hd : 1 ≤ d)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    klDiv (projectedGaussian (alg1Matrix hd μ₁ μ₂ S S hS hS) μ₁ S)
      (projectedGaussian (alg1Matrix hd μ₁ μ₂ S S hS hS) μ₂ S) =
      klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  set A := alg1Matrix hd μ₁ μ₂ S S hS hS
  have hASA : (A * S * Aᵀ).PosDef := alg1Matrix_rank1_posDef hd hμ hS hS
  rw [projectedGaussian_eq A μ₁ hS.posSemidef, projectedGaussian_eq A μ₂ hS.posSemidef,
    InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hASA,
    InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hS,
    ← kldMeanTerm_def, ← kldMeanTerm_def, alg1Matrix_rank1_kldMeanTerm_eq hd hμ hS hS]

/-- Real-valued version of `klDiv_projectedGaussian_alg1Matrix_rank1_same_cov`. -/
theorem toReal_klDiv_projectedGaussian_alg1Matrix_rank1_same_cov {d : ℕ} (hd : 1 ≤ d)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (klDiv (projectedGaussian (alg1Matrix hd μ₁ μ₂ S S hS hS) μ₁ S)
      (projectedGaussian (alg1Matrix hd μ₁ μ₂ S S hS hS) μ₂ S)).toReal =
      (klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal := by
  rw [klDiv_projectedGaussian_alg1Matrix_rank1_same_cov hd hμ hS]

/-- Rows `1 .. r - 1` of `alg1Matrix` are generalized eigenvectors of the matrix pencil
`(S₂, S₁)` corresponding to the eigenvalues selected by descending `gFun`. -/
theorem alg1Matrix_row_succ_isPencilEigenpair {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin r) (hi : 0 < (i : ℕ)) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let idx : Fin d := perm ⟨i.1 - 1, by omega⟩
    Matrix.IsPencilEigenpair S₂ S₁ (hW.eigenvalues idx)
      (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ i) := by
  intro hW perm idx
  set W := Matrix.posDefInvSqrt S₁
  set C := Matrix.covSqrt S₁
  set u := hW.eigenvectorBasis idx
  have hrow : alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ i = W *ᵥ u.ofLp := by
    ext j; simp [alg1Matrix_apply, Nat.ne_of_gt hi, perm, idx, W, u]
  rw [hrow, Matrix.isPencilEigenpair_iff]
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := WithLp.ofLp_injective 2 h0
    have hnorm : ‖u‖ = 1 := hW.eigenvectorBasis.orthonormal.1 idx
    rw [hu0, norm_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨fun h0 ↦ hu_ne ?_, ?_⟩
  · rw [← Matrix.one_mulVec u.ofLp, ← hS₁.covSqrt_mul_posDefInvSqrt, ← Matrix.mulVec_mulVec]
    change S₁.covSqrt *ᵥ (W *ᵥ u.ofLp) = 0
    rw [h0, Matrix.mulVec_zero]
  · have heig : (W * S₂ * W) *ᵥ u.ofLp = hW.eigenvalues idx • u.ofLp := by
      change (Matrix.posDefInvSqrt S₁ * S₂ * Matrix.posDefInvSqrt S₁) *ᵥ
        (hW.eigenvectorBasis idx).ofLp =
        hW.eigenvalues idx • (hW.eigenvectorBasis idx).ofLp
      rw [← whitenedCov_def]
      simpa only [RCLike.real_smul_eq_coe_smul] using hW.mulVec_eigenvectorBasis idx
    have hCW : C * W = 1 := hS₁.covSqrt_mul_posDefInvSqrt
    have hS₂_eq : S₂ *ᵥ (W *ᵥ u.ofLp) = C *ᵥ (hW.eigenvalues idx • u.ofLp) := by
      calc S₂ *ᵥ (W *ᵥ u.ofLp) = (C * W) *ᵥ (S₂ *ᵥ (W *ᵥ u.ofLp)) := by
            rw [hCW, Matrix.one_mulVec]
        _ = C *ᵥ ((W * S₂ * W) *ᵥ u.ofLp) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = C *ᵥ (hW.eigenvalues idx • u.ofLp) := by rw [heig]
    have hS₁_eq : S₁ *ᵥ (W *ᵥ u.ofLp) = C *ᵥ u.ofLp := by
      calc S₁ *ᵥ (W *ᵥ u.ofLp) = ((C * C) * W) *ᵥ u.ofLp := by
            rw [hS₁.posSemidef.covSqrt_mul_self, Matrix.mulVec_mulVec]
        _ = C *ᵥ ((C * W) *ᵥ u.ofLp) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = C *ᵥ u.ofLp := by rw [hCW, Matrix.one_mulVec]
    rw [hS₂_eq, hS₁_eq, Matrix.mulVec_smul]

/-- The generalized eigenvalues associated with rows `1 .. r - 1` of `alg1Matrix` are ordered
by descending `gFun`. -/
theorem alg1Matrix_row_succ_gFun_antitone {d r : ℕ} (hrd : r ≤ d)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {i j : Fin r} (hij : i ≤ j) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    gFun (hW.eigenvalues (perm ⟨j.1 - 1, by omega⟩)) ≤
      gFun (hW.eigenvalues (perm ⟨i.1 - 1, by omega⟩)) := by
  intro hW perm
  exact antitone_comp_descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij 1))

/-- Every eigenvalue selected by rows `1 .. r - 1` of `alg1Matrix` achieves a `gFun` value at
least as large as any unselected eigenvalue of `whitenedCov S₁ S₂`. -/
theorem alg1Matrix_row_succ_gFun_ge_unselected {d r : ℕ} (hrd : r ≤ d)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (i : Fin r) (k : Fin d)
    (hk : k ∉ Set.range fun m : Fin (r - 1) ↦
      descOrderPerm (fun j : Fin d ↦
        gFun ((isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues j))
        ⟨m.1, by omega⟩) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun j : Fin d ↦ gFun (hW.eigenvalues j))
    gFun (hW.eigenvalues k) ≤ gFun (hW.eigenvalues (perm ⟨i.1 - 1, by omega⟩)) := by
  intro hW perm
  let m := perm.symm k
  have hm : r - 1 ≤ m.1 := by
    by_contra! hlt
    exact hk ⟨⟨m.1, hlt⟩, by simp [m, perm]⟩
  have hm' : r - 1 ≤ (m : ℕ) := hm
  have hi' : (i : ℕ) < r := i.2
  have hle : (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le i.2 hrd)⟩ : Fin d) ≤
      m :=
    Fin.mk_le_mk.mpr (le_trans (Nat.sub_le_sub_right hi'.le 1) hm')
  have hanti := antitone_comp_descOrderPerm (fun j : Fin d ↦ gFun (hW.eigenvalues j)) hle
  simpa [m, perm] using hanti

/-- LQ/QR orthonormalization of Algorithm 1 (Section 5.1): whenever `alg1Matrix` has full row
rank `r`, there exists a matrix `Q` with orthonormal rows (`Q.IsUnitaryRows`) spanning the
same row space that achieves the exact same projected KLD. -/
theorem alg1Matrix_exists_isUnitaryRows_of_rank_eq {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hrank : (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).rank = r) :
    ∃ Q : Matrix (Fin r) (Fin d) ℝ, Q.IsUnitaryRows ∧
      klDiv (projectedGaussian Q μ₁ S₁) (projectedGaussian Q μ₂ S₂) =
        klDiv (projectedGaussian (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂) μ₁ S₁)
          (projectedGaussian (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂) μ₂ S₂) := by
  set A := alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  obtain ⟨L₁, Q₁, _, _, _, hLunit, hQ₁, _, _, _, hAQ, _⟩ :=
    Matrix.exists_full_row_rank_lq_factorization hrd hrank
  refine ⟨Q₁, hQ₁, ?_⟩
  have hdetL : IsUnit L₁.det := (Matrix.isUnit_iff_isUnit_det L₁).mp hLunit
  have hAL : ∀ μ S, projectedGaussian A μ S =
      (projectedGaussian Q₁ μ S).map L₁.toEuclideanLin := fun μ S ↦ by
    rw [projectedGaussian_def, projectedGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x
    simp only [Function.comp_apply, hAQ, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hQL : ∀ μ S, projectedGaussian Q₁ μ S =
      (projectedGaussian A μ S).map L₁⁻¹.toEuclideanLin := fun μ S ↦ by
    rw [hAL μ S, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : L₁⁻¹.toEuclideanLin ∘ L₁.toEuclideanLin = id := by
      funext x
      simp only [Function.comp_apply, id_eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul L₁ hdetL, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hid, Measure.map_id]
  have hfin : ∀ M : Matrix (Fin r) (Fin d) ℝ, ∀ μ S,
      IsFiniteMeasure (projectedGaussian M μ S) := fun M μ S ↦ by
    rw [projectedGaussian_def]; infer_instance
  have := hfin A μ₁ S₁; have := hfin A μ₂ S₂; have := hfin Q₁ μ₁ S₁; have := hfin Q₁ μ₂ S₂
  refine le_antisymm ?_ ?_
  · rw [hQL μ₁ S₁, hQL μ₂ S₂]
    exact klDiv_map_le (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂) (by fun_prop)
  · rw [hAL μ₁ S₁, hAL μ₂ S₂]
    exact klDiv_map_le (projectedGaussian Q₁ μ₁ S₁) (projectedGaussian Q₁ μ₂ S₂) (by fun_prop)

/-- Concrete `d = 3`, `r = 2` non-vacuity witness for `alg1Matrix_kldMeanTerm_eq`: with
`S₁ = I₃`, `S₂ = diag(2, 3, 4)`, `μ₁ = 0`, and `μ₂ = (2, 3, 4)`, we have `μ₁ ≠ μ₂`, `S₁ ≠ S₂`,
`(A * S₂ * Aᵀ).PosDef`, and exact preservation of `kldMeanTerm` under `alg1Matrix`. -/
theorem alg1Matrix_d3_r2_nonvacuous_witness :
    ∃ (μ₁ μ₂ : EuclideanSpace ℝ (Fin 3)) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
      (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef),
      μ₁ ≠ μ₂ ∧ S₁ ≠ S₂ ∧
      (alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
        (alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ).PosDef ∧
      kldMeanTerm ((alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₁)
        ((alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂).toEuclideanLin μ₂)
        (alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂ * S₂ *
          (alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂)ᵀ) =
        kldMeanTerm μ₁ μ₂ S₂ := by
  let dvec : Fin 3 → ℝ := ![2, 3, 4]
  let μ₁ : EuclideanSpace ℝ (Fin 3) := 0
  let μ₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 dvec
  let S₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal dvec
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [dvec]
  have hμ : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; norm_num [μ₁, μ₂, dvec] at h0
  have hS : S₁ ≠ S₂ := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; norm_num [S₁, S₂, dvec] at h0
  set A := alg1Matrix (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂
  have hS₂_one : S₂ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (μ₂ - μ₁).ofLp := by
    ext j; simp [S₂, μ₁, μ₂, Matrix.mulVec_diagonal]
  have hrow0 : A 0 = fun _ : Fin 3 ↦ (1 : ℝ) := by
    have h0 := alg1Matrix_row_zero (by omega : 0 < 2) (by decide : 2 ≤ 3) μ₁ μ₂ S₁ S₂ hS₁ hS₂
    change A 0 = S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp at h0
    rw [h0, ← hS₂_one, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul S₂ (isUnit_det_of_posDef hS₂), Matrix.one_mulVec]
  have hW_id : Matrix.posDefInvSqrt S₁ = 1 :=
    ((Matrix.PosDef.one.eq_posDefInvSqrt_iff Matrix.PosSemidef.one).mpr
      (by rw [Matrix.inv_eq_left_inv (Matrix.one_mul _), Matrix.one_mul])).symm
  have hwhit : whitenedCov S₁ S₂ = S₂ := by
    rw [whitenedCov_def, hW_id, Matrix.one_mul, Matrix.mul_one]
  set hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
  set perm := descOrderPerm (fun k : Fin 3 ↦ gFun (hW.eigenvalues k))
  set idx : Fin 3 := perm ⟨0, by decide⟩
  set u := hW.eigenvectorBasis idx
  have hrow1 : A 1 = u.ofLp := by
    ext m
    have h1 : ((1 : Fin 2) : ℕ) ≠ 0 := by decide
    simp only [A, alg1Matrix_apply, h1, ↓reduceIte, hW_id, Matrix.one_mulVec]
    rfl
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := WithLp.ofLp_injective 2 h0
    have hnorm : ‖u‖ = 1 := hW.eigenvectorBasis.orthonormal.1 idx
    rw [hu0, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, u.ofLp k ≠ 0 := by
    by_contra! h; exact hu_ne (funext h)
  have heig : ∀ m : Fin 3, dvec m * u.ofLp m = hW.eigenvalues idx * u.ofLp m := fun m ↦ by
    have hmul : S₂ *ᵥ u.ofLp = hW.eigenvalues idx • u.ofLp := by
      have h1 := congrArg (· *ᵥ u.ofLp) hwhit
      have h2 : whitenedCov S₁ S₂ *ᵥ u.ofLp = hW.eigenvalues idx • u.ofLp := by
        simpa only [RCLike.real_smul_eq_coe_smul] using hW.mulVec_eigenvectorBasis idx
      exact h1.symm.trans h2
    simpa only [S₂, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hmul m
  have hlam : hW.eigenvalues idx = dvec k := (mul_right_cancel₀ hk (heig k)).symm
  let j : Fin 3 := if k = 0 then 1 else 0
  have hd_ne : dvec j - dvec k ≠ 0 := by fin_cases k <;> norm_num [j, dvec]
  have huj : u.ofLp j = 0 := by
    have hj := heig j; rw [hlam] at hj
    exact (mul_eq_zero.mp (show (dvec j - dvec k) * u.ofLp j = 0 by linarith)).resolve_left hd_ne
  have hinj : Function.Injective A.vecMul := fun x y hxy ↦ by
    have hcoord : ∀ v : Fin 2 → ℝ, ∀ m : Fin 3, (v ᵥ* A) m = v 0 + v 1 * u.ofLp m := fun v m ↦ by
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hrow0, hrow1]; simp [mul_one]
    have hj := congrFun hxy j; dsimp only at hj
    rw [hcoord x j, hcoord y j, huj, mul_zero, mul_zero, add_zero, add_zero] at hj
    have hkx := congrFun hxy k; dsimp only at hkx
    rw [hcoord x k, hcoord y k, hj] at hkx
    have hx1 : x 1 = y 1 := mul_right_cancel₀ hk (add_left_cancel hkx)
    ext i; fin_cases i <;> assumption
  have hPos : (A * S₂ * Aᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₂.mul_mul_conjTranspose_same hinj
  exact ⟨μ₁, μ₂, S₁, S₂, hS₁, hS₂, hμ, hS, hPos,
    alg1Matrix_kldMeanTerm_eq (by decide : 0 < 2) (by decide : 2 ≤ 3) μ₁ μ₂ hS₁ hS₂ hPos⟩

end LargeMuRegime

/-! ### 2. Section 5.2: The Small-`μ` Regime, Additivity Theorem, and Algorithm 2 -/

section SmallMuRegime

private lemma posDefInvSqrt_mul_cov_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Matrix.posDefInvSqrt S * S * (Matrix.posDefInvSqrt S)ᵀ = 1 := by
  have hW : Matrix.IsWhiteningMatrix S (Matrix.posDefInvSqrt S) := by
    rw [hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv,
      hS.isSymm_posDefInvSqrt.eq, hS.posDefInvSqrt_mul_self]
  exact Matrix.isWhiteningMatrix_iff.mp hW

/-- Whitening transformation `x ↦ S₁⁻¹/² (x - μ₁)` maps `N(μ₁, S₁)` to `N(0, I)`. -/
theorem whitening_map_multivariateGaussian_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (multivariateGaussian μ₁ S₁).map
      (fun x ↦ (Matrix.posDefInvSqrt S₁).toEuclideanLin (x - μ₁)) =
      multivariateGaussian 0 1 := by
  set W := Matrix.posDefInvSqrt S₁
  have hmap : (fun x ↦ W.toEuclideanLin (x - μ₁)) =
      (fun x ↦ W.toEuclideanLin x + (-W.toEuclideanLin μ₁)) := by
    funext x
    rw [map_sub, sub_eq_add_neg]
  rw [hmap, TauCeti.Probability.map_affine_multivariateGaussian μ₁ hS₁.posSemidef W _,
    add_neg_cancel, posDefInvSqrt_mul_cov_mul_transpose hS₁]

/-- Whitening transformation `x ↦ S₁⁻¹/² (x - μ₁)` maps `N(μ₂, S₂)` to
`N(S₁⁻¹/² (μ₂ - μ₁), whitenedCov S₁ S₂)`. -/
theorem whitening_map_multivariateGaussian_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian μ₂ S₂).map
      (fun x ↦ (Matrix.posDefInvSqrt S₁).toEuclideanLin (x - μ₁)) =
      multivariateGaussian ((Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁))
        (whitenedCov S₁ S₂) := by
  set W := Matrix.posDefInvSqrt S₁
  have hmap : (fun x ↦ W.toEuclideanLin (x - μ₁)) =
      (fun x ↦ W.toEuclideanLin x + (-W.toEuclideanLin μ₁)) := by
    funext x
    rw [map_sub, sub_eq_add_neg]
  rw [hmap, TauCeti.Probability.map_affine_multivariateGaussian μ₂ hS₂ W _,
    ← sub_eq_add_neg, ← map_sub, whitenedCov_def, hS₁.isSymm_posDefInvSqrt.eq]

/-- Orthogonal diagonalization of the whitened sample `z = Uᵀ S₁⁻¹/² (x - μ₁)` maps `N(μ₁, S₁)`
to `N(0, I)`. -/
theorem diagonalize_whitened_map_multivariateGaussian_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let U : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
    (multivariateGaussian μ₁ S₁).map
      (fun x ↦ (Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (x - μ₁)) =
      multivariateGaussian 0 1 := by
  intro hW U
  set W := Matrix.posDefInvSqrt S₁
  have hcomp : (fun x ↦ (Uᵀ * W).toEuclideanLin (x - μ₁)) =
      Uᵀ.toEuclideanLin ∘ (fun x ↦ W.toEuclideanLin (x - μ₁)) := by
    funext x
    simp [Matrix.toLpLin_mul_same]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    whitening_map_multivariateGaussian_fst μ₁ hS₁]
  have hU : Uᵀ * (1 : Matrix ι ι ℝ) * (Uᵀ)ᵀ = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.2
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_one, Matrix.transpose_transpose] using hmem
  simpa only [map_zero, add_zero, hU] using
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Uᵀ 0

/-- Orthogonal diagonalization of the whitened sample `z = Uᵀ S₁⁻¹/² (x - μ₁)` maps `N(μ₂, S₂)`
to `N(Uᵀ S₁⁻¹/² (μ₂ - μ₁), diagonal λ)`. -/
theorem diagonalize_whitened_map_multivariateGaussian_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let U : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
    (multivariateGaussian μ₂ S₂).map
      (fun x ↦ (Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (x - μ₁)) =
      multivariateGaussian
        ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁))
        (Matrix.diagonal hW.eigenvalues) := by
  intro hW U
  set W := Matrix.posDefInvSqrt S₁
  have hcomp : (fun x ↦ (Uᵀ * W).toEuclideanLin (x - μ₁)) =
      Uᵀ.toEuclideanLin ∘ (fun x ↦ W.toEuclideanLin (x - μ₁)) := by
    funext x
    simp [Matrix.toLpLin_mul_same]
  have hdiag : Uᵀ * whitenedCov S₁ S₂ * (Uᵀ)ᵀ = Matrix.diagonal hW.eigenvalues := by
    have hspec := hW.conjStarAlgAut_star_eigenvectorUnitary
    dsimp only [U]
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
  have hW_psd : (whitenedCov S₁ S₂).PosSemidef := by
    simpa only [whitenedCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS₁.isSymm_posDefInvSqrt.eq] using
      hS₂.mul_mul_conjTranspose_same (Matrix.posDefInvSqrt S₁)
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    whitening_map_multivariateGaussian_snd μ₁ μ₂ hS₁ hS₂]
  simpa only [add_zero, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hdiag] using
    TauCeti.Probability.map_affine_multivariateGaussian (W.toEuclideanLin (μ₂ - μ₁)) hW_psd Uᵀ 0

/-- Coordinate `i` of the rotated whitened mean difference `Uᵀ S₁⁻¹/² (μ₂ - μ₁)` equals the
inner product `⟪u_i, S₁⁻¹/² (μ₂ - μ₁)⟫_ℝ`. -/
theorem diagonalize_whitened_mean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) (i : ι) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let U : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
    ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)) i =
      ⟪hW.eigenvectorBasis i, (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)⟫_ℝ := by
  intro hW U
  set μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    show (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁) = μw from rfl,
    Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.transpose_apply, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm]

/-- Invariance of KLD under whitening `y = S₁⁻¹/² (x - μ₁)` and orthogonal diagonalization
`z = Uᵀ y`. -/
theorem klDiv_multivariateGaussian_eq_klDiv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let U : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
    klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      klDiv (multivariateGaussian 0 1)
        (multivariateGaussian ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁))
          (Matrix.diagonal hW.eigenvalues)) := by
  intro hW U
  set W := Matrix.posDefInvSqrt S₁
  set C := Matrix.covSqrt S₁
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ (Uᵀ * W).toEuclideanLin (x - μ₁)
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ (C * U).toEuclideanLin z + μ₁
  have hUU : U * Uᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hW.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.2
  have hgf : ∀ x, g (f x) = x := fun x ↦ by
    have hmat : (C * U) * (Uᵀ * W) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ W, hUU, Matrix.one_mul,
        hS₁.covSqrt_mul_posDefInvSqrt]
    simp only [g, f, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmat,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_add_cancel]
  have hfg : ∀ z, f (g z) = z := fun z ↦ by
    have hmat : (Uᵀ * W) * (C * U) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W C U, hS₁.posDefInvSqrt_mul_covSqrt,
        Matrix.one_mul, hUtU]
    simp only [f, g, add_sub_cancel_right, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hmat, Matrix.toLpLin_one, LinearMap.id_apply]
  have h1 : (multivariateGaussian μ₁ S₁).map f = multivariateGaussian 0 1 :=
    diagonalize_whitened_map_multivariateGaussian_fst μ₁ hS₁ hS₂.isHermitian
  have h2 : (multivariateGaussian μ₂ S₂).map f =
      multivariateGaussian ((Uᵀ * W).toEuclideanLin (μ₂ - μ₁))
        (Matrix.diagonal hW.eigenvalues) :=
    diagonalize_whitened_map_multivariateGaussian_snd μ₁ μ₂ hS₁ hS₂
  rw [← h1, ← h2]
  refine le_antisymm ?_ (klDiv_map_le (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)
    (by fun_prop))
  have hback := klDiv_map_le ((multivariateGaussian μ₁ S₁).map f)
    ((multivariateGaussian μ₂ S₂).map f) (by fun_prop : Measurable g)
  rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    show g ∘ f = id from funext hgf, Measure.map_id, Measure.map_id] at hback

/-- Product-measure identification of a multivariate Gaussian with diagonal covariance:
`N(m, diag d)` is the image under `WithLp.toLp 2` of the product `∏ i, N(m i, d i)`. -/
theorem multivariateGaussian_diagonal_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian m (Matrix.diagonal d) =
      (Measure.pi fun i ↦ gaussianReal (m i) (NNReal.mk (d i) (hd i))).map
        (WithLp.toLp 2) := by
  let s : ι → ℝ := fun i ↦ Real.sqrt (d i)
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x i ↦ m i + s i * x i) =
      Measure.pi fun i ↦ gaussianReal (m i) (NNReal.mk (d i) (hd i)) := by
    rw [Measure.pi_map_pi (f := fun i t ↦ m i + s i * t) (fun _ ↦ by fun_prop)]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    exact NNReal.eq (by simpa only [NNReal.coe_mk] using Real.sq_sqrt (hd i))
  rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  have hcomp : ((WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘
      fun x i ↦ m i + s i * x i) =
      (fun y ↦ (Matrix.diagonal s).toEuclideanLin y + m) ∘ WithLp.toLp 2 := by
    funext x
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, add_comm]
  have h1 : multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa only [PiLp.zero_apply] using
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  rw [hcomp, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _), ← h1,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
      (Matrix.diagonal s) m,
    map_zero, zero_add]
  have hcov : Matrix.diagonal s * 1 * (Matrix.diagonal s)ᵀ = Matrix.diagonal d := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [s, Real.mul_self_sqrt (hd i)]
    · simp [hij]
  rw [hcov]

private lemma klDiv_map_toLp {ι : Type*}
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν (WithLp.measurable_toLp 2 _)) ?_
  have h := klDiv_map_le (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2))
    (WithLp.measurable_ofLp 2 _)
  rwa [Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _),
    Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _),
    show (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id from rfl,
    Measure.map_id, Measure.map_id] at h

/-- **Additivity Theorem (`thm:additivity`, `eq:KLDsum`)**: the KLD between `N(μ₁, Σ₁)` and
`N(μ₂, Σ₂)` decomposes as the sum of `d` univariate Gaussian KLDs `D(N(0, 1) ‖ N(u_iᵀ μ, λ_i))`
where `(λ_i, u_i)` are the eigenpairs of `Σ̃ = Σ₁⁻¹/² Σ₂ Σ₁⁻¹/²` and `μ = Σ₁⁻¹/² (μ₂ - μ₁)`. -/
theorem toReal_klDiv_eq_sum_univariate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal =
      ∑ i : ι, (klDiv (gaussianReal 0 1)
        (gaussianReal ⟪hW.eigenvectorBasis i, μw⟫_ℝ
          (NNReal.mk (hW.eigenvalues i)
            ((posDef_whitenedCov hS₁ hS₂).eigenvalues_pos i).le))).toReal := by
  intro hW μw
  set U : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
  have hlam_pos : ∀ i : ι, 0 < hW.eigenvalues i :=
    (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos
  have hv₂ : ∀ i : ι, NNReal.mk (hW.eigenvalues i) (hlam_pos i).le ≠ 0 := fun i h ↦
    (hlam_pos i).ne' (congrArg NNReal.toReal h)
  rw [klDiv_multivariateGaussian_eq_klDiv_diagonal μ₁ μ₂ hS₁ hS₂.posSemidef,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    multivariateGaussian_diagonal_eq_map_pi ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin
      (μ₂ - μ₁)) (fun i ↦ (hlam_pos i).le),
    klDiv_map_toLp,
    InformationTheory.toReal_klDiv_pi_gaussianReal (fun i ↦ (0 : EuclideanSpace ℝ ι) i)
      (fun i ↦ ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)) i)
      (fun _ ↦ one_ne_zero) hv₂,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.toReal_klDiv_gaussianReal _ _ one_ne_zero (hv₂ i)]
  have hmean : ((Uᵀ * Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)) i =
      ⟪hW.eigenvectorBasis i, μw⟫_ℝ :=
    diagonalize_whitened_mean_apply μ₁ μ₂ hS₁ hS₂.isHermitian i
  simp only [PiLp.zero_apply, zero_sub, hmean, neg_sq, NNReal.coe_one, div_one]

/-- Extended-nonnegative version of `toReal_klDiv_eq_sum_univariate`. -/
theorem klDiv_eq_sum_univariate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ∑ i : ι, klDiv (gaussianReal 0 1)
        (gaussianReal ⟪hW.eigenvectorBasis i, μw⟫_ℝ
          (NNReal.mk (hW.eigenvalues i)
            ((posDef_whitenedCov hS₁ hS₂).eigenvalues_pos i).le)) := by
  intro hW μw
  have hlam_pos : ∀ i : ι, 0 < hW.eigenvalues i :=
    (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos
  have hv₂ : ∀ i : ι, NNReal.mk (hW.eigenvalues i) (hlam_pos i).le ≠ 0 := fun i h ↦
    (hlam_pos i).ne' (congrArg NNReal.toReal h)
  have hsum : klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ENNReal.ofReal (∑ i : ι, (klDiv (gaussianReal 0 1)
        (gaussianReal ⟪hW.eigenvectorBasis i, μw⟫_ℝ
          (NNReal.mk (hW.eigenvalues i) (hlam_pos i).le))).toReal) := by
    rw [← toReal_klDiv_eq_sum_univariate μ₁ μ₂ hS₁ hS₂,
      ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂)]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ENNReal.ofReal_toReal (InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero (hv₂ i))

/-- Law of a 1D linear projection `y ↦ ⟪u, y⟫_ℝ` of a multivariate Gaussian vector `y ~ N(m, S)`.
-/
theorem map_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (fun y ↦ ⟪u, y⟫_ℝ) =
      gaussianReal ⟪u, m⟫_ℝ
        (NNReal.mk (u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)) (by
          simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg u.ofLp)) := by
  let rowU : Matrix (Fin 1) ι ℝ := Matrix.of fun _ j ↦ u.ofLp j
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫_ℝ) =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘ rowU.toEuclideanLin := by
    funext y
    simp only [Function.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowU]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmean : (rowU.toEuclideanLin m) 0 = ⟪u, m⟫_ℝ := by
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowU]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvar : (rowU * S * rowUᵀ) 0 0 = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, rowU]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnonneg : 0 ≤ u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg u.ofLp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have haff : (multivariateGaussian m S).map rowU.toEuclideanLin =
      multivariateGaussian (rowU.toEuclideanLin m) (rowU * S * rowUᵀ) := by
    simpa only [add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS rowU 0
  have hsingle : multivariateGaussian (rowU.toEuclideanLin m) (rowU * S * rowUᵀ) =
      (gaussianReal ((rowU.toEuclideanLin m) 0) ((rowU * S * rowUᵀ) 0 0).toNNReal).map
        (EuclideanSpace.single (0 : Fin 1)) := by
    convert EuclideanSpace.multivariateGaussian_eq_map_single
      (rowU.toEuclideanLin m) (rowU * S * rowUᵀ)
  have hm_single :
      Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
    have hfn : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
        (WithLp.toLp 2) ∘ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 := by
      funext a
      exact (PiLp.toLp_single 2 (β := fun _ : Fin 1 ↦ ℝ) 0 a).symm
    rw [hfn]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_update (0 : Fin 1 → ℝ) (a := 0))
  rw [haff, hsingle, Measure.map_map (by fun_prop) hm_single,
    show ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘ EuclideanSpace.single (0 : Fin 1)) =
      id from funext fun t ↦ by simp,
    Measure.map_id, hmean]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by rw [hvar]; exact hnonneg), hvar, NNReal.coe_mk]

/-- Projecting the whitened class-1 sample `N(0, I)` onto eigenvector `u_i` gives `N(0, 1)`. -/
theorem map_inner_eigenvectorBasis_whitened_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) (i : ι) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
      (fun y ↦ ⟪hW.eigenvectorBasis i, y⟫_ℝ) =
      gaussianReal 0 1 := by
  intro hW
  rw [map_inner_multivariateGaussian 0 Matrix.PosSemidef.one (hW.eigenvectorBasis i),
    inner_zero_right]
  congr 1
  have hnorm : ‖hW.eigenvectorBasis i‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
  have hdot : (hW.eigenvectorBasis i).ofLp ⬝ᵥ (1 *ᵥ (hW.eigenvectorBasis i).ofLp) = 1 := by
    rw [Matrix.one_mulVec]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using
      (real_inner_self_eq_norm_sq (hW.eigenvectorBasis i)).trans (by rw [hnorm, one_pow])
  exact NNReal.eq (by simpa only [NNReal.coe_mk, NNReal.coe_one] using hdot)

/-- Projecting the whitened class-2 sample `N(μ_w, Σ̃)` onto eigenvector `u_i` gives
`N(⟪u_i, μ_w⟫, λ_i)`. -/
theorem map_inner_eigenvectorBasis_whitened_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : ι) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    (multivariateGaussian μw (whitenedCov S₁ S₂)).map
      (fun y ↦ ⟪hW.eigenvectorBasis i, y⟫_ℝ) =
      gaussianReal ⟪hW.eigenvectorBasis i, μw⟫_ℝ
        (NNReal.mk (hW.eigenvalues i)
          ((posDef_whitenedCov hS₁ hS₂).eigenvalues_pos i).le) := by
  intro hW μw
  have hW_psd : (whitenedCov S₁ S₂).PosSemidef := (posDef_whitenedCov hS₁ hS₂).posSemidef
  rw [map_inner_multivariateGaussian μw hW_psd (hW.eigenvectorBasis i)]
  congr 1
  apply NNReal.eq
  have heig : whitenedCov S₁ S₂ *ᵥ (hW.eigenvectorBasis i).ofLp =
      hW.eigenvalues i • (hW.eigenvectorBasis i).ofLp := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hW.mulVec_eigenvectorBasis i
  have hnorm : ‖hW.eigenvectorBasis i‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
  have hself : (hW.eigenvectorBasis i).ofLp ⬝ᵥ (hW.eigenvectorBasis i).ofLp = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using
      (real_inner_self_eq_norm_sq (hW.eigenvectorBasis i)).trans (by rw [hnorm, one_pow])
  rw [NNReal.coe_mk, NNReal.coe_mk, heig, dotProduct_smul, smul_eq_mul, hself, mul_one]

/-- **Second sentence of `thm:additivity` (L387)**: each `i`-th univariate term in the additivity
sum equals the KLD attained by projecting the whitened sample `y = Σ₁⁻¹/² (x - μ₁)` onto the
1D subspace spanned by eigenvector `u_i`. -/
theorem toReal_klDiv_whitened_proj_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : ι) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    (klDiv ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
        (fun y ↦ ⟪hW.eigenvectorBasis i, y⟫_ℝ))
      ((multivariateGaussian μw (whitenedCov S₁ S₂)).map
        (fun y ↦ ⟪hW.eigenvectorBasis i, y⟫_ℝ))).toReal =
      (klDiv (gaussianReal 0 1)
        (gaussianReal ⟪hW.eigenvectorBasis i, μw⟫_ℝ
          (NNReal.mk (hW.eigenvalues i)
            ((posDef_whitenedCov hS₁ hS₂).eigenvalues_pos i).le))).toReal := by
  intro hW μw
  rw [map_inner_eigenvectorBasis_whitened_fst hS₁ hS₂.isHermitian i,
    map_inner_eigenvectorBasis_whitened_snd μ₁ μ₂ hS₁ hS₂ i]

/-- Closed-form expression for each component KLD in Algorithm 2 (`alg2CompScore`). -/
theorem toReal_klDiv_gaussianReal_whitened_eq_alg2CompScore {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (k : Fin d) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    (klDiv (gaussianReal 0 1)
      (gaussianReal ⟪hW.eigenvectorBasis k, μw⟫_ℝ
        (NNReal.mk (hW.eigenvalues k)
          ((posDef_whitenedCov hS₁ hS₂).eigenvalues_pos k).le))).toReal =
      alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian k := by
  intro hW μw
  have hlam : 0 < hW.eigenvalues k := (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos k
  have hv₂ : NNReal.mk (hW.eigenvalues k) hlam.le ≠ 0 := fun h ↦
    hlam.ne' (congrArg NNReal.toReal h)
  rw [InformationTheory.toReal_klDiv_gaussianReal 0 _ one_ne_zero hv₂,
    alg2CompScore_def]
  dsimp only [hW, μw]
  simp only [NNReal.coe_mk, NNReal.coe_one, div_one, zero_sub, neg_sq]
  ring

/-- Nonnegativity of each Algorithm 2 component KLD score. -/
theorem alg2CompScore_nonneg {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (k : Fin d) :
    0 ≤ alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian k := by
  rw [← toReal_klDiv_gaussianReal_whitened_eq_alg2CompScore μ₁ μ₂ hS₁ hS₂ k]
  exact ENNReal.toReal_nonneg

private lemma alg2Matrix_row_eq {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) (a : Fin r) :
    (fun k ↦ alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ a k) =
      ⇑((isHermitian_whitenedCov hS₁ hS₂).eigenvectorBasis
        (descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂)
          ⟨a.1, lt_of_lt_of_le a.2 hrd⟩)) := by
  have hcomp : (fun k : Fin d ↦
      2⁻¹ * (Real.log ((isHermitian_whitenedCov hS₁ hS₂).eigenvalues k) - 1 +
        (1 + ⟪(isHermitian_whitenedCov hS₁ hS₂).eigenvectorBasis k,
          (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)⟫_ℝ ^ 2) /
        (isHermitian_whitenedCov hS₁ hS₂).eigenvalues k)) =
      alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂ := by
    funext k'
    exact (alg2CompScore_def μ₁ μ₂ S₁ S₂ hS₁ hS₂ k').symm
  funext k
  rw [alg2Matrix_apply]
  dsimp only
  rw [hcomp]

/-- The rows of `alg2Matrix` are orthonormal (`alg2Matrix.IsUnitaryRows`). -/
theorem isUnitaryRows_alg2Matrix {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    (alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).IsUnitaryRows := by
  rw [Matrix.isUnitaryRows_iff]
  set A := alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  set hW := isHermitian_whitenedCov hS₁ hS₂
  set perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : ∀ a : Fin r, (fun k ↦ A a k) =
      ⇑(hW.eigenvectorBasis (perm ⟨a.1, lt_of_lt_of_le a.2 hrd⟩)) := fun a ↦
    alg2Matrix_row_eq hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ a
  have hinner : ∑ k : Fin d, A i k * Aᴴ k j =
      ⟪hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩),
        hW.eigenvectorBasis (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩)⟫_ℝ := by
    simp only [Matrix.conjTranspose_apply, star_trivial, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congrFun (hrow i) k, congrFun (hrow j) k, mul_comm]
  rw [hinner, (orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal)]
  have heq : (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩ =
      perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩) ↔ i = j := by
    constructor
    · intro h
      have h' := perm.injective h
      exact Fin.ext (by simpa using congrArg (Fin.val : Fin d → ℕ) h')
    · intro h
      subst h; rfl
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, mt heq.mp hij]

/-- Algorithm 2 has full row rank `r`. -/
theorem rank_alg2Matrix {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    (alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂).rank = r := by
  simpa only [Fintype.card_fin] using
    (isUnitaryRows_alg2Matrix hrd μ₁ μ₂ hS₁ hS₂).rank_eq_card

/-- Algorithm 2 maintains the isotropic standard normal law `N(0, I_r)` in `ℝ^r` when applied
to whitened class-1 samples `y ~ N(0, I_d)` (L447). -/
theorem projectedGaussian_alg2Matrix_zero_one {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    projectedGaussian (alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂) 0 1 =
      multivariateGaussian 0 1 := by
  set A := alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂
  have hAA : A * Aᵀ = 1 := by
    simpa only [Matrix.isUnitaryRows_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
      isUnitaryRows_alg2Matrix hrd μ₁ μ₂ hS₁ hS₂
  rw [projectedGaussian_eq A 0 Matrix.PosSemidef.one, map_zero, Matrix.mul_one, hAA]

/-- Projected class-2 whitened Gaussian law under Algorithm 2: diagonal covariance given by the
selected eigenvalues of `whitenedCov S₁ S₂`. -/
theorem projectedGaussian_alg2Matrix_whitened {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    let perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian)
    projectedGaussian (alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian) μw (whitenedCov S₁ S₂) =
      multivariateGaussian
        (WithLp.toLp 2 fun i : Fin r ↦
          ⟪hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩), μw⟫_ℝ)
        (Matrix.diagonal fun i : Fin r ↦
          hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro hW μw perm
  set A := alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
  have hW_psd : (whitenedCov S₁ S₂).PosSemidef := (posDef_whitenedCov hS₁ hS₂).posSemidef
  rw [projectedGaussian_eq A μw hW_psd]
  have hrow : ∀ a : Fin r, (fun k ↦ A a k) =
      ⇑(hW.eigenvectorBasis (perm ⟨a.1, lt_of_lt_of_le a.2 hrd⟩)) := fun a ↦
    alg2Matrix_row_eq hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian a
  have hmean : A.toEuclideanLin μw = WithLp.toLp 2 fun i : Fin r ↦
      ⟪hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩), μw⟫_ℝ := by
    ext i
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congrFun (hrow i) k, mul_comm]
  have hcov : A * whitenedCov S₁ S₂ * Aᵀ =
      Matrix.diagonal fun i : Fin r ↦
        hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    have hcol : (whitenedCov S₁ S₂ * Aᵀ).col j =
        hW.eigenvalues (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩) •
          ⇑(hW.eigenvectorBasis (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩)) := by
      ext k
      simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmul : (∑ l : Fin d, whitenedCov S₁ S₂ k l * A j l) =
          (whitenedCov S₁ S₂ *ᵥ
            (hW.eigenvectorBasis (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩)).ofLp) k := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [congrFun (hrow j) l]
      rw [hmul, hW.mulVec_eigenvectorBasis (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩)]
      simp [smul_eq_mul]
    have hsum : ∑ k : Fin d, A i k * (whitenedCov S₁ S₂ * Aᵀ) k j =
        hW.eigenvalues (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩) *
          ⟪hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩),
            hW.eigenvectorBasis (perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congrFun hcol k
      simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk, congrFun (hrow i) k]
      ring
    rw [hsum, (orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal)]
    have heq : (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩ =
        perm ⟨j.1, lt_of_lt_of_le j.2 hrd⟩) ↔ i = j := by
      constructor
      · intro h
        exact Fin.ext (by simpa using congrArg (Fin.val : Fin d → ℕ) (perm.injective h))
      · intro h; subst h; rfl
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, mt heq.mp hij]
  rw [hmean, hcov]

/-- **Projected KLD of Algorithm 2**: projecting the whitened samples `(N(0, I), N(μ_w, Σ̃))`
via `alg2Matrix` achieves the sum of the `r` largest `alg2CompScore` component KLDs. -/
theorem toReal_klDiv_projectedGaussian_alg2Matrix {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    let perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian)
    let A := alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
    (klDiv (projectedGaussian A 0 1) (projectedGaussian A μw (whitenedCov S₁ S₂))).toReal =
      ∑ i : Fin r,
        alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) := by
  intro μw perm A
  set hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
  have hlam_pos : ∀ k : Fin d, 0 < hW.eigenvalues k :=
    (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos
  have hv₂ : ∀ i : Fin r,
      NNReal.mk (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩))
        (hlam_pos _).le ≠ 0 := fun i h ↦
    (hlam_pos _).ne' (congrArg NNReal.toReal h)
  rw [projectedGaussian_alg2Matrix_zero_one hrd μ₁ μ₂ hS₁ hS₂.isHermitian,
    projectedGaussian_alg2Matrix_whitened hrd μ₁ μ₂ hS₁ hS₂,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    multivariateGaussian_diagonal_eq_map_pi _ (fun i ↦ (hlam_pos _).le),
    klDiv_map_toLp,
    InformationTheory.toReal_klDiv_pi_gaussianReal _ _ (fun _ ↦ one_ne_zero) hv₂,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alg2CompScore_def]
  dsimp only [hW, μw, perm]
  simp only [PiLp.zero_apply, zero_sub, neg_sq, NNReal.coe_mk, NNReal.coe_one, div_one]
  ring

/-- The component scores selected by Algorithm 2 are ordered descending and dominate all
unselected component scores. -/
theorem alg2Matrix_scores_antitone {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂)
    Antitone (fun i : Fin r ↦
      alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂ (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro perm i j hij
  exact antitone_comp_descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂) (Fin.mk_le_mk.mpr hij)

/-- Every component score selected by Algorithm 2 is at least as large as every unselected
component score. -/
theorem alg2Matrix_scores_ge_unselected {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) (i : Fin r) (k : Fin d)
    (hk : k ∉ Set.range fun m : Fin r ↦
      descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂) ⟨m.1, lt_of_lt_of_le m.2 hrd⟩) :
    let perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂)
    alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂ k ≤
      alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂ (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) := by
  intro perm
  let m := perm.symm k
  have hm : r ≤ m.1 := by
    by_contra! hlt
    exact hk ⟨⟨m.1, hlt⟩, by simp [m, perm]⟩
  have hm' : r ≤ (m : ℕ) := hm
  have hi' : (i : ℕ) < r := i.2
  have hle : (⟨i.1, lt_of_lt_of_le i.2 hrd⟩ : Fin d) ≤ m :=
    Fin.mk_le_mk.mpr (le_trans hi'.le hm')
  have hanti := antitone_comp_descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂) hle
  simpa [m, perm] using hanti

/-- Monotonicity in projected dimension `r`: increasing `r₁ ≤ r₂ ≤ d` monotonically increases
the projected KLD achieved by Algorithm 2. -/
theorem toReal_klDiv_projectedGaussian_alg2Matrix_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    let A₁ := alg2Matrix (hr.trans hr₂) μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
    let A₂ := alg2Matrix hr₂ μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
    (klDiv (projectedGaussian A₁ 0 1) (projectedGaussian A₁ μw (whitenedCov S₁ S₂))).toReal ≤
      (klDiv (projectedGaussian A₂ 0 1)
        (projectedGaussian A₂ μw (whitenedCov S₁ S₂))).toReal := by
  intro μw A₁ A₂
  rw [toReal_klDiv_projectedGaussian_alg2Matrix (hr.trans hr₂) μ₁ μ₂ hS₁ hS₂,
    toReal_klDiv_projectedGaussian_alg2Matrix hr₂ μ₁ μ₂ hS₁ hS₂]
  set perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian)
  set f : Fin d → ℝ := alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
  have hcast :
      (∑ i : Fin r₁, f (perm ⟨i.1, lt_of_lt_of_le i.2 (hr.trans hr₂)⟩)) =
      ∑ j ∈ (Finset.univ : Finset (Fin r₁)).image (Fin.castLE hr),
        f (perm ⟨j.1, lt_of_lt_of_le j.2 hr₂⟩) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hr hab)]
    rfl
  rw [hcast]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ ↦ alg2CompScore_nonneg μ₁ μ₂ hS₁ hS₂ _)

/-- At full dimension `r = d`, Algorithm 2 completely recovers the original multivariate Gaussian
KLD (L423). -/
theorem toReal_klDiv_projectedGaussian_alg2Matrix_full {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
    let A := alg2Matrix (le_refl d) μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
    (klDiv (projectedGaussian A 0 1) (projectedGaussian A μw (whitenedCov S₁ S₂))).toReal =
      (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal := by
  intro μw A
  rw [toReal_klDiv_projectedGaussian_alg2Matrix (le_refl d) μ₁ μ₂ hS₁ hS₂,
    toReal_klDiv_eq_sum_univariate μ₁ μ₂ hS₁ hS₂]
  set perm := descOrderPerm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian)
  have hsum : (∑ i : Fin d, alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian (perm i)) =
      ∑ k : Fin d, alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian k :=
    Equiv.sum_comp perm (alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian)
  have hfin : (∑ i : Fin d, alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian
      (perm ⟨i.1, lt_of_lt_of_le i.2 (le_refl d)⟩)) =
      ∑ i : Fin d, alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂.isHermitian (perm i) := rfl
  rw [hfin, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (toReal_klDiv_gaussianReal_whitened_eq_alg2CompScore μ₁ μ₂ hS₁ hS₂ k).symm

/-- Equal-covariance specialization (L449): `whitenedCov S S = 1`. -/
theorem whitenedCov_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    whitenedCov S S = 1 := by
  rw [whitenedCov_def]
  nth_rw 2 [← hS.isSymm_posDefInvSqrt.eq]
  exact posDefInvSqrt_mul_cov_mul_transpose hS

/-- Equal-covariance specialization (L449): all eigenvalues of `whitenedCov S S` equal `1`. -/
theorem whitenedCov_self_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (k : ι) :
    (isHermitian_whitenedCov hS hS.isHermitian).eigenvalues k = 1 := by
  set hW := isHermitian_whitenedCov hS hS.isHermitian
  have heig := hW.eigenvalues_eq k
  have hW1 : whitenedCov S S = 1 := whitenedCov_self hS
  have hnorm : ‖hW.eigenvectorBasis k‖ = 1 := hW.eigenvectorBasis.orthonormal.1 k
  have hself : star ⇑(hW.eigenvectorBasis k) ⬝ᵥ ⇑(hW.eigenvectorBasis k) = 1 := by
    simpa only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      using (real_inner_self_eq_norm_sq (hW.eigenvectorBasis k)).trans (by rw [hnorm, one_pow])
  have hmul : whitenedCov S S *ᵥ (hW.eigenvectorBasis k).ofLp =
      (hW.eigenvectorBasis k).ofLp := by
    have h := congrArg (· *ᵥ (hW.eigenvectorBasis k).ofLp) hW1
    simpa only [Matrix.one_mulVec] using h
  rw [heig, hmul, hself, RCLike.one_re]

/-- Norm-squared identity for the whitened mean difference (L451):
`2⁻¹ * ‖S⁻¹/² (μ₂ - μ₁)‖² = kldMeanTerm μ₁ μ₂ S`. -/
theorem half_sq_norm_whitened_mean_eq_kldMeanTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    2⁻¹ * ‖(Matrix.posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)‖ ^ 2 =
      kldMeanTerm μ₁ μ₂ S := by
  set W := Matrix.posDefInvSqrt S
  rw [← real_inner_self_eq_norm_sq, kldMeanTerm_def, inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct]
  congr 1
  calc (W *ᵥ (μ₂ - μ₁).ofLp) ⬝ᵥ (W *ᵥ (μ₂ - μ₁).ofLp)
      = (μ₂ - μ₁).ofLp ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ (μ₂ - μ₁).ofLp)) := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    _ = (μ₂ - μ₁).ofLp ⬝ᵥ (S⁻¹ *ᵥ (μ₂ - μ₁).ofLp) := by
        rw [Matrix.mulVec_mulVec, hS.isSymm_posDefInvSqrt.eq, hS.posDefInvSqrt_mul_self]

/-- Equal-covariance specialization of Algorithm 2 (L449–452): when `S₁ = S₂ = S` and
`μ₁ ≠ μ₂`, projecting the whitened sample `y = S⁻¹/² (x - μ₁)` onto the normalized whitened
mean direction `u = μ_w / ‖μ_w‖` recovers the entire KLD `2⁻¹ * ‖μ_w‖² = D_μ = D(p₁ ‖ p₂)`. -/
theorem toReal_klDiv_whitened_proj_normalized_mean_same_cov
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ : μ₁ ≠ μ₂) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let W := Matrix.posDefInvSqrt S
    let μw := W.toEuclideanLin (μ₂ - μ₁)
    let u := (‖μw‖)⁻¹ • μw
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun y ↦ ⟪u, y⟫_ℝ) =
        gaussianReal 0 1 ∧
      (multivariateGaussian μw (whitenedCov S S)).map (fun y ↦ ⟪u, y⟫_ℝ) =
        gaussianReal ‖μw‖ 1 ∧
      (klDiv ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun y ↦ ⟪u, y⟫_ℝ))
        ((multivariateGaussian μw (whitenedCov S S)).map (fun y ↦ ⟪u, y⟫_ℝ))).toReal =
        kldMeanTerm μ₁ μ₂ S ∧
      kldMeanTerm μ₁ μ₂ S =
        (klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal := by
  intro W μw u
  have hμw_ne : μw ≠ 0 := by
    intro h0
    have hdiff : (μ₂ - μ₁).ofLp = 0 := by
      calc (μ₂ - μ₁).ofLp = (Matrix.covSqrt S * W) *ᵥ (μ₂ - μ₁).ofLp := by
            rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = Matrix.covSqrt S *ᵥ (W.toEuclideanLin (μ₂ - μ₁)).ofLp := by
            rw [← Matrix.mulVec_mulVec, ofLp_toEuclideanLin_eq_mulVec]
        _ = 0 := by
            change Matrix.covSqrt S *ᵥ μw.ofLp = 0
            rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero]
    exact hμ (sub_eq_zero.mp (WithLp.ofLp_injective 2 hdiff)).symm
  have hnorm_ne : ‖μw‖ ≠ 0 := norm_ne_zero_iff.mpr hμw_ne
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_ne
  have hdot_one : u.ofLp ⬝ᵥ (1 *ᵥ u.ofLp) = 1 := by
    rw [Matrix.one_mulVec]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using
      (real_inner_self_eq_norm_sq u).trans (by rw [hu_norm, one_pow])
  have hp1 : (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun y ↦ ⟪u, y⟫_ℝ) =
      gaussianReal 0 1 := by
    rw [map_inner_multivariateGaussian 0 Matrix.PosSemidef.one u, inner_zero_right]
    exact congrArg (gaussianReal 0)
      (NNReal.eq (by simpa only [NNReal.coe_mk, NNReal.coe_one] using hdot_one))
  have hp2 : (multivariateGaussian μw (whitenedCov S S)).map (fun y ↦ ⟪u, y⟫_ℝ) =
      gaussianReal ‖μw‖ 1 := by
    rw [whitenedCov_self hS, map_inner_multivariateGaussian μw Matrix.PosSemidef.one u]
    have hmean : ⟪u, μw⟫_ℝ = ‖μw‖ := by
      simp only [u, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq]
      field_simp [hnorm_ne]
    rw [hmean]
    exact congrArg (gaussianReal ‖μw‖)
      (NNReal.eq (by simpa only [NNReal.coe_mk, NNReal.coe_one] using hdot_one))
  refine ⟨hp1, hp2, ?_, ?_⟩
  · rw [hp1, hp2, InformationTheory.toReal_klDiv_gaussianReal_same_var 0 ‖μw‖ one_ne_zero]
    simp only [zero_sub, neg_sq, NNReal.coe_one, mul_one,
      ← half_sq_norm_whitened_mean_eq_kldMeanTerm μ₁ μ₂ hS]
    ring
  · rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hS, kldMeanTerm_def]

/-- Equal-mean reduction of Algorithm 2 (L423): when `μ₁ = μ₂ = μ`, each Algorithm 2 component
KLD score reduces to `gFun` evaluated at the corresponding eigenvalue of `whitenedCov S₁ S₂`. -/
theorem alg2CompScore_same_mean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian)
    (k : Fin d) :
    alg2CompScore μ μ S₁ S₂ hS₁ hS₂ k =
      gFun ((isHermitian_whitenedCov hS₁ hS₂).eigenvalues k) := by
  rw [alg2CompScore_def, gFun_def, sub_self, map_zero]
  dsimp only
  rw [inner_zero_right]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_div]

/-- Equal-mean projected KLD of Algorithm 2 (L423): when `μ₁ = μ₂ = μ`, projecting whitened
samples via `alg2Matrix` achieves the exact Lemma 3 / Poincaré equal-mean optimal sum
`∑ i, gFun (λ_{perm i})` over the top `r` eigenvalues ordered by `gFun`. -/
theorem toReal_klDiv_projectedGaussian_alg2Matrix_same_mean {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let A := alg2Matrix hrd μ μ S₁ S₂ hS₁ hS₂.isHermitian
    (klDiv (projectedGaussian A 0 1) (projectedGaussian A 0 (whitenedCov S₁ S₂))).toReal =
      ∑ i : Fin r, gFun (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro hW perm A
  have hperm : descOrderPerm (alg2CompScore μ μ S₁ S₂ hS₁ hS₂.isHermitian) = perm :=
    congrArg descOrderPerm (funext (alg2CompScore_same_mean μ S₁ S₂ hS₁ hS₂.isHermitian))
  have hmain := toReal_klDiv_projectedGaussian_alg2Matrix hrd μ μ hS₁ hS₂
  dsimp only at hmain
  rw [sub_self, map_zero] at hmain
  rw [hmain, hperm]
  exact Finset.sum_congr rfl fun i _ ↦
    alg2CompScore_same_mean μ S₁ S₂ hS₁ hS₂.isHermitian (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)

/-- Equal-mean full-sample reduction (L423): when `μ₁ = μ₂ = μ`, applying Algorithm 2 to the
whitened sample via `B = alg2Matrix * S₁⁻¹/²` directly on `N(μ, S₁)` and `N(μ, S₂)` achieves the
exact Lemma 3 / Poincaré equal-mean optimal KLD value `∑ i, gFun (λ_{perm i})`. -/
theorem toReal_klDiv_projectedGaussian_alg2Matrix_mul_posDefInvSqrt_same_mean
    {d r : ℕ} (hrd : r ≤ d) (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let B := alg2Matrix hrd μ μ S₁ S₂ hS₁ hS₂.isHermitian * Matrix.posDefInvSqrt S₁
    (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal =
      ∑ i : Fin r, gFun (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro hW perm B
  set A := alg2Matrix hrd μ μ S₁ S₂ hS₁ hS₂.isHermitian
  set W := Matrix.posDefInvSqrt S₁
  have hBS₁_eq : B * S₁ * Bᵀ = A * (1 : Matrix (Fin d) (Fin d) ℝ) * Aᵀ := by
    calc (A * W) * S₁ * (A * W)ᵀ = A * (W * S₁ * Wᵀ) * Aᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A * (1 : Matrix (Fin d) (Fin d) ℝ) * Aᵀ := by
          rw [posDefInvSqrt_mul_cov_mul_transpose hS₁]
  have hBS₂_eq : B * S₂ * Bᵀ = A * whitenedCov S₁ S₂ * Aᵀ := by
    rw [show B = A * W from rfl, Matrix.transpose_mul]
    dsimp only [W]
    rw [hS₁.isSymm_posDefInvSqrt.eq, whitenedCov_def]
    simp only [Matrix.mul_assoc]
  have hAA : A * (1 : Matrix (Fin d) (Fin d) ℝ) * Aᵀ = 1 := by
    simpa only [Matrix.mul_one, Matrix.isUnitaryRows_iff,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      isUnitaryRows_alg2Matrix hrd μ μ hS₁ hS₂.isHermitian
  have hBS₁ : (B * S₁ * Bᵀ).PosDef := by rw [hBS₁_eq, hAA]; exact Matrix.PosDef.one
  have hBS₂ : (B * S₂ * Bᵀ).PosDef := by
    rw [hBS₂_eq]
    exact ((posDef_whitenedCov hS₁ hS₂).mul_mul_transpose_same_iff_rank_eq_card A).mpr
      (by simpa only [Fintype.card_fin] using rank_alg2Matrix hrd μ μ hS₁ hS₂.isHermitian)
  rw [projectedGaussian_eq B μ hS₁.posSemidef, projectedGaussian_eq B μ hS₂.posSemidef,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean (B.toEuclideanLin μ) hBS₁ hBS₂,
    ← InformationTheory.toReal_klDiv_multivariateGaussian_same_mean (0 : EuclideanSpace ℝ (Fin r))
      hBS₁ hBS₂,
    hBS₁_eq, hBS₂_eq, ← map_zero A.toEuclideanLin,
    ← projectedGaussian_eq A 0 Matrix.PosSemidef.one,
    ← projectedGaussian_eq A 0 (posDef_whitenedCov hS₁ hS₂).posSemidef]
  exact toReal_klDiv_projectedGaussian_alg2Matrix_same_mean hrd μ hS₁ hS₂

end SmallMuRegime

/-! ### 3. Section 5.3: Regime Selection Rule of Thumb -/

section RegimeSelection

/-- **Section 5.3 rule of thumb (L461–464)**: for `1 < r`, the threshold
`D_μ ≥ (r - 1)⁻¹ * D_Σ` for selecting Algorithm 1 is equivalent to `D_μ` capturing at least
`(r : ℝ)⁻¹` of `(klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal`. -/
theorem kldMeanTerm_ge_inv_card_toReal_klDiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 < r) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ((r : ℝ) - 1)⁻¹ * kldCovTerm S₁ S₂ ≤ kldMeanTerm μ₁ μ₂ S₂ ↔
      (r : ℝ)⁻¹ * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal ≤
        kldMeanTerm μ₁ μ₂ S₂ := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    linarith
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  rw [toReal_klDiv_split μ₁ μ₂ hS₁ hS₂]
  constructor <;> intro h
  · have h1 : kldCovTerm S₁ S₂ ≤ ((r : ℝ) - 1) * kldMeanTerm μ₁ μ₂ S₂ :=
      (inv_mul_le_iff₀ hr1).mp h
    have h2 : kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂ ≤ (r : ℝ) * kldMeanTerm μ₁ μ₂ S₂ := by
      linarith
    exact (inv_mul_le_iff₀ hr0).mpr h2
  · have h1 : kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂ ≤ (r : ℝ) * kldMeanTerm μ₁ μ₂ S₂ :=
      (inv_mul_le_iff₀ hr0).mp h
    have h2 : kldCovTerm S₁ S₂ ≤ ((r : ℝ) - 1) * kldMeanTerm μ₁ μ₂ S₂ := by linarith
    exact (inv_mul_le_iff₀ hr1).mpr h2

/-- Direct implication from the Section 5.3 rule-of-thumb inequality to the total-KLD share
bound `(r : ℝ)⁻¹ * D(p₁ ‖ p₂) ≤ D_μ`. -/
theorem kldMeanTerm_ge_inv_card_toReal_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 < r) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hrule : ((r : ℝ) - 1)⁻¹ * kldCovTerm S₁ S₂ ≤ kldMeanTerm μ₁ μ₂ S₂) :
    (r : ℝ)⁻¹ * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal ≤
      kldMeanTerm μ₁ μ₂ S₂ :=
  (kldMeanTerm_ge_inv_card_toReal_klDiv_iff hr μ₁ μ₂ hS₁ hS₂).mp hrule

end RegimeSelection

/-! ### 4. Section 7.1: Linear Gaussian Channel Data Processing Inequality -/

section LinearGaussianChannel

/-- For any positive-semidefinite signal covariance `S`, channel matrix `H`, and nonzero noise
standard deviation `σ ≠ 0`, the received covariance `H S Hᵀ + σ² I` is positive definite. -/
theorem posDef_channelCov {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    (H * S * Hᵀ + (σ ^ 2) • (1 : Matrix κ κ ℝ)).PosDef := by
  have := Fintype.ofFinite κ
  have hHS : (H * S * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same H
  exact (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).posSemidef_add hHS

/-- Law of the received sample `x = H s + z` through the linear Gaussian channel (`eq:x`), where
`s ~ N(μ, S)` and `z ~ N(0, σ² I)` are independent. -/
theorem HasLaw.linearGaussianChannel {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ)
    {s : Ω → EuclideanSpace ℝ ι} {z : Ω → EuclideanSpace ℝ κ}
    (hind : IndepFun s z P)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (σ : ℝ)
    (hs : HasLaw s (multivariateGaussian μ S) P)
    (hz : HasLaw z (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix κ κ ℝ))) P) :
    HasLaw (fun ω ↦ H.toEuclideanLin (s ω) + z ω)
      (multivariateGaussian (H.toEuclideanLin μ) (H * S * Hᵀ + (σ ^ 2) • 1)) P := by
  have hHs_law : HasLaw (fun ω ↦ H.toEuclideanLin (s ω))
      (multivariateGaussian (H.toEuclideanLin μ) (H * S * Hᵀ)) P := by
    have hmap : (multivariateGaussian μ S).map H.toEuclideanLin =
        multivariateGaussian (H.toEuclideanLin μ) (H * S * Hᵀ) := by
      simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian μ hS H 0
    exact hmap ▸ HasLaw.comp ⟨by fun_prop, rfl⟩ hs
  have hHS_psd : (H * S * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same H
  simpa only [Pi.add_def, add_zero, Function.comp_apply, id_eq] using
    (hind.comp (by fun_prop) measurable_id).hasLaw_add_multivariateGaussian hHs_law hz
      hHS_psd (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Law of the dimension-reduced representation `y = A x = A (H s + z)` in Section 7.1. -/
theorem HasLaw.projectedLinearGaussianChannel {Ω ι κ τ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [Fintype κ] [Finite τ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (H : Matrix κ ι ℝ)
    {s : Ω → EuclideanSpace ℝ ι} {z : Ω → EuclideanSpace ℝ κ}
    (hind : IndepFun s z P)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (σ : ℝ)
    (hs : HasLaw s (multivariateGaussian μ S) P)
    (hz : HasLaw z (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix κ κ ℝ))) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (H.toEuclideanLin (s ω) + z ω))
      (projectedGaussian A (H.toEuclideanLin μ) (H * S * Hᵀ + (σ ^ 2) • 1)) P := by
  have := Fintype.ofFinite τ
  have hx := Papers.arxiv_2408_05827.HasLaw.linearGaussianChannel H hind hS σ hs hz
  rw [projectedGaussian_def]
  exact HasLaw.comp ⟨by fun_prop, rfl⟩ hx

/-- Distribution-level convolution representation of `p_x = N(H μ, H S Hᵀ + σ² I)` as the
pushforward of `p_s × p_z` under `(s, z) ↦ H s + z`. -/
theorem map_prod_linearGaussianChannel_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (σ : ℝ) :
    ((multivariateGaussian μ S).prod
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix κ κ ℝ)))).map
      (fun p ↦ H.toEuclideanLin p.1 + p.2) =
      multivariateGaussian (H.toEuclideanLin μ) (H * S * Hᵀ + (σ ^ 2) • 1) := by
  set μs := multivariateGaussian μ S
  set μz := multivariateGaussian (0 : EuclideanSpace ℝ κ) ((σ ^ 2) • (1 : Matrix κ κ ℝ))
  have hs : HasLaw Prod.fst μs (μs.prod μz) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hz : HasLaw Prod.snd μz (μs.prod μz) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  exact (Papers.arxiv_2408_05827.HasLaw.linearGaussianChannel H
    (indepFun_prod measurable_id measurable_id) hS σ hs hz).map_eq

/-- **Linear Gaussian Channel Data Processing Inequality (`eq:KLDs`, `eq:KLDx`, `eq:KLDy`)**:
with `p_{s,k} = N(μ_k, S_k)`, `p_{x,k} = N(H μ_k, H S_k Hᵀ + σ² I)`, and
`p_{y,k} = projectedGaussian A (H μ_k) (H S_k Hᵀ + σ² I)`, we have `D_y ≤ D_x ≤ D_s`. -/
theorem klDiv_channel_dpi {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Finite τ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (H : Matrix κ ι ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (σ : ℝ) :
    let ps₁ := multivariateGaussian μ₁ S₁
    let ps₂ := multivariateGaussian μ₂ S₂
    let px₁ := multivariateGaussian (H.toEuclideanLin μ₁) (H * S₁ * Hᵀ + (σ ^ 2) • 1)
    let px₂ := multivariateGaussian (H.toEuclideanLin μ₂) (H * S₂ * Hᵀ + (σ ^ 2) • 1)
    let py₁ := projectedGaussian A (H.toEuclideanLin μ₁) (H * S₁ * Hᵀ + (σ ^ 2) • 1)
    let py₂ := projectedGaussian A (H.toEuclideanLin μ₂) (H * S₂ * Hᵀ + (σ ^ 2) • 1)
    klDiv py₁ py₂ ≤ klDiv px₁ px₂ ∧ klDiv px₁ px₂ ≤ klDiv ps₁ ps₂ := by
  intro ps₁ ps₂ px₁ px₂ py₁ py₂
  have := Fintype.ofFinite τ
  refine ⟨?_, ?_⟩
  · rw [show py₁ = px₁.map A.toEuclideanLin from projectedGaussian_def _ _ _,
      show py₂ = px₂.map A.toEuclideanLin from projectedGaussian_def _ _ _]
    exact klDiv_map_le px₁ px₂ (by fun_prop)
  · set pz := multivariateGaussian (0 : EuclideanSpace ℝ κ) ((σ ^ 2) • (1 : Matrix κ κ ℝ))
    dsimp only [px₁, px₂, ps₁, ps₂]
    rw [← map_prod_linearGaussianChannel_eq H μ₁ hS₁ σ,
      ← map_prod_linearGaussianChannel_eq H μ₂ hS₂ σ]
    exact (klDiv_map_le (ps₁.prod pz) (ps₂.prod pz) (by fun_prop)).trans_eq
      (by rw [Measure.klDiv_prod_left pz, measure_univ, one_mul])

/-- Real-valued linear Gaussian channel data processing inequality `D_y ≤ D_x ≤ D_s` when `S₁`
and `S₂` are positive definite. -/
theorem toReal_klDiv_channel_dpi {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Finite τ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (H : Matrix κ ι ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (σ : ℝ) :
    let ps₁ := multivariateGaussian μ₁ S₁
    let ps₂ := multivariateGaussian μ₂ S₂
    let px₁ := multivariateGaussian (H.toEuclideanLin μ₁) (H * S₁ * Hᵀ + (σ ^ 2) • 1)
    let px₂ := multivariateGaussian (H.toEuclideanLin μ₂) (H * S₂ * Hᵀ + (σ ^ 2) • 1)
    let py₁ := projectedGaussian A (H.toEuclideanLin μ₁) (H * S₁ * Hᵀ + (σ ^ 2) • 1)
    let py₂ := projectedGaussian A (H.toEuclideanLin μ₂) (H * S₂ * Hᵀ + (σ ^ 2) • 1)
    (klDiv py₁ py₂).toReal ≤ (klDiv px₁ px₂).toReal ∧
      (klDiv px₁ px₂).toReal ≤ (klDiv ps₁ ps₂).toReal := by
  intro ps₁ ps₂ px₁ px₂ py₁ py₂
  have ⟨hyx, hxs⟩ := klDiv_channel_dpi A H μ₁ μ₂ hS₁.posSemidef hS₂.posSemidef σ
  have hs_ne : klDiv ps₁ ps₂ ≠ ∞ := klDiv_multivariateGaussian_ne_top hS₁ hS₂
  have hx_ne : klDiv px₁ px₂ ≠ ∞ := (lt_of_le_of_lt hxs (lt_top_iff_ne_top.mpr hs_ne)).ne
  exact ⟨ENNReal.toReal_mono hx_ne hyx, ENNReal.toReal_mono hs_ne hxs⟩

end LinearGaussianChannel

end Papers.arxiv_2408_05827

end
