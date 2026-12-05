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

public import Papers.arxiv_2408_05827.LinearProjection

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# General Chernoff Information and Special Cases (`arxiv-2408.05827`, Secs. 3.1 and 4)

Formalizes the general multivariate Gaussian Chernoff information formula and
all results in Section 4 of Chen and Kortje, *Divergence Maximizing
Linear Projection for Supervised Dimension Reduction* (`arXiv:2408.05827`, DOI
`10.1109/tit.2025.3528340`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2408_05827.chernoffInfo_multivariateGaussian_eq_iSup_gaussianChernoffObj`,
  `Papers.arxiv_2408_05827.chernoffInfo_same_cov_eq_ofReal`, and
  `Papers.arxiv_2408_05827.toReal_chernoffInfo_same_cov_eq_quarter_klDiv`: general Gaussian
  Chernoff information and the equal-covariance factor-of-4 equivalence with KLD.
* `Papers.arxiv_2408_05827.ldaProjMatrix`,
  `Papers.arxiv_2408_05827.klDiv_projectedGaussian_ldaProjMatrix_same_cov`,
  `Papers.arxiv_2408_05827.chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov`,
  `Papers.arxiv_2408_05827.klDiv_projectedGaussian_le_ldaProjMatrix`, and
  `Papers.arxiv_2408_05827.chernoffInfo_projectedGaussian_le_ldaProjMatrix`: Lemma 2, rank-1 LDA
  sufficiency and optimality for KLD and Chernoff information.
* `Papers.arxiv_2408_05827.isPencilEigenpair_iff_whitenedCov_right` and
  `Papers.arxiv_2408_05827.lem_generalized_optimal_subspace`: Lemma 3, generalized
  eigendecomposition equivalence and optimal subspace.
* `Papers.arxiv_2408_05827.order_invariance_same_mean_iff` and
  `Papers.arxiv_2408_05827.topGProjMatrix_maximizes_both_orders`: Theorem 1, order-invariance of
  the optimal equal-mean subspace when all generalized eigenvalues lie in `[1, ∞)` or `(0, 1]`.
* `Papers.arxiv_2408_05827.signalPlusNoise_optimal_subspace_invariant`: Corollary 1, invariance
  for the Gaussian signal-plus-noise model.
* `Papers.arxiv_2408_05827.specialCases_nonvacuous_witness`: concrete `d = 2, r = 1`
  non-vacuity witness satisfying all standing and local hypotheses simultaneously.

## Source correspondence

* `arxiv.tex`: `\label{eq:CI}` (lines 197-205), and `\label{cor:signalplusnoise}` (lines 238-349).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set PaperLib
open scoped ENNReal NNReal Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2408_05827

/-! ### 1. General Gaussian Chernoff information and equal-covariance equivalence -/

section ChernoffGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hellingerIntegral_one_sub_multivariateGaussian {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    hellingerIntegral (1 - s) (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ENNReal.ofReal (Real.exp (-gaussianChernoffObj s μ₁ μ₂ S₁ S₂)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h1s_lt : 1 - s < 1 := sub_lt_self 1 hs.1
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  let Ss : Matrix ι ι ℝ := s • S₁ + (1 - s) • S₂
  have hSs : Ss.PosDef := (hS₁.smul hs.1).add (hS₂.smul h1s)
  let Q : Matrix ι ι ℝ := (1 - s) • S₁⁻¹ + s • S₂⁻¹
  have hQ : Q.PosDef := (hS₁.inv.smul h1s).add (hS₂.inv.smul hs.1)
  let Seff : Matrix ι ι ℝ := Q⁻¹
  have hSeff : Seff.PosDef := hQ.inv
  have hSeff_inv : Seff⁻¹ = Q :=
    Matrix.nonsing_inv_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')
  have hS₁_mul_inv : S₁ * S₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hdet₁.ne')
  have hS₁_inv_mul : S₁⁻¹ * S₁ = 1 :=
    Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hdet₁.ne')
  have hS₂_inv_mul : S₂⁻¹ * S₂ = 1 :=
    Matrix.nonsing_inv_mul S₂ (isUnit_iff_ne_zero.mpr hdet₂.ne')
  have hSs_mul_inv : Ss * Ss⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Ss (isUnit_iff_ne_zero.mpr hSs.det_pos.ne')
  have hmul_Q : S₁ * Q * S₂ = Ss := by
    simp only [Q, Ss, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hS₁_mul_inv, Matrix.one_mul, Matrix.mul_assoc, hS₂_inv_mul, Matrix.mul_one, add_comm]
  have hdet_Q : S₁.det * Q.det * S₂.det = Ss.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hmul_Q]
  have hdet_Seff : Seff.det = S₁.det * S₂.det / Ss.det := by
    change Q⁻¹.det = S₁.det * S₂.det / Ss.det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hSs_ne : Ss.det ≠ 0 := hSs.det_pos.ne'
    have hQ_ne : Q.det ≠ 0 := hQ.det_pos.ne'
    field_simp
    rw [← hdet_Q]
    ring
  have hlin_mul : ∀ (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι),
      A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := fun A B v ↦ by
    change WithLp.toLp 2 (A *ᵥ (B *ᵥ v.ofLp)) = WithLp.toLp 2 ((A * B) *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec]
  have hlin_one : ∀ v : EuclideanSpace ℝ ι, (1 : Matrix ι ι ℝ).toEuclideanLin v = v := fun v ↦ by
    change WithLp.toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ v.ofLp) = v
    simp
  have hsymm : ∀ (A : Matrix ι ι ℝ), A.IsHermitian →
      ∀ a b : EuclideanSpace ℝ ι, ⟪a, A.toEuclideanLin b⟫ = ⟪b, A.toEuclideanLin a⟫ :=
    fun A hA a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change (A *ᵥ b.ofLp) ⬝ᵥ a.ofLp = (A *ᵥ a.ofLp) ⬝ᵥ b.ofLp
      have hAT : Aᵀ = A := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
      rw [dotProduct_comm (A *ᵥ b.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT]
  let w : EuclideanSpace ℝ ι := Ss⁻¹.toEuclideanLin (μ₂ - μ₁)
  let m : EuclideanSpace ℝ ι := μ₁ + s • S₁.toEuclideanLin w
  have hSs_w : Ss.toEuclideanLin w = μ₂ - μ₁ := by
    dsimp [w]
    rw [hlin_mul, hSs_mul_inv, hlin_one]
  have hm1 : m - μ₁ = s • S₁.toEuclideanLin w := by
    dsimp [m]; abel
  have hm2 : m - μ₂ = -(1 - s) • S₂.toEuclideanLin w := by
    have hSs_exp : Ss.toEuclideanLin w =
        s • S₁.toEuclideanLin w + (1 - s) • S₂.toEuclideanLin w := by
      simp only [Ss, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    have hdiff : s • S₁.toEuclideanLin w = (μ₂ - μ₁) - (1 - s) • S₂.toEuclideanLin w := by
      rw [← hSs_w, hSs_exp]; abel
    rw [show m - μ₂ = μ₁ + s • S₁.toEuclideanLin w - μ₂ by rfl, hdiff, neg_smul]
    abel
  have hS1inv_m1 : S₁⁻¹.toEuclideanLin (m - μ₁) = s • w := by
    rw [hm1, map_smul, hlin_mul, hS₁_inv_mul, hlin_one]
  have hS2inv_m2 : S₂⁻¹.toEuclideanLin (m - μ₂) = -(1 - s) • w := by
    rw [hm2, map_smul, hlin_mul, hS₂_inv_mul, hlin_one]
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      (1 - s) * ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ +
          s * ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ =
        ⟪x - m, Seff⁻¹.toEuclideanLin (x - m)⟫ +
          s * (1 - s) * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ := fun x ↦ by
    set u := x - m
    have hx1 : x - μ₁ = u + (m - μ₁) := by dsimp [u]; abel
    have hx2 : x - μ₂ = u + (m - μ₂) := by dsimp [u]; abel
    have hq1 : ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ =
        ⟪u, S₁⁻¹.toEuclideanLin u⟫ + 2 * s * ⟪u, w⟫ + s ^ 2 * ⟪S₁.toEuclideanLin w, w⟫ := by
      rw [hx1, map_add, inner_add_left, inner_add_right, inner_add_right,
        hsymm S₁⁻¹ hS₁.inv.isHermitian (m - μ₁) u, hS1inv_m1, hm1,
        inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have hq2 : ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ =
        ⟪u, S₂⁻¹.toEuclideanLin u⟫ - 2 * (1 - s) * ⟪u, w⟫ +
          (1 - s) ^ 2 * ⟪S₂.toEuclideanLin w, w⟫ := by
      rw [hx2, map_add, inner_add_left, inner_add_right, inner_add_right,
        hsymm S₂⁻¹ hS₂.inv.isHermitian (m - μ₂) u, hS2inv_m2, hm2,
        inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have hQu : ⟪u, Seff⁻¹.toEuclideanLin u⟫ =
        (1 - s) * ⟪u, S₁⁻¹.toEuclideanLin u⟫ + s * ⟪u, S₂⁻¹.toEuclideanLin u⟫ := by
      rw [hSeff_inv]
      have hQ_exp : Q.toEuclideanLin u =
          (1 - s) • S₁⁻¹.toEuclideanLin u + s • S₂⁻¹.toEuclideanLin u := by
        simp only [Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [hQ_exp, inner_add_right, inner_smul_right, inner_smul_right]
    have hSsw : s * ⟪S₁.toEuclideanLin w, w⟫ + (1 - s) * ⟪S₂.toEuclideanLin w, w⟫ =
        ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ := by
      have hSs_exp : Ss.toEuclideanLin w =
          s • S₁.toEuclideanLin w + (1 - s) • S₂.toEuclideanLin w := by
        simp only [Ss, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have hinner : ⟪Ss.toEuclideanLin w, w⟫ =
          s * ⟪S₁.toEuclideanLin w, w⟫ + (1 - s) * ⟪S₂.toEuclideanLin w, w⟫ := by
        rw [hSs_exp, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
      rw [← hinner, hSs_w]
    rw [hq1, hq2, hQu, ← hSsw]
    ring
  have hconst : (S₁.det ^ (-(1 : ℝ) / 2)) ^ (1 - s) * (S₂.det ^ (-(1 : ℝ) / 2)) ^ s =
      Real.exp (-(2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s))))) *
        Seff.det ^ (-(1 : ℝ) / 2) := by
    have hdet_Seff_pos : 0 < Seff.det := hSeff.det_pos
    have hdet_Ss_pos : 0 < Ss.det := hSs.det_pos
    have hdenom_pos : 0 < S₁.det ^ s * S₂.det ^ (1 - s) := by positivity
    rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hdet₁ _),
      Real.rpow_def_of_pos (Real.rpow_pos_of_pos hdet₂ _),
      Real.rpow_def_of_pos hdet_Seff_pos,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hdet_Seff, Real.log_rpow hdet₁, Real.log_rpow hdet₂,
      Real.log_div hdet_Ss_pos.ne' hdenom_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hdet₁ s).ne' (Real.rpow_pos_of_pos hdet₂ (1 - s)).ne',
      Real.log_rpow hdet₁, Real.log_rpow hdet₂,
      Real.log_div (mul_pos hdet₁ hdet₂).ne' hdet_Ss_pos.ne',
      Real.log_mul hdet₁.ne' hdet₂.ne']
    ring
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDF μ₁ S₁ x ^ (1 - s) *
          TauCeti.Probability.multivariateGaussianPDF μ₂ S₂ x ^ s =
        ENNReal.ofReal (Real.exp (-gaussianChernoffObj s μ₁ μ₂ S₁ S₂)) *
          TauCeti.Probability.multivariateGaussianPDF m Seff x := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [ENNReal.ofReal_rpow_of_pos
        (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet₁ μ₁ x),
      ENNReal.ofReal_rpow_of_pos
        (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet₂ μ₂ x),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₁ S₁ x) _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      gaussianChernoffObj_def]
    dsimp only
    set p : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
    have hp : 0 < p := by positivity
    have hd1 : 0 < S₁.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet₁ _
    have hd2 : 0 < S₂.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet₂ _
    rw [Real.mul_rpow (mul_pos hp hd1).le (Real.exp_pos _).le,
      Real.mul_rpow (mul_pos hp hd2).le (Real.exp_pos _).le,
      Real.mul_rpow hp.le hd1.le, Real.mul_rpow hp.le hd2.le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hppow : p ^ (1 - s) * p ^ s = p := by
      rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    have hexp_eq :
        Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * (1 - s)) *
          Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * s) =
        Real.exp (-(s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫)) *
          Real.exp (-⟪x - m, Seff⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith [hquad x]
    have hsplit :
        Real.exp (-(s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ +
          2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s))))) =
        Real.exp (-(s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫)) *
          Real.exp (-(2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s))))) := by
      rw [neg_add, Real.exp_add]
    calc p ^ (1 - s) * (S₁.det ^ (-(1 : ℝ) / 2)) ^ (1 - s) *
          Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * (1 - s)) *
          (p ^ s * (S₂.det ^ (-(1 : ℝ) / 2)) ^ s *
            Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * s))
        = (p ^ (1 - s) * p ^ s) *
          ((S₁.det ^ (-(1 : ℝ) / 2)) ^ (1 - s) * (S₂.det ^ (-(1 : ℝ) / 2)) ^ s) *
          (Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * (1 - s)) *
            Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * s)) := by ring
      _ = p * (Real.exp (-(2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s))))) *
            Seff.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫)) *
            Real.exp (-⟪x - m, Seff⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by
          rw [hppow, hconst, hexp_eq]
      _ = Real.exp (-(s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ +
            2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s))))) *
          (p * Seff.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - m, Seff⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by
          rw [hsplit]; ring
  have hac₂ : multivariateGaussian μ₂ S₂ ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ μ₂]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hac₂ h1s h1s_lt, sub_sub_cancel]
  have hae : (fun x ↦ (multivariateGaussian μ₁ S₁).rnDeriv volume x ^ (1 - s) *
        (multivariateGaussian μ₂ S₂).rnDeriv volume x ^ s) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (Real.exp (-gaussianChernoffObj s μ₁ μ₂ S₁ S₂)) *
        TauCeti.Probability.multivariateGaussianPDF m Seff x := by
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS₁ μ₁,
      TauCeti.Probability.rnDeriv_multivariateGaussian hS₂ μ₂] with x h₁ h₂
    rw [h₁, h₂, hpt x]
  rw [lintegral_congr_ae hae, lintegral_const_mul _
    (TauCeti.Probability.measurable_multivariateGaussianPDF m Seff)]
  have hint : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m Seff x ∂volume = 1 := by
    have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hSeff m
    have h1 : (multivariateGaussian m Seff) Set.univ = 1 := measure_univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  rw [hint, mul_one]

/-- For `s ∈ (0, 1)`, `(-ENNReal.log (H_{1-s}(p₁, p₂))).toENNReal` between nondegenerate
multivariate Gaussians equals `ENNReal.ofReal (gaussianChernoffObj s μ₁ μ₂ S₁ S₂)`. -/
theorem neg_ennrealLog_hellingerIntegral_one_sub_multivariateGaussian
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (-ENNReal.log (hellingerIntegral (1 - s)
      (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂))).toENNReal =
      ENNReal.ofReal (gaussianChernoffObj s μ₁ μ₂ S₁ S₂) := by
  rw [hellingerIntegral_one_sub_multivariateGaussian hs μ₁ μ₂ hS₁ hS₂,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_neg, neg_neg,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

/-- **General Gaussian Chernoff information**: for positive-definite
covariances `S₁, S₂`,
`chernoffInfo (N(μ₁, S₁)) (N(μ₂, S₂)) = ⨆ s ∈ [0, 1], ENNReal.ofReal (gaussianChernoffObj ...)`.
-/
theorem chernoffInfo_multivariateGaussian_eq_iSup_gaussianChernoffObj
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    chernoffInfo (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ⨆ s ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (gaussianChernoffObj s μ₁ μ₂ S₁ S₂) := by
  have h0_obj : gaussianChernoffObj 0 μ₁ μ₂ S₁ S₂ = 0 := by
    simp [gaussianChernoffObj_def, hS₂.det_pos.ne']
  have h1_obj : gaussianChernoffObj 1 μ₁ μ₂ S₁ S₂ = 0 := by
    simp [gaussianChernoffObj_def, hS₁.det_pos.ne']
  have h0_hel :
      hellingerIntegral 0 (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 :=
    hellingerIntegral_zero_eq_one_iff.mpr
      (multivariateGaussian_absolutelyContinuous_multivariateGaussian μ₂ μ₁ hS₂ hS₁)
  have h1_hel :
      hellingerIntegral 1 (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 := by
    have := Measure.haveLebesgueDecomposition_of_finiteMeasure
      (μ := multivariateGaussian μ₁ S₁) (ν := multivariateGaussian μ₂ S₂)
    rw [hellingerIntegral_one_of_ac
      (multivariateGaussian_absolutelyContinuous_multivariateGaussian μ₁ μ₂ hS₁ hS₂),
      measure_univ]
  refine le_antisymm ?_ ?_
  · rw [chernoffInfo_def]
    refine iSup₂_le fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [h0_hel]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [h1_hel]
    have hs : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht1, sub_lt_self 1 ht0⟩
    rw [← sub_sub_cancel 1 t,
      neg_ennrealLog_hellingerIntegral_one_sub_multivariateGaussian hs μ₁ μ₂ hS₁ hS₂]
    exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal (gaussianChernoffObj s μ₁ μ₂ S₁ S₂))
      (1 - t) ⟨hs.1.le, hs.2.le⟩
  · refine iSup₂_le fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs0; · simp [h0_obj]
    rcases eq_or_lt_of_le hs.2 with rfl | hs1; · simp [h1_obj]
    rw [← neg_ennrealLog_hellingerIntegral_one_sub_multivariateGaussian ⟨hs0, hs1⟩ μ₁ μ₂ hS₁ hS₂,
      chernoffInfo_def]
    exact le_iSup₂ (f := fun t _ ↦
      (-ENNReal.log (hellingerIntegral t
        (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂))).toENNReal)
      (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩

private lemma inner_posDef_inv_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- **Equal-covariance Chernoff information closed form**:
`C(N(μ₁, Σ), N(μ₂, Σ)) = ENNReal.ofReal (8⁻¹ * ⟪μ₂ - μ₁, Σ⁻¹ (μ₂ - μ₁)⟫)`. -/
theorem chernoffInfo_same_cov_eq_ofReal (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      ENNReal.ofReal (8⁻¹ * ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) := by
  rw [chernoffInfo_multivariateGaussian_eq_iSup_gaussianChernoffObj μ₁ μ₂ hS hS]
  set q : ℝ := ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫
  have hq : 0 ≤ q := inner_posDef_inv_nonneg hS (μ₂ - μ₁)
  have hobj : ∀ s : ℝ, gaussianChernoffObj s μ₁ μ₂ S S = s * (1 - s) / 2 * q := fun s ↦ by
    rw [gaussianChernoffObj_def, show s • S + (1 - s) • S = S by
        rw [← add_smul, add_sub_cancel, one_smul],
      ← Real.rpow_add hS.det_pos, add_sub_cancel, Real.rpow_one, div_self hS.det_pos.ne',
      Real.log_one, mul_zero, add_zero]
  refine le_antisymm (iSup₂_le fun s _ ↦ ?_) ?_
  · rw [hobj s]
    have : s * (1 - s) ≤ 4⁻¹ := by nlinarith [sq_nonneg (s - 2⁻¹)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [show (8⁻¹ * q : ℝ) = gaussianChernoffObj (2⁻¹ : ℝ) μ₁ μ₂ S S by rw [hobj]; ring]
    exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal (gaussianChernoffObj s μ₁ μ₂ S S))
      (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩

/-- **Equal-covariance Chernoff–KLD equivalence (Section 4.1, L245)**:
`C(N(μ₁, Σ), N(μ₂, Σ)) = 4⁻¹ * D(N(μ₁, Σ) ‖ N(μ₂, Σ))` in `ℝ`. -/
theorem toReal_chernoffInfo_same_cov_eq_quarter_klDiv (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal =
      4⁻¹ * (klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal := by
  rw [chernoffInfo_same_cov_eq_ofReal μ₁ μ₂ hS,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (inner_posDef_inv_nonneg hS _)),
    toReal_klDiv_same_cov μ₁ μ₂ hS, kldMeanTerm_def]
  ring

private lemma chernoffInfo_self_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    chernoffInfo μ μ = 0 := by
  rw [chernoffInfo_def]
  exact le_antisymm (iSup₂_le fun s hs ↦ by simp [hellingerIntegral_self μ hs.1]) bot_le

end ChernoffGaussian

/-! ### 2. Rank-1 LDA projection optimality (`lem:LDA`) -/

section LemmaLDA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binary LDA 1-by-`d` projection matrix whose sole row is `S⁻¹ (μ₂ - μ₁)`. -/
def ldaProjMatrix (μ₁ μ₂ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Matrix (Fin 1) ι ℝ :=
  Matrix.of fun _ j ↦ (S⁻¹.toEuclideanLin (μ₂ - μ₁)) j

/-- Definitional unfolding of `ldaProjMatrix`. -/
theorem ldaProjMatrix_def (μ₁ μ₂ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ldaProjMatrix μ₁ μ₂ S = Matrix.of fun _ j ↦ (S⁻¹.toEuclideanLin (μ₂ - μ₁)) j := by
  rfl

/-- Entrywise evaluation of `ldaProjMatrix`. -/
@[simp, grind =]
theorem ldaProjMatrix_apply (μ₁ μ₂ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (i : Fin 1) (j : ι) :
    ldaProjMatrix μ₁ μ₂ S i j = (S⁻¹.toEuclideanLin (μ₂ - μ₁)) j := by
  rw [ldaProjMatrix_def]
  rfl

private lemma ldaProjMatrix_toEuclideanLin_apply (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (ldaProjMatrix μ₁ μ₂ S).toEuclideanLin x 0 = ⟪S⁻¹.toEuclideanLin (μ₂ - μ₁), x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ((ldaProjMatrix μ₁ μ₂ S) *ᵥ x.ofLp) 0 = _
  simp [Matrix.mulVec, dotProduct, ldaProjMatrix_apply, mul_comm]

private lemma ldaProjMatrix_mul_cov_mul_transpose (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ldaProjMatrix μ₁ μ₂ S * S * (ldaProjMatrix μ₁ μ₂ S)ᵀ =
      Matrix.diagonal (fun _ : Fin 1 ↦ ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) := by
  let a : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin (μ₂ - μ₁)
  have hSa : S.toEuclideanLin a = μ₂ - μ₁ := by
    change S.toEuclideanLin (S⁻¹.toEuclideanLin (μ₂ - μ₁)) = μ₂ - μ₁
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
    simp
  ext i k
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : k = 0 := Fin.eq_zero k
  rw [Matrix.diagonal_apply_eq, Matrix.mul_apply]
  have hinner :
      (∑ j : ι, (ldaProjMatrix μ₁ μ₂ S * S) 0 j * (ldaProjMatrix μ₁ μ₂ S)ᵀ j 0) =
        ⟪S.toEuclideanLin a, a⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      ldaProjMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (a.ofLp j)]
    congr 1
    change (∑ l : ι, a.ofLp l * S l j) = (S *ᵥ a.ofLp) j
    rw [Matrix.mulVec]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show S l j = S j l by
        simpa [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun hS.isHermitian.eq j) l,
      mul_comm]
  rw [hinner, hSa, real_inner_comm]

private lemma inner_posDef_inv_pos {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ : μ₁ ≠ μ₂)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ := by
  have hne : (μ₂ - μ₁).ofLp ≠ 0 := fun h ↦
    hμ (sub_eq_zero.mp (PiLp.ext fun k ↦ congrFun h k)).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change 0 < (μ₂ - μ₁).ofLp ⬝ᵥ (S⁻¹ *ᵥ (μ₂ - μ₁).ofLp)
  simpa only [RCLike.re_to_real, star_trivial] using hS.inv.re_dotProduct_pos hne

/-- For distinct means `μ₁ ≠ μ₂` and `S.PosDef`, the projected variance
`ldaProjMatrix μ₁ μ₂ S * S * (ldaProjMatrix μ₁ μ₂ S)ᵀ` is a positive-definite `1 × 1` matrix. -/
theorem posDef_ldaProjMatrix_mul_cov_mul_transpose {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hμ : μ₁ ≠ μ₂) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (ldaProjMatrix μ₁ μ₂ S * S * (ldaProjMatrix μ₁ μ₂ S)ᵀ).PosDef := by
  rw [ldaProjMatrix_mul_cov_mul_transpose μ₁ μ₂ hS]
  exact Matrix.PosDef.diagonal fun _ ↦ inner_posDef_inv_pos hμ hS

/-- For distinct means `μ₁ ≠ μ₂` and `S.PosDef`, `ldaProjMatrix μ₁ μ₂ S` has rank `1`. -/
theorem ldaProjMatrix_rank_eq_one {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hμ : μ₁ ≠ μ₂) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (ldaProjMatrix μ₁ μ₂ S).rank = 1 := by
  simpa only [Fintype.card_fin] using
    (hS.mul_mul_transpose_same_iff_rank_eq_card (ldaProjMatrix μ₁ μ₂ S)).mp
      (posDef_ldaProjMatrix_mul_cov_mul_transpose hμ hS)

private lemma ldaProjMatrix_mahalanobis_eq {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hμ : μ₁ ≠ μ₂) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let A := ldaProjMatrix μ₁ μ₂ S
    ⟪A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁,
        (A * S * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁)⟫ =
      ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ := by
  intro A
  set q : ℝ := ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫
  have hq_pos : 0 < q := inner_posDef_inv_pos hμ hS
  have hAS : A * S * Aᵀ = Matrix.diagonal (fun _ : Fin 1 ↦ q) :=
    ldaProjMatrix_mul_cov_mul_transpose μ₁ μ₂ hS
  have hAS_inv : (A * S * Aᵀ)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ q⁻¹) := by
    rw [hAS]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; simp [hq_pos.ne']
  have hdiff : (A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁) 0 = q := by
    rw [← map_sub]
    simpa only [q, real_inner_comm] using ldaProjMatrix_toEuclideanLin_apply μ₁ μ₂ S (μ₂ - μ₁)
  rw [hAS_inv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_one]
  change (Matrix.diagonal (fun _ : Fin 1 ↦ q⁻¹) *ᵥ
      (A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁).ofLp) 0 *
      (A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁) 0 = q
  rw [Matrix.mulVec_diagonal, hdiff]
  field_simp [hq_pos.ne']

/-- **Lemma 2, KLD preservation**: projecting onto the 1D LDA direction
preserves the entire equal-covariance multivariate Gaussian KLD. -/
theorem klDiv_projectedGaussian_ldaProjMatrix_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₁ S)
        (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₂ S) =
      klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  by_cases hμ : μ₁ = μ₂
  · subst hμ; rw [projectedGaussian_eq _ _ hS.posSemidef, klDiv_self, klDiv_self]
  · let A := ldaProjMatrix μ₁ μ₂ S
    have hAS := posDef_ldaProjMatrix_mul_cov_mul_transpose hμ hS
    rw [projectedGaussian_eq A μ₁ hS.posSemidef, projectedGaussian_eq A μ₂ hS.posSemidef,
      klDiv_multivariateGaussian_same_cov _ _ hAS, klDiv_multivariateGaussian_same_cov _ _ hS,
      ldaProjMatrix_mahalanobis_eq hμ hS]

/-- **Lemma 2, Chernoff information preservation**: projecting onto the 1D LDA
direction preserves the entire equal-covariance Chernoff information. -/
theorem chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    chernoffInfo (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₁ S)
        (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₂ S) =
      chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    rw [projectedGaussian_eq _ _ hS.posSemidef, chernoffInfo_self_measure,
      chernoffInfo_self_measure]
  · let A := ldaProjMatrix μ₁ μ₂ S
    have hAS := posDef_ldaProjMatrix_mul_cov_mul_transpose hμ hS
    rw [projectedGaussian_eq A μ₁ hS.posSemidef, projectedGaussian_eq A μ₂ hS.posSemidef,
      chernoffInfo_same_cov_eq_ofReal _ _ hAS, chernoffInfo_same_cov_eq_ofReal _ _ hS,
      ldaProjMatrix_mahalanobis_eq hμ hS]

/-- **Lemma 2, KLD optimality over all linear projections**: any linear
projection `B : Matrix κ ι ℝ` achieves at most the KLD of the 1D LDA projection. -/
theorem klDiv_projectedGaussian_le_ldaProjMatrix {κ : Type*} [Finite κ]
    (B : Matrix κ ι ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (projectedGaussian B μ₁ S) (projectedGaussian B μ₂ S) ≤
      klDiv (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₁ S)
        (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₂ S) := by
  rw [klDiv_projectedGaussian_ldaProjMatrix_same_cov μ₁ μ₂ hS]
  exact klDiv_projectedGaussian_le B μ₁ μ₂ S S

/-- **Lemma 2, Chernoff optimality over all linear projections**: any linear
projection `B : Matrix κ ι ℝ` achieves at most the Chernoff information of the 1D LDA
projection. -/
theorem chernoffInfo_projectedGaussian_le_ldaProjMatrix {κ : Type*} [Finite κ]
    (B : Matrix κ ι ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    chernoffInfo (projectedGaussian B μ₁ S) (projectedGaussian B μ₂ S) ≤
      chernoffInfo (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₁ S)
        (projectedGaussian (ldaProjMatrix μ₁ μ₂ S) μ₂ S) := by
  have := Fintype.ofFinite κ
  have := Classical.decEq κ
  rw [chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov μ₁ μ₂ hS,
    projectedGaussian_def, projectedGaussian_def]
  exact chernoffInfo_map_le _ _ B.toEuclideanLin.continuous_of_finiteDimensional.measurable

/-- Existence of a rank-1 projection preserving both KLD and Chernoff information for equal
covariances when `1 ≤ d`, handling both `μ₁ ≠ μ₂` and `μ₁ = μ₂`. -/
theorem exists_rank_one_proj_preserving_klDiv_chernoffInfo_same_cov {d : ℕ} (hd : 1 ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ A : Matrix (Fin 1) (Fin d) ℝ, A.rank = 1 ∧
      klDiv (projectedGaussian A μ₁ S) (projectedGaussian A μ₂ S) =
        klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) ∧
      chernoffInfo (projectedGaussian A μ₁ S) (projectedGaussian A μ₂ S) =
        chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    let A : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ if j = ⟨0, hd⟩ then 1 else 0
    have hA_one : A * (1 : Matrix (Fin d) (Fin d) ℝ) * Aᵀ = 1 := by
      ext i k; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero k
      simp [A, Matrix.mul_apply]
    have hA_rank : A.rank = 1 := by
      simpa only [Fintype.card_fin] using
        (Matrix.PosDef.one.mul_mul_transpose_same_iff_rank_eq_card A).mp
          (by rw [hA_one]; exact Matrix.PosDef.one)
    refine ⟨A, hA_rank, ?_, ?_⟩
    · rw [projectedGaussian_eq _ _ hS.posSemidef, klDiv_self, klDiv_self]
    · rw [projectedGaussian_eq _ _ hS.posSemidef, chernoffInfo_self_measure,
        chernoffInfo_self_measure]
  · exact ⟨ldaProjMatrix μ₁ μ₂ S, ldaProjMatrix_rank_eq_one hμ hS,
      klDiv_projectedGaussian_ldaProjMatrix_same_cov μ₁ μ₂ hS,
      chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov μ₁ μ₂ hS⟩

end LemmaLDA

/-! ### 3. Generalized eigendecomposition characterization (`lem:generalized`) -/

section LemmaGeneralized

/-- Generalized eigenpairs of `(S₂, S₁)` correspond bijectively via `v ↦ S₁^{1/2} v` to ordinary
eigenpairs of `whitenedCov S₁ S₂ = S₁⁻¹/² S₂ S₁⁻¹/²`. -/
theorem isPencilEigenpair_iff_whitenedCov_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (S₂ : Matrix ι ι ℝ) (lam : ℝ) (v : ι → ℝ) :
    Matrix.IsPencilEigenpair S₂ S₁ lam v ↔
      Matrix.IsPencilEigenpair (whitenedCov S₁ S₂) 1 lam (Matrix.covSqrt S₁ *ᵥ v) := by
  let R := Matrix.posDefInvSqrt S₁
  let C := Matrix.covSqrt S₁
  have hRC := hS₁.posDefInvSqrt_mul_covSqrt
  have hCR := hS₁.covSqrt_mul_posDefInvSqrt
  have hcancel : ∀ x : ι → ℝ, C *ᵥ (R *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hCR, Matrix.one_mulVec]
  have hcancel' : ∀ x : ι → ℝ, R *ᵥ (C *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hRC, Matrix.one_mulVec]
  have hLHS : whitenedCov S₁ S₂ *ᵥ (C *ᵥ v) = R *ᵥ (S₂ *ᵥ v) := by
    rw [whitenedCov_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (R * S₂) R C, hRC,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hRHS : lam • ((1 : Matrix ι ι ℝ) *ᵥ (C *ᵥ v)) = R *ᵥ (lam • (S₁ *ᵥ v)) := by
    rw [Matrix.one_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
      ← hS₁.posSemidef.covSqrt_mul_self, Matrix.mulVec_mulVec, ← Matrix.mul_assoc R C C,
      hRC, Matrix.one_mul]
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff]
  refine ⟨fun ⟨hv, heq⟩ ↦ ⟨fun h0 ↦ hv ?_, by rw [hLHS, hRHS, heq]⟩,
      fun ⟨hCv, heq⟩ ↦ ⟨fun hv ↦ hCv (by rw [hv, Matrix.mulVec_zero]), ?_⟩⟩
  · rw [← hcancel' v, h0, Matrix.mulVec_zero]
  · rw [hLHS, hRHS] at heq; rw [← hcancel (S₂ *ᵥ v), heq, hcancel]

/-- Dimension of the row space `LinearMap.range Aᵀ.toEuclideanLin` for any full-row-rank
matrix `A : Matrix (Fin r) (Fin d) ℝ`. -/
theorem finrank_range_transpose_of_rank_eq {d r : ℕ}
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    Module.finrank ℝ (LinearMap.range Aᵀ.toEuclideanLin) = r := by
  have hAAt : (A * Aᵀ).PosDef := by
    simpa only [Matrix.mul_one] using posDef_congr_of_rank_eq Matrix.PosDef.one hA
  have hdet : IsUnit (A * Aᵀ).det := hAAt.det_pos.ne'.isUnit
  have hinj : Function.Injective Aᵀ.toEuclideanLin := fun x y hxy ↦ by
    have hcomp : ∀ z, ((A * Aᵀ)⁻¹ * A).toEuclideanLin (Aᵀ.toEuclideanLin z) = z := fun z ↦ by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdet]
      simp
    simpa only [hcomp] using congrArg ((A * Aᵀ)⁻¹ * A).toEuclideanLin hxy
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- Dimension of the row space of `topGProjMatrix` equals `r`. -/
theorem finrank_range_transpose_topGProjMatrix {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    Module.finrank ℝ (LinearMap.range
      (topGProjMatrix hrd S₁ S₂ hS₁ hS₂)ᵀ.toEuclideanLin) = r :=
  finrank_range_transpose_of_rank_eq (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂)

/-- The range of `Aᵀ.toEuclideanLin` is literally the span of the rows of `A`. -/
theorem range_transpose_toEuclideanLin_eq_span_rows {d r : ℕ}
    (A : Matrix (Fin r) (Fin d) ℝ) :
    LinearMap.range Aᵀ.toEuclideanLin =
      Submodule.span ℝ (Set.range fun i : Fin r ↦ WithLp.toLp 2 (A i)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro y ⟨x, rfl⟩
    rw [show Aᵀ.toEuclideanLin x = ∑ i : Fin r, (x i) • WithLp.toLp 2 (A i) by
      ext k; change (Aᵀ *ᵥ x.ofLp) k = _; simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro y ⟨i, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single i (1 : ℝ)), ?_⟩
    ext k; change (Aᵀ *ᵥ Pi.single i (1 : ℝ)) k = A i k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Lemma 3**: for `r ≤ d` and positive-definite `S₁, S₂`,
`topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian` has rank `r`, row space of dimension `r`, rows
equal to generalized eigenvectors of `(S₂, S₁)` for the top-`r` eigenvalues ordered by `gFun`,
and maximizes `D(q₁ ‖ q₂)` over all rank-`r` matrices `B : Matrix (Fin r) (Fin d) ℝ`. -/
theorem lem_generalized_optimal_subspace {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let A := topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian
    A.rank = r ∧
      Module.finrank ℝ (LinearMap.range Aᵀ.toEuclideanLin) = r ∧
      (∀ i : Fin r, Matrix.IsPencilEigenpair S₂ S₁
        (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) (A i)) ∧
      (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
        (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal ≤
          (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal) := by
  intro hW perm A
  refine ⟨topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian,
    finrank_range_transpose_topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian,
    fun i ↦ isPencilEigenpair_topGProjMatrix_row hrd S₁ S₂ hS₁ hS₂.isHermitian i,
    fun B hB ↦ ?_⟩
  rw [toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix hrd μ hS₁ hS₂]
  exact toReal_klDiv_projectedGaussian_same_mean_le_topG hrd μ hS₁ hS₂ hB

end LemmaGeneralized

/-! ### 4. Order-invariance under `[1, ∞)` or `(0, 1]` generalized eigenvalues (`thm:order`) -/

section TheoremOrder

/-- Generalized eigenpairs of `(S₂, S₁)` and `(S₁, S₂)` have identical eigenvectors and positive
reciprocal eigenvalues when `S₁, S₂` are positive definite. -/
theorem isPencilEigenpair_swap_iff {ι : Type*} [Fintype ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (lam : ℝ) (v : ι → ℝ) :
    Matrix.IsPencilEigenpair S₂ S₁ lam v ↔
      0 < lam ∧ Matrix.IsPencilEigenpair S₁ S₂ lam⁻¹ v := by
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff]
  refine ⟨fun ⟨hv, heq⟩ ↦ ?_, fun ⟨hlam, hv, heq⟩ ↦ ⟨hv, ?_⟩⟩
  · have hq₁ : 0 < v ⬝ᵥ (S₁ *ᵥ v) := by
      simpa only [RCLike.re_to_real, star_trivial] using hS₁.re_dotProduct_pos hv
    have hq₂ : 0 < v ⬝ᵥ (S₂ *ᵥ v) := by
      simpa only [RCLike.re_to_real, star_trivial] using hS₂.re_dotProduct_pos hv
    have hdot : v ⬝ᵥ (S₂ *ᵥ v) = lam * (v ⬝ᵥ (S₁ *ᵥ v)) := by
      rw [heq, dotProduct_smul, smul_eq_mul]
    have hlam : 0 < lam := by nlinarith
    exact ⟨hlam, hv, by rw [heq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]⟩
  · rw [heq, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]

private lemma eigenvaluesInc_eq_eigenvalues_rev {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (i : Fin (Fintype.card (Fin d))) :
    hM.eigenvaluesInc i =
      hM.eigenvalues ((Fin.revPerm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))) i) := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Equiv.trans_apply, Fin.revPerm_apply]
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

private lemma toReal_klDiv_projectedGaussian_same_mean_eq_sum {d r : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    let hWr := isHermitian_whitenedCov (posDef_congr_of_rank_eq hS₁ hA)
      (posDef_congr_of_rank_eq hS₂ hA).isHermitian
    (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal =
      ∑ i : Fin (Fintype.card (Fin r)), gFun (hWr.eigenvaluesInc i) := by
  intro hWr
  let er : Fin (Fintype.card (Fin r)) ≃ Fin r :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))
  rw [projectedGaussian_eq A μ hS₁.posSemidef, projectedGaussian_eq A μ hS₂.posSemidef,
    toReal_klDiv_same_mean _ (posDef_congr_of_rank_eq hS₁ hA) (posDef_congr_of_rank_eq hS₂ hA),
    kldCovTerm_eq_sum_gFun (posDef_congr_of_rank_eq hS₁ hA) (posDef_congr_of_rank_eq hS₂ hA),
    ← Equiv.sum_comp er (fun k ↦ gFun (hWr.eigenvalues k))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eigenvaluesInc_eq_eigenvalues_rev hWr i]

/-- Reversed-order projected equal-mean KLD expressed via reciprocals of the eigenvalues of
`whitenedCov (A * S₁ * Aᵀ) (A * S₂ * Aᵀ)`. -/
theorem toReal_klDiv_projectedGaussian_same_mean_swap {d r : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    let hWr := isHermitian_whitenedCov (posDef_congr_of_rank_eq hS₁ hA)
      (posDef_congr_of_rank_eq hS₂ hA).isHermitian
    (klDiv (projectedGaussian A μ S₂) (projectedGaussian A μ S₁)).toReal =
      ∑ i : Fin (Fintype.card (Fin r)), gFun ((hWr.eigenvaluesInc i)⁻¹) := by
  intro hWr
  let S₁r := A * S₁ * Aᵀ; let S₂r := A * S₂ * Aᵀ
  have hS₁r : S₁r.PosDef := posDef_congr_of_rank_eq hS₁ hA
  have hS₂r : S₂r.PosDef := posDef_congr_of_rank_eq hS₂ hA
  let Wr := whitenedCov S₁r S₂r; let R := Matrix.posDefInvSqrt S₁r
  have hpos : ∀ i : Fin r, 0 < hWr.eigenvalues i :=
    fun i ↦ (posDef_whitenedCov hS₁r hS₂r).eigenvalues_pos i
  have hdet_Wr : Wr.det = S₂r.det / S₁r.det := by
    dsimp only [Wr]
    rw [whitenedCov_def, Matrix.det_mul, Matrix.det_mul,
      show R.det * S₂r.det * R.det = S₂r.det * (R * R).det by rw [Matrix.det_mul]; ring,
      hS₁r.posDefInvSqrt_mul_self, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]
  have htr : (S₁r⁻¹ * S₂r).trace = Wr.trace := by
    dsimp only [Wr]
    rw [whitenedCov_def, ← hS₁r.posDefInvSqrt_mul_self, Matrix.mul_assoc R R S₂r,
      Matrix.trace_mul_comm R (R * S₂r)]
  have hlog : Real.log (S₁r.det / S₂r.det) = ∑ i : Fin r, Real.log ((hWr.eigenvalues i)⁻¹) := by
    rw [show S₁r.det / S₂r.det = Wr.det⁻¹ by rw [hdet_Wr, inv_div], Real.log_inv,
      show Wr.det = ∏ i : Fin r, hWr.eigenvalues i by simpa using hWr.det_eq_prod_eigenvalues,
      Real.log_prod fun i _ ↦ (hpos i).ne', ← Finset.sum_neg_distrib]
    simp_rw [Real.log_inv]
  have htr_eig : (S₁r⁻¹ * S₂r).trace = ∑ i : Fin r, ((hWr.eigenvalues i)⁻¹)⁻¹ := by
    let U : Matrix (Fin r) (Fin r) ℝ := hWr.eigenvectorUnitary
    have hspec : Wr = U * Matrix.diagonal hWr.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hWr.spectral_theorem
    conv_lhs => rw [htr, hspec]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc,
      Unitary.coe_star_mul_self hWr.eigenvectorUnitary, mul_one, Matrix.trace_diagonal]
    simp_rw [inv_inv]
  let er : Fin (Fintype.card (Fin r)) ≃ Fin r :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))
  rw [projectedGaussian_eq A μ hS₂.posSemidef, projectedGaussian_eq A μ hS₁.posSemidef,
    toReal_klDiv_same_mean _ hS₂r hS₁r, kldCovTerm_def, hlog, htr_eig,
    show (Fintype.card (Fin r) : ℝ) = ∑ _i : Fin r, (1 : ℝ) by simp,
    show 2⁻¹ * (∑ i : Fin r, Real.log ((hWr.eigenvalues i)⁻¹) - ∑ _i : Fin r, (1 : ℝ) +
        ∑ i : Fin r, ((hWr.eigenvalues i)⁻¹)⁻¹) = ∑ i : Fin r, gFun ((hWr.eigenvalues i)⁻¹) by
      simp_rw [gFun_def, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib],
    ← Equiv.sum_comp er (fun k ↦ gFun ((hWr.eigenvalues k)⁻¹))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eigenvaluesInc_eq_eigenvalues_rev hWr i]

/-- `λ ↦ gFun (λ⁻¹)` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_gFun_inv : StrictMonoOn (fun x : ℝ ↦ gFun x⁻¹) (Set.Ici 1) :=
  fun _ hx _ hy h ↦
    let hx0 := lt_of_lt_of_le one_pos hx; let hy0 := lt_trans hx0 h
    strictAntiOn_gFun ⟨inv_pos.mpr hy0, inv_le_one_of_one_le₀ hy⟩
      ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ hx⟩ ((inv_lt_inv₀ hy0 hx0).mpr h)

/-- `λ ↦ gFun (λ⁻¹)` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_gFun_inv : StrictAntiOn (fun x : ℝ ↦ gFun x⁻¹) (Set.Ioc 0 1) :=
  fun _ hx _ hy h ↦ strictMonoOn_gFun ((one_le_inv₀ hy.1).mpr hy.2)
    ((one_le_inv₀ hx.1).mpr hx.2) ((inv_lt_inv₀ hy.1 hx.1).mpr h)

private def projEigInc {d r : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    Fin (Fintype.card (Fin r)) → ℝ :=
  (isHermitian_whitenedCov (posDef_congr_of_rank_eq hS₁ hA)
    (posDef_congr_of_rank_eq hS₂ hA).isHermitian).eigenvaluesInc

private lemma projected_eigenvaluesInc_bounds {d r : ℕ} (hrd : r ≤ d)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) (i : Fin (Fintype.card (Fin r))) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by
      simpa only [Fintype.card_fin] using hrd
    hW.eigenvaluesInc (Fin.castLE hcard i) ≤ projEigInc hS₁ hS₂ hA i ∧
      projEigInc hS₁ hS₂ hA i ≤
        hW.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
          by have := i.2; omega⟩ := by
  intro hW hcard
  let hWr := isHermitian_whitenedCov (posDef_congr_of_rank_eq hS₁ hA)
    (posDef_congr_of_rank_eq hS₂ hA).isHermitian
  let U := Matrix.covSqrt S₁ * Aᵀ * Matrix.posDefInvSqrt (A * S₁ * Aᵀ)
  obtain ⟨hUTU, hW_comp⟩ := whitenedCov_congr_eq_conjTranspose_mul_mul hS₁ S₂ hA
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hW
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUTU)
  change hW.eigenvaluesInc (Fin.castLE hcard i) ≤ hWr.eigenvaluesInc i ∧ hWr.eigenvaluesInc i ≤ _
  rw [Matrix.IsHermitian.eigenvaluesInc_congr
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_comp)
    hWr (Matrix.isHermitian_conjTranspose_mul_mul U hW)]
  exact ⟨hinter.le_eigenvaluesInc i, hinter.eigenvaluesInc_le i⟩

private lemma topG_projEigInc_eq_emb {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (emb : Fin (Fintype.card (Fin r)) ↪ Fin (Fintype.card (Fin d)))
    (hle : ∀ i,
      gFun (projEigInc hS₁ hS₂ (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian) i) ≤
        gFun ((isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvaluesInc (emb i)))
    (hlt : ∀ i,
      projEigInc hS₁ hS₂ (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian) i ≠
        (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvaluesInc (emb i) →
      gFun (projEigInc hS₁ hS₂ (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian) i) <
        gFun ((isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvaluesInc (emb i))) :
    ∀ i, projEigInc hS₁ hS₂ (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian) i =
      (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvaluesInc (emb i) := by
  let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
  let hA₀ := topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  let e_r : Fin r ≃ Fin (Fintype.card (Fin r)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
  let σ : Fin r ↪ Fin d := e_r.toEmbedding.trans (emb.trans e.toEmbedding)
  have hsum_eq :
      ∑ i, gFun (projEigInc hS₁ hS₂ hA₀ i) = ∑ i, gFun (hW.eigenvaluesInc (emb i)) := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) ?_
    change ∑ i, gFun (hW.eigenvaluesInc (emb i)) ≤
      ∑ i, gFun ((isHermitian_whitenedCov (posDef_congr_of_rank_eq hS₁ hA₀)
        (posDef_congr_of_rank_eq hS₂ hA₀).isHermitian).eigenvaluesInc i)
    rw [← toReal_klDiv_projectedGaussian_same_mean_eq_sum μ hS₁ hS₂ hA₀,
      toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix hrd μ hS₁ hS₂]
    have heq : ∑ i, gFun (hW.eigenvaluesInc (emb i)) = ∑ i, gFun (hW.eigenvalues (σ i)) := by
      rw [← Equiv.sum_comp e_r]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [eigenvaluesInc_eq_eigenvalues_rev hW (emb (e_r i))]; rfl
    rw [heq]
    exact sum_comp_le_sum_descOrderPerm hrd (fun k ↦ gFun (hW.eigenvalues k)) σ
  have heq_i := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum_eq
  exact fun i ↦ by_contra fun hne ↦ (hlt i hne).ne (heq_i i (Finset.mem_univ i))

private lemma max_sum_iff_eq_target {d r : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (target : Fin (Fintype.card (Fin r)) → ℝ) (f : ℝ → ℝ)
    (score : Matrix (Fin r) (Fin d) ℝ → ℝ)
    (hscore : ∀ {B : Matrix (Fin r) (Fin d) ℝ} (hB : B.rank = r),
      score B = ∑ i, f (projEigInc hS₁ hS₂ hB i))
    (hle : ∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
      f (projEigInc hS₁ hS₂ hC i) ≤ f (target i))
    (hlt : ∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
      projEigInc hS₁ hS₂ hC i ≠ target i → f (projEigInc hS₁ hS₂ hC i) < f (target i))
    {A₀ : Matrix (Fin r) (Fin d) ℝ} (hA₀ : A₀.rank = r)
    (hA₀_eig : ∀ i, projEigInc hS₁ hS₂ hA₀ i = target i)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r → score B ≤ score A) ↔
      ∀ i, projEigInc hS₁ hS₂ hA i = target i := by
  refine ⟨fun hmax ↦ ?_, fun heig B hB ↦ ?_⟩
  · have hge := hmax A₀ hA₀
    rw [hscore hA₀, hscore hA] at hge; simp_rw [hA₀_eig] at hge
    have heq_i := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle hA i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ ↦ hle hA i) hge)
    exact fun i ↦ by_contra fun hne ↦ (hlt hA i hne).ne (heq_i i (Finset.mem_univ i))
  · rw [hscore hB, hscore hA]
    exact Finset.sum_le_sum fun i _ ↦ by rw [heig i]; exact hle hB i

/-- **Theorem 1**: if all generalized eigenvalues of `(S₂, S₁)` are `≥ 1`
or all are `≤ 1`, then a rank-`r` projection `A` maximizes `D(q₁ ‖ q₂)` if and only if it
maximizes `D(q₂ ‖ q₁)`. -/
theorem order_invariance_same_mean_iff {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hEig : (∀ k : Fin d, 1 ≤ (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues k) ∨
      (∀ k : Fin d, (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues k ≤ 1))
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
      (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal ≤
        (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal) ↔
      (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
        (klDiv (projectedGaussian B μ S₂) (projectedGaussian B μ S₁)).toReal ≤
          (klDiv (projectedGaussian A μ S₂) (projectedGaussian A μ S₁)).toReal) := by
  let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
  have hA₀ := topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_fin] using hrd
  have hs₁ : ∀ {B : Matrix (Fin r) (Fin d) ℝ} (hB : B.rank = r),
      (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal =
        ∑ i, gFun (projEigInc hS₁ hS₂ hB i) :=
    fun hB ↦ toReal_klDiv_projectedGaussian_same_mean_eq_sum μ hS₁ hS₂ hB
  have hs₂ : ∀ {B : Matrix (Fin r) (Fin d) ℝ} (hB : B.rank = r),
      (klDiv (projectedGaussian B μ S₂) (projectedGaussian B μ S₁)).toReal =
        ∑ i, gFun ((projEigInc hS₁ hS₂ hB i)⁻¹) :=
    fun hB ↦ toReal_klDiv_projectedGaussian_same_mean_swap μ hS₁ hS₂ hB
  rcases hEig with hAll | hAll
  · let topFun : Fin (Fintype.card (Fin r)) → Fin (Fintype.card (Fin d)) := fun i ↦
      ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
        by have := i.2; simp only [Fintype.card_fin] at *; omega⟩
    let topEmb : Fin (Fintype.card (Fin r)) ↪ Fin (Fintype.card (Fin d)) :=
      ⟨topFun, fun _ _ h ↦ Fin.ext
        (by have := congrArg Fin.val h; dsimp [topFun] at this; omega)⟩
    have hbounds : ∀ (f : ℝ → ℝ), StrictMonoOn f (Set.Ici 1) →
        (∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          f (projEigInc hS₁ hS₂ hC i) ≤ f (hW.eigenvaluesInc (topEmb i))) ∧
        (∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          projEigInc hS₁ hS₂ hC i ≠ hW.eigenvaluesInc (topEmb i) →
          f (projEigInc hS₁ hS₂ hC i) < f (hW.eigenvaluesInc (topEmb i))) := fun f hf ↦ by
      have h1 : ∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          1 ≤ projEigInc hS₁ hS₂ hC i ∧
            projEigInc hS₁ hS₂ hC i ≤ hW.eigenvaluesInc (topEmb i) := fun hC i ↦ by
        obtain ⟨hlo, hhi⟩ := projected_eigenvaluesInc_bounds hrd hS₁ hS₂ hC i
        exact ⟨le_trans (by rw [eigenvaluesInc_eq_eigenvalues_rev hW]; exact hAll _) hlo, hhi⟩
      exact ⟨fun hC i ↦ hf.monotoneOn (h1 hC i).1 ((h1 hC i).1.trans (h1 hC i).2) (h1 hC i).2,
        fun hC i hne ↦ hf (h1 hC i).1 ((h1 hC i).1.trans (h1 hC i).2)
          (lt_of_le_of_ne (h1 hC i).2 hne)⟩
    obtain ⟨hle_g, hlt_g⟩ := hbounds gFun strictMonoOn_gFun
    obtain ⟨hle_gi, hlt_gi⟩ := hbounds (fun x ↦ gFun x⁻¹) strictMonoOn_gFun_inv
    have hA₀_eig := topG_projEigInc_eq_emb hrd μ hS₁ hS₂ topEmb (hle_g hA₀) (hlt_g hA₀)
    exact (max_sum_iff_eq_target hS₁ hS₂ _ gFun _ hs₁ hle_g hlt_g hA₀ hA₀_eig hA).trans
      (max_sum_iff_eq_target hS₁ hS₂ _ (fun x ↦ gFun x⁻¹) _
        hs₂ hle_gi hlt_gi hA₀ hA₀_eig hA).symm
  · let botEmb : Fin (Fintype.card (Fin r)) ↪ Fin (Fintype.card (Fin d)) :=
      ⟨Fin.castLE hcard, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hbounds : ∀ (f : ℝ → ℝ), StrictAntiOn f (Set.Ioc 0 1) →
        (∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          f (projEigInc hS₁ hS₂ hC i) ≤ f (hW.eigenvaluesInc (botEmb i))) ∧
        (∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          projEigInc hS₁ hS₂ hC i ≠ hW.eigenvaluesInc (botEmb i) →
          f (projEigInc hS₁ hS₂ hC i) < f (hW.eigenvaluesInc (botEmb i))) := fun f hf ↦ by
      have h01 : ∀ {C : Matrix (Fin r) (Fin d) ℝ} (hC : C.rank = r) i,
          0 < hW.eigenvaluesInc (botEmb i) ∧
            hW.eigenvaluesInc (botEmb i) ≤ projEigInc hS₁ hS₂ hC i ∧
            projEigInc hS₁ hS₂ hC i ≤ 1 := fun hC i ↦ by
        obtain ⟨hlo, hhi⟩ := projected_eigenvaluesInc_bounds hrd hS₁ hS₂ hC i
        have hpos : 0 < hW.eigenvaluesInc (Fin.castLE hcard i) := by
          rw [eigenvaluesInc_eq_eigenvalues_rev hW]
          exact (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos _
        have hhi1 : hW.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
            by have := i.2; simp only [Fintype.card_fin] at *; omega⟩ ≤ 1 := by
          rw [eigenvaluesInc_eq_eigenvalues_rev hW]; exact hAll _
        exact ⟨hpos, hlo, hhi.trans hhi1⟩
      exact ⟨fun hC i ↦ hf.antitoneOn ⟨(h01 hC i).1, (h01 hC i).2.1.trans (h01 hC i).2.2⟩
          ⟨lt_of_lt_of_le (h01 hC i).1 (h01 hC i).2.1, (h01 hC i).2.2⟩ (h01 hC i).2.1,
        fun hC i hne ↦ hf ⟨(h01 hC i).1, (h01 hC i).2.1.trans (h01 hC i).2.2⟩
          ⟨lt_of_lt_of_le (h01 hC i).1 (h01 hC i).2.1, (h01 hC i).2.2⟩
          (lt_of_le_of_ne (h01 hC i).2.1 (Ne.symm hne))⟩
    obtain ⟨hle_g, hlt_g⟩ := hbounds gFun strictAntiOn_gFun
    obtain ⟨hle_gi, hlt_gi⟩ := hbounds (fun x ↦ gFun x⁻¹) strictAntiOn_gFun_inv
    have hA₀_eig := topG_projEigInc_eq_emb hrd μ hS₁ hS₂ botEmb (hle_g hA₀) (hlt_g hA₀)
    exact (max_sum_iff_eq_target hS₁ hS₂ _ gFun _ hs₁ hle_g hlt_g hA₀ hA₀_eig hA).trans
      (max_sum_iff_eq_target hS₁ hS₂ _ (fun x ↦ gFun x⁻¹) _
        hs₂ hle_gi hlt_gi hA₀ hA₀_eig hA).symm

/-- Under the hypotheses of Theorem 1, `topGProjMatrix` simultaneously
maximizes both `D(q₁ ‖ q₂)` and `D(q₂ ‖ q₁)`, and its rows are generalized eigenvectors of both
`(S₂, S₁)` and `(S₁, S₂)`. -/
theorem topGProjMatrix_maximizes_both_orders {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hEig : (∀ k : Fin d, 1 ≤ (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues k) ∨
      (∀ k : Fin d, (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues k ≤ 1)) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let A := topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian
    (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
      (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal ≤
        (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal) ∧
    (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
      (klDiv (projectedGaussian B μ S₂) (projectedGaussian B μ S₁)).toReal ≤
        (klDiv (projectedGaussian A μ S₂) (projectedGaussian A μ S₁)).toReal) ∧
    (∀ i : Fin r,
      Matrix.IsPencilEigenpair S₂ S₁
        (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) (A i) ∧
      0 < hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) ∧
      Matrix.IsPencilEigenpair S₁ S₂
        (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩))⁻¹ (A i)) := by
  intro hW perm A
  have hmax1 : ∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
      (klDiv (projectedGaussian B μ S₁) (projectedGaussian B μ S₂)).toReal ≤
        (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal := fun B hB ↦ by
    rw [toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix hrd μ hS₁ hS₂]
    exact toReal_klDiv_projectedGaussian_same_mean_le_topG hrd μ hS₁ hS₂ hB
  refine ⟨hmax1, (order_invariance_same_mean_iff hrd μ hS₁ hS₂ hEig
    (topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian)).mp hmax1, fun i ↦ ?_⟩
  have hpair := isPencilEigenpair_topGProjMatrix_row hrd S₁ S₂ hS₁ hS₂.isHermitian i
  exact ⟨hpair, (isPencilEigenpair_swap_iff hS₁ hS₂ _ _).mp hpair⟩

end TheoremOrder

/-! ### 5. Signal-plus-noise order-invariance (`cor:signalplusnoise`) -/

section SignalPlusNoise

private lemma posDef_add_of_posSemidef {ι : Type*}
    {Ss Sn : Matrix ι ι ℝ} (hSs : Ss.PosSemidef) (hSn : Sn.PosDef) :
    (Ss + Sn).PosDef := by
  refine ⟨hSs.isHermitian.add hSn.isHermitian, fun x hx ↦ ?_⟩
  simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]
  exact add_pos_of_nonneg_of_pos (hSs.2 x) (hSn.2 hx)

/-- All eigenvalues of `whitenedCov Sn (Ss + Sn)` are at least `1` whenever `Sn.PosDef` and
`Ss.PosSemidef`. -/
theorem one_le_eigenvalues_whitenedCov_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ss Sn : Matrix ι ι ℝ} (hSs : Ss.PosSemidef) (hSn : Sn.PosDef) (k : ι) :
    1 ≤ (isHermitian_whitenedCov hSn (hSs.isHermitian.add hSn.isHermitian)).eigenvalues k := by
  let hW := isHermitian_whitenedCov hSn (hSs.isHermitian.add hSn.isHermitian)
  let R := Matrix.posDefInvSqrt Sn; let C := Matrix.covSqrt Sn; let u := hW.eigenvectorBasis k
  have hRSnR : R * Sn * R = 1 := by
    rw [← hSn.posSemidef.covSqrt_mul_self, ← Matrix.mul_assoc R C C, Matrix.mul_assoc (R * C),
      hSn.posDefInvSqrt_mul_covSqrt, hSn.covSqrt_mul_posDefInvSqrt, mul_one]
  have hR_ss_R : (R * Ss * R).PosSemidef := by
    have hsym : Rᴴ = R := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSn.isSymm_posDefInvSqrt.eq
    nth_rw 2 [← hsym]; exact hSs.mul_mul_conjTranspose_same R
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : ⟪u, u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hW.eigenvectorBasis.orthonormal.1 k, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have heig : u.ofLp ⬝ᵥ (whitenedCov Sn (Ss + Sn) *ᵥ u.ofLp) = hW.eigenvalues k := by
    rw [hW.mulVec_eigenvectorBasis k, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
  have hnn : 0 ≤ u.ofLp ⬝ᵥ ((R * Ss * R) *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hR_ss_R.dotProduct_mulVec_nonneg u.ofLp
  rw [← heig, whitenedCov_def, Matrix.mul_add, Matrix.add_mul, hRSnR, Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_add, hu_dot]
  linarith

/-- Every generalized eigenvalue of `(Ss + Sn, Sn)` satisfies `1 ≤ lam`. -/
theorem one_le_of_isPencilEigenpair_add {ι : Type*} [Fintype ι]
    {Ss Sn : Matrix ι ι ℝ} (hSs : Ss.PosSemidef) (hSn : Sn.PosDef)
    {lam : ℝ} {v : ι → ℝ} (hv : Matrix.IsPencilEigenpair (Ss + Sn) Sn lam v) :
    1 ≤ lam := by
  rcases Matrix.isPencilEigenpair_iff.mp hv with ⟨hv0, heq⟩
  have h1 : 0 ≤ v ⬝ᵥ (Ss *ᵥ v) := by
    simpa only [star_trivial] using hSs.dotProduct_mulVec_nonneg v
  have h2 : 0 < v ⬝ᵥ (Sn *ᵥ v) := by
    simpa only [RCLike.re_to_real, star_trivial] using hSn.re_dotProduct_pos hv0
  have hdot : v ⬝ᵥ (Ss *ᵥ v) + v ⬝ᵥ (Sn *ᵥ v) = lam * (v ⬝ᵥ (Sn *ᵥ v)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, heq, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- **Corollary 1**: for independent zero-mean Gaussian signal
`s ~ N(0, Ss)` (`Ss.PosSemidef`) and noise `n ~ N(0, Sn)` (`Sn.PosDef`), `s + n` has law
`N(0, Ss + Sn)`, and the optimal rank-`r` subspace maximizing `D(A n ‖ A(s + n))` coincides with
that maximizing `D(A(s + n) ‖ A n)`, both attained by `topGProjMatrix`. -/
theorem signalPlusNoise_optimal_subspace_invariant {d r : ℕ} (hrd : r ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s n : Ω → EuclideanSpace ℝ (Fin d)}
    {Ss Sn : Matrix (Fin d) (Fin d) ℝ}
    (hind : IndepFun s n P) (hSs : Ss.PosSemidef) (hSn : Sn.PosDef)
    (hs : HasLaw s (multivariateGaussian 0 Ss) P)
    (hn : HasLaw n (multivariateGaussian 0 Sn) P) :
    HasLaw (s + n) (multivariateGaussian 0 (Ss + Sn)) P ∧
      (∀ A : Matrix (Fin r) (Fin d) ℝ, A.rank = r →
        ((∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
          (klDiv (P.map (B.toEuclideanLin ∘ n))
            (P.map (B.toEuclideanLin ∘ (s + n)))).toReal ≤
          (klDiv (P.map (A.toEuclideanLin ∘ n))
            (P.map (A.toEuclideanLin ∘ (s + n)))).toReal) ↔
        (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
          (klDiv (P.map (B.toEuclideanLin ∘ (s + n)))
            (P.map (B.toEuclideanLin ∘ n))).toReal ≤
          (klDiv (P.map (A.toEuclideanLin ∘ (s + n)))
            (P.map (A.toEuclideanLin ∘ n))).toReal))) ∧
      (let A₀ := topGProjMatrix hrd Sn (Ss + Sn) hSn (hSs.isHermitian.add hSn.isHermitian)
       A₀.rank = r ∧
         (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
           (klDiv (P.map (B.toEuclideanLin ∘ n))
             (P.map (B.toEuclideanLin ∘ (s + n)))).toReal ≤
           (klDiv (P.map (A₀.toEuclideanLin ∘ n))
             (P.map (A₀.toEuclideanLin ∘ (s + n)))).toReal) ∧
         (∀ B : Matrix (Fin r) (Fin d) ℝ, B.rank = r →
           (klDiv (P.map (B.toEuclideanLin ∘ (s + n)))
             (P.map (B.toEuclideanLin ∘ n))).toReal ≤
           (klDiv (P.map (A₀.toEuclideanLin ∘ (s + n)))
             (P.map (A₀.toEuclideanLin ∘ n))).toReal)) := by
  have hsn := hind.hasLaw_add_multivariateGaussian_zero hs hn hSs hSn.posSemidef
  have hSsn := posDef_add_of_posSemidef hSs hSn
  have hEig := one_le_eigenvalues_whitenedCov_add hSs hSn
  have hmap_n : ∀ C : Matrix (Fin r) (Fin d) ℝ,
      P.map (C.toEuclideanLin ∘ n) = projectedGaussian C 0 Sn := fun C ↦ by
    rw [← AEMeasurable.map_map_of_aemeasurable
      C.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable hn.aemeasurable,
      hn.map_eq, projectedGaussian_def]
  have hmap_sn : ∀ C : Matrix (Fin r) (Fin d) ℝ,
      P.map (C.toEuclideanLin ∘ (s + n)) = projectedGaussian C 0 (Ss + Sn) := fun C ↦ by
    rw [← AEMeasurable.map_map_of_aemeasurable
      C.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable hsn.aemeasurable,
      hsn.map_eq, projectedGaussian_def]
  refine ⟨hsn, fun A hA ↦ ?_, ?_⟩
  · simp_rw [hmap_n, hmap_sn]
    exact order_invariance_same_mean_iff hrd 0 hSn hSsn (Or.inl hEig) hA
  · obtain ⟨hmax1, hmax2, _⟩ :=
      topGProjMatrix_maximizes_both_orders hrd 0 hSn hSsn (Or.inl hEig)
    refine ⟨topGProjMatrix_rank hrd Sn (Ss + Sn) hSn hSsn.isHermitian, ?_, ?_⟩ <;>
      simpa only [hmap_n, hmap_sn] using ‹_›

end SignalPlusNoise

/-! ### 6. Intended-domain non-vacuity witness -/

section Witness

/-- Concrete `d = 2, r = 1` intended-domain non-vacuity witness with non-identity `Sn`,
nonzero positive-semidefinite `Ss`, and distinct means `μ₁ ≠ μ₂` satisfying `lem:LDA`,
`lem:generalized`, `thm:order`, and `cor:signalplusnoise` simultaneously. -/
theorem specialCases_nonvacuous_witness :
    let Sn : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (4 : ℝ)]
    let Ss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (4 : ℝ)]
    let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (4 : ℝ)]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (s n : Ω → EuclideanSpace ℝ (Fin 2)),
      Sn ≠ 1 ∧ Ss ≠ 0 ∧ μ₁ ≠ μ₂ ∧ Sn.PosDef ∧ Ss.PosSemidef ∧ (Ss + Sn).PosDef ∧
      IsProbabilityMeasure P ∧ IndepFun s n P ∧
      HasLaw s (multivariateGaussian 0 Ss) P ∧ HasLaw n (multivariateGaussian 0 Sn) P ∧
      HasLaw (s + n) (multivariateGaussian 0 (Ss + Sn)) P ∧
      (ldaProjMatrix μ₁ μ₂ Sn).rank = 1 ∧
      (chernoffInfo (projectedGaussian (ldaProjMatrix μ₁ μ₂ Sn) μ₁ Sn)
        (projectedGaussian (ldaProjMatrix μ₁ μ₂ Sn) μ₂ Sn)).toReal =
          4⁻¹ * (klDiv (multivariateGaussian μ₁ Sn) (multivariateGaussian μ₂ Sn)).toReal ∧
      (∀ k : Fin 2, 1 ≤ (isHermitian_whitenedCov
        (show Sn.PosDef from Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)
        ((show Ss.PosSemidef from Matrix.PosSemidef.diagonal fun i ↦ by
            fin_cases i <;> norm_num).isHermitian.add
          (show Sn.PosDef from Matrix.PosDef.diagonal fun i ↦ by
            fin_cases i <;> norm_num).isHermitian)).eigenvalues k) := by
  let Sn : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (4 : ℝ)]
  let Ss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (4 : ℝ)]
  let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
  let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (4 : ℝ)]
  have hSn : Sn.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSs : Ss.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSn_ne : Sn ≠ 1 := fun h ↦ by have h11 := congr_fun₂ h 1 1; simp [Sn] at h11
  have hSs_ne : Ss ≠ 0 := fun h ↦ by have h00 := congr_fun₂ h 0 0; simp [Ss] at h00
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [μ₁, μ₂] at h0
  let μs : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
    ![multivariateGaussian 0 Ss, multivariateGaussian 0 Sn]
  have hμs : ∀ i : Fin 2, IsProbabilityMeasure (μs i) := fun i ↦ by
    fin_cases i <;> dsimp [μs] <;> infer_instance
  let P := Measure.pi μs
  let s : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω 0
  let n : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω 1
  have hind : IndepFun s n P :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
      (by decide : (0 : Fin 2) ≠ 1)
  have hs := (measurePreserving_eval μs 0).hasLaw
  have hn := (measurePreserving_eval μs 1).hasLaw
  refine ⟨Fin 2 → EuclideanSpace ℝ (Fin 2), inferInstance, P, s, n,
    hSn_ne, hSs_ne, hμ_ne, hSn, hSs, posDef_add_of_posSemidef hSs hSn, inferInstance,
    hind, hs, hn, hind.hasLaw_add_multivariateGaussian_zero hs hn hSs hSn.posSemidef,
    ldaProjMatrix_rank_eq_one hμ_ne hSn, ?_, one_le_eigenvalues_whitenedCov_add hSs hSn⟩
  rw [chernoffInfo_projectedGaussian_ldaProjMatrix_same_cov μ₁ μ₂ hSn,
    toReal_chernoffInfo_same_cov_eq_quarter_klDiv μ₁ μ₂ hSn]

end Witness

end Papers.arxiv_2408_05827

end
