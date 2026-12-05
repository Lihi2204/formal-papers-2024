module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.RelativeBelief
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Linear Regression: Relative Belief, MAP, and Predictive Inference

Formalization of Section 4, Example 2 (*Regression*, lines 867–952) of `arXiv:2406.08732v1`, proved
under standard Lean axioms:

1. **Full-parameter RB vs. OLS / MLE**: in $y = X\beta + e$ with $e \sim N_n(0, \sigma^2 I_n)$ and
   full column rank $X$, $b = (X^\top X)^{-1} X^\top y$ is the unique relative belief estimate for
   every strictly positive prior density $\pi$.
2. **Conjugate prior, posterior, and shrinkage**: under $\beta \sim N_k(0, \tau^2 I_k)$, the
   posterior is $N_k(\beta_{\mathrm{post}}(y), \Sigma_{\mathrm{post}})$ with $\Sigma_{\mathrm{post}}
   = (\tau^{-2} I_k + \sigma^{-2} X^\top X)^{-1}$ and $\beta_{\mathrm{post}}(y) =
   \beta_{\mathrm{MAP}}(y) = \Sigma_{\mathrm{post}} (\sigma^{-2} X^\top X b)$, strictly shrinking
   every nonzero $b$ in norm and simplifying to $(r/(1 + r)) b$ ($r = \tau^2/\sigma^2$) when
   $X^\top X = I_k$.
3. **Mean response $\psi = w^\top \beta$**: marginal Gaussian laws and Eq. (9) (`\label{est1}`,
   line 913), $\psi_{RB}(y) = (1 - \sigma_{\psi,\mathrm{post}}^2 / \sigma_\psi^2)^{-1}
   \psi_{\mathrm{MAP}}(y)$, $|\psi_{\mathrm{MAP}}(y)| < |\psi_{RB}(y)|$, $\psi_{RB}(y) \to
   w^\top b$ as $\tau \to \infty$, and $\psi_{RB}(y) = w^\top b$ when $X^\top X = I_k$.
4. **Prediction $z$ at $w$**: predictive Gaussian laws and Eq. (10) (`\label{pred1}`, line 936),
   $z_{RB}(y) = (1 - \sigma_{\mathrm{post}}^2(z) / \sigma_{\mathrm{prior}}^2(z))^{-1}
   \mu_{\mathrm{post}}(z)$, $|\mu_{\mathrm{post}}(z)| < |z_{RB}(y)|$, the repaired dispersion
   identity $z_{RB}(y) = (1 + \sigma^2 / (\tau^2 w^\top w)) \psi_{RB}(y)$, strict ordering
   $|\psi_{RB}(y)| < |z_{RB}(y)|$, and a concrete disproof of the printed formula and prose.

## Main declarations

- **Full-parameter RB**: `regSamplingDensity`, `regSamplingDensity_eq_exp`,
  `regSamplingDensity_pos`, `regSamplingDensity_le_multipleOlsEstimate`,
  `regSamplingDensity_lt_multipleOlsEstimate`, `isUniqueRelativeBeliefEstimate_multipleOlsEstimate`,
  `isUniqueRelativeBeliefEstimate_multipleOlsEstimate_volume`.
- **Conjugate prior & shrinkage**: `regGaussianPrior`, `regGaussianPrior_eq_exp`,
  `regGaussianPrior_pos`, `regPostPrecision`, `regPostCov`, `regPostMean`,
  `regPostCov_eq_inv_ridgePrecision`, `posDef_regPostCov`, `isSymm_regPostCov`,
  `regPostMean_eq_ridgeMean`, `regPostMean_eq_cov_mulVec_gram_multipleOlsEstimate`,
  `regJointConst`, `regGaussianPrior_mul_regSamplingDensity`,
  `priorPredictiveDensity_volume_regGaussianPrior`, `posteriorDensity_volume_regGaussianPrior`,
  `isUniqueMAPEstimate_regPostMean`, `isUniqueMAPEstimate_regPostMean_volume`,
  `norm_regPostMean_le_norm_multipleOlsEstimate`, `norm_regPostMean_lt_norm_multipleOlsEstimate`,
  `regPostCov_of_orthonormal`, `regPostMean_of_orthonormal`.
- **Mean response & prediction**: `regMeanPriorVar`, `regMeanPostVar`, `regMeanMAP`,
  `regMeanPriorDensity`, `regMeanPostDensity`, `regMeanRB`, `regMeanPostVar_lt_regMeanPriorVar`,
  `map_multivariateGaussian_regGaussianPrior_dotProduct`,
  `map_multivariateGaussian_regPost_dotProduct`, `isUniqueRelativeBeliefEstimate_regMeanRB`,
  `abs_regMeanMAP_le_abs_regMeanRB`, `abs_regMeanMAP_lt_abs_regMeanRB`, `tendsto_regMeanRB_atTop`,
  `regMeanRB_of_orthonormal`, `regPredPriorVar`, `regPredPostVar`, `regPredPostMean`,
  `regPredPriorDensity`, `regPredPostDensity`, `regPredRB`,
  `regPredPriorVar_sub_regPredPostVar`, `regPredPostVar_lt_regPredPriorVar`,
  `map_prod_multivariateGaussian_prior_add`, `map_prod_multivariateGaussian_post_add`,
  `isUniqueRelativeBeliefEstimate_regPredRB`, `abs_regPredPostMean_le_abs_regPredRB`,
  `abs_regPredPostMean_lt_regPredRB`, `regPredRB_eq_varRatio_mul_regMeanRB`,
  `regPredRB_eq_one_add_div_mul_regMeanRB`, `regPredRB_of_dotProduct_eq_one`,
  `abs_regMeanRB_le_abs_regPredRB`, `abs_regMeanRB_lt_abs_regPredRB`,
  `exists_regPredRB_ne_printed_dispersion`.

## Source correspondence

Section 4, Example 2 (*Regression*, lines 867–952) of `arXiv:2406.08732v1`, including Eq. (9)
(`\label{est1}`, line 913) and Eq. (10) (`\label{pred1}`, line 936).

## Formalization Notes

In Section 4, Example 2 (`arXiv:2406.08732v1`, lines 945–950), the paper prints $z_{RB}(y) =
(\sigma_{\mathrm{prior}}^2(z) / \sigma_{\mathrm{post}}^2(\psi))\, w'\, \psi_{RB}(y) = (1 +
\sigma^2/\tau^2)\, \psi_{RB}(y)$ and writes that "$\psi_{RB}(y)$ at $w$ is more dispersed than
the $z_{RB}(y)$ estimate of the mean at $w$":
1. Because $\sigma_{\mathrm{prior}}^2(z) - \sigma_{\mathrm{post}}^2(z) = \sigma_\psi^2 -
   \sigma_{\psi,\mathrm{post}}^2$, the exact identity is $z_{RB}(y) = (\sigma_{\mathrm{prior}}^2(z)
   / \sigma_\psi^2)\, \psi_{RB}(y) = (1 + \sigma^2 / (\tau^2 w^\top w))\, \psi_{RB}(y)$
   (`regPredRB_eq_varRatio_mul_regMeanRB`, `regPredRB_eq_one_add_div_mul_regMeanRB`); the printed
   $(1 + \sigma^2/\tau^2)\,\psi_{RB}(y)$ requires $\|w\|^2 = 1$ (`regPredRB_of_dotProduct_eq_one`).
2. Since $1 + \sigma^2 / (\tau^2 w^\top w) > 1$, $|z_{RB}(y)| > |\psi_{RB}(y)|$ whenever
   $\psi_{\mathrm{MAP}}(y) \ne 0$ (`abs_regMeanRB_lt_abs_regPredRB`), reversing the prose claim.
   Both discrepancies are witnessed in `exists_regPredRB_ne_printed_dispersion`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_08732

/-! ### Elementary Euclidean, Matrix, and 1D Gaussian Relative Belief Helpers -/

section Helpers

private lemma dotProduct_self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg v) (fun h ↦ hv ?_)
  ext i; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (v j)).mp h.symm i (Finset.mem_univ i))

private lemma sq_apply_le_dotProduct_self {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    v i ^ 2 ≤ v ⬝ᵥ v :=
  (sq (v i)).symm ▸ Finset.single_le_sum (f := fun j ↦ v j * v j)
    (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

private lemma norm_toLp_sq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma inner_toLp_eq_dotProduct {k : ℕ} (u v : Fin k → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma toEuclideanLin_toLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := by
  ext i; exact congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A (WithLp.toLp 2 v)) i

private lemma smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])

private lemma isotropic_quad_pdf_eq_exp {n : ℕ} (m x : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 m)
        (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (WithLp.toLp 2 x) =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-((x - m) ⬝ᵥ (x - m)) / (2 * v)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    smul_one_inv hv.ne']
  have hdet : (v ^ n) ^ (-(1 : ℝ) / 2) = v ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast v n, ← Real.rpow_mul hv.le]; congr 1; ring
  have hconst : (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) := by rw [← Real.mul_rpow (by positivity) hv.le]
  have hsub : WithLp.toLp 2 x - WithLp.toLp 2 m = WithLp.toLp 2 (x - m) := rfl
  have hlin : (v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (WithLp.toLp 2 (x - m)) =
      v⁻¹ • WithLp.toLp 2 (x - m) := by
    rw [toEuclideanLin_toLp, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hquad : ⟪WithLp.toLp 2 x - WithLp.toLp 2 m,
      (v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin
        (WithLp.toLp 2 x - WithLp.toLp 2 m)⟫ = v⁻¹ * ((x - m) ⬝ᵥ (x - m)) := by
    rw [hsub, hlin, inner_smul_right, real_inner_self_eq_norm_sq, norm_toLp_sq_eq_dotProduct]
  rw [hdet, hconst, hquad]; congr 2; ring

private lemma inv_smul_one_add_inv_smul_gram {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ τ : ℝ) :
    (τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + (σ ^ 2)⁻¹ • (Xᵀ * X) =
      ProbabilityTheory.ridgePrecision (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) := by
  rw [ProbabilityTheory.ridgePrecision_def]
  have hdiag : Matrix.diagonal (fun _ : Fin k ↦ (τ ^ 2)⁻¹) =
      (τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hgram : (σ⁻¹ • X)ᵀ * (σ⁻¹ • X) = (σ ^ 2)⁻¹ • (Xᵀ * X) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hdiag, hgram, add_comm]

private lemma toNNReal_ofReal_ne_zero_of_pos {x : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal x).toNNReal ≠ 0 := fun h ↦
  hx.ne' ((Real.coe_toNNReal x hx.le).symm.trans (congrArg NNReal.toReal h))

private lemma gaussianPDFReal_ratio_eq_mul_exp {μ v₀ v₁ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₀)
    (x : ℝ) :
    relativeBeliefRatio (gaussianPDFReal 0 (ENNReal.ofReal v₀).toNNReal)
        (gaussianPDFReal μ (ENNReal.ofReal v₁).toNNReal) x =
      relativeBeliefRatio (gaussianPDFReal 0 (ENNReal.ofReal v₀).toNNReal)
          (gaussianPDFReal μ (ENNReal.ofReal v₁).toNNReal) ((1 - v₁ / v₀)⁻¹ * μ) *
        Real.exp (-((v₀ - v₁) / (2 * v₁ * v₀)) * (x - (1 - v₁ / v₀)⁻¹ * μ) ^ 2) := by
  have hv₀ : 0 < v₀ := hv₁.trans hv
  set xRB := (1 - v₁ / v₀)⁻¹ * μ
  have hq₀ : ((ENNReal.ofReal v₀).toNNReal : ℝ) = v₀ := Real.coe_toNNReal v₀ hv₀.le
  have hq₁ : ((ENNReal.ofReal v₁).toNNReal : ℝ) = v₁ := Real.coe_toNNReal v₁ hv₁.le
  simp only [relativeBeliefRatio_apply, gaussianPDFReal_def, hq₀, hq₁, sub_zero]
  have hexp :
      (-(x - μ) ^ 2 / (2 * v₁)) - (-x ^ 2 / (2 * v₀)) =
        (-(xRB - μ) ^ 2 / (2 * v₁)) - (-xRB ^ 2 / (2 * v₀)) +
          (-((v₀ - v₁) / (2 * v₁ * v₀)) * (x - xRB) ^ 2) := by
    dsimp [xRB]; field_simp [hv₀.ne', hv₁.ne', (sub_pos.mpr hv).ne']; ring
  calc
    (√(2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v₁)) /
        ((√(2 * Real.pi * v₀))⁻¹ * Real.exp (-x ^ 2 / (2 * v₀)))
      = ((√(2 * Real.pi * v₁))⁻¹ / (√(2 * Real.pi * v₀))⁻¹) *
          Real.exp ((-(x - μ) ^ 2 / (2 * v₁)) - (-x ^ 2 / (2 * v₀))) := by
        rw [mul_div_mul_comm, ← Real.exp_sub]
    _ = ((√(2 * Real.pi * v₁))⁻¹ / (√(2 * Real.pi * v₀))⁻¹) *
          (Real.exp ((-(xRB - μ) ^ 2 / (2 * v₁)) - (-xRB ^ 2 / (2 * v₀))) *
            Real.exp (-((v₀ - v₁) / (2 * v₁ * v₀)) * (x - xRB) ^ 2)) := by
        rw [hexp, Real.exp_add]
    _ = _ := by rw [Real.exp_sub, ← mul_assoc, ← mul_div_mul_comm]

private lemma isUniqueRelativeBeliefEstimate_gaussianPDFReal {μ v₀ v₁ : ℝ} (hv₁ : 0 < v₁)
    (hv : v₁ < v₀) :
    IsUniqueRelativeBeliefEstimate (gaussianPDFReal 0 (ENNReal.ofReal v₀).toNNReal)
      (gaussianPDFReal μ (ENNReal.ofReal v₁).toNNReal) ((1 - v₁ / v₀)⁻¹ * μ) := by
  have hv₀ := hv₁.trans hv
  set xRB := (1 - v₁ / v₀)⁻¹ * μ
  have hbase_pos : 0 < relativeBeliefRatio (gaussianPDFReal 0 (ENNReal.ofReal v₀).toNNReal)
      (gaussianPDFReal μ (ENNReal.ofReal v₁).toNNReal) xRB := by
    rw [relativeBeliefRatio_apply]
    exact div_pos (gaussianPDFReal_pos μ _ xRB (toNNReal_ofReal_ne_zero_of_pos hv₁))
      (gaussianPDFReal_pos 0 _ xRB (toNNReal_ofReal_ne_zero_of_pos hv₀))
  have hcoeff_pos : 0 < (v₀ - v₁) / (2 * v₁ * v₀) := div_pos (sub_pos.mpr hv) (by positivity)
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun x ↦ ?_, fun x hne ↦ ?_⟩
  · rw [gaussianPDFReal_ratio_eq_mul_exp hv₁ hv x]
    exact mul_le_of_le_one_right hbase_pos.le (Real.exp_le_one_iff.mpr
      (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hcoeff_pos.le (sq_nonneg _))))
  · rw [gaussianPDFReal_ratio_eq_mul_exp hv₁ hv x]
    exact mul_lt_of_lt_one_right hbase_pos (Real.exp_lt_one_iff.mpr (by
      rw [neg_mul]; exact neg_neg_of_pos (mul_pos hcoeff_pos (sq_pos_of_ne_zero
        (sub_ne_zero.mpr hne)))))

private lemma abs_le_abs_rb_of_var_lt {μ v₀ v₁ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₀) :
    |μ| ≤ |(1 - v₁ / v₀)⁻¹ * μ| := by
  have hv₀ := hv₁.trans hv
  have hsub_pos : 0 < 1 - v₁ / v₀ := sub_pos.mpr ((div_lt_one hv₀).mpr hv)
  have hinv_gt : 1 < (1 - v₁ / v₀)⁻¹ := (one_lt_inv₀ hsub_pos).mpr (sub_lt_self 1 (div_pos hv₁ hv₀))
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsub_pos)]
  exact le_mul_of_one_le_left (abs_nonneg μ) hinv_gt.le

private lemma abs_lt_abs_rb_of_var_lt {μ v₀ v₁ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₀) (hμ : μ ≠ 0) :
    |μ| < |(1 - v₁ / v₀)⁻¹ * μ| := by
  have hv₀ := hv₁.trans hv
  have hsub_pos : 0 < 1 - v₁ / v₀ := sub_pos.mpr ((div_lt_one hv₀).mpr hv)
  have hinv_gt : 1 < (1 - v₁ / v₀)⁻¹ := (one_lt_inv₀ hsub_pos).mpr (sub_lt_self 1 (div_pos hv₁ hv₀))
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsub_pos)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hμ) hinv_gt

private lemma measurable_dotProduct_ofLp {k : ℕ} (w : Fin k → ℝ) :
    Measurable (fun β : EuclideanSpace ℝ (Fin k) ↦ w ⬝ᵥ β.ofLp) := by
  have heq : (fun β : EuclideanSpace ℝ (Fin k) ↦ w ⬝ᵥ β.ofLp) =
      ⇑(innerSL ℝ (WithLp.toLp 2 w)) := by
    ext β; change w ⬝ᵥ β.ofLp = ⟪WithLp.toLp 2 w, β⟫
    have h : β = WithLp.toLp 2 β.ofLp := rfl; rw [h, inner_toLp_eq_dotProduct]
  rw [heq]; exact (innerSL ℝ (WithLp.toLp 2 w)).continuous.measurable

private lemma map_multivariateGaussian_dotProduct {k : ℕ} (μ : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (w : Fin k → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 μ) S).map (fun β ↦ w ⬝ᵥ β.ofLp) =
      gaussianReal (w ⬝ᵥ μ) (ENNReal.ofReal (w ⬝ᵥ (S *ᵥ w))).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 w)
  have hL_eq : (fun β : EuclideanSpace ℝ (Fin k) ↦ w ⬝ᵥ β.ofLp) = L := by
    ext β; change w ⬝ᵥ β.ofLp = ⟪WithLp.toLp 2 w, β⟫
    have h : β = WithLp.toLp 2 β.ofLp := rfl; rw [h, inner_toLp_eq_dotProduct]
  have hL_fn : (L : EuclideanSpace ℝ (Fin k) → ℝ) = fun u ↦ ⟪WithLp.toLp 2 w, u⟫ := rfl
  rw [hL_eq, IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm
    IsGaussian.integrable_id, integral_id_multivariateGaussian]
  have hmean : L (WithLp.toLp 2 μ) = w ⬝ᵥ μ := inner_toLp_eq_dotProduct w μ
  have hvar : Var[L; multivariateGaussian (WithLp.toLp 2 μ) S] = w ⬝ᵥ (S *ᵥ w) := by
    rw [← covariance_self L.continuous.measurable.aemeasurable, hL_fn,
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
  rw [hmean, hvar]; rfl

private lemma map_prod_multivariateGaussian_add {k : ℕ} (μ : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (w : Fin k → ℝ) (σ : ℝ) :
    let P := (multivariateGaussian (WithLp.toLp 2 μ) S).prod
      (gaussianReal 0 (ENNReal.ofReal (σ ^ 2)).toNNReal)
    P.map (fun p ↦ w ⬝ᵥ p.1.ofLp + p.2) =
      gaussianReal (w ⬝ᵥ μ) (ENNReal.ofReal (σ ^ 2 + w ⬝ᵥ (S *ᵥ w))).toNNReal := by
  intro P
  have hw_m := measurable_dotProduct_ofLp w
  have h1 : HasLaw (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ w ⬝ᵥ p.1.ofLp)
      (gaussianReal (w ⬝ᵥ μ) (ENNReal.ofReal (w ⬝ᵥ (S *ᵥ w))).toNNReal) P := by
    refine ⟨(hw_m.comp measurable_fst).aemeasurable, ?_⟩
    have hcomp : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ w ⬝ᵥ p.1.ofLp) =
        (fun β : EuclideanSpace ℝ (Fin k) ↦ w ⬝ᵥ β.ofLp) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hw_m measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact map_multivariateGaussian_dotProduct μ hS w
  have h2 : HasLaw (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ p.2)
      (gaussianReal 0 (ENNReal.ofReal (σ ^ 2)).toNNReal) P :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hadd := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hw_m measurable_id) h1 h2
  change P.map (fun p ↦ w ⬝ᵥ p.1.ofLp + p.2) = gaussianReal (w ⬝ᵥ μ + 0)
    ((ENNReal.ofReal (w ⬝ᵥ (S *ᵥ w))).toNNReal + (ENNReal.ofReal (σ ^ 2)).toNNReal) at hadd
  rw [hadd, add_zero]; congr 1; ext
  have hnn₁ : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w
  have hnn₂ : 0 ≤ σ ^ 2 := sq_nonneg σ
  change ((Real.toNNReal (w ⬝ᵥ (S *ᵥ w)) + Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) =
    (Real.toNNReal (σ ^ 2 + w ⬝ᵥ (S *ᵥ w)) : ℝ)
  rw [NNReal.coe_add, Real.coe_toNNReal _ hnn₁, Real.coe_toNNReal _ hnn₂,
    Real.coe_toNNReal _ (add_nonneg hnn₂ hnn₁), add_comm]

private lemma tendsto_finset_sum_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### Section 4, Example 2 (Lines 869–875): Sampling Model and Full-Parameter Relative Belief -/

section FullParameterRB

/-- Gaussian linear model sampling density $f(y \mid \beta) = (2\pi\sigma^2)^{-n/2} \exp(-\|y -
X\beta\|_2^2 / (2\sigma^2))$. -/
noncomputable def regSamplingDensity {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ)
    (β : Fin k → ℝ) (y : Fin n → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ β))
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (WithLp.toLp 2 y)

/-- Definitional unfolding of `regSamplingDensity`. -/
lemma regSamplingDensity_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) :
    regSamplingDensity X σ = fun β y ↦
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ β))
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (WithLp.toLp 2 y) := by rfl

/-- Evaluation of `regSamplingDensity` at $(\beta, y)$. -/
@[simp, grind =]
lemma regSamplingDensity_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ)
    (β : Fin k → ℝ) (y : Fin n → ℝ) :
    regSamplingDensity X σ β y =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ β))
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (WithLp.toLp 2 y) := by rfl

/-- Explicit exponential sum-of-squares formula for `regSamplingDensity` when $\sigma > 0$. -/
theorem regSamplingDensity_eq_exp {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin k → ℝ) (y : Fin n → ℝ) :
    regSamplingDensity X σ β y =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2)) := by
  rw [regSamplingDensity_apply, isotropic_quad_pdf_eq_exp (X *ᵥ β) y (sq_pos_of_pos hσ),
    ProbabilityTheory.olsObjective_def]
  congr 3; simp [dotProduct, sq]

/-- Strict positivity of `regSamplingDensity` when $\sigma > 0$. -/
lemma regSamplingDensity_pos {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin k → ℝ) (y : Fin n → ℝ) : 0 < regSamplingDensity X σ β y := by
  rw [regSamplingDensity_eq_exp X hσ β y]; positivity

/-- Global likelihood maximization at `ProbabilityTheory.multipleOlsEstimate X y` under full
column rank (`Function.Injective X.mulVec`). -/
theorem regSamplingDensity_le_multipleOlsEstimate {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ) (β : Fin k → ℝ) :
    regSamplingDensity X σ β y ≤
      regSamplingDensity X σ (ProbabilityTheory.multipleOlsEstimate X y) y := by
  have hunit := (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hle := ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunit y β
  rw [regSamplingDensity_eq_exp X hσ β y, regSamplingDensity_eq_exp X hσ _ y]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity))) (by positivity)

/-- Strict uniqueness of the likelihood maximizer at `ProbabilityTheory.multipleOlsEstimate X y`
under full column rank (`Function.Injective X.mulVec`). -/
theorem regSamplingDensity_lt_multipleOlsEstimate {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ) {β : Fin k → ℝ}
    (hβ : β ≠ ProbabilityTheory.multipleOlsEstimate X y) :
    regSamplingDensity X σ β y <
      regSamplingDensity X σ (ProbabilityTheory.multipleOlsEstimate X y) y := by
  have hunit := (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  set b := ProbabilityTheory.multipleOlsEstimate X y
  have hexcess := ProbabilityTheory.olsObjective_eq_add_of_normalEq
    (ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hunit y) β
  have hdiff_ne : X *ᵥ (β - b) ≠ 0 := fun hzero ↦
    hβ (sub_eq_zero.mp (hX (by rwa [Matrix.mulVec_zero])))
  have hsum_pos : 0 < ∑ i : Fin n, (X *ᵥ (β - b)) i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun h ↦ hdiff_ne ?_)
    ext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      h.symm i (Finset.mem_univ i))
  have hlt : ProbabilityTheory.olsObjective X y b < ProbabilityTheory.olsObjective X y β := by
    linarith
  rw [regSamplingDensity_eq_exp X hσ β y, regSamplingDensity_eq_exp X hσ b y]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (neg_lt_neg hlt) (by positivity))) (by positivity)

/-- For every strictly positive prior density $\pi$ with positive prior predictive density at $y$,
the OLS/MLE estimator `ProbabilityTheory.multipleOlsEstimate X y` is the unique relative belief
estimate of $\beta$. -/
theorem isUniqueRelativeBeliefEstimate_multipleOlsEstimate {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ) (ν : Measure (Fin k → ℝ))
    {π : (Fin k → ℝ) → ℝ} (hπ : ∀ β, 0 < π β) {y : Fin n → ℝ}
    (hm : 0 < priorPredictiveDensity ν π (regSamplingDensity X σ) y) :
    IsUniqueRelativeBeliefEstimate π
      (fun β ↦ posteriorDensity ν π (regSamplingDensity X σ) β y)
      (ProbabilityTheory.multipleOlsEstimate X y) := by
  set b := ProbabilityTheory.multipleOlsEstimate X y
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun β ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [relativeBeliefRatio_posteriorDensity ν π (regSamplingDensity X σ) y (hπ β),
      relativeBeliefRatio_posteriorDensity ν π (regSamplingDensity X σ) y (hπ b)]
    exact div_le_div_of_nonneg_right (regSamplingDensity_le_multipleOlsEstimate hX hσ y β) hm.le
  · rw [relativeBeliefRatio_posteriorDensity ν π (regSamplingDensity X σ) y (hπ β),
      relativeBeliefRatio_posteriorDensity ν π (regSamplingDensity X σ) y (hπ b)]
    exact div_lt_div_of_pos_right (regSamplingDensity_lt_multipleOlsEstimate hX hσ y hβ) hm

/-- Specialization to Lebesgue reference measure `volume`: for every Lebesgue-integrable strictly
positive prior density $\pi$, `ProbabilityTheory.multipleOlsEstimate X y` is the unique relative
belief estimate of $\beta$. -/
theorem isUniqueRelativeBeliefEstimate_multipleOlsEstimate_volume {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ)
    {π : (Fin k → ℝ) → ℝ} (hπ : ∀ β, 0 < π β) (hπ_int : Integrable π (volume : Measure (Fin k → ℝ)))
    (y : Fin n → ℝ) :
    IsUniqueRelativeBeliefEstimate π
      (fun β ↦ posteriorDensity volume π (regSamplingDensity X σ) β y)
      (ProbabilityTheory.multipleOlsEstimate X y) := by
  have hmeas : Measurable (fun β ↦ regSamplingDensity X σ β y) := by
    have hcont : Continuous (fun β : Fin k → ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2))) := by
      simp_rw [ProbabilityTheory.olsObjective_def, Matrix.mulVec, dotProduct]; fun_prop
    simpa only [funext fun β ↦ regSamplingDensity_eq_exp X hσ β y] using hcont.measurable
  have hbdd : ∀ β, ‖regSamplingDensity X σ β y‖ ≤ (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) :=
    fun β ↦ by
      rw [Real.norm_of_nonneg (regSamplingDensity_pos X hσ β y).le, regSamplingDensity_eq_exp X hσ]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (ProbabilityTheory.olsObjective_nonneg X y β)) (by positivity)))
  have hint : Integrable (fun β ↦ π β * regSamplingDensity X σ β y) volume := by
    simpa only [mul_comm] using hπ_int.bdd_mul hmeas.aestronglyMeasurable (ae_of_all volume hbdd)
  have hm_pos : 0 < priorPredictiveDensity volume π (regSamplingDensity X σ) y := by
    rw [priorPredictiveDensity_apply, integral_pos_iff_support_of_nonneg_ae
      (ae_of_all volume fun β ↦ mul_nonneg (hπ β).le (regSamplingDensity_pos X hσ β y).le) hint]
    have hsupp : Function.support (fun β ↦ π β * regSamplingDensity X σ β y) = Set.univ := by
      ext β; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (mul_pos (hπ β) (regSamplingDensity_pos X hσ β y)).ne'
    rw [hsupp]; exact isOpen_univ.measure_pos volume Set.univ_nonempty
  exact isUniqueRelativeBeliefEstimate_multipleOlsEstimate hX hσ volume hπ hm_pos

end FullParameterRB

/-! ### Section 4, Example 2 (Lines 876–898): Conjugate Prior, Posterior, and Shrinkage -/

section ConjugatePosteriorAndShrinkage

/-- Isotropic Gaussian prior density $\pi(\beta) = \phi_{N_k(0, \tau^2 I_k)}(\beta)$. -/
noncomputable def regGaussianPrior {k : ℕ} (τ : ℝ) (β : Fin k → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))
    (WithLp.toLp 2 β)

/-- Definitional unfolding of `regGaussianPrior`. -/
lemma regGaussianPrior_def {k : ℕ} (τ : ℝ) :
    regGaussianPrior τ = fun β ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
      ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) (WithLp.toLp 2 β) := by rfl

/-- Evaluation of `regGaussianPrior` at $\beta$. -/
@[simp, grind =]
lemma regGaussianPrior_apply {k : ℕ} (τ : ℝ) (β : Fin k → ℝ) :
    regGaussianPrior τ β = TauCeti.Probability.multivariateGaussianPDFReal 0
      ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) (WithLp.toLp 2 β) := by rfl

/-- Explicit exponential formula for `regGaussianPrior` when $\tau > 0$. -/
theorem regGaussianPrior_eq_exp {k : ℕ} {τ : ℝ} (hτ : 0 < τ) (β : Fin k → ℝ) :
    regGaussianPrior τ β =
      (2 * Real.pi * τ ^ 2) ^ (-(k : ℝ) / 2) * Real.exp (-(β ⬝ᵥ β) / (2 * τ ^ 2)) := by
  have hz : (0 : EuclideanSpace ℝ (Fin k)) = WithLp.toLp 2 0 := rfl
  rw [regGaussianPrior_apply, hz, isotropic_quad_pdf_eq_exp 0 β (sq_pos_of_pos hτ), sub_zero]

/-- Strict positivity of `regGaussianPrior` when $\tau > 0$. -/
lemma regGaussianPrior_pos {k : ℕ} {τ : ℝ} (hτ : 0 < τ) (β : Fin k → ℝ) :
    0 < regGaussianPrior τ β := by
  rw [regGaussianPrior_eq_exp hτ β]; positivity

/-- Posterior precision matrix $\Sigma_{\mathrm{post}}^{-1} = \tau^{-2} I_k + \sigma^{-2}
X^\top X$. -/
noncomputable def regPostPrecision {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + (σ ^ 2)⁻¹ • (Xᵀ * X)

/-- Definitional unfolding of `regPostPrecision`. -/
lemma regPostPrecision_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    regPostPrecision X σ τ =
      (τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + (σ ^ 2)⁻¹ • (Xᵀ * X) := by rfl

/-- Identification of `regPostPrecision` with `ProbabilityTheory.ridgePrecision`. -/
theorem regPostPrecision_eq_ridgePrecision {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    regPostPrecision X σ τ = ProbabilityTheory.ridgePrecision (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) := by
  rw [regPostPrecision_def, inv_smul_one_add_inv_smul_gram]

/-- Symmetry of `regPostPrecision`. -/
lemma isSymm_regPostPrecision {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    (regPostPrecision X σ τ).IsSymm := by
  rw [regPostPrecision_eq_ridgePrecision]; exact ProbabilityTheory.isSymm_ridgePrecision _ _

/-- Positive definiteness of `regPostPrecision` when $\tau > 0$. -/
theorem posDef_regPostPrecision {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (regPostPrecision X σ τ).PosDef := by
  rw [regPostPrecision_eq_ridgePrecision]
  exact ProbabilityTheory.posDef_ridgePrecision _ fun _ ↦ inv_pos.mpr (sq_pos_of_pos hτ)

/-- Posterior covariance matrix $\Sigma_{\mathrm{post}} = (\tau^{-2} I_k + \sigma^{-2}
X^\top X)^{-1}$. -/
noncomputable def regPostCov {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ((τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + (σ ^ 2)⁻¹ • (Xᵀ * X))⁻¹

/-- Definitional unfolding of `regPostCov`. -/
lemma regPostCov_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    regPostCov X σ τ =
      ((τ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + (σ ^ 2)⁻¹ • (Xᵀ * X))⁻¹ := by rfl

/-- Bridge from `regPostCov` to the inverse of `ProbabilityTheory.ridgePrecision`. -/
theorem regPostCov_eq_inv_ridgePrecision {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    regPostCov X σ τ = (ProbabilityTheory.ridgePrecision (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹))⁻¹ := by
  rw [regPostCov_def, inv_smul_one_add_inv_smul_gram]

/-- Positive definiteness of `regPostCov` when $\tau > 0$. -/
theorem posDef_regPostCov {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (regPostCov X σ τ).PosDef := by
  rw [regPostCov_eq_inv_ridgePrecision]
  exact ProbabilityTheory.posDef_inv_ridgePrecision _ fun _ ↦ inv_pos.mpr (sq_pos_of_pos hτ)

/-- Symmetry of `regPostCov`. -/
lemma isSymm_regPostCov {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) :
    (regPostCov X σ τ).IsSymm := by
  rw [regPostCov_eq_inv_ridgePrecision]; exact (ProbabilityTheory.isSymm_ridgePrecision _ _).inv

private lemma regPostPrecision_mul_regPostCov {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) : regPostPrecision X σ τ * regPostCov X σ τ = 1 := by
  rw [regPostCov_def, ← regPostPrecision_def]
  exact (regPostPrecision X σ τ).mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr (posDef_regPostPrecision X σ hτ).det_pos.ne')

private lemma regPostCov_inv {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (regPostCov X σ τ)⁻¹ = regPostPrecision X σ τ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [regPostCov_def, ← regPostPrecision_def]
  exact (regPostPrecision X σ τ).nonsing_inv_mul
    (isUnit_iff_ne_zero.mpr (posDef_regPostPrecision X σ hτ).det_pos.ne')

/-- Posterior mean and MAP estimate $\beta_{\mathrm{post}}(y) = \Sigma_{\mathrm{post}}
(\sigma^{-2} X^\top y)$. -/
noncomputable def regPostMean {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (y : Fin n → ℝ) : Fin k → ℝ :=
  regPostCov X σ τ *ᵥ ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y))

/-- Definitional unfolding of `regPostMean`. -/
lemma regPostMean_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (y : Fin n → ℝ) :
    regPostMean X σ τ y = regPostCov X σ τ *ᵥ ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y)) := by rfl

/-- Evaluation of `regPostMean` at coordinate $j$. -/
@[simp, grind =]
lemma regPostMean_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (y : Fin n → ℝ)
    (j : Fin k) : regPostMean X σ τ y j = (regPostCov X σ τ *ᵥ ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y))) j := by rfl

/-- Bridge from `regPostMean` to `ProbabilityTheory.ridgeMean`. -/
theorem regPostMean_eq_ridgeMean {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (y : Fin n → ℝ) :
    regPostMean X σ τ y = ProbabilityTheory.ridgeMean (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y) := by
  rw [regPostMean_def, ProbabilityTheory.ridgeMean_def, regPostCov_eq_inv_ridgePrecision]
  congr 1; rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  congr 1; ring

/-- Expression of $\beta_{\mathrm{post}}(y)$ in terms of the OLS estimate $b$:
$\beta_{\mathrm{post}}(y) = \Sigma_{\mathrm{post}} (\sigma^{-2} X^\top X b)$. -/
theorem regPostMean_eq_cov_mulVec_gram_multipleOlsEstimate {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : Function.Injective X.mulVec) (σ τ : ℝ)
    (y : Fin n → ℝ) :
    regPostMean X σ τ y = regPostCov X σ τ *ᵥ
      ((σ ^ 2)⁻¹ • ((Xᵀ * X) *ᵥ ProbabilityTheory.multipleOlsEstimate X y)) := by
  have hunit := (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hnorm := ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hunit y
  rw [ProbabilityTheory.gramMatrix_def] at hnorm; rw [regPostMean_def, hnorm]

/-- Positive $\beta$-independent normalizing factor relating the joint density
$\pi(\beta) f(y \mid \beta)$ to the posterior multivariate Gaussian density. -/
noncomputable def regJointConst {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * (τ ^ 2) ^ (-(k : ℝ) / 2) *
    (regPostCov X σ τ).det ^ ((1 : ℝ) / 2) *
    Real.exp (-ProbabilityTheory.ridgeRss (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y) / 2)

/-- Definitional unfolding of `regJointConst`. -/
lemma regJointConst_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (y : Fin n → ℝ) :
    regJointConst X σ τ y = (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * (τ ^ 2) ^ (-(k : ℝ) / 2) *
      (regPostCov X σ τ).det ^ ((1 : ℝ) / 2) *
      Real.exp (-ProbabilityTheory.ridgeRss (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y) / 2) := by rfl

/-- Positivity of `regJointConst` whenever $\sigma > 0$ and $\tau > 0$. -/
lemma regJointConst_pos {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (y : Fin n → ℝ) : 0 < regJointConst X σ τ y := by
  have hdet := (posDef_regPostCov X σ hτ).det_pos; rw [regJointConst_def]; positivity

/-- Exact Gaussian completion-of-squares identity: the joint density $\pi(\beta) f(y \mid \beta)$
equals `regJointConst X σ τ y` times the $N_k(\beta_{\mathrm{post}}(y), \Sigma_{\mathrm{post}})$
density at $\beta$. -/
theorem regGaussianPrior_mul_regSamplingDensity {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (β : Fin k → ℝ) (y : Fin n → ℝ) :
    regGaussianPrior τ β * regSamplingDensity X σ β y =
      regJointConst X σ τ y *
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (regPostMean X σ τ y))
          (regPostCov X σ τ) (WithLp.toLp 2 β) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hdet := (posDef_regPostCov X σ hτ).det_pos
  have hcomp := ProbabilityTheory.ridge_completion_of_square (σ⁻¹ • X)
    (ψ := fun _ : Fin k ↦ (τ ^ 2)⁻¹) (fun _ ↦ inv_pos.mpr hτ2) (σ⁻¹ • y) β
  have hlhs_y : (σ⁻¹ • y - (σ⁻¹ • X) *ᵥ β) ⬝ᵥ (σ⁻¹ • y - (σ⁻¹ • X) *ᵥ β) =
      (σ ^ 2)⁻¹ * ProbabilityTheory.olsObjective X y β := by
    have hvec : σ⁻¹ • y - (σ⁻¹ • X) *ᵥ β = σ⁻¹ • (y - X *ᵥ β) := by
      rw [Matrix.smul_mulVec, smul_sub]
    rw [hvec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ProbabilityTheory.olsObjective_def, show (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) =
        ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ (sq (y i - (X *ᵥ β) i)).symm]
    ring
  have hlhs_b : β ⬝ᵥ (Matrix.diagonal (fun _ : Fin k ↦ (τ ^ 2)⁻¹) *ᵥ β) =
      (τ ^ 2)⁻¹ * (β ⬝ᵥ β) := by
    have hdiag : Matrix.diagonal (fun _ : Fin k ↦ (τ ^ 2)⁻¹) *ᵥ β = (τ ^ 2)⁻¹ • β := by
      ext j; simp [Matrix.mulVec_diagonal]
    rw [hdiag, dotProduct_smul, smul_eq_mul]
  have hrhs_quad :
      (β - ProbabilityTheory.ridgeMean (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y)) ⬝ᵥ
          (ProbabilityTheory.ridgePrecision (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) *ᵥ
            (β - ProbabilityTheory.ridgeMean (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y))) =
        ⟪WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y),
          (regPostCov X σ τ)⁻¹.toEuclideanLin
            (WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y))⟫ := by
    rw [← regPostMean_eq_ridgeMean, ← regPostPrecision_eq_ridgePrecision, ← regPostCov_inv X σ hτ]
    have hsub : WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y) =
        WithLp.toLp 2 (β - regPostMean X σ τ y) := rfl
    rw [hsub, toEuclideanLin_toLp, inner_toLp_eq_dotProduct]
  rw [hlhs_y, hlhs_b, hrhs_quad] at hcomp
  rw [regGaussianPrior_eq_exp hτ β, regSamplingDensity_eq_exp X hσ β y, regJointConst_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [Fintype.card_fin]
  have hexp_eq :
      -(β ⬝ᵥ β) / (2 * τ ^ 2) + -ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2) =
        -ProbabilityTheory.ridgeRss (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y) / 2 +
          -⟪WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y),
            (regPostCov X σ τ)⁻¹.toEuclideanLin
              (WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y))⟫ / 2 := by
    have hl := show -(β ⬝ᵥ β) / (2 * τ ^ 2) + -ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2) =
        -((σ ^ 2)⁻¹ * ProbabilityTheory.olsObjective X y β + (τ ^ 2)⁻¹ * (β ⬝ᵥ β)) / 2 by
      field_simp [hσ2.ne', hτ2.ne']; ring
    linarith
  have hpi : (2 * Real.pi * τ ^ 2) ^ (-(k : ℝ) / 2) =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * (τ ^ 2) ^ (-(k : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hτ2.le
  have hdet_mul : (regPostCov X σ τ).det ^ ((1 : ℝ) / 2) *
      (regPostCov X σ τ).det ^ (-(1 : ℝ) / 2) = 1 := by rw [← Real.rpow_add hdet]; norm_num
  calc
    (2 * Real.pi * τ ^ 2) ^ (-(k : ℝ) / 2) * Real.exp (-(β ⬝ᵥ β) / (2 * τ ^ 2)) *
        ((2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
          Real.exp (-ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * (τ ^ 2) ^ (-(k : ℝ) / 2) *
          (2 * Real.pi) ^ (-(k : ℝ) / 2)) * Real.exp (-(β ⬝ᵥ β) / (2 * τ ^ 2) +
            -ProbabilityTheory.olsObjective X y β / (2 * σ ^ 2)) := by rw [hpi, Real.exp_add]; ring
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * (τ ^ 2) ^ (-(k : ℝ) / 2) *
          ((regPostCov X σ τ).det ^ ((1 : ℝ) / 2) * (regPostCov X σ τ).det ^ (-(1 : ℝ) / 2)) *
          (2 * Real.pi) ^ (-(k : ℝ) / 2)) *
          (Real.exp (-ProbabilityTheory.ridgeRss (σ⁻¹ • X) (fun _ ↦ (τ ^ 2)⁻¹) (σ⁻¹ • y) / 2) *
            Real.exp (-⟪WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y),
              (regPostCov X σ τ)⁻¹.toEuclideanLin
                (WithLp.toLp 2 β - WithLp.toLp 2 (regPostMean X σ τ y))⟫ / 2)) := by
        rw [hdet_mul, mul_one, hexp_eq, Real.exp_add]
    _ = _ := by ring

private lemma integral_multivariateGaussianPDFReal_toLp {k : ℕ} (μ : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∫ β : Fin k → ℝ, TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 μ) S (WithLp.toLp 2 β) = 1 := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal (WithLp.toLp 2 μ) S
  have heq : (∫ β : Fin k → ℝ, TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 μ) S (WithLp.toLp 2 β)) = ∫ x : EuclideanSpace ℝ (Fin k),
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S x :=
    (PiLp.volume_preserving_toLp (Fin k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding _
  rw [heq]
  have hprob : (multivariateGaussian (WithLp.toLp 2 μ) S) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS (WithLp.toLp 2 μ),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at hprob
  have hnonneg : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 μ) S :=
    ae_of_all volume (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _)
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S)
      volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral]
    have hcongr : (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 μ) S x‖ₑ) = fun x ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S x) := by
      ext x
      exact Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x)
    rw [hcongr, hprob]; exact ENNReal.one_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ← ENNReal.ofReal_one] at hprob
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x) zero_le_one).mp hprob

/-- Exact prior predictive density under the conjugate isotropic Gaussian prior with respect to
Lebesgue measure `volume`. -/
theorem priorPredictiveDensity_volume_regGaussianPrior {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    priorPredictiveDensity volume (regGaussianPrior τ) (regSamplingDensity X σ) y =
      regJointConst X σ τ y := by
  rw [priorPredictiveDensity_apply]; simp_rw [regGaussianPrior_mul_regSamplingDensity X hσ hτ _ y]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_toLp (regPostMean X σ τ y) (posDef_regPostCov X σ hτ),
    mul_one]

/-- Exact posterior density under the conjugate isotropic Gaussian prior with respect to
Lebesgue measure `volume`: the posterior of $\beta$ is $N_k(\beta_{\mathrm{post}}(y),
\Sigma_{\mathrm{post}})$. -/
theorem posteriorDensity_volume_regGaussianPrior {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (β : Fin k → ℝ) (y : Fin n → ℝ) :
    posteriorDensity volume (regGaussianPrior τ) (regSamplingDensity X σ) β y =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (regPostMean X σ τ y))
        (regPostCov X σ τ) (WithLp.toLp 2 β) := by
  rw [posteriorDensity_apply, priorPredictiveDensity_volume_regGaussianPrior X hσ hτ y,
    regGaussianPrior_mul_regSamplingDensity X hσ hτ β y,
    mul_div_cancel_left₀ _ (regJointConst_pos X hσ hτ y).ne']

/-- For any reference measure $\nu$ with positive prior predictive density at $y$,
`regPostMean X σ τ y` is the unique MAP estimate under the conjugate Gaussian prior. -/
theorem isUniqueMAPEstimate_regPostMean {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (ν : Measure (Fin k → ℝ)) {y : Fin n → ℝ}
    (hm : 0 < priorPredictiveDensity ν (regGaussianPrior τ) (regSamplingDensity X σ) y) :
    IsUniqueMAPEstimate
      (fun β ↦ posteriorDensity ν (regGaussianPrior τ) (regSamplingDensity X σ) β y)
      (regPostMean X σ τ y) := by
  set μ := regPostMean X σ τ y; set S := regPostCov X σ τ
  have hS := posDef_regPostCov X σ hτ; have hSinv := hS.inv
  have hpost : ∀ β : Fin k → ℝ,
      posteriorDensity ν (regGaussianPrior τ) (regSamplingDensity X σ) β y =
        (regJointConst X σ τ y /
          priorPredictiveDensity ν (regGaussianPrior τ) (regSamplingDensity X σ) y) *
          TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S
            (WithLp.toLp 2 β) := fun β ↦ by
    rw [posteriorDensity_apply, regGaussianPrior_mul_regSamplingDensity X hσ hτ β y,
      mul_div_right_comm]
  have hc_pos := div_pos (regJointConst_pos X hσ hτ y) hm
  have hpre_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) := by have hdet := hS.det_pos; positivity
  have hpdf_at_μ : TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S
      (WithLp.toLp 2 μ) =
      (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp
  rw [isUniqueMAPEstimate_iff, isMAPEstimate_iff]
  refine ⟨fun β ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hpost β, hpost μ, hpdf_at_μ]; refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    refine mul_le_of_le_one_right hpre_pos.le (Real.exp_le_one_iff.mpr ?_)
    have hsub : WithLp.toLp 2 β - WithLp.toLp 2 μ = WithLp.toLp 2 (β - μ) := rfl
    rw [hsub, toEuclideanLin_toLp, inner_toLp_eq_dotProduct]
    have hnn : 0 ≤ (β - μ) ⬝ᵥ (S⁻¹ *ᵥ (β - μ)) := by
      simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg (β - μ)
    linarith
  · rw [hpost β, hpost μ, hpdf_at_μ]; refine mul_lt_mul_of_pos_left ?_ hc_pos
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    refine mul_lt_of_lt_one_right hpre_pos (Real.exp_lt_one_iff.mpr ?_)
    have hsub : WithLp.toLp 2 β - WithLp.toLp 2 μ = WithLp.toLp 2 (β - μ) := rfl
    rw [hsub, toEuclideanLin_toLp, inner_toLp_eq_dotProduct]
    have hquad_pos : 0 < (β - μ) ⬝ᵥ (S⁻¹ *ᵥ (β - μ)) := by
      simpa only [star_trivial] using hSinv.dotProduct_mulVec_pos (sub_ne_zero.mpr hβ)
    linarith

/-- Specialization to Lebesgue reference measure `volume`: `regPostMean X σ τ y` is the unique
MAP estimate of the conjugate Gaussian posterior. -/
theorem isUniqueMAPEstimate_regPostMean_volume {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    IsUniqueMAPEstimate
      (fun β ↦ posteriorDensity volume (regGaussianPrior τ) (regSamplingDensity X σ) β y)
      (regPostMean X σ τ y) :=
  isUniqueMAPEstimate_regPostMean X hσ hτ volume (by
    rw [priorPredictiveDensity_volume_regGaussianPrior X hσ hτ y]
    exact regJointConst_pos X hσ hτ y)

private lemma multipleOlsEstimate_sub_regPostMean_eq {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate X y - regPostMean X σ τ y =
      (τ ^ 2)⁻¹ • (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ regPostMean X σ τ y) := by
  set H := (σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X
  set b := ProbabilityTheory.multipleOlsEstimate X y; set u := regPostMean X σ τ y
  have hH := ((ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX).smul
    (inv_pos.mpr (sq_pos_of_pos hσ))
  have hH_inv : H⁻¹ * H = 1 := H.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hH.det_pos.ne')
  have hu_eq : u = regPostCov X σ τ *ᵥ (H *ᵥ b) := by
    dsimp [u, b, H]; rw [ProbabilityTheory.gramMatrix_def, Matrix.smul_mulVec]
    exact regPostMean_eq_cov_mulVec_gram_multipleOlsEstimate hX σ τ y
  have hAu : regPostPrecision X σ τ *ᵥ u = H *ᵥ b := by
    rw [hu_eq, Matrix.mulVec_mulVec, regPostPrecision_mul_regPostCov X σ hτ, Matrix.one_mulVec]
  have hA_split : regPostPrecision X σ τ *ᵥ u = (τ ^ 2)⁻¹ • u + H *ᵥ u := by
    rw [regPostPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← ProbabilityTheory.gramMatrix_def]
  have hH_sub : H *ᵥ (b - u) = (τ ^ 2)⁻¹ • u := by
    rw [Matrix.mulVec_sub]; exact (eq_sub_of_add_eq (hA_split.symm.trans hAu)).symm
  calc b - u = (H⁻¹ * H) *ᵥ (b - u) := by rw [hH_inv, Matrix.one_mulVec]
    _ = H⁻¹ *ᵥ (H *ᵥ (b - u)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (τ ^ 2)⁻¹ • (H⁻¹ *ᵥ u) := by rw [hH_sub, Matrix.mulVec_smul]

private lemma dotProduct_multipleOlsEstimate_sub_dotProduct_regPostMean {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : Function.Injective X.mulVec) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate X y ⬝ᵥ ProbabilityTheory.multipleOlsEstimate X y -
        regPostMean X σ τ y ⬝ᵥ regPostMean X σ τ y =
      2 * (τ ^ 2)⁻¹ * (regPostMean X σ τ y ⬝ᵥ
          (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ regPostMean X σ τ y)) +
        ((τ ^ 2)⁻¹) ^ 2 * ((((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ
          regPostMean X σ τ y) ⬝ᵥ (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ
          regPostMean X σ τ y)) := by
  set b := ProbabilityTheory.multipleOlsEstimate X y; set u := regPostMean X σ τ y
  set H := (σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X
  have hdiff := multipleOlsEstimate_sub_regPostMean_eq hX hσ hτ y
  have hb_eq : b = u + (τ ^ 2)⁻¹ • (H⁻¹ *ᵥ u) := by rw [← hdiff]; abel
  have hsum : b + u = (2 : ℝ) • u + (τ ^ 2)⁻¹ • (H⁻¹ *ᵥ u) := by rw [hb_eq]; ext j; simp; ring
  have hsq : b ⬝ᵥ b - u ⬝ᵥ u = (b + u) ⬝ᵥ (b - u) := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b u]; ring
  rw [hsq, hsum, hdiff, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

/-- Unconditional Euclidean norm shrinkage: under full column rank, the conjugate Gaussian MAP /
posterior mean has Euclidean norm at most that of the OLS estimator. -/
theorem norm_regPostMean_le_norm_multipleOlsEstimate {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (regPostMean X σ τ y)‖ ≤
      ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y)‖ := by
  set b := ProbabilityTheory.multipleOlsEstimate X y; set u := regPostMean X σ τ y
  have hHinv := (((ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX).smul
    (inv_pos.mpr (sq_pos_of_pos hσ))).inv
  have hdiff := dotProduct_multipleOlsEstimate_sub_dotProduct_regPostMean hX hσ hτ y
  have h1 : 0 ≤ u ⬝ᵥ (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hHinv.posSemidef.dotProduct_mulVec_nonneg u
  have h2 := dotProduct_self_nonneg (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ u)
  have hτ2 : 0 < (τ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hτ)
  have hdot_le : u ⬝ᵥ u ≤ b ⬝ᵥ b := by
    have hnn : 0 ≤ b ⬝ᵥ b - u ⬝ᵥ u := by rw [hdiff]; positivity
    linarith
  have hsq_le : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 b‖ ^ 2 := by
    rwa [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
  nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (WithLp.toLp 2 b)]

/-- Strict Euclidean norm shrinkage: under full column rank, whenever the OLS estimator is nonzero,
the conjugate Gaussian MAP / posterior mean has strictly smaller Euclidean norm than the OLS
estimator. -/
theorem norm_regPostMean_lt_norm_multipleOlsEstimate {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ)
    (hb : ProbabilityTheory.multipleOlsEstimate X y ≠ 0) :
    ‖WithLp.toLp 2 (regPostMean X σ τ y)‖ <
      ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y)‖ := by
  set b := ProbabilityTheory.multipleOlsEstimate X y; set u := regPostMean X σ τ y
  have hHinv := (((ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX).smul
    (inv_pos.mpr (sq_pos_of_pos hσ))).inv
  have hu_ne : u ≠ 0 := fun hu ↦ hb (by
    have hsub := multipleOlsEstimate_sub_regPostMean_eq hX hσ hτ y
    change b - u = (τ ^ 2)⁻¹ • (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ u) at hsub
    rwa [hu, Matrix.mulVec_zero, smul_zero, sub_zero] at hsub)
  have hdiff := dotProduct_multipleOlsEstimate_sub_dotProduct_regPostMean hX hσ hτ y
  have h1 : 0 < u ⬝ᵥ (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hHinv.dotProduct_mulVec_pos hu_ne
  have h2 := dotProduct_self_nonneg (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ u)
  have hτ2 : 0 < (τ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hτ)
  have hdot_lt : u ⬝ᵥ u < b ⬝ᵥ b := by
    have hpos : 0 < b ⬝ᵥ b - u ⬝ᵥ u := by rw [hdiff]; positivity
    linarith
  have hsq_lt : ‖WithLp.toLp 2 u‖ ^ 2 < ‖WithLp.toLp 2 b‖ ^ 2 := by
    rwa [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
  nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (WithLp.toLp 2 b)]

/-- Orthonormal-column posterior covariance formula: when $X^\top X = I_k$ and $r = \tau^2 /
\sigma^2$, $\Sigma_{\mathrm{post}} = (\tau^2 / (1 + r)) I_k$. -/
theorem regPostCov_of_orthonormal {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    regPostCov X σ τ = (τ ^ 2 / (1 + τ ^ 2 / σ ^ 2)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hc_pos : 0 < (τ ^ 2)⁻¹ + (σ ^ 2)⁻¹ := add_pos (inv_pos.mpr hτ2) (inv_pos.mpr hσ2)
  rw [regPostCov_def, hX, ← add_smul, smul_one_inv hc_pos.ne']
  congr 1; field_simp [hσ2.ne', hτ2.ne']

/-- Orthonormal-column shrinkage formula: when $X^\top X = I_k$ and $r = \tau^2 / \sigma^2$,
$\beta_{\mathrm{post}}(y) = (r / (1 + r)) b$. -/
theorem regPostMean_of_orthonormal {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Fin n → ℝ) :
    let r := τ ^ 2 / σ ^ 2
    regPostMean X σ τ y = (r / (1 + r)) • ProbabilityTheory.multipleOlsEstimate X y := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hone_inv : (1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hols : ProbabilityTheory.multipleOlsEstimate X y = Xᵀ *ᵥ y := by
    rw [ProbabilityTheory.multipleOlsEstimate_def, ProbabilityTheory.gramMatrix_def, hX,
      hone_inv, Matrix.one_mulVec]
  rw [regPostMean_def, regPostCov_of_orthonormal hX hσ hτ, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, hols]
  congr 1; field_simp [hσ2.ne', hτ2.ne']

end ConjugatePosteriorAndShrinkage

/-! ### Section 4, Example 2 (Lines 900–924): Marginal Mean Response $\psi = w^\top \beta$ -/

section MeanResponse

/-- Prior variance $\sigma_\psi^2 = \tau^2 (w^\top w)$ of $\psi = w^\top \beta$. -/
def regMeanPriorVar {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) : ℝ := τ ^ 2 * (w ⬝ᵥ w)

/-- Definitional unfolding of `regMeanPriorVar`. -/
lemma regMeanPriorVar_def {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) :
    regMeanPriorVar τ w = τ ^ 2 * (w ⬝ᵥ w) := by rfl

/-- Positivity of `regMeanPriorVar` when $\tau > 0$ and $w \ne 0$. -/
lemma regMeanPriorVar_pos {k : ℕ} {τ : ℝ} (hτ : 0 < τ) {w : Fin k → ℝ} (hw : w ≠ 0) :
    0 < regMeanPriorVar τ w := by
  rw [regMeanPriorVar_def]; exact mul_pos (sq_pos_of_pos hτ) (dotProduct_self_pos_of_ne_zero hw)

/-- Posterior variance $\sigma_{\psi,\mathrm{post}}^2 = w^\top \Sigma_{\mathrm{post}} w$. -/
noncomputable def regMeanPostVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) : ℝ := w ⬝ᵥ (regPostCov X σ τ *ᵥ w)

/-- Definitional unfolding of `regMeanPostVar`. -/
lemma regMeanPostVar_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ) :
    regMeanPostVar X σ τ w = w ⬝ᵥ (regPostCov X σ τ *ᵥ w) := by rfl

/-- Positivity of `regMeanPostVar` when $\tau > 0$ and $w \ne 0$. -/
lemma regMeanPostVar_pos {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) {w : Fin k → ℝ} (hw : w ≠ 0) : 0 < regMeanPostVar X σ τ w := by
  rw [regMeanPostVar_def]
  simpa only [star_trivial] using (posDef_regPostCov X σ hτ).dotProduct_mulVec_pos hw

private lemma regMeanPriorVar_sub_regMeanPostVar_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : Fin k → ℝ) :
    regMeanPriorVar τ w - regMeanPostVar X σ τ w =
      (regPostCov X σ τ *ᵥ w) ⬝ᵥ (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ
        (regPostCov X σ τ *ᵥ w)) +
      τ ^ 2 * ((((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w)) ⬝ᵥ
        (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w))) := by
  set v := regPostCov X σ τ *ᵥ w; set H := (σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X
  have hτ2 : τ ^ 2 ≠ 0 := (sq_pos_of_pos hτ).ne'
  have hAv : regPostPrecision X σ τ *ᵥ v = w := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, regPostPrecision_mul_regPostCov X σ hτ, Matrix.one_mulVec]
  have hw_eq : w = (τ ^ 2)⁻¹ • v + H *ᵥ v := by
    rw [← hAv, regPostPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← ProbabilityTheory.gramMatrix_def]
  have hvv : w ⬝ᵥ v = (τ ^ 2)⁻¹ * (v ⬝ᵥ v) + v ⬝ᵥ (H *ᵥ v) := by
    conv_lhs => rw [hw_eq]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (H *ᵥ v) v]
  have hww : τ ^ 2 * (w ⬝ᵥ w) =
      (τ ^ 2)⁻¹ * (v ⬝ᵥ v) + 2 * (v ⬝ᵥ (H *ᵥ v)) + τ ^ 2 * ((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) := by
    conv_lhs => rw [hw_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (H *ᵥ v) v]
    field_simp [hτ2]; ring
  rw [regMeanPriorVar_def, regMeanPostVar_def]; change τ ^ 2 * (w ⬝ᵥ w) - w ⬝ᵥ v = _; linarith

/-- Unconditional variance reduction `regMeanPostVar X σ τ w ≤ regMeanPriorVar τ w` when
$\tau > 0$. -/
lemma regMeanPostVar_le_regMeanPriorVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (w : Fin k → ℝ) :
    regMeanPostVar X σ τ w ≤ regMeanPriorVar τ w := by
  have hdiff := regMeanPriorVar_sub_regMeanPostVar_eq X σ hτ w
  have hH_psd := (ProbabilityTheory.gramMatrix_posSemidef X).smul (inv_nonneg.mpr (sq_nonneg σ))
  have h1 : 0 ≤ (regPostCov X σ τ *ᵥ w) ⬝ᵥ
      (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w)) := by
    simpa only [star_trivial] using hH_psd.dotProduct_mulVec_nonneg (regPostCov X σ τ *ᵥ w)
  have hnn := mul_nonneg (sq_nonneg τ) (dotProduct_self_nonneg
    (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w)))
  linarith

/-- Strict posterior variance reduction $\sigma_{\psi,\mathrm{post}}^2 < \sigma_\psi^2$ under
full column rank and $w \ne 0$. -/
theorem regMeanPostVar_lt_regMeanPriorVar {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) : regMeanPostVar X σ τ w < regMeanPriorVar τ w := by
  have hdiff := regMeanPriorVar_sub_regMeanPostVar_eq X σ hτ w
  have hH := ((ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX).smul
    (inv_pos.mpr (sq_pos_of_pos hσ))
  have hv_ne : regPostCov X σ τ *ᵥ w ≠ 0 := fun hv ↦ by
    have hpos := regMeanPostVar_pos X σ hτ hw
    rw [regMeanPostVar_def, hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 : 0 < (regPostCov X σ τ *ᵥ w) ⬝ᵥ
      (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w)) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv_ne
  have hnn := mul_nonneg (sq_nonneg τ) (dotProduct_self_nonneg
    (((σ ^ 2)⁻¹ • ProbabilityTheory.gramMatrix X) *ᵥ (regPostCov X σ τ *ᵥ w)))
  linarith

/-- Posterior mean and MAP estimate $\psi_{\mathrm{MAP}}(y) = w^\top \beta_{\mathrm{post}}(y)$
for $\psi = w^\top \beta$. -/
noncomputable def regMeanMAP {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) : ℝ := w ⬝ᵥ regPostMean X σ τ y

/-- Definitional unfolding of `regMeanMAP`. -/
lemma regMeanMAP_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) : regMeanMAP X σ τ w y = w ⬝ᵥ regPostMean X σ τ y := by rfl

/-- Marginal prior density of $\psi = w^\top \beta$. -/
noncomputable def regMeanPriorDensity {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (ψ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (ENNReal.ofReal (regMeanPriorVar τ w)).toNNReal ψ

/-- Definitional unfolding of `regMeanPriorDensity`. -/
lemma regMeanPriorDensity_def {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) :
    regMeanPriorDensity τ w =
      ProbabilityTheory.gaussianPDFReal 0 (ENNReal.ofReal (regMeanPriorVar τ w)).toNNReal := by rfl

/-- Evaluation of `regMeanPriorDensity` at $\psi$. -/
@[simp, grind =]
lemma regMeanPriorDensity_apply {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (ψ : ℝ) :
    regMeanPriorDensity τ w ψ =
      ProbabilityTheory.gaussianPDFReal 0
        (ENNReal.ofReal (regMeanPriorVar τ w)).toNNReal ψ := by rfl

/-- Marginal posterior density of $\psi = w^\top \beta$. -/
noncomputable def regMeanPostDensity {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) (ψ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (regMeanMAP X σ τ w y)
    (ENNReal.ofReal (regMeanPostVar X σ τ w)).toNNReal ψ

/-- Definitional unfolding of `regMeanPostDensity`. -/
lemma regMeanPostDensity_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) :
    regMeanPostDensity X σ τ w y = ProbabilityTheory.gaussianPDFReal (regMeanMAP X σ τ w y)
      (ENNReal.ofReal (regMeanPostVar X σ τ w)).toNNReal := by rfl

/-- Evaluation of `regMeanPostDensity` at $\psi$. -/
@[simp, grind =]
lemma regMeanPostDensity_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) (ψ : ℝ) :
    regMeanPostDensity X σ τ w y ψ = ProbabilityTheory.gaussianPDFReal (regMeanMAP X σ τ w y)
      (ENNReal.ofReal (regMeanPostVar X σ τ w)).toNNReal ψ := by rfl

/-- Pushforward of the $N_k(0, \tau^2 I_k)$ prior measure along $\beta \mapsto w^\top \beta$ is
the 1D Gaussian $N(0, \sigma_\psi^2)$. -/
theorem map_multivariateGaussian_regGaussianPrior_dotProduct {k : ℕ} (τ : ℝ) (w : Fin k → ℝ) :
    (multivariateGaussian 0 ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun β ↦ w ⬝ᵥ β.ofLp) =
      gaussianReal 0 (ENNReal.ofReal (regMeanPriorVar τ w)).toNNReal := by
  have hS : ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have hm := map_multivariateGaussian_dotProduct (0 : Fin k → ℝ) hS w
  have hz : (WithLp.toLp 2 (0 : Fin k → ℝ)) = 0 := rfl
  rwa [hz, dotProduct_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← regMeanPriorVar_def] at hm

/-- Pushforward of the $N_k(\beta_{\mathrm{post}}(y), \Sigma_{\mathrm{post}})$ posterior measure
along $\beta \mapsto w^\top \beta$ is $N(\psi_{\mathrm{MAP}}(y), \sigma_{\psi,\mathrm{post}}^2)$.
-/
theorem map_multivariateGaussian_regPost_dotProduct {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : Fin k → ℝ) (y : Fin n → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (regPostMean X σ τ y)) (regPostCov X σ τ)).map
        (fun β ↦ w ⬝ᵥ β.ofLp) =
      gaussianReal (regMeanMAP X σ τ w y)
        (ENNReal.ofReal (regMeanPostVar X σ τ w)).toNNReal := by
  rw [regMeanMAP_def, regMeanPostVar_def]
  exact map_multivariateGaussian_dotProduct (regPostMean X σ τ y)
    (posDef_regPostCov X σ hτ).posSemidef w

/-- Relative belief estimate $\psi_{RB}(y) = (1 - \sigma_{\psi,\mathrm{post}}^2 /
\sigma_\psi^2)^{-1} \psi_{\mathrm{MAP}}(y)$ of the mean response $\psi = w^\top \beta$. -/
noncomputable def regMeanRB {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (1 - regMeanPostVar X σ τ w / regMeanPriorVar τ w)⁻¹ * regMeanMAP X σ τ w y

/-- Definitional unfolding of `regMeanRB`. -/
lemma regMeanRB_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) :
    regMeanRB X σ τ w y =
      (1 - regMeanPostVar X σ τ w / regMeanPriorVar τ w)⁻¹ * regMeanMAP X σ τ w y := by rfl

/-- Evaluation of `regMeanRB`. -/
@[simp, grind =]
lemma regMeanRB_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) :
    regMeanRB X σ τ w y =
      (1 - regMeanPostVar X σ τ w / regMeanPriorVar τ w)⁻¹ * regMeanMAP X σ τ w y := by rfl

/-- Unique relative belief optimality of `regMeanRB` for the marginal Gaussian prior and
posterior densities of $\psi = w^\top \beta$. -/
theorem isUniqueRelativeBeliefEstimate_regMeanRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    IsUniqueRelativeBeliefEstimate (regMeanPriorDensity τ w) (regMeanPostDensity X σ τ w y)
      (regMeanRB X σ τ w y) := by
  rw [regMeanPriorDensity_def, regMeanPostDensity_def, regMeanRB_def]
  exact isUniqueRelativeBeliefEstimate_gaussianPDFReal (regMeanPostVar_pos X σ hτ hw)
    (regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw)

/-- Unconditional inequality $|\psi_{\mathrm{MAP}}(y)| \le |\psi_{RB}(y)|$. -/
theorem abs_regMeanMAP_le_abs_regMeanRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    |regMeanMAP X σ τ w y| ≤ |regMeanRB X σ τ w y| := by
  rw [regMeanRB_def]
  exact abs_le_abs_rb_of_var_lt (regMeanPostVar_pos X σ hτ hw)
    (regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw)

/-- Strict inequality $|\psi_{\mathrm{MAP}}(y)| < |\psi_{RB}(y)|$ whenever
$\psi_{\mathrm{MAP}}(y) \ne 0$. -/
theorem abs_regMeanMAP_lt_abs_regMeanRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) {y : Fin n → ℝ} (hmap : regMeanMAP X σ τ w y ≠ 0) :
    |regMeanMAP X σ τ w y| < |regMeanRB X σ τ w y| := by
  rw [regMeanRB_def]
  exact abs_lt_abs_rb_of_var_lt (regMeanPostVar_pos X σ hτ hw)
    (regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw) hmap

/-- Large-prior-variance limit: $\psi_{RB}(y) \to w^\top b$ as $\tau \to \infty$. -/
theorem tendsto_regMeanRB_atTop {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ) {w : Fin k → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) :
    Tendsto (fun τ ↦ regMeanRB X σ τ w y) atTop
      (𝓝 (w ⬝ᵥ ProbabilityTheory.multipleOlsEstimate X y)) := by
  set b := ProbabilityTheory.multipleOlsEstimate X y
  set G := ProbabilityTheory.gramMatrix X; set H := (σ ^ 2)⁻¹ • G
  have hG := (ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX
  have hτ2_inv : Tendsto (fun τ : ℝ ↦ (τ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hcoord : ∀ j : Fin k, Tendsto (fun τ ↦ regPostMean X σ τ y j) atTop (𝓝 (b j)) := fun j ↦ by
    let B : ℝ := (∑ l : Fin k, |H⁻¹ j l|) * √(b ⬝ᵥ b)
    have hbound : ∀ᶠ τ : ℝ in atTop,
        -((τ ^ 2)⁻¹ * B) ≤ b j - regPostMean X σ τ y j ∧
          b j - regPostMean X σ τ y j ≤ (τ ^ 2)⁻¹ * B := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hdiff := multipleOlsEstimate_sub_regPostMean_eq hX hσ hτ y
      change b - regPostMean X σ τ y = (τ ^ 2)⁻¹ • (H⁻¹ *ᵥ regPostMean X σ τ y) at hdiff
      have hsq : ‖WithLp.toLp 2 (regPostMean X σ τ y)‖ ^ 2 ≤ ‖WithLp.toLp 2 b‖ ^ 2 := by
        have hle := norm_regPostMean_le_norm_multipleOlsEstimate hX hσ hτ y; gcongr
      have hdot_le : regPostMean X σ τ y ⬝ᵥ regPostMean X σ τ y ≤ b ⬝ᵥ b := by
        rwa [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct] at hsq
      have hcomp_le : ∀ l : Fin k, |regPostMean X σ τ y l| ≤ √(b ⬝ᵥ b) := fun l ↦ by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((sq_apply_le_dotProduct_self _ l).trans hdot_le)
      have hj_eq : b j - regPostMean X σ τ y j =
          (τ ^ 2)⁻¹ * ∑ l : Fin k, H⁻¹ j l * regPostMean X σ τ y l := by
        have hrow := congrFun hdiff j
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using hrow
      refine abs_le.mp ?_
      rw [hj_eq, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hτ))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg τ))
      calc |∑ l : Fin k, H⁻¹ j l * regPostMean X σ τ y l|
          ≤ ∑ l : Fin k, |H⁻¹ j l * regPostMean X σ τ y l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin k, |H⁻¹ j l| * |regPostMean X σ τ y l| := by simp_rw [abs_mul]
        _ ≤ ∑ l : Fin k, |H⁻¹ j l| * √(b ⬝ᵥ b) := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hcomp_le l) (abs_nonneg _)
        _ = B := by rw [← Finset.sum_mul]
    have htend_rhs : Tendsto (fun τ : ℝ ↦ (τ ^ 2)⁻¹ * B) atTop (𝓝 0) := by
      simpa [zero_mul] using hτ2_inv.mul_const B
    have hdiff_zero : Tendsto (fun τ ↦ b j - regPostMean X σ τ y j) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [neg_zero] using htend_rhs.neg)
        htend_rhs (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    simpa [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := b j)).sub hdiff_zero
  have hmap_tend : Tendsto (fun τ ↦ regMeanMAP X σ τ w y) atTop (𝓝 (w ⬝ᵥ b)) := by
    simp_rw [regMeanMAP_def, dotProduct]
    exact tendsto_finset_sum_nhds Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hcoord j)
  have hHeq : (σ⁻¹ • X)ᵀ * (σ⁻¹ • X) = H := by
    dsimp [H, G]; rw [ProbabilityTheory.gramMatrix_def]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have hvar_upper : ∀ᶠ τ : ℝ in atTop, regMeanPostVar X σ τ w ≤ w ⬝ᵥ (H⁻¹ *ᵥ w) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hle := ProbabilityTheory.inv_ridgePrecision_le_inv_gram
      (by rw [hHeq]; exact hG.smul (inv_pos.mpr (sq_pos_of_pos hσ)))
      (fun _ : Fin k ↦ (inv_pos.mpr (sq_pos_of_pos hτ)).le)
    rw [← regPostCov_eq_inv_ridgePrecision, hHeq] at hle
    have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg w
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
    rw [regMeanPostVar_def]; linarith
  have hratio_bound : ∀ᶠ τ : ℝ in atTop, 0 ≤ regMeanPostVar X σ τ w / regMeanPriorVar τ w ∧
      regMeanPostVar X σ τ w / regMeanPriorVar τ w ≤
        (τ ^ 2)⁻¹ * ((w ⬝ᵥ (H⁻¹ *ᵥ w)) / (w ⬝ᵥ w)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hvar_upper] with τ hτ hup
    refine ⟨div_nonneg (regMeanPostVar_pos X σ hτ hw).le (regMeanPriorVar_pos hτ hw).le, ?_⟩
    rw [regMeanPriorVar_def]
    calc regMeanPostVar X σ τ w / (τ ^ 2 * (w ⬝ᵥ w))
        ≤ (w ⬝ᵥ (H⁻¹ *ᵥ w)) / (τ ^ 2 * (w ⬝ᵥ w)) := div_le_div_of_nonneg_right hup
          (mul_pos (sq_pos_of_pos hτ) (dotProduct_self_pos_of_ne_zero hw)).le
      _ = (τ ^ 2)⁻¹ * ((w ⬝ᵥ (H⁻¹ *ᵥ w)) / (w ⬝ᵥ w)) := by ring
  have hratio_tend : Tendsto (fun τ ↦ regMeanPostVar X σ τ w / regMeanPriorVar τ w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [zero_mul] using hτ2_inv.mul_const ((w ⬝ᵥ (H⁻¹ *ᵥ w)) / (w ⬝ᵥ w)))
      (hratio_bound.mono fun _ h ↦ h.1) (hratio_bound.mono fun _ h ↦ h.2)
  have hpref_tend :
      Tendsto (fun τ ↦ (1 - regMeanPostVar X σ τ w / regMeanPriorVar τ w)⁻¹) atTop (𝓝 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hratio_tend
    rw [sub_zero] at hsub; simpa [inv_one] using hsub.inv₀ one_ne_zero
  simp_rw [regMeanRB_def]; simpa [one_mul] using hpref_tend.mul hmap_tend

/-- Orthonormal-column identity: when $X^\top X = I_k$ and $w \ne 0$, $\psi_{RB}(y) = w^\top b$.
-/
theorem regMeanRB_of_orthonormal {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ} (hw : w ≠ 0) (y : Fin n → ℝ) :
    regMeanRB X σ τ w y = w ⬝ᵥ ProbabilityTheory.multipleOlsEstimate X y := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ; have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hw2 : (w ⬝ᵥ w) ≠ 0 := (dotProduct_self_pos_of_ne_zero hw).ne'
  have hpostVar : regMeanPostVar X σ τ w = (τ ^ 2 / (1 + τ ^ 2 / σ ^ 2)) * (w ⬝ᵥ w) := by
    rw [regMeanPostVar_def, regPostCov_of_orthonormal hX hσ hτ, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hmap : regMeanMAP X σ τ w y = ((τ ^ 2 / σ ^ 2) / (1 + τ ^ 2 / σ ^ 2)) *
      (w ⬝ᵥ ProbabilityTheory.multipleOlsEstimate X y) := by
    rw [regMeanMAP_def, regPostMean_of_orthonormal hX hσ hτ y, dotProduct_smul, smul_eq_mul]
  rw [regMeanRB_def, hpostVar, regMeanPriorVar_def, hmap]; field_simp [hσ2.ne', hτ2.ne', hw2]; ring

end MeanResponse

/-! ### Section 4, Example 2 (Lines 925–952): Prediction $z$ at $w$, Dispersion Repair, and Erratum
-/

section PredictiveInference

/-- Prior predictive variance $\sigma_{\mathrm{prior}}^2(z) = \sigma^2 + \tau^2 (w^\top w)$. -/
def regPredPriorVar {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) : ℝ := σ ^ 2 + τ ^ 2 * (w ⬝ᵥ w)

/-- Definitional unfolding of `regPredPriorVar`. -/
lemma regPredPriorVar_def {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) :
    regPredPriorVar σ τ w = σ ^ 2 + τ ^ 2 * (w ⬝ᵥ w) := by rfl

/-- Positivity of `regPredPriorVar` when $\sigma > 0$. -/
lemma regPredPriorVar_pos {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) (w : Fin k → ℝ) :
    0 < regPredPriorVar σ τ w := by
  rw [regPredPriorVar_def]
  have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2 : 0 ≤ τ ^ 2 * (w ⬝ᵥ w) := mul_nonneg (sq_nonneg τ) (dotProduct_self_nonneg w)
  linarith

/-- Posterior predictive variance $\sigma_{\mathrm{post}}^2(z) = \sigma^2 + w^\top
\Sigma_{\mathrm{post}} w$. -/
noncomputable def regPredPostVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) : ℝ := σ ^ 2 + w ⬝ᵥ (regPostCov X σ τ *ᵥ w)

/-- Definitional unfolding of `regPredPostVar`. -/
lemma regPredPostVar_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ) :
    regPredPostVar X σ τ w = σ ^ 2 + w ⬝ᵥ (regPostCov X σ τ *ᵥ w) := by rfl

/-- Positivity of `regPredPostVar` when $\sigma > 0$ and $\tau > 0$. -/
lemma regPredPostVar_pos {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (w : Fin k → ℝ) : 0 < regPredPostVar X σ τ w := by
  rw [regPredPostVar_def]
  have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2 : 0 ≤ w ⬝ᵥ (regPostCov X σ τ *ᵥ w) := by
    simpa only [star_trivial] using (posDef_regPostCov X σ hτ).posSemidef.dotProduct_mulVec_nonneg w
  linarith

/-- Posterior predictive mean $\mu_{\mathrm{post}}(z) = z_{\mathrm{MAP}}(y) = w^\top
\beta_{\mathrm{post}}(y)$. -/
noncomputable def regPredPostMean {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) : ℝ := w ⬝ᵥ regPostMean X σ τ y

/-- Definitional unfolding of `regPredPostMean`. -/
lemma regPredPostMean_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) : regPredPostMean X σ τ w y = w ⬝ᵥ regPostMean X σ τ y := by rfl

/-- Coincidence $\mu_{\mathrm{post}}(z) = \psi_{\mathrm{MAP}}(y)$. -/
theorem regPredPostMean_eq_regMeanMAP {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) :
    regPredPostMean X σ τ w y = regMeanMAP X σ τ w y := by
  rw [regPredPostMean_def, regMeanMAP_def]

/-- Variance gap identity $\sigma_{\mathrm{prior}}^2(z) - \sigma_{\mathrm{post}}^2(z) =
\sigma_\psi^2 - \sigma_{\psi,\mathrm{post}}^2$. -/
theorem regPredPriorVar_sub_regPredPostVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) :
    regPredPriorVar σ τ w - regPredPostVar X σ τ w =
      regMeanPriorVar τ w - regMeanPostVar X σ τ w := by
  rw [regPredPriorVar_def, regPredPostVar_def, regMeanPriorVar_def, regMeanPostVar_def]; ring

/-- Strict predictive variance reduction $\sigma_{\mathrm{post}}^2(z) <
\sigma_{\mathrm{prior}}^2(z)$ under full column rank and $w \ne 0$. -/
theorem regPredPostVar_lt_regPredPriorVar {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) : regPredPostVar X σ τ w < regPredPriorVar σ τ w := by
  have hlt := regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw
  have hgap := regPredPriorVar_sub_regPredPostVar X σ τ w; linarith

/-- Prior predictive density of a future response $z$ at $w$. -/
noncomputable def regPredPriorDensity {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (ENNReal.ofReal (regPredPriorVar σ τ w)).toNNReal z

/-- Definitional unfolding of `regPredPriorDensity`. -/
lemma regPredPriorDensity_def {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) :
    regPredPriorDensity σ τ w =
      ProbabilityTheory.gaussianPDFReal 0
        (ENNReal.ofReal (regPredPriorVar σ τ w)).toNNReal := by rfl

/-- Evaluation of `regPredPriorDensity` at $z$. -/
@[simp, grind =]
lemma regPredPriorDensity_apply {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) (z : ℝ) :
    regPredPriorDensity σ τ w z =
      ProbabilityTheory.gaussianPDFReal 0
        (ENNReal.ofReal (regPredPriorVar σ τ w)).toNNReal z := by rfl

/-- Posterior predictive density of a future response $z$ at $w$. -/
noncomputable def regPredPostDensity {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (regPredPostMean X σ τ w y)
    (ENNReal.ofReal (regPredPostVar X σ τ w)).toNNReal z

/-- Definitional unfolding of `regPredPostDensity`. -/
lemma regPredPostDensity_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) :
    regPredPostDensity X σ τ w y = ProbabilityTheory.gaussianPDFReal (regPredPostMean X σ τ w y)
      (ENNReal.ofReal (regPredPostVar X σ τ w)).toNNReal := by rfl

/-- Evaluation of `regPredPostDensity` at $z$. -/
@[simp, grind =]
lemma regPredPostDensity_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ)
    (w : Fin k → ℝ) (y : Fin n → ℝ) (z : ℝ) :
    regPredPostDensity X σ τ w y z = ProbabilityTheory.gaussianPDFReal (regPredPostMean X σ τ w y)
      (ENNReal.ofReal (regPredPostVar X σ τ w)).toNNReal z := by rfl

/-- Prior predictive law of $z = w^\top \beta + e_{\mathrm{new}}$ under independent
$\beta \sim N_k(0, \tau^2 I_k)$ and $e_{\mathrm{new}} \sim N(0, \sigma^2)$. -/
theorem map_prod_multivariateGaussian_prior_add {k : ℕ} (σ τ : ℝ) (w : Fin k → ℝ) :
    let P := (multivariateGaussian 0 ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))).prod
      (gaussianReal 0 (ENNReal.ofReal (σ ^ 2)).toNNReal)
    P.map (fun p ↦ w ⬝ᵥ p.1.ofLp + p.2) =
      gaussianReal 0 (ENNReal.ofReal (regPredPriorVar σ τ w)).toNNReal := by
  have hz : (0 : EuclideanSpace ℝ (Fin k)) = WithLp.toLp 2 0 := rfl
  have hS : ((τ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have hm := map_prod_multivariateGaussian_add (0 : Fin k → ℝ) hS w σ
  rwa [← hz, dotProduct_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← regPredPriorVar_def] at hm

/-- Posterior predictive law of $z = w^\top \beta + e_{\mathrm{new}}$ under independent
$\beta \mid y \sim N_k(\beta_{\mathrm{post}}(y), \Sigma_{\mathrm{post}})$ and
$e_{\mathrm{new}} \sim N(0, \sigma^2)$. -/
theorem map_prod_multivariateGaussian_post_add {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : Fin k → ℝ) (y : Fin n → ℝ) :
    let P := (multivariateGaussian (WithLp.toLp 2 (regPostMean X σ τ y))
      (regPostCov X σ τ)).prod (gaussianReal 0 (ENNReal.ofReal (σ ^ 2)).toNNReal)
    P.map (fun p ↦ w ⬝ᵥ p.1.ofLp + p.2) =
      gaussianReal (regPredPostMean X σ τ w y)
        (ENNReal.ofReal (regPredPostVar X σ τ w)).toNNReal := by
  rw [regPredPostMean_def, regPredPostVar_def]
  exact map_prod_multivariateGaussian_add (regPostMean X σ τ y)
    (posDef_regPostCov X σ hτ).posSemidef w σ

/-- Relative belief prediction $z_{RB}(y) = (1 - \sigma_{\mathrm{post}}^2(z) /
\sigma_{\mathrm{prior}}^2(z))^{-1} \mu_{\mathrm{post}}(z)$ at $w$. -/
noncomputable def regPredRB {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (1 - regPredPostVar X σ τ w / regPredPriorVar σ τ w)⁻¹ * regPredPostMean X σ τ w y

/-- Definitional unfolding of `regPredRB`. -/
lemma regPredRB_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) :
    regPredRB X σ τ w y =
      (1 - regPredPostVar X σ τ w / regPredPriorVar σ τ w)⁻¹ * regPredPostMean X σ τ w y := by rfl

/-- Evaluation of `regPredRB`. -/
@[simp, grind =]
lemma regPredRB_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ)
    (y : Fin n → ℝ) :
    regPredRB X σ τ w y =
      (1 - regPredPostVar X σ τ w / regPredPriorVar σ τ w)⁻¹ * regPredPostMean X σ τ w y := by rfl

/-- Unique relative belief optimality of `regPredRB` for the predictive Gaussian prior and
posterior densities of $z$ at $w$. -/
theorem isUniqueRelativeBeliefEstimate_regPredRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    IsUniqueRelativeBeliefEstimate (regPredPriorDensity σ τ w) (regPredPostDensity X σ τ w y)
      (regPredRB X σ τ w y) := by
  rw [regPredPriorDensity_def, regPredPostDensity_def, regPredRB_def]
  exact isUniqueRelativeBeliefEstimate_gaussianPDFReal (regPredPostVar_pos X hσ hτ w)
    (regPredPostVar_lt_regPredPriorVar hX hσ hτ hw)

/-- Unconditional inequality $|\mu_{\mathrm{post}}(z)| \le |z_{RB}(y)|$. -/
theorem abs_regPredPostMean_le_abs_regPredRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    |regPredPostMean X σ τ w y| ≤ |regPredRB X σ τ w y| := by
  rw [regPredRB_def]
  exact abs_le_abs_rb_of_var_lt (regPredPostVar_pos X hσ hτ w)
    (regPredPostVar_lt_regPredPriorVar hX hσ hτ hw)

/-- Strict inequality $|\mu_{\mathrm{post}}(z)| < |z_{RB}(y)|$ whenever
$\mu_{\mathrm{post}}(z) \ne 0$. -/
theorem abs_regPredPostMean_lt_abs_regPredRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) {y : Fin n → ℝ} (hmap : regPredPostMean X σ τ w y ≠ 0) :
    |regPredPostMean X σ τ w y| < |regPredRB X σ τ w y| := by
  rw [regPredRB_def]
  exact abs_lt_abs_rb_of_var_lt (regPredPostVar_pos X hσ hτ w)
    (regPredPostVar_lt_regPredPriorVar hX hσ hτ hw) hmap

/-- Repaired dispersion identity (variance-ratio form): for every full-rank design matrix $X$ and
nonzero predictor $w$, $z_{RB}(y) = (\sigma_{\mathrm{prior}}^2(z) / \sigma_\psi^2)\,
\psi_{RB}(y)$. -/
theorem regPredRB_eq_varRatio_mul_regMeanRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    regPredRB X σ τ w y = (regPredPriorVar σ τ w / regMeanPriorVar τ w) * regMeanRB X σ τ w y := by
  have hmv_pos := regMeanPriorVar_pos hτ hw
  have hpv_pos := regPredPriorVar_pos hσ τ w
  have hgap_pos : 0 < regMeanPriorVar τ w - regMeanPostVar X σ τ w :=
    sub_pos.mpr (regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw)
  have hgap_eq := regPredPriorVar_sub_regPredPostVar X σ τ w
  rw [regPredRB_def, regMeanRB_def, regPredPostMean_eq_regMeanMAP]
  have h1 : 1 - regPredPostVar X σ τ w / regPredPriorVar σ τ w =
      (regMeanPriorVar τ w - regMeanPostVar X σ τ w) / regPredPriorVar σ τ w := by
    rw [← hgap_eq]; field_simp [hpv_pos.ne']
  have h2 : 1 - regMeanPostVar X σ τ w / regMeanPriorVar τ w =
      (regMeanPriorVar τ w - regMeanPostVar X σ τ w) / regMeanPriorVar τ w := by
    field_simp [hmv_pos.ne']
  rw [h1, h2]; field_simp [hpv_pos.ne', hmv_pos.ne', hgap_pos.ne']

/-- Repaired dispersion identity (explicit norm-weighted form): for every full-rank design matrix
$X$ and nonzero predictor $w$, $z_{RB}(y) = (1 + \sigma^2 / (\tau^2 (w^\top w)))\, \psi_{RB}(y)$.
-/
theorem regPredRB_eq_one_add_div_mul_regMeanRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    regPredRB X σ τ w y = (1 + σ ^ 2 / (τ ^ 2 * (w ⬝ᵥ w))) * regMeanRB X σ τ w y := by
  rw [regPredRB_eq_varRatio_mul_regMeanRB hX hσ hτ hw y, regPredPriorVar_def, regMeanPriorVar_def]
  have hw2 : w ⬝ᵥ w ≠ 0 := (dotProduct_self_pos_of_ne_zero hw).ne'
  field_simp [hτ.ne', hw2]; ring

/-- Unit-predictor specialization: when $w^\top w = 1$, $z_{RB}(y) = (1 + \sigma^2 / \tau^2)\,
\psi_{RB}(y)$. -/
theorem regPredRB_of_dotProduct_eq_one {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw_unit : w ⬝ᵥ w = 1) (y : Fin n → ℝ) :
    regPredRB X σ τ w y = (1 + σ ^ 2 / τ ^ 2) * regMeanRB X σ τ w y := by
  have hw : w ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hw_unit; exact zero_ne_one hw_unit
  rw [regPredRB_eq_one_add_div_mul_regMeanRB hX hσ hτ hw y, hw_unit, mul_one]

/-- Unconditional dispersion ordering $|\psi_{RB}(y)| \le |z_{RB}(y)|$. -/
theorem abs_regMeanRB_le_abs_regPredRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) :
    |regMeanRB X σ τ w y| ≤ |regPredRB X σ τ w y| := by
  rw [regPredRB_eq_one_add_div_mul_regMeanRB hX hσ hτ hw y, abs_mul]
  have hpos : 0 < σ ^ 2 / (τ ^ 2 * (w ⬝ᵥ w)) :=
    div_pos (sq_pos_of_pos hσ) (mul_pos (sq_pos_of_pos hτ) (dotProduct_self_pos_of_ne_zero hw))
  have hfac_gt : 1 < 1 + σ ^ 2 / (τ ^ 2 * (w ⬝ᵥ w)) := by linarith
  rw [abs_of_pos (zero_lt_one.trans hfac_gt)]
  exact le_mul_of_one_le_left (abs_nonneg _) hfac_gt.le

/-- Strict dispersion ordering $|\psi_{RB}(y)| < |z_{RB}(y)|$ whenever $\psi_{\mathrm{MAP}}(y)
\ne 0$, reversing the printed prose comparison. -/
theorem abs_regMeanRB_lt_abs_regPredRB {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.mulVec) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {w : Fin k → ℝ}
    (hw : w ≠ 0) {y : Fin n → ℝ} (hmap : regMeanMAP X σ τ w y ≠ 0) :
    |regMeanRB X σ τ w y| < |regPredRB X σ τ w y| := by
  have hrb_ne : regMeanRB X σ τ w y ≠ 0 := by
    have hlt := regMeanPostVar_lt_regMeanPriorVar hX hσ hτ hw
    have hsub_ne := (sub_pos.mpr ((div_lt_one (regMeanPriorVar_pos hτ hw)).mpr hlt)).ne'
    rw [regMeanRB_def]; exact mul_ne_zero (inv_ne_zero hsub_ne) hmap
  rw [regPredRB_eq_one_add_div_mul_regMeanRB hX hσ hτ hw y, abs_mul]
  have hpos : 0 < σ ^ 2 / (τ ^ 2 * (w ⬝ᵥ w)) :=
    div_pos (sq_pos_of_pos hσ) (mul_pos (sq_pos_of_pos hτ) (dotProduct_self_pos_of_ne_zero hw))
  have hfac_gt : 1 < 1 + σ ^ 2 / (τ ^ 2 * (w ⬝ᵥ w)) := by linarith
  rw [abs_of_pos (zero_lt_one.trans hfac_gt)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hrb_ne) hfac_gt

/-- Concrete full-rank counterexample disproving both the printed dispersion formula
$z_{RB}(y) = (1 + \sigma^2/\tau^2)\,\psi_{RB}(y)$ and the printed prose comparison asserting that
$\psi_{RB}(y)$ is more dispersed than $z_{RB}(y)$. -/
theorem exists_regPredRB_ne_printed_dispersion :
    ∃ (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (σ τ : ℝ) (w : Fin k → ℝ) (y : Fin n → ℝ),
      0 < σ ∧ 0 < τ ∧ Function.Injective X.mulVec ∧ w ≠ 0 ∧
        regPredRB X σ τ w y ≠ (1 + σ ^ 2 / τ ^ 2) * regMeanRB X σ τ w y ∧
        |regMeanRB X σ τ w y| < |regPredRB X σ τ w y| := by
  have hX : Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := fun u v huv ↦ by
    simpa only [Matrix.one_mulVec] using huv
  have hw : (fun _ : Fin 1 ↦ (2 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hX_orth : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 := by simp
  have hone_inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hm_rb : regMeanRB (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ ↦ 2) (fun _ ↦ 1) = 2 := by
    rw [regMeanRB_of_orthonormal hX_orth one_pos one_pos hw,
      ProbabilityTheory.multipleOlsEstimate_def, ProbabilityTheory.gramMatrix_def, hX_orth,
      hone_inv, Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mulVec]
    simp [dotProduct]
  have hp_rb : regPredRB (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ ↦ 2) (fun _ ↦ 1) = 5 / 2 := by
    rw [regPredRB_eq_one_add_div_mul_regMeanRB hX one_pos one_pos hw, hm_rb]
    simp [dotProduct]; norm_num
  refine ⟨1, 1, 1, 1, 1, (fun _ ↦ 2), (fun _ ↦ 1), one_pos, one_pos, hX, hw, ?_, ?_⟩
  · rw [hp_rb, hm_rb]; norm_num
  · rw [hm_rb, hp_rb]; norm_num

end PredictiveInference

end Papers.arxiv_2406_08732
